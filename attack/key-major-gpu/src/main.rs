//! Key-major join on the GPU.
//!
//! usage:
//!   key_major_gpu verify <b> <lo> <hi> <t> <k> <j> [kb]   GPU over every key vs brute force
//!   key_major_gpu bench <b> <t> <k> <j> <groups> <keys_per_group> <seed> [kb] [pfrac] [bfrac]
//!   key_major_gpu verify-keys <b> <t> <k> <j> <klow> <dt>...  GPU keys vs a CPU join (whole base range)
//!   key_major_gpu client <b> <field_size> <fields> <seed>  the client's own GPU nice-only path
//!   key_major_gpu nicetest                                 exact check kernel vs the host
mod gpu;
mod host;
mod kernels;
mod reference;

use anyhow::{Context, Result, ensure};
use cubecl::prelude::*;
use gpu::{Gpu, Options};
use host::Shape;
use std::time::Instant;

type Rt = cubecl::wgpu::WgpuRuntime;

fn arg<T: std::str::FromStr>(a: &[String], i: usize, name: &str) -> Result<T> {
    a.get(i)
        .with_context(|| format!("missing <{name}>"))?
        .parse::<T>()
        .map_err(|_| anyhow::anyhow!("bad <{name}>"))
}

fn device() -> (ComputeClient<Rt>, String) {
    let dev = cubecl::wgpu::WgpuDevice::default();
    let setup = cubecl::wgpu::init_setup::<cubecl::wgpu::AutoGraphicsApi>(&dev, Default::default());
    let info = setup.adapter.get_info();
    let client = Rt::client(&dev);
    let name = format!("{} ({:?}, {})", info.name, info.backend, <Rt as Runtime>::name(&client));
    (client, name)
}

fn threads() -> usize {
    std::thread::available_parallelism().map_or(4, |n| n.get())
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let mut x = self.0;
        x ^= x >> 33;
        x = x.wrapping_mul(0xff51afd7ed558ccd);
        x ^ (x >> 33)
    }
}

fn verify(a: &[String]) -> Result<()> {
    let b: u32 = arg(a, 2, "b")?;
    let lo: u128 = arg(a, 3, "lo")?;
    let hi: u128 = arg(a, 4, "hi")?;
    let (t, k, j): (u32, u32, u32) = (arg(a, 5, "t")?, arg(a, 6, "k")?, arg(a, 7, "j")?);
    let kb: u32 = arg(a, 8, "kb").unwrap_or(16);
    let sh = Shape::new(b, lo, hi, t, k, j)?;
    println!(
        "b={b} L={} t={t} k={k} j={j} f0={} o={} QD={} blocks P in [{}, {}] roots {:?}",
        sh.l, sh.f0, sh.o, sh.qd, sh.pmin, sh.pmax, sh.roots
    );
    let (client, name) = device();
    println!("device: {name}");
    let opt = Options { kb, pfrac: 1.0, bfrac: 1.0, ccap: 1 << 22, read_cands: true };
    let mut g = Gpu::new(client, sh.clone(), opt, threads())?;
    println!("prefix list {} bottom prefixes {} (setup {:.2}s)", g.ntl_total, g.nbp_total, g.setup_secs);
    let t1 = Instant::now();
    let rf = reference::brute(&sh, threads());
    let rsecs = t1.elapsed().as_secs_f64();
    println!("ref       : tops {} pairs {} and {} cands {} hits {:?}  ({rsecs:.2}s)", rf.tops, rf.pairs, rf.and_surv, rf.cands.len(), rf.hits);
    let hu = u32::try_from(u128::from(b).pow(sh.o - 1))?;
    let dts: Vec<u32> = (0..b).filter(|&d| u128::from(d) * u128::from(hu) < sh.bo).collect();
    // every join variant against the same reference: digit planes, four-Russians 5 and 6
    let mut all_same = true;
    for (gw, label) in [(0u32, "planes"), (5, "4r5"), (6, "4r6")] {
        g.gw = gw;
        let t0 = Instant::now();
        let mut tops = 0u64;
        let mut pairs = 0u64;
        let mut and_s = 0u64;
        let mut cands: Vec<u128> = Vec::new();
        let mut hits: Vec<u128> = Vec::new();
        for klow in 0..hu {
            let r = g.run_group(klow, &dts)?;
            for ks in &r.keys {
                tops += ks.tops;
                pairs += ks.pairs;
                and_s += ks.and_surv;
            }
            cands.extend(r.cand_list.iter().map(|&(key, q, rp)| g.n_of(key, q, rp)));
            hits.extend(r.hits.iter().map(|&(key, q, rp)| g.n_of(key, q, rp)));
        }
        cands.sort_unstable();
        hits.sort_unstable();
        let gsecs = t0.elapsed().as_secs_f64();
        let same = tops == rf.tops && pairs == rf.pairs && and_s == rf.and_surv && cands == rf.cands && hits == rf.hits;
        println!(
            "gpu {label:<6}: tops {tops} pairs {pairs} and {and_s} cands {} hits {:?}  ({gsecs:.2}s) {}",
            cands.len(),
            hits,
            if same { "same" } else { "DIFFERENT" }
        );
        if !same {
            let a: std::collections::BTreeSet<_> = cands.iter().collect();
            let bset: std::collections::BTreeSet<_> = rf.cands.iter().collect();
            let only_gpu: Vec<_> = a.difference(&bset).take(5).collect();
            let only_ref: Vec<_> = bset.difference(&a).take(5).collect();
            println!("  candidates only on the GPU: {only_gpu:?}; only in the reference: {only_ref:?}");
        }
        all_same &= same;
    }
    println!("verify: {}", if all_same { "OK" } else { "MISMATCH" });
    ensure!(all_same, "mismatch");
    Ok(())
}

fn verify_keys(a: &[String]) -> Result<()> {
    let b: u32 = arg(a, 2, "b")?;
    let (t, k, j): (u32, u32, u32) = (arg(a, 3, "t")?, arg(a, 4, "k")?, arg(a, 5, "j")?);
    let klow: u32 = arg(a, 6, "klow")?;
    let dts: Vec<u32> = a[7..].iter().map(|x| x.parse().unwrap()).collect();
    let r = nice_common::base_range::get_base_range_u128(b)
        .map_err(|e| anyhow::anyhow!("{e:?}"))?
        .context("base has no range")?;
    let sh = Shape::new(b, r.start(), r.start() + r.size() - 1, t, k, j)?;
    let (client, name) = device();
    println!("device: {name}");
    // capacities as in the benchmark (overflow is detected and reported)
    let opt = Options { kb: 8, pfrac: 0.35, bfrac: 0.85, ccap: 1 << 22, read_cands: true };
    let g = Gpu::new(client, sh.clone(), opt, threads())?;
    println!("prefix list {} bottom prefixes {} (setup {:.2}s)", g.ntl_total, g.nbp_total, g.setup_secs);
    let res = g.run_group(klow, &dts)?;
    println!("gpu run {:.1}s", res.secs);
    let mut all_ok = true;
    for ks in &res.keys {
        let mut cands: Vec<u128> = res
            .cand_list
            .iter()
            .filter(|c| c.0 == ks.key)
            .map(|&(key, q, rp)| g.n_of(key, q, rp))
            .collect();
        cands.sort_unstable();
        let t0 = Instant::now();
        let rf = reference::key_ref(&sh, u128::from(ks.key), threads());
        let ok = ks.tops == rf.tops && ks.bottoms == rf.bottoms && ks.pairs == rf.pairs && ks.and_surv == rf.and_surv && cands == rf.cands;
        all_ok &= ok;
        println!(
            "key {}: gpu tops {} bottoms {} pairs {} and {} cands {} | cpu {} {} {} {} {} ({:.1}s) -> {}",
            ks.key, ks.tops, ks.bottoms, ks.pairs, ks.and_surv, cands.len(),
            rf.tops, rf.bottoms, rf.pairs, rf.and_surv, rf.cands.len(), t0.elapsed().as_secs_f64(),
            if ok { "OK" } else { "MISMATCH" }
        );
    }
    ensure!(all_ok, "mismatch");
    println!("verify-keys: OK");
    Ok(())
}

fn bench(a: &[String]) -> Result<()> {
    let b: u32 = arg(a, 2, "b")?;
    let (t, k, j): (u32, u32, u32) = (arg(a, 3, "t")?, arg(a, 4, "k")?, arg(a, 5, "j")?);
    let groups: u32 = arg(a, 6, "groups")?;
    let kpg: u32 = arg(a, 7, "keys_per_group")?;
    let seed: u64 = arg(a, 8, "seed")?;
    let kb: u32 = arg(a, 9, "kb").unwrap_or(8);
    let pfrac: f64 = arg(a, 10, "pfrac").unwrap_or(0.35);
    let bfrac: f64 = arg(a, 11, "bfrac").unwrap_or(0.85);
    let r = nice_common::base_range::get_base_range_u128(b)
        .map_err(|e| anyhow::anyhow!("{e:?}"))?
        .context("base has no range")?;
    let (lo, hi) = (r.start(), r.start() + r.size() - 1);
    let sh = Shape::new(b, lo, hi, t, k, j)?;
    let keys_total = sh.bo;
    println!(
        "b={b} [{lo}, {hi}] L={} t={t} k={k} j={j} f0={} o={} QD={} keys {keys_total} roots {:?}",
        sh.l, sh.f0, sh.o, sh.qd, sh.roots
    );
    let (client, name) = device();
    println!("device: {name}");
    let opt = Options { kb, pfrac, bfrac, ccap: 1 << 22, read_cands: false };
    let g = Gpu::new(client, sh.clone(), opt, threads())?;
    println!("prefix list {} bottom prefixes {} (host setup {:.2}s)", g.ntl_total, g.nbp_total, g.setup_secs);
    let hu = u128::from(b).pow(sh.o - 1);
    let mut rng = Rng(seed);
    let (mut nums, mut secs, mut nkeys) = (0f64, 0f64, 0u64);
    let (mut tops, mut bots, mut pairs, mut ands, mut cands) = (0f64, 0f64, 0f64, 0f64, 0f64);
    let mut all_hits = Vec::new();
    let mut stages = [0f64; 5];
    for gi in 0..=groups {
        let klow = u32::try_from(u128::from(rng.next()) % hu)?;
        // the group's top digits with a non-empty Q range, in random order
        let mut dts: Vec<u32> = (0..b)
            .filter(|&d| sh.numbers_of_key(u128::from(klow) + u128::from(d) * hu) > 0)
            .collect();
        for i in (1..dts.len()).rev() {
            let jx = (rng.next() % (i as u64 + 1)) as usize;
            dts.swap(i, jx);
        }
        dts.truncate(kpg as usize);
        let r = g.run_group(klow, &dts)?;
        let n: f64 = r.keys.iter().map(|x| x.numbers as f64).sum();
        if gi == 0 {
            println!("warm-up group: {} keys {:.2}s", r.keys.len(), r.secs);
            continue;
        }
        nums += n;
        secs += r.secs;
        nkeys += r.keys.len() as u64;
        for (a, x) in stages.iter_mut().zip(r.stage_secs) {
            *a += x;
        }
        for x in &r.keys {
            tops += x.tops as f64;
            bots += x.bottoms as f64;
            pairs += x.pairs as f64;
            ands += x.and_surv as f64;
            cands += x.cands as f64;
        }
        all_hits.extend(r.hits.iter().map(|&(key, q, rp)| g.n_of(key, q, rp)));
        println!(
            "group {gi}: klow {klow} keys {} {:.3}s -> {:.3e} numbers/s",
            r.keys.len(),
            r.secs,
            n / r.secs
        );
    }
    ensure!(nkeys > 0, "no keys ran");
    let nk = nkeys as f64;
    println!(
        "per key: numbers {:.3e} tops {:.0} bottoms {:.0} pairs {:.3e} AND survivors {:.3e} candidates {:.1}",
        nums / nk,
        tops / nk,
        bots / nk,
        pairs / nk,
        ands / nk,
        cands / nk
    );
    println!("hits: {all_hits:?}");
    if stages.iter().sum::<f64>() > 0.0 {
        let nk = nkeys as f64;
        println!(
            "profile (ms per key, each stage synced): parents {:.3} tops {:.3} leaves {:.3} join {:.3} check {:.3}",
            1e3 * stages[0] / nk,
            1e3 * stages[1] / nk,
            1e3 * stages[2] / nk,
            1e3 * stages[3] / nk,
            1e3 * stages[4] / nk
        );
    }
    println!(
        "RESULT b{b} ({t},{k},{j}) {nkeys} keys {secs:.2}s -> {:.4e} numbers/s ({:.2} ms/key) on {name}",
        nums / secs,
        1000.0 * secs / nk
    );
    Ok(())
}

fn client(a: &[String]) -> Result<()> {
    use nice_common::FieldSize;
    use nice_common::cubecl_backend::CubeclContext;
    use nice_common::gpu_route::{begin_niceonly, finish_niceonly, NiceonlyStarted};
    let b: u32 = arg(a, 2, "b")?;
    let fsz: u128 = arg(a, 3, "field_size")?;
    let nf: u32 = arg(a, 4, "fields")?;
    let seed: u64 = arg(a, 5, "seed")?;
    let r = nice_common::base_range::get_base_range_u128(b)
        .map_err(|e| anyhow::anyhow!("{e:?}"))?
        .context("base has no range")?;
    let ctx = CubeclContext::new_default()?;
    let mut rng = Rng(seed);
    let nfields = r.size().div_ceil(fsz);
    let (mut nums, mut secs) = (0f64, 0f64);
    // Every field is counted: a field takes minutes, so shader compilation in the first is noise.
    for _ in 0..nf {
        let idx = u128::from(rng.next()) % nfields;
        let s = r.start() + idx * fsz;
        let e = (s + fsz).min(r.start() + r.size());
        let field = FieldSize::new(s, e);
        let t0 = Instant::now();
        let stats = match begin_niceonly(&ctx, &field, b)? {
            NiceonlyStarted::Immediate(_) => None,
            NiceonlyStarted::Queued(tk) => Some(finish_niceonly(&ctx, tk)?.1),
        };
        let dt = t0.elapsed().as_secs_f64();
        let n = (e - s) as f64;
        nums += n;
        secs += dt;
        println!("field {idx} [{s}, {e}): {dt:.3}s -> {:.3e} numbers/s", n / dt);
        if let Some(st) = stats {
            println!("  telemetry: {}", st.telemetry_json());
        }
    }
    println!("RESULT client b{b} {nf} fields of {fsz}: {secs:.2}s -> {:.4e} numbers/s", nums / secs);
    Ok(())
}

fn nicetest() -> Result<()> {
    let (client, name) = device();
    println!("device: {name}");
    // base 10: every two-digit n
    let ns: Vec<u128> = (10..100).collect();
    let mut flat = Vec::new();
    for &n in &ns {
        flat.extend(host::digits(n, 10));
    }
    let ih = client.create(cubecl::bytes::Bytes::from_elems(flat));
    let oh = client.empty(ns.len() * 4);
    unsafe {
        kernels::nice_kernel::launch_unchecked::<Rt>(
            &client,
            CubeCount::Static(1, 1, 1),
            CubeDim::new_1d(kernels::WG),
            ArrayArg::from_raw_parts(ih, 2 * ns.len()),
            ArrayArg::from_raw_parts(oh.clone(), ns.len()),
            ns.len() as u32,
            10,
            2,
        );
    }
    let out = u32::from_bytes(&client.read_one(oh).unwrap()).to_vec();
    let got: Vec<u128> = ns.iter().zip(&out).filter(|(_, o)| **o == 1).map(|(n, _)| *n).collect();
    println!("base 10 nice two-digit numbers on the GPU: {got:?}");
    ensure!(got == vec![69], "expected [69]");
    // base 62: random n of the range against the host check (all should agree; none nice)
    let r = nice_common::base_range::get_base_range_u128(62).unwrap().unwrap();
    let mut rng = Rng(7);
    let cnt = 100_000usize;
    let mut flat = Vec::with_capacity(cnt * 13);
    let mut want = Vec::with_capacity(cnt);
    for _ in 0..cnt {
        let n = r.start() + (u128::from(rng.next()) << 64 | u128::from(rng.next())) % r.size();
        flat.extend(host::digits(n, 62));
        want.push(u32::from(host::is_nice(n, 62)));
    }
    let ih = client.create(cubecl::bytes::Bytes::from_elems(flat));
    let oh = client.empty(cnt * 4);
    unsafe {
        kernels::nice_kernel::launch_unchecked::<Rt>(
            &client,
            CubeCount::Static((cnt as u32).div_ceil(kernels::WG), 1, 1),
            CubeDim::new_1d(kernels::WG),
            ArrayArg::from_raw_parts(ih, 13 * cnt),
            ArrayArg::from_raw_parts(oh.clone(), cnt),
            cnt as u32,
            62,
            13,
        );
    }
    let out = u32::from_bytes(&client.read_one(oh).unwrap()).to_vec();
    ensure!(out == want, "base 62 check differs from the host");
    println!("base 62: {cnt} random n agree with the host check");
    println!("nicetest: OK");
    Ok(())
}

fn main() -> Result<()> {
    let a: Vec<String> = std::env::args().collect();
    match a.get(1).map(String::as_str) {
        Some("verify") => verify(&a),
        Some("bench") => bench(&a),
        Some("verify-keys") => verify_keys(&a),
        Some("client") => client(&a),
        Some("nicetest") => nicetest(),
        _ => {
            eprintln!("usage: see the header of src/main.rs");
            Ok(())
        }
    }
}
