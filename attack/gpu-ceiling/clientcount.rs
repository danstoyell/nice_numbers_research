//! Work counts of the client's overlap join (the shape its GPU kernels run) on a field:
//! tops, bottom entries, key-equal pairs (AND tests) and AND survivors, per partition,
//! using the client's own Base/FieldSetup code. Local measurement harness, not part of the client.
//! usage: clientcount <base> <field_start> <field_size> <slices> <slice_samples> <parts_per_slice> <seed>
use nice_common::overlap_join::{join_verdict, FieldSetup};
use nice_common::FieldSize;
use std::time::Instant;

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let b: u32 = a[1].parse().unwrap();
    let s0: u128 = a[2].parse().unwrap();
    let fsz: u128 = a[3].parse().unwrap();
    let nslices: u128 = a[4].parse().unwrap();
    let nss: usize = a[5].parse().unwrap();
    let npp: usize = a[6].parse().unwrap();
    let mut seed: u64 = a[7].parse().unwrap();
    let mut rnd = || {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let mut x = seed;
        x ^= x >> 33;
        x = x.wrapping_mul(0xff51afd7ed558ccd);
        x ^ (x >> 33)
    };
    let field = FieldSize::new(s0, s0 + fsz);
    let jp = join_verdict(b, &field).expect("join takes the field");
    let fs = FieldSetup::new(b, s0, s0 + fsz, jp).unwrap();
    let base = &fs.base;
    let (t, k, pp) = (jp.t, jp.k, jp.p);
    let l = base.l;
    let f0 = l - t;
    let o = t + k - l;
    let m1 = u128::from(b - 1);
    println!("base {b} L {l} jp {jp:?} f0 {f0} o {o} k2 {} roots {:?} bpre(all) {} ", fs.k2, base.roots, fs.bp_all.0.len());
    let (mut tops_t, mut bots_t, mut pairs_t, mut surv_t, mut nums_t, mut cand_t) = (0f64, 0f64, 0f64, 0f64, 0f64, 0f64);
    let t0 = Instant::now();
    let slice_w = fsz / nslices;
    for _ in 0..nss {
        let si = (rnd() as u128) % nslices;
        let (ss, se) = (s0 + si * slice_w, s0 + si * slice_w + slice_w);
        let sl = fs.sub_range(ss, se).unwrap();
        let nparts = sl.nparts;
        let keyspace = base.powu(o - pp);
        let pdiv = nparts;
        let kdiv = base.powu(f0 + pp) as u64;
        let lowmod = base.powu(f0) as u64;
        let w_t = sl.w;
        let mut slice_tops = 0f64;
        let mut slice_cands = 0f64;
        for _ in 0..npp {
            let v = (rnd() as u128) % nparts;
            // tops of partition v
            let mut tops: Vec<(u128, u64)> = Vec::new();
            for &(p0, _) in &sl.tlay {
                let p = p0 * pdiv + v;
                if p < sl.plo || p > sl.phi {
                    continue;
                }
                slice_cands += 1.0;
                let aa = (p * w_t).max(ss);
                let ee = (p * w_t + w_t - 1).min(se - 1);
                if let Some(m) = base.cert(aa, ee, k) {
                    tops.push((p, m));
                }
            }
            slice_tops += tops.len() as f64;
            // bottoms of partition v, pruned by the slice certificate at every digit
            let mut bl: Vec<(u64, u64)> = Vec::new();
            for (&r, &m) in sl.bp_r.iter().zip(&sl.bp_m) {
                let mut out = Vec::new();
                base.bot_dfs(u128::from(r), m, f0, k, f0, pp, v, &mut out);
                for (r2, m2) in out {
                    if m2 & sl.fc == 0 {
                        bl.push((r2, m2));
                    }
                }
            }
            let nb = keyspace as usize * (b - 1) as usize;
            let bkt = |r: u64| ((r / kdiv) as usize) * (b as usize - 1) + ((r % lowmod) % (b as u64 - 1)) as usize;
            let mut off = vec![0usize; nb + 1];
            for &(r, _) in &bl {
                off[bkt(r) + 1] += 1;
            }
            for x in 0..nb {
                off[x + 1] += off[x];
            }
            let mut cur = off.clone();
            let mut sorted = vec![0u64; bl.len()];
            for &(r, m) in &bl {
                let kx = bkt(r);
                sorted[cur[kx]] = m;
                cur[kx] += 1;
            }
            let (mut pairs, mut surv) = (0u64, 0u64);
            for &(p, tm) in &tops {
                let key = ((p / pdiv) % keyspace) as usize;
                let pc = (p % m1) as usize;
                for &root in &base.roots {
                    let bx = key * (b as usize - 1) + (root as usize + (b as usize - 1) - pc) % (b as usize - 1);
                    let bucket = &sorted[off[bx]..off[bx + 1]];
                    pairs += bucket.len() as u64;
                    for &bm in bucket {
                        surv += u64::from(tm & bm == 0);
                    }
                }
            }
            tops_t += tops.len() as f64;
            bots_t += bl.len() as f64;
            pairs_t += pairs as f64;
            surv_t += surv as f64;
            nums_t += (se - ss) as f64 / nparts as f64;
            cand_t += 0.0;
        }
        println!(
            "slice {si}: fc digits {} bpre kept {} of {}, tops/partition {:.0} (candidates {:.0})",
            sl.fc.count_ones(),
            sl.bp_r.len(),
            sl.bp_all.0.len(),
            slice_tops / npp as f64,
            slice_cands / npp as f64
        );
    }
    let _ = cand_t;
    println!(
        "per number: tops {:.3e} bottom entries {:.3e} pairs {:.3e} AND survivors {:.3e}   ({:.1}s)",
        tops_t / nums_t,
        bots_t / nums_t,
        pairs_t / nums_t,
        surv_t / nums_t,
        t0.elapsed().as_secs_f64()
    );
}
