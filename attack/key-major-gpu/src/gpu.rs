//! Host driver: tables on the device, one group of keys at a time.
//!
//! A group is the keys that share every key digit but the highest (`klow`). Its parents
//! (bottom prefixes extended by those digits) are built once; each key then extends them by
//! its highest digit (the leaves), certifies its tops, and joins.

use crate::host::{Shape, class_blocks};
use crate::kernels::{self, TOP_CAP, WG};
use anyhow::{Result, ensure};
use cubecl::prelude::*;
use cubecl::server::Handle;
use std::time::Instant;

/// Per-key results of one run.
#[derive(Clone, Debug, Default)]
pub struct KeyStat {
    pub key: u32,
    pub numbers: u128,
    pub tops: u64,
    pub bottoms: u64,
    pub pairs: u64,
    pub and_surv: u64,
    pub cands: u64,
}

#[derive(Clone, Debug, Default)]
pub struct GroupResult {
    pub keys: Vec<KeyStat>,
    /// Candidates (key, Q, r): pairs that passed the AND and the cross digits.
    pub cand_list: Vec<(u32, u32, u32)>,
    /// Nice numbers found, as (key, Q, r).
    pub hits: Vec<(u32, u32, u32)>,
    pub secs: f64,
    /// With KMG_PROFILE=1: device time of parents, tops, leaves, join, check (each synced).
    pub stage_secs: [f64; 5],
}

pub struct Options {
    /// Keys per launch (slots).
    pub kb: u32,
    /// Parent capacity per class, as a fraction of the class's bottom prefixes.
    pub pfrac: f64,
    /// Bottom capacity per (key, class), as a fraction of the parent capacity.
    pub bfrac: f64,
    /// Candidate capacity per launch.
    pub ccap: u32,
    /// Read every candidate back (verification).
    pub read_cands: bool,
}

pub struct Gpu<R: Runtime> {
    pub client: ComputeClient<R>,
    pub sh: Shape,
    opt: Options,
    ntl: u32,
    tl: Handle,
    tseg: Handle,
    tblk: Handle,
    ntblk: u32,
    bp: Handle,
    bblk: Handle,
    nbblk: u32,
    poff: Handle,
    pcap_v: Vec<u32>,
    pcap: Handle,
    pout: Handle,
    pblk: Handle,
    npblk: u32,
    boff: Handle,
    bcap_v: Vec<u32>,
    bcap: Handle,
    bstride: u32,
    bout: Handle,
    tout: Handle,
    roots: Handle,
    cand: Handle,
    hits: Handle,
    pub ntl_total: usize,
    /// Tops per pass of the join (multiple of 256): KMG_TCAP, default 1024.
    pub tcap: u32,
    /// Join variant: 0 = digit planes (default); 5 or 6 = four-Russians tables of that many
    /// digits per group (KMG_JOIN=4r5 or 4r6).
    pub gw: u32,
    plen: usize,
    blen: usize,
    tlen: usize,
    pub nbp_total: usize,
    pub setup_secs: f64,
}

fn up<R: Runtime>(c: &ComputeClient<R>, v: &[u32]) -> Handle {
    let v = if v.is_empty() { vec![0u32] } else { v.to_vec() };
    c.create(cubecl::bytes::Bytes::from_elems(v))
}

fn read<R: Runtime>(c: &ComputeClient<R>, h: &Handle) -> Vec<u32> {
    u32::from_bytes(&c.read_one(h.clone()).expect("device read")).to_vec()
}

impl<R: Runtime> Gpu<R> {
    pub fn new(client: ComputeClient<R>, sh: Shape, opt: Options, threads: usize) -> Result<Self> {
        let t0 = Instant::now();
        let m1 = sh.m1 as usize;
        let (tl, tseg) = sh.prefix_list(threads);
        let (bp, bseg, nbp) = sh.bottom_prefixes();
        ensure!(!tl.is_empty() && nbp > 0, "empty prefix or bottom list");
        let tblk = class_blocks(&tseg, WG);
        let bblk = class_blocks(&bseg, WG);
        // parent capacity per class
        let mut poff = vec![0u32; m1 + 1];
        let mut pcap_v = vec![0u32; m1];
        for c in 0..m1 {
            let n = bseg[c + 1] - bseg[c];
            pcap_v[c] = n.min(((f64::from(n) * opt.pfrac).ceil() as u32).saturating_add(WG));
            poff[c + 1] = poff[c] + pcap_v[c];
        }
        let mut pseg = vec![0u32; m1 + 1];
        for c in 0..m1 {
            pseg[c + 1] = pseg[c] + pcap_v[c];
        }
        // blocks over each class's capacity, indices relative to the class
        let mut pblk = Vec::new();
        for c in 0..m1 {
            let mut s = 0u32;
            while s < pcap_v[c] {
                pblk.extend_from_slice(&[c as u32, s, (s + WG).min(pcap_v[c])]);
                s += WG;
            }
        }
        let mut boff = vec![0u32; m1 + 1];
        let mut bcap_v = vec![0u32; m1];
        for c in 0..m1 {
            let n = pcap_v[c];
            bcap_v[c] = n.min(((f64::from(n) * opt.bfrac).ceil() as u32).saturating_add(WG));
            boff[c + 1] = boff[c] + bcap_v[c];
        }
        let bstride = boff[m1];
        let ntl = tl.len() as u32;
        // one launch's buffers must each fit the device's largest binding
        let maxb = client.properties().memory.max_page_size;
        let slot_bytes = (u64::from(bstride) * 20).max(u64::from(ntl) * 12).max(1);
        let kb = opt.kb.min(u32::try_from(maxb / slot_bytes).unwrap_or(u32::MAX));
        ensure!(kb >= 1, "one key's bottoms ({slot_bytes} bytes) exceed the device's largest binding ({maxb}); lower --pfrac/--bfrac");
        ensure!((bp.len() as u64) * 4 <= maxb, "bottom prefixes ({} bytes) exceed the device's largest binding ({maxb})", bp.len() * 4);
        ensure!(u64::from(poff[m1]) * 28 <= maxb, "parents ({} bytes) exceed the device's largest binding ({maxb}); lower --pfrac", u64::from(poff[m1]) * 28);
        let opt = Options { kb, ..opt };
        let c = &client;
        let g = Self {
            tl: up(c, &tl),
            tseg: up(c, &tseg),
            ntblk: (tblk.len() / 3) as u32,
            tblk: up(c, &tblk),
            bp: up(c, &bp),
            nbblk: (bblk.len() / 3) as u32,
            bblk: up(c, &bblk),
            poff: up(c, &poff),
            pcap: up(c, &pcap_v),
            pout: c.empty((poff[m1] as usize).max(1) * 7 * 4),
            npblk: (pblk.len() / 3) as u32,
            pblk: up(c, &pblk),
            boff: up(c, &boff),
            bcap: up(c, &bcap_v),
            bstride,
            bout: c.empty((bstride as usize * kb as usize).max(1) * 5 * 4),
            tout: c.empty((ntl as usize * kb as usize).max(1) * 3 * 4),
            roots: up(c, &sh.roots),
            cand: c.empty(opt.ccap as usize * 3 * 4),
            hits: c.empty(1024 * 3 * 4),
            ntl,
            tcap: std::env::var("KMG_TCAP").ok().and_then(|v| v.parse().ok()).filter(|v: &u32| *v >= 256 && v % 256 == 0).unwrap_or(TOP_CAP),
            gw: match std::env::var("KMG_JOIN").as_deref() {
                Ok("4r5") => 5,
                Ok("4r6") => 6,
                _ => 0,
            },
            plen: (poff[m1] as usize).max(1) * 7,
            blen: (bstride as usize * kb as usize).max(1) * 5,
            tlen: (ntl as usize * kb as usize).max(1) * 3,
            pcap_v,
            bcap_v,
            ntl_total: tl.len(),
            nbp_total: nbp,
            setup_secs: t0.elapsed().as_secs_f64(),
            client,
            sh,
            opt,
        };
        Ok(g)
    }

    /// Run the keys klow + dt * b^(o-1) for every dt in `dts`.
    #[allow(clippy::too_many_lines)]
    pub fn run_group(&self, klow: u32, dts: &[u32]) -> Result<GroupResult> {
        let t0 = Instant::now();
        let sh = &self.sh;
        let c = &self.client;
        let m1 = sh.m1;
        let (b, f0, o, qd, k, j) = (sh.b, sh.f0, sh.o, sh.qd, sh.k, sh.j);
        let hi_unit = u32::try_from(u128::from(b).pow(o - 1)).unwrap();
        let mut res = GroupResult::default();
        let profile = std::env::var("KMG_PROFILE").is_ok_and(|v| v == "1");
        let mut mark = Instant::now();
        let mut stage = |res: &mut GroupResult, i: usize| {
            if profile {
                cubecl_common::future::block_on(c.sync()).expect("device sync");
                res.stage_secs[i] += mark.elapsed().as_secs_f64();
                mark = Instant::now();
            }
        };
        // parents
        let pcnt = up(c, &vec![0u32; m1 as usize]);
        unsafe {
            kernels::parent_kernel::launch_unchecked::<R>(
                c,
                CubeCount::Static(self.nbblk, 1, 1),
                CubeDim::new_1d(WG),
                ArrayArg::from_raw_parts(self.bp.clone(), 3 * self.nbp_total.max(1)),
                ArrayArg::from_raw_parts(self.bblk.clone(), 3 * self.nbblk as usize),
                ArrayArg::from_raw_parts(self.poff.clone(), m1 as usize + 1),
                ArrayArg::from_raw_parts(self.pcap.clone(), m1 as usize),
                ArrayArg::from_raw_parts(self.pout.clone(), self.plen),
                ArrayArg::from_raw_parts(pcnt.clone(), m1 as usize),
                klow,
                b,
                f0,
                k,
            );
        }
        stage(&mut res, 0);
        for chunk in dts.chunks(self.opt.kb as usize) {
            let ns = chunk.len() as u32;
            let mut keyv = Vec::with_capacity(3 * chunk.len());
            for &dt in chunk {
                let key = klow + dt * hi_unit;
                let (qlo, qhi) = sh
                    .q_range(u128::from(key))
                    .map_or((1u32, 0u32), |(a, z)| (a as u32, z as u32));
                keyv.extend_from_slice(&[key, qlo, qhi]);
            }
            let keys = up(c, &keyv);
            let tcnt = up(c, &vec![0u32; (ns * m1) as usize]);
            let bcnt = up(c, &vec![0u32; (ns * m1) as usize]);
            let stats = up(c, &vec![0u32; ns as usize]);
            let ccnt = up(c, &[0u32]);
            let hcnt = up(c, &[0u32]);
            unsafe {
                kernels::top_kernel::launch_unchecked::<R>(
                    c,
                    CubeCount::Static(self.ntblk, ns, 1),
                    CubeDim::new_1d(WG),
                    ArrayArg::from_raw_parts(self.tl.clone(), self.ntl as usize),
                    ArrayArg::from_raw_parts(self.tblk.clone(), 3 * self.ntblk as usize),
                    ArrayArg::from_raw_parts(keys.clone(), 3 * ns as usize),
                    ArrayArg::from_raw_parts(self.tseg.clone(), m1 as usize + 1),
                    ArrayArg::from_raw_parts(self.tout.clone(), self.tlen),
                    ArrayArg::from_raw_parts(tcnt.clone(), (ns * m1) as usize),
                    self.ntl,
                    b,
                    f0,
                    o,
                    qd,
                    sh.s2,
                    sh.s3,
                    sh.minpos,
                    m1,
                );
            }
            stage(&mut res, 1);
            unsafe {
                kernels::leaf_kernel::launch_unchecked::<R>(
                    c,
                    CubeCount::Static(self.npblk, ns, 1),
                    CubeDim::new_1d(WG),
                    ArrayArg::from_raw_parts(self.pout.clone(), self.plen),
                    ArrayArg::from_raw_parts(pcnt.clone(), m1 as usize),
                    ArrayArg::from_raw_parts(self.poff.clone(), m1 as usize + 1),
                    ArrayArg::from_raw_parts(self.pblk.clone(), 3 * self.npblk as usize),
                    ArrayArg::from_raw_parts(keys.clone(), 3 * ns as usize),
                    ArrayArg::from_raw_parts(self.boff.clone(), m1 as usize + 1),
                    ArrayArg::from_raw_parts(self.bcap.clone(), m1 as usize),
                    ArrayArg::from_raw_parts(self.bout.clone(), self.blen),
                    ArrayArg::from_raw_parts(bcnt.clone(), (ns * m1) as usize),
                    self.bstride,
                    b,
                    o,
                    k,
                    j,
                    m1,
                );
            }
            stage(&mut res, 2);
            unsafe {
                if self.gw == 0 {
                kernels::join_kernel::launch_unchecked::<R>(
                    c,
                    CubeCount::Static(m1, ns, 1),
                    CubeDim::new_1d(WG),
                    ArrayArg::from_raw_parts(self.tout.clone(), self.tlen),
                    ArrayArg::from_raw_parts(tcnt.clone(), (ns * m1) as usize),
                    ArrayArg::from_raw_parts(self.tseg.clone(), m1 as usize + 1),
                    ArrayArg::from_raw_parts(self.bout.clone(), self.blen),
                    ArrayArg::from_raw_parts(bcnt.clone(), (ns * m1) as usize),
                    ArrayArg::from_raw_parts(self.boff.clone(), m1 as usize + 1),
                    ArrayArg::from_raw_parts(self.pout.clone(), self.plen),
                    ArrayArg::from_raw_parts(keys.clone(), 3 * ns as usize),
                    ArrayArg::from_raw_parts(self.roots.clone(), sh.roots.len()),
                    ArrayArg::from_raw_parts(self.cand.clone(), 3 * self.opt.ccap as usize),
                    ArrayArg::from_raw_parts(ccnt.clone(), 1),
                    ArrayArg::from_raw_parts(stats.clone(), ns as usize),
                    self.ntl,
                    sh.roots.len() as u32,
                    self.bstride,
                    self.opt.ccap,
                    b,
                    k,
                    j,
                    m1,
                    self.tcap,
                );
                } else {
                kernels::join4r_kernel::launch_unchecked::<R>(
                    c,
                    CubeCount::Static(m1, ns, 1),
                    CubeDim::new_1d(WG),
                    ArrayArg::from_raw_parts(self.tout.clone(), self.tlen),
                    ArrayArg::from_raw_parts(tcnt.clone(), (ns * m1) as usize),
                    ArrayArg::from_raw_parts(self.tseg.clone(), m1 as usize + 1),
                    ArrayArg::from_raw_parts(self.bout.clone(), self.blen),
                    ArrayArg::from_raw_parts(bcnt.clone(), (ns * m1) as usize),
                    ArrayArg::from_raw_parts(self.boff.clone(), m1 as usize + 1),
                    ArrayArg::from_raw_parts(self.pout.clone(), self.plen),
                    ArrayArg::from_raw_parts(keys.clone(), 3 * ns as usize),
                    ArrayArg::from_raw_parts(self.roots.clone(), sh.roots.len()),
                    ArrayArg::from_raw_parts(self.cand.clone(), 3 * self.opt.ccap as usize),
                    ArrayArg::from_raw_parts(ccnt.clone(), 1),
                    ArrayArg::from_raw_parts(stats.clone(), ns as usize),
                    self.ntl,
                    sh.roots.len() as u32,
                    self.bstride,
                    self.opt.ccap,
                    b,
                    j,
                    m1,
                    self.gw,
                );
                }
            }
            stage(&mut res, 3);
            unsafe {
                kernels::check_kernel::launch_unchecked::<R>(
                    c,
                    CubeCount::Static(64, 1, 1),
                    CubeDim::new_1d(WG),
                    ArrayArg::from_raw_parts(self.cand.clone(), 3 * self.opt.ccap as usize),
                    ArrayArg::from_raw_parts(ccnt.clone(), 1),
                    self.opt.ccap,
                    ArrayArg::from_raw_parts(keys.clone(), 3 * ns as usize),
                    ArrayArg::from_raw_parts(self.hits.clone(), 1024 * 3),
                    ArrayArg::from_raw_parts(hcnt.clone(), 1),
                    b,
                    f0,
                    o,
                    qd,
                );
            }
            stage(&mut res, 4);
            let ncand = read(c, &ccnt)[0];
            ensure!(ncand <= self.opt.ccap, "candidate list overflow ({ncand}); raise --ccap");
            let tc = read(c, &tcnt);
            let bc = read(c, &bcnt);
            let st = read(c, &stats);
            let pc = read(c, &pcnt);
            for cl in 0..m1 as usize {
                ensure!(pc[cl] <= self.pcap_v[cl], "parent overflow in class {cl}: {} > {}; raise --pfrac", pc[cl], self.pcap_v[cl]);
            }
            let cands = if ncand > 0 && self.opt.read_cands {
                read(c, &self.cand)[..3 * ncand as usize].to_vec()
            } else {
                Vec::new()
            };
            let nh = if ncand > 0 { read(c, &hcnt)[0] } else { 0 };
            let hv = if nh > 0 { read(c, &self.hits) } else { Vec::new() };
            for (si, &dt) in chunk.iter().enumerate() {
                let key = klow + dt * hi_unit;
                let mut ks = KeyStat { key, numbers: sh.numbers_of_key(u128::from(key)), ..Default::default() };
                for cl in 0..m1 {
                    let tci = tc[(si as u32 * m1 + cl) as usize];
                    let bci = bc[(si as u32 * m1 + cl) as usize];
                    ensure!(bci <= self.bcap_v[cl as usize], "bottom overflow (key {key}, class {cl}): {bci} > {}; raise --bfrac", self.bcap_v[cl as usize]);
                    ks.tops += u64::from(tci);
                    ks.bottoms += u64::from(bci);
                    let mut comp = 0u64;
                    for &r in &sh.roots {
                        comp += u64::from(tc[(si as u32 * m1 + (r + m1 - cl) % m1) as usize]);
                    }
                    ks.pairs += u64::from(bci) * comp;
                }
                ks.and_surv = u64::from(st[si]);
                res.keys.push(ks);
            }
            for x in cands.chunks(3) {
                let key = klow + chunk[x[0] as usize] * hi_unit;
                if let Some(ks) = res.keys.iter_mut().rev().find(|s| s.key == key) {
                    ks.cands += 1;
                }
                res.cand_list.push((key, x[1], x[2]));
            }
            if !self.opt.read_cands {
                // candidate counts per key are only known in bulk without the list
                if let Some(first) = res.keys.iter_mut().rev().nth(chunk.len() - 1) {
                    first.cands += u64::from(ncand);
                }
            }
            for x in hv.chunks(3).take(nh.min(1024) as usize) {
                let key = klow + chunk[x[0] as usize] * hi_unit;
                res.hits.push((key, x[1], x[2]));
            }
        }
        res.secs = t0.elapsed().as_secs_f64();
        Ok(res)
    }

    /// n from a candidate (key, Q, packed r digits).
    pub fn n_of(&self, key: u32, q: u32, rp: u32) -> u128 {
        let sh = &self.sh;
        let mut r = 0u128;
        let mut p = 1u128;
        for x in 0..sh.f0 {
            r += u128::from((rp >> (6 * x)) & 63) * p;
            p *= u128::from(sh.b);
        }
        u128::from(q) * u128::from(sh.b).pow(sh.k) + u128::from(key) * sh.w + r
    }
}
