//! Brute-force reference for small bases: every n of the whole top blocks of the range,
//! with the definitions in `host.rs` applied directly to n^2 and n^3.

use crate::host::{Shape, digits, is_nice, mul};

#[derive(Default, Debug)]
pub struct RefResult {
    /// n whose top and bottom certificates pass and whose class is a root.
    pub pairs: u64,
    /// ... whose certificates are also disjoint.
    pub and_surv: u64,
    /// ... whose cross digits are also distinct and new.
    pub cands: Vec<u128>,
    pub hits: Vec<u128>,
    /// Tops passing their certificate.
    pub tops: u64,
}

pub fn brute(sh: &Shape, threads: usize) -> RefResult {
    let np = (sh.pmax - sh.pmin + 1) as usize;
    let chunk = np.div_ceil(threads.max(1));
    let parts: Vec<RefResult> = std::thread::scope(|s| {
        let hs: Vec<_> = (0..threads.max(1))
            .map(|ti| {
                s.spawn(move || {
                    let mut r = RefResult::default();
                    let a0 = ti * chunk;
                    let a1 = ((ti + 1) * chunk).min(np);
                    for pi in a0..a1 {
                        let p = sh.pmin + pi as u128;
                        let Some(mt) = sh.top_cert(p) else { continue };
                        r.tops += 1;
                        for rr in 0..sh.w {
                            let n = p * sh.w + rr;
                            if !sh.roots.contains(&((n % u128::from(sh.m1)) as u32)) {
                                continue;
                            }
                            let d = digits(n, sh.b);
                            let d2 = mul(&d, &d, sh.b);
                            let d3 = mul(&d2, &d, sh.b);
                            let mut mb = 0u64;
                            let mut ok = true;
                            for x in 0..sh.k as usize {
                                for v in [d2[x], d3[x]] {
                                    if mb & (1u64 << v) != 0 {
                                        ok = false;
                                    }
                                    mb |= 1u64 << v;
                                }
                            }
                            if !ok {
                                continue;
                            }
                            r.pairs += 1;
                            if mt & mb != 0 {
                                continue;
                            }
                            r.and_surv += 1;
                            let mut used = mt | mb;
                            for x in sh.k as usize..(sh.k + sh.j) as usize {
                                for v in [d2[x], d3[x]] {
                                    if used & (1u64 << v) != 0 {
                                        ok = false;
                                    }
                                    used |= 1u64 << v;
                                }
                            }
                            if !ok {
                                continue;
                            }
                            r.cands.push(n);
                            if is_nice(n, sh.b) {
                                r.hits.push(n);
                            }
                        }
                    }
                    r
                })
            })
            .collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let mut out = RefResult::default();
    for p in parts {
        out.pairs += p.pairs;
        out.and_surv += p.and_surv;
        out.tops += p.tops;
        out.cands.extend(p.cands);
        out.hits.extend(p.hits);
    }
    out.cands.sort_unstable();
    out.hits.sort_unstable();
    out
}

/// One key of any base, joined on the CPU with the same definitions (tops by Q, bottoms by r).
#[derive(Default, Debug)]
pub struct KeyRef {
    pub tops: u64,
    pub bottoms: u64,
    pub pairs: u64,
    pub and_surv: u64,
    pub cands: Vec<u128>,
}

pub fn key_ref(sh: &Shape, key: u128, threads: usize) -> KeyRef {
    let m1 = sh.m1 as usize;
    let threads = threads.max(1);
    let mut out = KeyRef::default();
    // tops: (class, mask, Q)
    let mut tops: Vec<Vec<(u64, u128)>> = vec![Vec::new(); m1];
    if let Some((qlo, qhi)) = sh.q_range(key) {
        let n = (qhi - qlo + 1) as usize;
        let chunk = n.div_ceil(threads);
        let parts: Vec<Vec<(usize, u64, u128)>> = std::thread::scope(|s| {
            let hs: Vec<_> = (0..threads)
                .map(|ti| {
                    s.spawn(move || {
                        let mut v = Vec::new();
                        for i in ti * chunk..((ti + 1) * chunk).min(n) {
                            let q = qlo + i as u128;
                            let p = q * sh.bo + key;
                            if let Some(m) = sh.top_cert(p) {
                                v.push(((p % u128::from(sh.m1)) as usize, m, q));
                            }
                        }
                        v
                    })
                })
                .collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        for (c, m, q) in parts.into_iter().flatten() {
            tops[c].push((m, q));
            out.tops += 1;
        }
    }
    // bottoms: (class, mask, R)
    let w = sh.w as usize;
    let chunk = w.div_ceil(threads);
    let bk = u128::from(sh.b).pow(sh.k);
    let parts: Vec<Vec<(usize, u64, u128)>> = std::thread::scope(|s| {
        let hs: Vec<_> = (0..threads)
            .map(|ti| {
                s.spawn(move || {
                    let mut v = Vec::new();
                    for r in ti * chunk..((ti + 1) * chunk).min(w) {
                        let rr = key * sh.w + r as u128;
                        let d = digits(rr, sh.b);
                        let d2 = mul(&d, &d, sh.b);
                        let d3 = mul(&d2, &d, sh.b);
                        let mut m = 0u64;
                        let mut ok = true;
                        for x in 0..sh.k as usize {
                            for v2 in [d2.get(x).copied().unwrap_or(0), d3.get(x).copied().unwrap_or(0)] {
                                if m & (1u64 << v2) != 0 {
                                    ok = false;
                                }
                                m |= 1u64 << v2;
                            }
                        }
                        if ok {
                            v.push((r % sh.m1 as usize, m, rr));
                        }
                    }
                    v
                })
            })
            .collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    let mut bots: Vec<Vec<(u64, u128)>> = vec![Vec::new(); m1];
    for (c, m, rr) in parts.into_iter().flatten() {
        bots[c].push((m, rr));
        out.bottoms += 1;
    }
    // join
    let jobs: Vec<usize> = (0..m1).collect();
    let res: Vec<(u64, u64, Vec<u128>)> = std::thread::scope(|s| {
        let hs: Vec<_> = (0..threads)
            .map(|ti| {
                let (tops, bots, jobs) = (&tops, &bots, &jobs);
                s.spawn(move || {
                    let (mut pairs, mut ands, mut cands) = (0u64, 0u64, Vec::new());
                    for &cb in jobs.iter().skip(ti).step_by(threads) {
                        for &root in &sh.roots {
                            let ct = (root as usize + m1 - cb) % m1;
                            pairs += (bots[cb].len() * tops[ct].len()) as u64;
                            for &(mb, rr) in &bots[cb] {
                                for &(mt, q) in &tops[ct] {
                                    if mt & mb != 0 {
                                        continue;
                                    }
                                    ands += 1;
                                    let n = q * bk + rr;
                                    let d = digits(n, sh.b);
                                    let d2 = mul(&d, &d, sh.b);
                                    let d3 = mul(&d2, &d, sh.b);
                                    let mut used = mt | mb;
                                    let mut ok = true;
                                    for x in sh.k as usize..(sh.k + sh.j) as usize {
                                        for v2 in [d2[x], d3[x]] {
                                            if used & (1u64 << v2) != 0 {
                                                ok = false;
                                            }
                                            used |= 1u64 << v2;
                                        }
                                    }
                                    if ok {
                                        cands.push(n);
                                    }
                                }
                            }
                        }
                    }
                    (pairs, ands, cands)
                })
            })
            .collect();
        hs.into_iter().map(|h| h.join().unwrap()).collect()
    });
    for (p, a, c) in res {
        out.pairs += p;
        out.and_surv += a;
        out.cands.extend(c);
    }
    out.cands.sort_unstable();
    out
}
