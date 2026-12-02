//! Host-side arithmetic and the precomputed tables of the key-major join.
//!
//! Notation (as in `../key-major-join/REPORT.md`): base b, every n of the range has L digits;
//! shape (t, k, j). f0 = L - t, o = t + k - L, W = b^f0, QD = L - k.
//! n = P*W + r with the top P (t digits, r < W), and n = Q*b^k + R with the bottom R (k digits).
//! P = Q*b^o + K and R = K*W + r share the key K (o digits). Output digits of n^2 and n^3:
//! positions 0..k come from R (the bottom certificate), k..k+j are the cross digits
//! (from Q mod b^j and R), and positions >= k+j that are common to the whole top block
//! [P*W, P*W + W - 1] form the top certificate.

use anyhow::{Result, bail, ensure};

/// Base-b digits of x, least significant first (empty for 0).
pub fn digits(mut x: u128, b: u32) -> Vec<u32> {
    let mut d = Vec::new();
    while x > 0 {
        d.push((x % u128::from(b)) as u32);
        x /= u128::from(b);
    }
    d
}

/// Product of two digit vectors, normalized, without leading zeros.
pub fn mul(a: &[u32], c: &[u32], b: u32) -> Vec<u32> {
    if a.is_empty() || c.is_empty() {
        return Vec::new();
    }
    let mut acc = vec![0u64; a.len() + c.len()];
    for (i, &x) in a.iter().enumerate() {
        for (k, &y) in c.iter().enumerate() {
            acc[i + k] += u64::from(x) * u64::from(y);
        }
    }
    let mut out = Vec::with_capacity(acc.len() + 2);
    let mut carry = 0u64;
    for v in acc {
        let s = v + carry;
        out.push((s % u64::from(b)) as u32);
        carry = s / u64::from(b);
    }
    while carry > 0 {
        out.push((carry % u64::from(b)) as u32);
        carry /= u64::from(b);
    }
    while out.last() == Some(&0) {
        out.pop();
    }
    out
}

pub fn pow_u128(b: u32, e: u32) -> u128 {
    u128::from(b).pow(e)
}

/// One search shape over one range.
#[derive(Clone, Debug)]
pub struct Shape {
    pub b: u32,
    pub lo: u128,
    pub hi: u128,
    #[allow(dead_code)]
    pub t: u32,
    pub k: u32,
    pub j: u32,
    pub l: u32,
    pub s2: u32,
    pub s3: u32,
    pub f0: u32,
    pub o: u32,
    pub qd: u32,
    pub w: u128,
    pub bo: u128,
    pub m1: u32,
    pub minpos: u32,
    pub pmin: u128,
    pub pmax: u128,
    pub roots: Vec<u32>,
}

impl Shape {
    /// The shape (t, k, j) over [lo, hi] in base b. Every n of the range must have the same
    /// number of digits, and so must n^2 and n^3. Only whole top blocks are searched:
    /// P in [ceil(lo/W), floor((hi+1)/W) - 1].
    pub fn new(b: u32, lo: u128, hi: u128, t: u32, k: u32, j: u32) -> Result<Self> {
        ensure!((10..=64).contains(&b), "base {b} outside 10..=64");
        ensure!(lo <= hi, "empty range");
        let l = digits(lo, b).len() as u32;
        ensure!(digits(hi, b).len() as u32 == l, "n changes length in the range");
        let (dl, dh) = (digits(lo, b), digits(hi, b));
        let s2 = mul(&dl, &dl, b).len() as u32;
        let s3 = mul(&mul(&dl, &dl, b), &dl, b).len() as u32;
        ensure!(mul(&dh, &dh, b).len() as u32 == s2, "n^2 changes length in the range");
        ensure!(mul(&mul(&dh, &dh, b), &dh, b).len() as u32 == s3, "n^3 changes length in the range");
        ensure!(t < l && k < l && t + k > l, "need t, k < L < t + k (L = {l})");
        let f0 = l - t;
        let o = t + k - l;
        let qd = l - k;
        ensure!(k > f0, "need k > f0");
        ensure!(j >= 1 && j <= qd && j < k && j <= 5, "need 1 <= j <= min(QD, k - 1, 5)");
        ensure!(k + j < s2, "need k + j below the top of n^2");
        ensure!(l <= 16 && s3 <= 64 && k <= 10 && f0 <= 4, "shape too large for the kernels (f0 <= 4, k <= 10)");
        let w = pow_u128(b, f0);
        let bo = pow_u128(b, o);
        ensure!(bo < 1 << 31 && w < 1 << 31 && pow_u128(b, qd) < 1 << 31, "key, block or Q exceeds 31 bits");
        let m1 = b - 1;
        let target = (u64::from(b) * u64::from(b - 1) / 2) % u64::from(m1);
        let roots: Vec<u32> = (0..m1)
            .filter(|&c| {
                let c = u64::from(c);
                (c * c % u64::from(m1) * (c + 1)) % u64::from(m1) == target
            })
            .collect();
        ensure!(!roots.is_empty() && roots.len() <= 8, "base {b}: {} roots", roots.len());
        let pmin = lo.div_ceil(w);
        let pmax = (hi + 1) / w;
        if pmax == 0 || pmax - 1 < pmin {
            bail!("the range holds no whole top block");
        }
        let pmax = pmax - 1;
        Ok(Self { b, lo, hi, t, k, j, l, s2, s3, f0, o, qd, w, bo, m1, minpos: k + j, pmin, pmax, roots })
    }

    /// Top certificate of the n-interval [a, e]: the digits of n^2 and n^3 at positions >= k + j
    /// common to every n of it, or None if two of them repeat.
    pub fn cert(&self, a: u128, e: u128) -> Option<u64> {
        let b = self.b;
        let (da, de) = (digits(a, b), digits(e, b));
        let (a2, e2) = (mul(&da, &da, b), mul(&de, &de, b));
        let (a3, e3) = (mul(&a2, &da, b), mul(&e2, &de, b));
        debug_assert!(a2.len() == self.s2 as usize && e2.len() == self.s2 as usize);
        let mut m = 0u64;
        for (x, y, len) in [(&a2, &e2, self.s2), (&a3, &e3, self.s3)] {
            let mut pos = len as usize;
            while pos > self.minpos as usize {
                pos -= 1;
                if x[pos] != y[pos] {
                    break;
                }
                let bit = 1u64 << x[pos];
                if m & bit != 0 {
                    return None;
                }
                m |= bit;
            }
        }
        Some(m)
    }

    /// Top certificate of P (its whole block).
    pub fn top_cert(&self, p: u128) -> Option<u64> {
        self.cert(p * self.w, p * self.w + self.w - 1)
    }

    /// The Q range of key K: P = Q*b^o + K in [pmin, pmax]. None if empty.
    pub fn q_range(&self, key: u128) -> Option<(u128, u128)> {
        let lo = if self.pmin > key { (self.pmin - key).div_ceil(self.bo) } else { 0 };
        if self.pmax < key {
            return None;
        }
        let hi = (self.pmax - key) / self.bo;
        (lo <= hi).then_some((lo, hi))
    }

    /// Numbers covered by key K.
    pub fn numbers_of_key(&self, key: u128) -> u128 {
        self.q_range(key).map_or(0, |(a, z)| (z - a + 1) * self.w)
    }

    /// Q values whose whole prefix interval passes its certificate (a necessary condition
    /// for every top P = Q*b^o + K), sorted by Q mod (b - 1); with class offsets.
    pub fn prefix_list(&self, threads: usize) -> (Vec<u32>, Vec<u32>) {
        let qlo = self.pmin / self.bo;
        let qhi = self.pmax / self.bo;
        let span = self.bo * self.w;
        let n = (qhi - qlo + 1) as usize;
        let chunk = n.div_ceil(threads.max(1));
        let parts: Vec<Vec<u32>> = std::thread::scope(|s| {
            let hs: Vec<_> = (0..threads.max(1))
                .map(|ti| {
                    s.spawn(move || {
                        let mut v = Vec::new();
                        let a0 = ti * chunk;
                        let a1 = ((ti + 1) * chunk).min(n);
                        for i in a0..a1 {
                            let q = qlo + i as u128;
                            let a = (q * span).max(self.lo);
                            let e = (q * span + span - 1).min(self.hi);
                            if self.cert(a, e).is_some() {
                                v.push(q as u32);
                            }
                        }
                        v
                    })
                })
                .collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        let mut all: Vec<u32> = parts.into_iter().flatten().collect();
        all.sort_by_key(|&q| (q % self.m1, q));
        let seg = class_offsets(&all, self.m1, |&q| q % self.m1);
        (all, seg)
    }

    /// Bottom prefixes: residues r < W whose low f0 digits of r^2 and r^3 are 2 f0 distinct
    /// digits, sorted by r mod (b - 1). Three words each: r's f0 digits (6 bits each) with the
    /// carry of r^2's columns into position f0 in the top byte; r^2's low f0 digits with the
    /// carry of r^3's columns; r^3's low f0 digits.
    pub fn bottom_prefixes(&self) -> (Vec<u32>, Vec<u32>, usize) {
        let b = self.b;
        let f0 = self.f0 as usize;
        let mut ents: Vec<(u32, [u32; 3])> = Vec::new();
        let w = self.w as u32;
        for r in 0..w {
            let mut d = [0u32; 8];
            let mut x = r;
            for i in 0..f0 {
                d[i] = x % b;
                x /= b;
            }
            let mut s = [0u32; 8];
            let mut tt = [0u32; 8];
            let (mut c2, mut c3) = (0u32, 0u32);
            let mut m = 0u64;
            let mut ok = true;
            for i in 0..f0 {
                let mut col2 = c2;
                for a in 0..=i {
                    col2 += d[a] * d[i - a];
                }
                s[i] = col2 % b;
                c2 = col2 / b;
                let mut col3 = c3;
                for c in 0..=i {
                    col3 += s[i - c] * d[c];
                }
                let t = col3 % b;
                c3 = col3 / b;
                tt[i] = t;
                for dig in [s[i], t] {
                    let bit = 1u64 << dig;
                    if m & bit != 0 {
                        ok = false;
                    }
                    m |= bit;
                }
            }
            if !ok {
                continue;
            }
            let mut dp = 0u32;
            let mut sp = 0u32;
            let mut tp = 0u32;
            for i in 0..f0 {
                dp |= d[i] << (6 * i);
                sp |= s[i] << (6 * i);
                tp |= tt[i] << (6 * i);
            }
            assert!(c2 < 256 && c3 < 256, "carry exceeds a byte");
            ents.push((r % self.m1, [dp | (c2 << 24), sp | (c3 << 24), tp]));
        }
        ents.sort_by_key(|e| e.0);
        let n = ents.len();
        let seg = class_offsets(&ents, self.m1, |e| e.0);
        let flat: Vec<u32> = ents.iter().flat_map(|e| e.1).collect();
        (flat, seg, n)
    }
}

/// Offsets of the classes 0..m1 in a list sorted by class.
fn class_offsets<T>(v: &[T], m1: u32, cls: impl Fn(&T) -> u32) -> Vec<u32> {
    let mut seg = vec![0u32; m1 as usize + 1];
    for x in v {
        seg[cls(x) as usize + 1] += 1;
    }
    for c in 0..m1 as usize {
        seg[c + 1] += seg[c];
    }
    seg
}

/// Blocks of at most `wg` consecutive entries that stay inside one class segment:
/// (class, start, end) triples.
pub fn class_blocks(seg: &[u32], wg: u32) -> Vec<u32> {
    let mut out = Vec::new();
    for c in 0..seg.len() - 1 {
        let (mut s, e) = (seg[c], seg[c + 1]);
        while s < e {
            out.extend_from_slice(&[c as u32, s, (s + wg).min(e)]);
            s += wg;
        }
    }
    out
}

/// Exact niceness: the digits of n^2 and n^3 together are each digit of base b once.
pub fn is_nice(n: u128, b: u32) -> bool {
    let d = digits(n, b);
    let d2 = mul(&d, &d, b);
    let d3 = mul(&d2, &d, b);
    if d2.len() + d3.len() != b as usize {
        return false;
    }
    let mut m = 0u64;
    for &x in d2.iter().chain(d3.iter()) {
        if m & (1u64 << x) != 0 {
            return false;
        }
        m |= 1u64 << x;
    }
    true
}
