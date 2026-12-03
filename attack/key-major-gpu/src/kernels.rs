//! Device kernels of the key-major join (CubeCL 0.10). Everything is 32-bit integer
//! arithmetic on base-b digits: Apple GPUs emulate 64-bit integers.
//!
//! Records (u32 words):
//! - top list `tout`, 3 words: Q, mask lo, mask hi (top certificate digits);
//! - bottom prefix `bp` (host), 3 words: r's f0 digits | carry of R^2 into column f0 << 24,
//!   r^2's low f0 digits | carry of R^3 << 24, r^3's low f0 digits (6 bits per digit);
//! - parent `pout`, 7 words: R's first k-1 digits (2 words), R^2's first k-1 digits
//!   (2 words), carries into column k-1, mask lo, mask hi;
//! - bottom `bout`, 5 words: parent index, mask lo, mask hi, U, T with j digits each:
//!   U = digits k..k+j of R^2, T = digits k..k+j of R^3. The join forms G = 2R mod b^j and
//!   H = 3R^2 mod b^j from the parent's low digits (j < k);
//! - candidate `cand`, 3 words: slot, Q, r.
#![allow(
    clippy::too_many_arguments,
    clippy::needless_range_loop,
    clippy::cast_possible_truncation,
    clippy::similar_names,
    clippy::many_single_char_names,
    clippy::too_many_lines,
    clippy::manual_div_ceil,
    unused_assignments
)]

use cubecl::prelude::*;

pub const WG: u32 = 256;
/// Default tops per pass of the join (32 words of 32 tops); KMG_TCAP overrides it.
pub const TOP_CAP: u32 = 1024;

/// out = a * c (digit vectors of comptime lengths na and nc), normalized, na + nc digits.
#[cube]
fn mul_digits(
    a: &Array<u32>,
    c: &Array<u32>,
    out: &mut Array<u32>,
    #[comptime] na: u32,
    #[comptime] nc: u32,
    #[comptime] base: u32,
) {
    let mut carry = 0u32;
    #[unroll]
    for col in 0..comptime!(na + nc) {
        let mut v = carry;
        #[unroll]
        for ia in 0..na {
            if comptime!(col >= ia && col - ia < nc) {
                v += a[ia as usize] * c[comptime!(col - ia) as usize];
            }
        }
        out[col as usize] = v % base;
        carry = v / base;
    }
}

/// out = x (W - 1) = x b^f0 - x, for x of nx digits; out has nx + f0 digits.
#[cube]
fn times_wm1(x: &Array<u32>, out: &mut Array<u32>, #[comptime] nx: u32, #[comptime] f0: u32, #[comptime] base: u32) {
    let mut borrow = 0u32;
    #[unroll]
    for i in 0..comptime!(nx + f0) {
        let mut a = 0u32;
        if comptime!(i >= f0) {
            a = x[comptime!(i - f0) as usize];
        }
        let mut sb = borrow;
        if comptime!(i < nx) {
            sb += x[i as usize];
        }
        let tmp = a + base - sb;
        let ge = tmp >= base;
        out[i as usize] = select(ge, tmp - base, tmp);
        borrow = select(ge, 0u32, 1u32);
    }
}

/// Digit i of (b^f0 - 1)^e (host-side, for comptime constants).
pub fn wm1_pow_digit(base: u32, f0: u32, e: u32, i: u32) -> u32 {
    let mut v = (u128::from(base).pow(f0) - 1).pow(e);
    for _ in 0..i {
        v /= u128::from(base);
    }
    (v % u128::from(base)) as u32
}

/// Add digit `d` to the mask (lo, hi in m[0], m[1]); return false if it was already there.
#[cube]
fn add_digit(m: &mut Array<u32>, d: u32) -> bool {
    let lo = d < 32u32;
    let bit = 1u32 << (d % 32u32);
    let w = select(lo, m[0usize], m[1usize]);
    let fresh = (w & bit) == 0u32;
    if lo {
        m[0usize] = m[0usize] | bit;
    } else {
        m[1usize] = m[1usize] | bit;
    }
    fresh
}

/// Plane-aggregated append: every lane calls it; lanes with `keep` get distinct slots
/// counted in `cnt[ci]`. Returns the slot (meaningless where !keep).
#[cube]
fn append_slot(cnt: &mut Array<Atomic<u32>>, ci: u32, keep: bool) -> u32 {
    let kv = select(keep, 1u32, 0u32);
    let rank = plane_exclusive_sum(kv);
    let tot = plane_sum(kv);
    let mut got = 0u32;
    if keep && rank == 0u32 {
        got = cnt[ci as usize].fetch_add(tot);
    }
    plane_sum(got) + rank
}

/// Tops: one unit per (prefix-list entry, slot). P = Q*b^o + K; the top certificate compares
/// the digits of (P W)^2, (P W)^3 with those of (P W + W - 1)^2, (P W + W - 1)^3 from the top
/// down to position minpos.
#[cube(launch_unchecked)]
pub fn top_kernel(
    tl: &Array<u32>,
    tblk: &Array<u32>,
    keys: &Array<u32>,
    tseg: &Array<u32>,
    tout: &mut Array<u32>,
    tcnt: &mut Array<Atomic<u32>>,
    ntl: u32,
    #[comptime] base: u32,
    #[comptime] f0: u32,
    #[comptime] o: u32,
    #[comptime] qd: u32,
    #[comptime] s2: u32,
    #[comptime] s3: u32,
    #[comptime] minpos: u32,
    #[comptime] m1: u32,
) {
    let t = comptime!(o + qd);
    let blk = CUBE_POS_X;
    let slot = CUBE_POS_Y;
    let qc = tblk[(3u32 * blk) as usize];
    let st = tblk[(3u32 * blk + 1u32) as usize];
    let en = tblk[(3u32 * blk + 2u32) as usize];
    let key = keys[(3u32 * slot) as usize];
    let qlo = keys[(3u32 * slot + 1u32) as usize];
    let qhi = keys[(3u32 * slot + 2u32) as usize];
    let i = st + UNIT_POS_X;
    let mut q = 0u32;
    if i < en {
        q = tl[i as usize];
    }
    let inr = i < en && q >= qlo && q <= qhi;
    let mut m = Array::<u32>::new(2usize);
    m[0usize] = 0u32;
    m[1usize] = 0u32;
    let mut ok = inr;
    if inr {
        let mut p = Array::<u32>::new(t as usize);
        let mut x = key;
        #[unroll]
        for c in 0..o {
            p[c as usize] = x % base;
            x /= base;
        }
        let mut y = q;
        #[unroll]
        for c in 0..qd {
            p[comptime!(o + c) as usize] = y % base;
            y /= base;
        }
        // P^2 and P^3; the block's top end e = P W + (W - 1) has
        //   e^2 = P^2 W^2 + 2 X W + (W-1)^2,                 X = P (W-1) = P W - P,
        //   e^3 = P^3 W^3 + 3 Y W^2 + 3 Z W + (W-1)^3,     Y = P^2 (W-1), Z = X (W-1),
        // so only P^2 and P^3 need products. With f0 even, all of it runs on limbs of two
        // digits (radix b^2): a quarter of the products.
        let r = comptime!(if f0 % 2 == 0 { 2u32 } else { 1u32 });
        let rb = comptime!(base.pow(r));
        let tl = comptime!((t + r - 1) / r);
        let fl = comptime!(f0 / r);
        let ll = comptime!(fl + tl);
        let mut pl = Array::<u32>::new(tl as usize);
        #[unroll]
        for c in 0..tl {
            let mut v = p[comptime!(r * c) as usize];
            if comptime!(r == 2 && 2 * c + 1 < t) {
                v += base * p[comptime!(2 * c + 1) as usize];
            }
            pl[c as usize] = v;
        }
        let mut p2 = Array::<u32>::new(comptime!(2 * tl) as usize);
        let mut p3 = Array::<u32>::new(comptime!(3 * tl) as usize);
        mul_digits(&pl, &pl, &mut p2, tl, tl, rb);
        mul_digits(&p2, &pl, &mut p3, comptime!(2 * tl), tl, rb);
        let mut xx = Array::<u32>::new(comptime!(tl + fl) as usize);
        times_wm1(&pl, &mut xx, tl, fl, rb);
        let mut yy = Array::<u32>::new(comptime!(2 * tl + fl) as usize);
        times_wm1(&p2, &mut yy, comptime!(2 * tl), fl, rb);
        let mut zz = Array::<u32>::new(comptime!(tl + 2 * fl) as usize);
        times_wm1(&xx, &mut zz, comptime!(tl + fl), fl, rb);
        let mut e2 = Array::<u32>::new(comptime!(2 * ll) as usize);
        let mut e3 = Array::<u32>::new(comptime!(3 * ll) as usize);
        let mut cr = 0u32;
        #[unroll]
        for i in 0..comptime!(2 * ll) {
            let mut v = cr + comptime!(wm1_pow_digit(rb, fl, 2, i));
            if comptime!(i >= 2 * fl && i - 2 * fl < 2 * tl) {
                v += p2[comptime!(i - 2 * fl) as usize];
            }
            if comptime!(i >= fl && i - fl < tl + fl) {
                v += 2u32 * xx[comptime!(i - fl) as usize];
            }
            e2[i as usize] = v % rb;
            cr = v / rb;
        }
        cr = 0u32;
        #[unroll]
        for i in 0..comptime!(3 * ll) {
            let mut v = cr + comptime!(wm1_pow_digit(rb, fl, 3, i));
            if comptime!(i >= 3 * fl && i - 3 * fl < 3 * tl) {
                v += p3[comptime!(i - 3 * fl) as usize];
            }
            if comptime!(i >= 2 * fl && i - 2 * fl < 2 * tl + fl) {
                v += 3u32 * yy[comptime!(i - 2 * fl) as usize];
            }
            if comptime!(i >= fl && i - fl < tl + 2 * fl) {
                v += 3u32 * zz[comptime!(i - fl) as usize];
            }
            e3[i as usize] = v % rb;
            cr = v / rb;
        }
        // square: digit positions s2-1 down to minpos; a^2's digit at pos is P^2's digit
        // pos - 2 f0. A digit is a whole limb (r = 1) or one half of it (r = 2).
        let mut go = true;
        #[unroll]
        for idx in 0..comptime!(s2 - minpos) {
            let pos = comptime!(s2 - 1 - idx);
            let mut da = 0u32;
            if comptime!(pos >= 2 * f0) {
                let lv = p2[comptime!((pos - 2 * f0) / r) as usize];
                da = lv;
                if comptime!(r == 2) {
                    if comptime!((pos - 2 * f0) % 2 == 0) {
                        da = lv % base;
                    } else {
                        da = lv / base;
                    }
                }
            }
            let le = e2[comptime!(pos / r) as usize];
            let mut de = le;
            if comptime!(r == 2) {
                if comptime!(pos % 2 == 0) {
                    de = le % base;
                } else {
                    de = le / base;
                }
            }
            if go {
                if da != de {
                    go = false;
                } else if !add_digit(&mut m, da) {
                    ok = false;
                }
            }
        }
        go = true;
        #[unroll]
        for idx in 0..comptime!(s3 - minpos) {
            let pos = comptime!(s3 - 1 - idx);
            let mut da = 0u32;
            if comptime!(pos >= 3 * f0) {
                let lv = p3[comptime!((pos - 3 * f0) / r) as usize];
                da = lv;
                if comptime!(r == 2) {
                    if comptime!((pos - 3 * f0) % 2 == 0) {
                        da = lv % base;
                    } else {
                        da = lv / base;
                    }
                }
            }
            let le = e3[comptime!(pos / r) as usize];
            let mut de = le;
            if comptime!(r == 2) {
                if comptime!(pos % 2 == 0) {
                    de = le % base;
                } else {
                    de = le / base;
                }
            }
            if go {
                if da != de {
                    go = false;
                } else if !add_digit(&mut m, da) {
                    ok = false;
                }
            }
        }
    }
    let ct = (qc + key % m1) % m1;
    let slotpos = append_slot(tcnt, slot * m1 + ct, ok);
    if ok {
        let pos = slot * ntl + tseg[qc as usize] + slotpos;
        tout[(3u32 * pos) as usize] = q;
        tout[(3u32 * pos + 1u32) as usize] = m[0usize];
        tout[(3u32 * pos + 2u32) as usize] = m[1usize];
    }
}

/// Parents: every bottom prefix extended by the group's low key digits (all key digits but
/// the highest): columns f0..k-1 of R^2 and R^3, which do not depend on the highest key digit.
#[cube(launch_unchecked)]
pub fn parent_kernel(
    bp: &Array<u32>,
    bblk: &Array<u32>,
    poff: &Array<u32>,
    pcap: &Array<u32>,
    pout: &mut Array<u32>,
    pcnt: &mut Array<Atomic<u32>>,
    klow: u32,
    #[comptime] base: u32,
    #[comptime] f0: u32,
    #[comptime] k: u32,
) {
    let blk = CUBE_POS_X;
    let c = bblk[(3u32 * blk) as usize];
    let st = bblk[(3u32 * blk + 1u32) as usize];
    let en = bblk[(3u32 * blk + 2u32) as usize];
    let i = st + UNIT_POS_X;
    let valid = i < en;
    let mut d = Array::<u32>::new(k as usize);
    let mut s = Array::<u32>::new(k as usize);
    let mut m = Array::<u32>::new(2usize);
    let mut ok = valid;
    let mut c2 = 0u32;
    let mut c3 = 0u32;
    m[0usize] = 0u32;
    m[1usize] = 0u32;
    #[unroll]
    for x in 0..k {
        d[x as usize] = 0u32;
        s[x as usize] = 0u32;
    }
    if valid {
        let dp = bp[(3u32 * i) as usize];
        let sp = bp[(3u32 * i + 1u32) as usize];
        let tp = bp[(3u32 * i + 2u32) as usize];
        c2 = dp >> 24u32;
        c3 = sp >> 24u32;
        #[unroll]
        for x in 0..f0 {
            d[x as usize] = (dp >> comptime!(6 * x)) & 63u32;
            let sd = (sp >> comptime!(6 * x)) & 63u32;
            s[x as usize] = sd;
            add_digit(&mut m, sd);
            add_digit(&mut m, (tp >> comptime!(6 * x)) & 63u32);
        }
        let mut y = klow;
        #[unroll]
        for x in f0..comptime!(k - 1) {
            d[x as usize] = y % base;
            y /= base;
        }
        #[unroll]
        for col in f0..comptime!(k - 1) {
            let mut v = c2;
            #[unroll]
            for a in 0..=col {
                v += d[a as usize] * d[comptime!(col - a) as usize];
            }
            let sd = v % base;
            s[col as usize] = sd;
            c2 = v / base;
            let mut w = c3;
            #[unroll]
            for cc in 0..=col {
                w += s[comptime!(col - cc) as usize] * d[cc as usize];
            }
            let td = w % base;
            c3 = w / base;
            if ok {
                if sd == td {
                    ok = false;
                }
                if !add_digit(&mut m, sd) {
                    ok = false;
                }
                if !add_digit(&mut m, td) {
                    ok = false;
                }
            }
        }
    }
    let slot = append_slot(pcnt, c, ok);
    if ok && slot < pcap[c as usize] {
        let pos = poff[c as usize] + slot;
        let mut dlo = 0u32;
        let mut dhi = 0u32;
        let mut slo = 0u32;
        let mut shi = 0u32;
        #[unroll]
        for x in 0..comptime!(k - 1) {
            if comptime!(x < 5) {
                dlo |= d[x as usize] << comptime!(6 * x);
                slo |= s[x as usize] << comptime!(6 * x);
            } else {
                dhi |= d[x as usize] << comptime!(6 * (x - 5));
                shi |= s[x as usize] << comptime!(6 * (x - 5));
            }
        }
        pout[(7u32 * pos) as usize] = dlo;
        pout[(7u32 * pos + 1u32) as usize] = dhi;
        pout[(7u32 * pos + 2u32) as usize] = slo;
        pout[(7u32 * pos + 3u32) as usize] = shi;
        pout[(7u32 * pos + 4u32) as usize] = c2 | (c3 << 16u32);
        pout[(7u32 * pos + 5u32) as usize] = m[0usize];
        pout[(7u32 * pos + 6u32) as usize] = m[1usize];
    }
}

/// Leaves: one unit per (parent, slot). Adds the slot key's highest digit as R's digit k-1,
/// checks the last bottom column, and computes the cross data U, T, G, H.
#[cube(launch_unchecked)]
pub fn leaf_kernel(
    pin: &Array<u32>,
    pcnt: &Array<u32>,
    poff: &Array<u32>,
    pblk: &Array<u32>,
    keys: &Array<u32>,
    boff: &Array<u32>,
    bcap: &Array<u32>,
    bout: &mut Array<u32>,
    bcnt: &mut Array<Atomic<u32>>,
    slot_stride: u32,
    #[comptime] base: u32,
    #[comptime] o: u32,
    #[comptime] k: u32,
    #[comptime] j: u32,
    #[comptime] m1: u32,
) {
    let blk = CUBE_POS_X;
    let slot = CUBE_POS_Y;
    let c = pblk[(3u32 * blk) as usize];
    let st = pblk[(3u32 * blk + 1u32) as usize];
    let en = pblk[(3u32 * blk + 2u32) as usize];
    let n_c = pcnt[c as usize];
    let i = st + UNIT_POS_X;
    let valid = i < en && i < n_c;
    let pidx = poff[c as usize] + i;
    let key = keys[(3u32 * slot) as usize];
    let dt = key / comptime!(base.pow(o - 1));
    let kj = comptime!(k + j);
    let mut d = Array::<u32>::new(k as usize);
    let mut s = Array::<u32>::new(kj as usize);
    let mut m = Array::<u32>::new(2usize);
    let mut ok = valid;
    let mut ucr = 0u32;
    let mut tcr = 0u32;
    m[0usize] = 0u32;
    m[1usize] = 0u32;
    if valid {
        let dlo = pin[(7u32 * pidx) as usize];
        let dhi = pin[(7u32 * pidx + 1u32) as usize];
        let slo = pin[(7u32 * pidx + 2u32) as usize];
        let shi = pin[(7u32 * pidx + 3u32) as usize];
        let car = pin[(7u32 * pidx + 4u32) as usize];
        m[0usize] = pin[(7u32 * pidx + 5u32) as usize];
        m[1usize] = pin[(7u32 * pidx + 6u32) as usize];
        let mut c2 = car & 0xFFFFu32;
        let mut c3 = car >> 16u32;
        #[unroll]
        for x in 0..comptime!(k - 1) {
            if comptime!(x < 5) {
                d[x as usize] = (dlo >> comptime!(6 * x)) & 63u32;
                s[x as usize] = (slo >> comptime!(6 * x)) & 63u32;
            } else {
                d[x as usize] = (dhi >> comptime!(6 * (x - 5))) & 63u32;
                s[x as usize] = (shi >> comptime!(6 * (x - 5))) & 63u32;
            }
        }
        d[comptime!(k - 1) as usize] = dt;
        // columns k-1 .. k+j-1
        #[unroll]
        for col in comptime!(k - 1)..kj {
            let mut v = c2;
            #[unroll]
            for a in 0..k {
                if comptime!(col >= a && col - a < k) {
                    v += d[a as usize] * d[comptime!(col - a) as usize];
                }
            }
            let sd = v % base;
            s[col as usize] = sd;
            c2 = v / base;
            let mut w = c3;
            #[unroll]
            for cc in 0..k {
                if comptime!(col >= cc) {
                    w += s[comptime!(col - cc) as usize] * d[cc as usize];
                }
            }
            let td = w % base;
            c3 = w / base;
            if comptime!(col == k - 1) {
                if sd == td {
                    ok = false;
                }
                if !add_digit(&mut m, sd) {
                    ok = false;
                }
                if !add_digit(&mut m, td) {
                    ok = false;
                }
            } else {
                ucr |= sd << comptime!(6 * (col - k));
                tcr |= td << comptime!(6 * (col - k));
            }
        }
    }
    let sp = append_slot(bcnt, slot * m1 + c, ok);
    if ok && sp < bcap[c as usize] {
        let pos = slot * slot_stride + boff[c as usize] + sp;
        bout[(5u32 * pos) as usize] = pidx;
        bout[(5u32 * pos + 1u32) as usize] = m[0usize];
        bout[(5u32 * pos + 2u32) as usize] = m[1usize];
        bout[(5u32 * pos + 3u32) as usize] = ucr;
        bout[(5u32 * pos + 4u32) as usize] = tcr;
    }
}

/// A bottom's cross data, once per bottom: [U, T, G, H, packed low digits of R], with
/// G = 2R mod b^j and H = 3R^2 mod b^j formed from its parent's low digits of R and R^2.
#[cube]
fn bottom_cross(bout: &Array<u32>, pin: &Array<u32>, bpos: u32, bx: &mut Array<u32>, #[comptime] base: u32, #[comptime] j: u32) {
    bx[0usize] = bout[(5u32 * bpos + 3u32) as usize];
    bx[1usize] = bout[(5u32 * bpos + 4u32) as usize];
    let pidx = bout[(5u32 * bpos) as usize];
    let dlo = pin[(7u32 * pidx) as usize];
    let slo = pin[(7u32 * pidx + 2u32) as usize];
    let mut gcr = 0u32;
    let mut hcr = 0u32;
    let mut cg = 0u32;
    let mut ch = 0u32;
    #[unroll]
    for x in 0..j {
        let vg = 2u32 * ((dlo >> comptime!(6 * x)) & 63u32) + cg;
        gcr |= (vg % base) << comptime!(6 * x);
        cg = vg / base;
        let vh = 3u32 * ((slo >> comptime!(6 * x)) & 63u32) + ch;
        hcr |= (vh % base) << comptime!(6 * x);
        ch = vh / base;
    }
    bx[2usize] = gcr;
    bx[3usize] = hcr;
    bx[4usize] = dlo;
}

/// The cross digits of one pair that passed the AND: top record `tp` in `tout`, the bottom's
/// mask and cross data `bx` (from `bottom_cross`). If the 2j cross digits are distinct from
/// each other and from both certificates, the pair is appended to the candidates. Stops at
/// the first failing digit.
#[cube]
fn cross_check(
    tout: &Array<u32>,
    cand: &mut Array<u32>,
    ccnt: &mut Array<Atomic<u32>>,
    tp: u32,
    bml: u32,
    bmh: u32,
    bx: &Array<u32>,
    slot: u32,
    ccap: u32,
    #[comptime] base: u32,
    #[comptime] j: u32,
) {
    let qv = tout[(3u32 * tp) as usize];
    let mut used = Array::<u32>::new(2usize);
    used[0usize] = tout[(3u32 * tp + 1u32) as usize] | bml;
    used[1usize] = tout[(3u32 * tp + 2u32) as usize] | bmh;
    let ucr = bx[0usize];
    let tcr = bx[1usize];
    let gcr = bx[2usize];
    let hcr = bx[3usize];
    let mut qdg = Array::<u32>::new(j as usize);
    let mut y = qv;
    #[unroll]
    for x in 0..j {
        qdg[x as usize] = y % base;
        y /= base;
    }
    let mut ok = true;
    let mut c2 = 0u32;
    let mut c3 = 0u32;
    #[unroll]
    for x in 0..j {
        if ok {
            let mut v2 = ((ucr >> comptime!(6 * x)) & 63u32) + c2;
            let mut v3 = ((tcr >> comptime!(6 * x)) & 63u32) + c3;
            #[unroll]
            for a in 0..=x {
                let qq = qdg[comptime!(x - a) as usize];
                v2 += ((gcr >> comptime!(6 * a)) & 63u32) * qq;
                v3 += ((hcr >> comptime!(6 * a)) & 63u32) * qq;
            }
            let x2 = v2 % base;
            let x3 = v3 % base;
            c2 = v2 / base;
            c3 = v3 / base;
            if x2 == x3 {
                ok = false;
            }
            if !add_digit(&mut used, x2) {
                ok = false;
            }
            if !add_digit(&mut used, x3) {
                ok = false;
            }
        }
    }
    if ok {
        let cpos = ccnt[0usize].fetch_add(1u32);
        if cpos < ccap {
            cand[(3u32 * cpos) as usize] = slot;
            cand[(3u32 * cpos + 1u32) as usize] = qv;
            cand[(3u32 * cpos + 2u32) as usize] = bx[4usize];
        }
    }
}

/// Join: one cube per (bottom class cb, slot). The compatible classes' tops are taken
/// `tcap` at a time and transposed into shared memory, one word per (digit, 32 tops). Words
/// of one digit are `tcap/32 + 1` apart, so lanes reading the same word of different digits
/// hit different banks. A bottom's pass mask for a word is the complement of the OR of its
/// digits' words. Each passing pair goes through the j cross digits; the survivors become
/// candidates. Top records stay in global memory; shared memory holds only their positions.
#[cube(launch_unchecked)]
pub fn join_kernel(
    tout: &Array<u32>,
    tcnt: &Array<u32>,
    tseg: &Array<u32>,
    bout: &Array<u32>,
    bcnt: &Array<u32>,
    boff: &Array<u32>,
    pin: &Array<u32>,
    keys: &Array<u32>,
    roots: &Array<u32>,
    cand: &mut Array<u32>,
    ccnt: &mut Array<Atomic<u32>>,
    stats: &mut Array<Atomic<u32>>,
    ntl: u32,
    nroots: u32,
    slot_stride: u32,
    ccap: u32,
    #[comptime] base: u32,
    #[comptime] k: u32,
    #[comptime] j: u32,
    #[comptime] m1: u32,
    #[comptime] tcap: u32,
) {
    let nd = comptime!(2 * k);
    let ps = comptime!(tcap / 32 + 1);
    let cb = CUBE_POS_X;
    let slot = CUBE_POS_Y;
    let key = keys[(3u32 * slot) as usize];
    let km = key % m1;
    let nb = bcnt[(slot * m1 + cb) as usize];
    let bstart = slot * slot_stride + boff[cb as usize];
    let mut tpos = SharedMemory::<u32>::new(tcap as usize);
    let mut pl = SharedMemory::<u32>::new(comptime!(64 * (tcap / 32 + 1)) as usize);
    // total compatible tops
    let mut total = 0u32;
    let mut ri = 0u32;
    while ri < nroots {
        let ct = (roots[ri as usize] + m1 - cb) % m1;
        total += tcnt[(slot * m1 + ct) as usize];
        ri += 1u32;
    }
    let mut andc = 0u32;
    let mut cs = 0u32;
    while cs < total {
        let nc = select(total - cs < tcap, total - cs, tcap);
        // the chunk's top positions in `tout` (0xFFFFFFFF past the end)
        let mut idx = UNIT_POS_X;
        while idx < tcap {
            let mut pos = 0xFFFF_FFFFu32;
            if idx < nc {
                let mut g = cs + idx;
                let mut r2 = 0u32;
                let mut found = false;
                while r2 < nroots && !found {
                    let ct = (roots[r2 as usize] + m1 - cb) % m1;
                    let n_ct = tcnt[(slot * m1 + ct) as usize];
                    if g < n_ct {
                        let qc = (ct + m1 - km) % m1;
                        pos = slot * ntl + tseg[qc as usize] + g;
                        found = true;
                    } else {
                        g -= n_ct;
                    }
                    r2 += 1u32;
                }
            }
            tpos[idx as usize] = pos;
            idx += WG;
        }
        sync_cube();
        // transpose: pl[d * ps + w] bit i = top (w*32 + i) has digit d (tops past the end
        // have every digit, so they never pass)
        let mut tix = UNIT_POS_X;
        while tix < comptime!(64 * (tcap / 32)) {
            let w = tix / 64u32;
            let dg = tix % 64u32;
            let hw = select(dg < 32u32, 1u32, 2u32);
            let sh = dg % 32u32;
            let mut bits = 0u32;
            let mut ii = 0u32;
            while ii < 32u32 {
                let p = tpos[(w * 32u32 + ii) as usize];
                let mut bit = 1u32;
                if p != 0xFFFF_FFFFu32 {
                    bit = (tout[(3u32 * p + hw) as usize] >> sh) & 1u32;
                }
                bits |= bit << ii;
                ii += 1u32;
            }
            pl[(dg * ps + w) as usize] = bits;
            tix += WG;
        }
        sync_cube();
        // 8 words (256 tops) per group
        let ngroups = (nc + 255u32) / 256u32;
        let mut bi = UNIT_POS_X;
        while bi < nb {
            let bpos = bstart + bi;
            let bml = bout[(5u32 * bpos + 1u32) as usize];
            let bmh = bout[(5u32 * bpos + 2u32) as usize];
            let mut bx = Array::<u32>::new(5usize);
            let mut have_bx = false;
            // a bottom has exactly 2k digits: their plane offsets, once
            let mut off = Array::<u32>::new(nd as usize);
            let mut mlo = bml;
            let mut mhi = bmh;
            #[unroll]
            for x in 0..nd {
                let uselo = mlo != 0u32;
                let v = select(uselo, mlo, mhi);
                let dg = v.trailing_zeros() + select(uselo, 0u32, 32u32);
                off[x as usize] = dg * ps;
                let cl = v & (v - 1u32);
                mlo = select(uselo, cl, mlo);
                mhi = select(uselo, mhi, cl);
            }
            let mut gi = 0u32;
            while gi < ngroups {
                let w0 = 8u32 * gi;
                // eight accumulators as plain variables, so they stay in registers
                let mut a0 = 0u32;
                let mut a1 = 0u32;
                let mut a2 = 0u32;
                let mut a3 = 0u32;
                let mut a4 = 0u32;
                let mut a5 = 0u32;
                let mut a6 = 0u32;
                let mut a7 = 0u32;
                #[unroll]
                for x in 0..nd {
                    let b0 = off[x as usize] + w0;
                    a0 |= pl[b0 as usize];
                    a1 |= pl[(b0 + 1u32) as usize];
                    a2 |= pl[(b0 + 2u32) as usize];
                    a3 |= pl[(b0 + 3u32) as usize];
                    a4 |= pl[(b0 + 4u32) as usize];
                    a5 |= pl[(b0 + 5u32) as usize];
                    a6 |= pl[(b0 + 6u32) as usize];
                    a7 |= pl[(b0 + 7u32) as usize];
                }
                let mut wi = 0u32;
                while wi < 8u32 {
                    let acc = select(
                        wi < 4u32,
                        select(wi < 2u32, select(wi == 0u32, a0, a1), select(wi == 2u32, a2, a3)),
                        select(wi < 6u32, select(wi == 4u32, a4, a5), select(wi == 6u32, a6, a7)),
                    );
                    let mut pass = !acc;
                    while pass != 0u32 {
                        let bit = pass.trailing_zeros();
                        pass &= pass - 1u32;
                        let ti = (w0 + wi) * 32u32 + bit;
                        andc += 1u32;
                        if !have_bx {
                            bottom_cross(bout, pin, bpos, &mut bx, base, j);
                            have_bx = true;
                        }
                        cross_check(tout, cand, ccnt, tpos[ti as usize], bml, bmh, &bx, slot, ccap, base, j);
                    }
                    wi += 1u32;
                }
                gi += 1u32;
            }
            bi += WG;
        }
        sync_cube();
        cs += tcap;
    }
    stats[slot as usize].fetch_add(andc);
}

/// Join, four-Russians variant: tops 256 at a time (8 words). For each group of `gw` digits
/// and each word, shared memory holds the OR of the digit planes of every subset of the group
/// (2^gw rows, padded to 9 words so lanes on different rows hit different banks). A bottom
/// reads one row per group: ceil(64/gw) loads per word instead of 2k. Same output as
/// `join_kernel`.
#[cube(launch_unchecked)]
pub fn join4r_kernel(
    tout: &Array<u32>,
    tcnt: &Array<u32>,
    tseg: &Array<u32>,
    bout: &Array<u32>,
    bcnt: &Array<u32>,
    boff: &Array<u32>,
    pin: &Array<u32>,
    keys: &Array<u32>,
    roots: &Array<u32>,
    cand: &mut Array<u32>,
    ccnt: &mut Array<Atomic<u32>>,
    stats: &mut Array<Atomic<u32>>,
    ntl: u32,
    nroots: u32,
    slot_stride: u32,
    ccap: u32,
    #[comptime] base: u32,
    #[comptime] j: u32,
    #[comptime] m1: u32,
    #[comptime] gw: u32,
) {
    let ng = comptime!((64 + gw - 1) / gw);
    let rows = comptime!(1u32 << gw);
    let cb = CUBE_POS_X;
    let slot = CUBE_POS_Y;
    let key = keys[(3u32 * slot) as usize];
    let km = key % m1;
    let nb = bcnt[(slot * m1 + cb) as usize];
    let bstart = slot * slot_stride + boff[cb as usize];
    let mut tpos = SharedMemory::<u32>::new(256usize);
    let mut pp = SharedMemory::<u32>::new(512usize);
    let mut tb = SharedMemory::<u32>::new(comptime!(ng * (1u32 << gw) * 9) as usize);
    let mut total = 0u32;
    let mut ri = 0u32;
    while ri < nroots {
        let ct = (roots[ri as usize] + m1 - cb) % m1;
        total += tcnt[(slot * m1 + ct) as usize];
        ri += 1u32;
    }
    let mut andc = 0u32;
    let mut cs = 0u32;
    while cs < total {
        let nc = select(total - cs < 256u32, total - cs, 256u32);
        let idx = UNIT_POS_X;
        let mut pos = 0xFFFF_FFFFu32;
        if idx < nc {
            let mut g = cs + idx;
            let mut r2 = 0u32;
            let mut found = false;
            while r2 < nroots && !found {
                let ct = (roots[r2 as usize] + m1 - cb) % m1;
                let n_ct = tcnt[(slot * m1 + ct) as usize];
                if g < n_ct {
                    let qc = (ct + m1 - km) % m1;
                    pos = slot * ntl + tseg[qc as usize] + g;
                    found = true;
                } else {
                    g -= n_ct;
                }
                r2 += 1u32;
            }
        }
        tpos[idx as usize] = pos;
        sync_cube();
        // digit planes of the 8 words: pp[d * 8 + w]
        let mut tix = UNIT_POS_X;
        while tix < 512u32 {
            let w = tix / 64u32;
            let dg = tix % 64u32;
            let hw = select(dg < 32u32, 1u32, 2u32);
            let sh = dg % 32u32;
            let mut bits = 0u32;
            let mut ii = 0u32;
            while ii < 32u32 {
                let p = tpos[(w * 32u32 + ii) as usize];
                let mut bit = 1u32;
                if p != 0xFFFF_FFFFu32 {
                    bit = (tout[(3u32 * p + hw) as usize] >> sh) & 1u32;
                }
                bits |= bit << ii;
                ii += 1u32;
            }
            pp[(dg * 8u32 + w) as usize] = bits;
            tix += WG;
        }
        sync_cube();
        // tables: tb[((g * rows) + row) * 9 + w] = OR of the planes of the row's digits
        let mut tx = UNIT_POS_X;
        while tx < comptime!(ng * (1u32 << gw) * 8) {
            let w = tx % 8u32;
            let gr = tx / 8u32;
            let g = gr / rows;
            let row = gr % rows;
            let mut v = 0u32;
            let mut rr = row;
            while rr != 0u32 {
                let bit = rr.trailing_zeros();
                rr &= rr - 1u32;
                let dg = g * gw + bit;
                if dg < 64u32 {
                    v |= pp[(dg * 8u32 + w) as usize];
                }
            }
            tb[(gr * 9u32 + w) as usize] = v;
            tx += WG;
        }
        sync_cube();
        let mut bi = UNIT_POS_X;
        while bi < nb {
            let bpos = bstart + bi;
            let bml = bout[(5u32 * bpos + 1u32) as usize];
            let bmh = bout[(5u32 * bpos + 2u32) as usize];
            let mut bx = Array::<u32>::new(5usize);
            let mut have_bx = false;
            let mut a0 = 0u32;
            let mut a1 = 0u32;
            let mut a2 = 0u32;
            let mut a3 = 0u32;
            let mut a4 = 0u32;
            let mut a5 = 0u32;
            let mut a6 = 0u32;
            let mut a7 = 0u32;
            #[unroll]
            for g in 0..ng {
                let st = comptime!(g * gw);
                let mut row = 0u32;
                if comptime!(st + gw <= 32) {
                    row = (bml >> st) & comptime!((1u32 << gw) - 1);
                } else if comptime!(st >= 32) {
                    row = (bmh >> comptime!(st - 32)) & comptime!((1u32 << gw) - 1);
                } else {
                    row = ((bml >> st) | (bmh << comptime!(32 - st))) & comptime!((1u32 << gw) - 1);
                }
                let b0 = (comptime!(g * (1u32 << gw)) + row) * 9u32;
                a0 |= tb[b0 as usize];
                a1 |= tb[(b0 + 1u32) as usize];
                a2 |= tb[(b0 + 2u32) as usize];
                a3 |= tb[(b0 + 3u32) as usize];
                a4 |= tb[(b0 + 4u32) as usize];
                a5 |= tb[(b0 + 5u32) as usize];
                a6 |= tb[(b0 + 6u32) as usize];
                a7 |= tb[(b0 + 7u32) as usize];
            }
            let mut wi = 0u32;
            while wi < 8u32 {
                let acc = select(
                    wi < 4u32,
                    select(wi < 2u32, select(wi == 0u32, a0, a1), select(wi == 2u32, a2, a3)),
                    select(wi < 6u32, select(wi == 4u32, a4, a5), select(wi == 6u32, a6, a7)),
                );
                let mut pass = !acc;
                while pass != 0u32 {
                    let bit = pass.trailing_zeros();
                    pass &= pass - 1u32;
                    let ti = wi * 32u32 + bit;
                    andc += 1u32;
                    if !have_bx {
                        bottom_cross(bout, pin, bpos, &mut bx, base, j);
                        have_bx = true;
                    }
                    cross_check(tout, cand, ccnt, tpos[ti as usize], bml, bmh, &bx, slot, ccap, base, j);
                }
                wi += 1u32;
            }
            bi += WG;
        }
        sync_cube();
        cs += 256u32;
    }
    stats[slot as usize].fetch_add(andc);
}

/// Exact check of candidates: n's digits are r (f0 digits, packed in the candidate), the
/// slot's key K (o digits) and Q (qd digits); n^2 and n^3 must hold every digit once.
#[cube(launch_unchecked)]
pub fn check_kernel(
    cand: &Array<u32>,
    ccnt: &Array<u32>,
    ccap: u32,
    keys: &Array<u32>,
    hits: &mut Array<u32>,
    hcnt: &mut Array<Atomic<u32>>,
    #[comptime] base: u32,
    #[comptime] f0: u32,
    #[comptime] o: u32,
    #[comptime] qd: u32,
) {
    let l = comptime!(f0 + o + qd);
    // the candidate count is read on the device, so the host need not wait for the join
    let ncand = select(ccnt[0usize] < ccap, ccnt[0usize], ccap);
    let mut ci = ABSOLUTE_POS_X;
    while ci < ncand {
        let slot = cand[(3u32 * ci) as usize];
        let q = cand[(3u32 * ci + 1u32) as usize];
        let rp = cand[(3u32 * ci + 2u32) as usize];
        let key = keys[(3u32 * slot) as usize];
        let mut n = Array::<u32>::new(l as usize);
        #[unroll]
        for x in 0..f0 {
            n[x as usize] = (rp >> comptime!(6 * x)) & 63u32;
        }
        let mut y = key;
        #[unroll]
        for x in 0..o {
            n[comptime!(f0 + x) as usize] = y % base;
            y /= base;
        }
        let mut z = q;
        #[unroll]
        for x in 0..qd {
            n[comptime!(f0 + o + x) as usize] = z % base;
            z /= base;
        }
        if nice_digits(&n, l, base) {
            let h = hcnt[0usize].fetch_add(1u32);
            if h < 1024u32 {
                hits[(3u32 * h) as usize] = slot;
                hits[(3u32 * h + 1u32) as usize] = q;
                hits[(3u32 * h + 2u32) as usize] = rp;
            }
        }
        ci += CUBE_COUNT_X * CUBE_DIM_X;
    }
}

/// Whether the digits of n^2 and n^3 (n given by l digits) hold every base-b digit once.
#[cube]
fn nice_digits(n: &Array<u32>, #[comptime] l: u32, #[comptime] base: u32) -> bool {
    let mut n2 = Array::<u32>::new(comptime!(2 * l) as usize);
    let mut n3 = Array::<u32>::new(comptime!(3 * l) as usize);
    mul_digits(n, n, &mut n2, l, l, base);
    mul_digits(&n2, n, &mut n3, comptime!(2 * l), l, base);
    // lengths: highest nonzero digit
    let mut len2 = 0u32;
    #[unroll]
    for x in 0..comptime!(2 * l) {
        if n2[x as usize] != 0u32 {
            len2 = comptime!(x + 1);
        }
    }
    let mut len3 = 0u32;
    #[unroll]
    for x in 0..comptime!(3 * l) {
        if n3[x as usize] != 0u32 {
            len3 = comptime!(x + 1);
        }
    }
    let mut ok = len2 + len3 == base;
    let mut m = Array::<u32>::new(2usize);
    m[0usize] = 0u32;
    m[1usize] = 0u32;
    #[unroll]
    for x in 0..comptime!(2 * l) {
        if comptime!(x) < len2 && !add_digit(&mut m, n2[x as usize]) {
            ok = false;
        }
    }
    #[unroll]
    for x in 0..comptime!(3 * l) {
        if comptime!(x) < len3 && !add_digit(&mut m, n3[x as usize]) {
            ok = false;
        }
    }
    ok
}

/// Niceness of numbers given as digit vectors (tests).
#[cube(launch_unchecked)]
pub fn nice_kernel(ndig: &Array<u32>, out: &mut Array<u32>, cnt: u32, #[comptime] base: u32, #[comptime] l: u32) {
    let ci = ABSOLUTE_POS_X;
    if ci < cnt {
        let mut n = Array::<u32>::new(l as usize);
        #[unroll]
        for x in 0..l {
            n[x as usize] = ndig[(ci * l + x) as usize];
        }
        out[ci as usize] = select(nice_digits(&n, l, base), 1u32, 0u32);
    }
}
