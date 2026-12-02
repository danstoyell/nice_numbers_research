// keymajor.c - key-major join search for nice numbers (CPU, AVX-512).
//
// A number n of the base's range (L digits) is split two ways:
//   top     P = floor(n / b^f0)   (t digits),  f0 = L - t
//   bottom  R = n mod b^k         (k digits)
// The two share the o = t + k - L "key" digits K = P mod b^o = floor(R / b^f0), and every n
// is exactly one (P, R) pair with the same key. The top fixes the high digits of n^2 and n^3
// (the common prefix of [P^2 W^2, (P+1)^2 W^2) and likewise for the cube); the bottom fixes
// their low k digits. Both digit sets must be repeat-free, disjoint from each other, and
// disjoint from the j "cross" digits k..k+j-1 that depend on both (from R and Q mod b^j,
// P = Q b^o + K); the digit sum of n^2 + n^3 mod b-1 fixes the allowed class pairs.
//
// Per key: the tops come from a precomputed list of prefixes Q, certified 8 at a time with
// exact 52-bit limb arithmetic (IFMA); the bottoms come from a depth-first walk over the key
// digits, lowest first, whose last step (the top key digit) is affine and vectorized; the
// join bit-slices 512 tops of one class into 11 "four Russians" tables of 64 rows, so one
// bottom tests 512 tops with 11 loads and 5 ternary-logic ops; survivors go through the
// first cross digit, all j cross digits (both vectorized with gathers) and the exact check.
//
// Build: gcc -O3 -march=native -fopenmp keymajor.c -o keymajor
//        Needs AVX-512 F/DQ/VL/BW/CD with IFMA and VPOPCNTDQ (Ice Lake or newer, or Zen 4), and BMI2.
// Usage: keymajor b lo hi t k j [mode] ...   (see main for the modes)
#define _GNU_SOURCE
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#ifdef _OPENMP
#include <omp.h>
#endif

typedef unsigned __int128 u128;
typedef uint64_t u64;
typedef uint32_t u32;
typedef uint16_t u16;
typedef uint8_t u8;

// ---------------------------------------------------------------- params
static u32 B, L, S2, S3, T, KD, F0, O, J, QD, MINPOS, M1;
static u128 LO, HI;          // inclusive range of n
static u128 PMIN, PMAX;      // full top blocks: P*w >= LO, (P+1)*w-1 <= HI
static u64 W, BO, BJ;        // b^f0, b^o, b^j
static u64 PB[22];           // b^i while it fits
static u8 ROOT[64];
static u64 BINV;             // floor(2^64/b)+1: exact v/b for v < 2^58
static int NROOT;

static double now(void) {
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return ts.tv_sec + 1e-9 * ts.tv_nsec;
}
static u128 parse128(const char *s) {
  u128 x = 0;
  for (; *s; s++) x = x * 10 + (u128)(*s - '0');
  return x;
}
static void print128(u128 x, char *buf) {
  char tmp[64];
  int n = 0;
  if (x == 0) tmp[n++] = '0';
  while (x) { tmp[n++] = '0' + (int)(x % 10); x /= 10; }
  for (int i = 0; i < n; i++) buf[i] = tmp[n - 1 - i];
  buf[n] = 0;
}

static inline u64 divb(u64 v, u64 *r) {
  u64 q = (u64)(((u128)v * BINV) >> 64);
  *r = v - q * B;
  return q;
}
// x / d for x >> 64 < d (one divq)
static inline u64 div128(u128 x, u64 d, u64 *rem) {
  u64 hi = (u64)(x >> 64), lo = (u64)x, q, r;
  __asm__("divq %[d]" : "=a"(q), "=d"(r) : "a"(lo), "d"(hi), [d] "r"(d));
  *rem = r;
  return q;
}

// Exact u64 division by a constant (libdivide's u64 algorithm).
typedef struct { u64 magic, d; u8 more, add, pow2; } Div;
static Div div_new(u64 d) {
  Div r = {0, d, 0, 0, 0};
  u32 l = 63 - (u32)__builtin_clzll(d);
  if ((d & (d - 1)) == 0) { r.pow2 = 1; r.more = (u8)l; return r; }
  u64 rem;
  u64 m = div128((u128)1 << (64 + l) >> 0, d, &rem);  // 2^(64+l)/d, quotient < 2^64 since d > 2^l
  u64 e = d - rem;
  if (e < (1ULL << l)) { r.magic = m + 1; r.more = (u8)l; }
  else {
    m += m;
    u64 tr = rem + rem;
    if (tr >= d || tr < rem) m += 1;
    r.magic = m + 1; r.more = (u8)l; r.add = 1;
  }
  return r;
}
static inline u64 div_do(u64 x, const Div *D) {
  if (D->pow2) return x >> D->more;
  u64 q = (u64)(((u128)x * D->magic) >> 64);
  if (D->add) { u64 t = ((x - q) >> 1) + q; return t >> D->more; }
  return q >> D->more;
}

// ---------------------------------------------------------------- bigint (full check and tests)
typedef struct { u64 w[5]; } big;
static big big_from(u128 x) { big a = {{(u64)x, (u64)(x >> 64), 0, 0, 0}}; return a; }
static big big_mul(big a, big c) {
  big r = {{0}};
  for (int i = 0; i < 5; i++) {
    u128 carry = 0;
    for (int j = 0; i + j < 5; j++) {
      u128 cur = (u128)a.w[i] * c.w[j] + r.w[i + j] + carry;
      r.w[i + j] = (u64)cur;
      carry = cur >> 64;
    }
  }
  return r;
}
static int big_iszero(const big *a) { return !(a->w[0] | a->w[1] | a->w[2] | a->w[3] | a->w[4]); }
static u64 big_divsmall(big *a, u64 d) {
  u64 rem = 0;
  for (int i = 4; i >= 0; i--) {
    u128 cur = ((u128)rem << 64) | a->w[i];
    a->w[i] = div128(cur, d, &rem);
  }
  return rem;
}
static int big_digits(big a, u32 b, u8 *out) {
  int n = 0;
  u32 c = 1;
  u64 bc = b;
  while ((u128)bc * b < ((u128)1 << 64)) { bc *= b; c++; }
  while (!big_iszero(&a)) {
    u64 chunk = big_divsmall(&a, bc);
    int last = big_iszero(&a);
    for (u32 i = 0; i < c; i++) {
      if (last && chunk == 0) break;
      out[n++] = (u8)(chunk % b);
      chunk /= b;
    }
  }
  return n;
}
// Exact niceness test: digits of n^2 and n^3 in chunks of b^c (one u64 division chain per chunk),
// shrinking the limb count as the quotient shrinks, stopping at the first repeated digit.
static u64 NICE_BC;
static u32 NICE_C;
static int digits_check(u64 *w, int nl, u64 *seen, u32 *count) {
  u64 sn = *seen;
  u32 cnt = *count;
  while (nl > 0) {
    u64 rem = 0;
    for (int i = nl - 1; i >= 0; i--) w[i] = div128(((u128)rem << 64) | w[i], NICE_BC, &rem);
    while (nl > 0 && w[nl - 1] == 0) nl--;
    u64 chunk = rem;
    for (u32 i = 0; i < NICE_C; i++) {
      if (nl == 0 && chunk == 0) break;
      u64 d;
      chunk = divb(chunk, &d);
      if (sn >> d & 1) return 0;
      sn |= 1ULL << d;
      cnt++;
    }
  }
  *seen = sn;
  *count = cnt;
  return 1;
}
static int is_nice(u128 n) {
  if (!NICE_BC) {
    u64 bc = B; u32 c = 1;
    while ((u128)bc * B < ((u128)1 << 58)) { bc *= B; c++; }
    NICE_BC = bc; NICE_C = c;
  }
  big a = big_from(n);
  big sq = big_mul(a, a), cu = big_mul(sq, a);
  u64 seen = 0;
  u32 cnt = 0;
  int nl = 5;
  while (nl > 0 && sq.w[nl - 1] == 0) nl--;
  if (!digits_check(sq.w, nl, &seen, &cnt)) return 0;
  nl = 5;
  while (nl > 0 && cu.w[nl - 1] == 0) nl--;
  if (!digits_check(cu.w, nl, &seen, &cnt)) return 0;
  return cnt == B;
}

// ---------------------------------------------------------------- top certificate (exact)
static inline int common_digits(u64 X, u64 Y, u32 nd, u32 pos0, u32 lim, u64 *m) {
  u8 dx[24], dy[24];
  for (u32 i = 0; i < nd; i++) { u64 r; X = divb(X, &r); dx[i] = (u8)r; Y = divb(Y, &r); dy[i] = (u8)r; }
  if (Y != 0 || X != 0) return 1;
  int h = (int)nd - 1;
  while (h >= 0 && dx[h] == dy[h]) h--;
  u64 mm = *m;
  for (u32 i = (u32)(h + 1); i < nd; i++) {
    u32 pos = pos0 + i;
    if (pos < MINPOS || pos >= lim) continue;
    u64 bit = 1ULL << dx[i];
    if (mm & bit) return 0;
    mm |= bit;
  }
  *m = mm;
  return 1;
}
// Prefix Pf of lam digits: n in [Pf*b^g, (Pf+1)*b^g - 1], g = L - lam.
static int topcert(u64 Pf, u32 lam, u64 *mask) {
  u32 g = L - lam;
  u128 sq = (u128)Pf * Pf;
  u64 rem;
  u64 Xh = div128(sq, PB[lam], &rem);
  u64 s = rem + 2 * Pf, d = 0;
  while (s >= PB[lam]) { s -= PB[lam]; d++; }
  u64 Yh = Xh + d;
  u64 m = 0;
  if (!common_digits(Xh, Yh, lam, 2 * g + lam, S2, &m)) return 0;
  u64 r1;
  u64 q1 = div128((u128)rem * Pf, PB[lam - 1], &r1);
  u128 num = (u128)Xh * Pf * B + q1;
  u64 r3;
  u64 X3 = div128(num, PB[lam], &r3);
  u64 q1b = div128((u128)rem * (Pf + 3) + 3 * (u128)Pf, PB[lam - 1], &r1);
  u128 numb = (u128)Xh * (Pf + 3) * B + q1b;
  u64 Y3 = div128(numb, PB[lam], &r3);
  if (!common_digits(X3, Y3, lam + 1, 3 * g + 2 * lam - 1, S3, &m)) return 0;
  *mask = m;
  return 1;
}

// ---------------------------------------------------------------- bottoms
// A list of partial bottoms at depth d: R = n mod b^d, the mask of the low d digits of
// n^2 and n^3, z2 = floor(R^2/b^d) mod b^m, z3 = floor(R^3/b^d) mod b^m, m = k + j - d,
// and the class r mod (b-1) of r = R mod w. Lists keep bpre's class order.
typedef struct {
  u64 *R, *m, *z2, *z3;
  u8 *cls;
  u64 n, cap;
} BList;

static void bl_reserve(BList *L_, u64 cap) {
  if (L_->cap >= cap) return;
  L_->cap = cap;
  L_->R = realloc(L_->R, 8 * cap);
  L_->m = realloc(L_->m, 8 * cap);
  L_->z2 = realloc(L_->z2, 8 * cap);
  L_->z3 = realloc(L_->z3, 8 * cap);
  L_->cls = realloc(L_->cls, cap);
}

static BList BPRE;

static void build_bpre(void) {
  u32 m0 = KD + J - F0;
  u64 M = PB[m0];
  u64 cnt[64] = {0};
  u8 *ok = malloc(W);
  u64 *mk = malloc(8 * W);
  for (u64 r = 0; r < W; r++) {
    u64 s = (u64)(((u128)r * r) % W), c = (u64)(((u128)r * r * r) % W), m = 0;
    int good = 1;
    for (u32 i = 0; i < F0 && good; i++) {
      u64 d2 = s % B, d3 = c % B;
      s /= B; c /= B;
      if ((m >> d2 & 1)) { good = 0; break; }
      m |= 1ULL << d2;
      if ((m >> d3 & 1)) { good = 0; break; }
      m |= 1ULL << d3;
    }
    ok[r] = (u8)good;
    mk[r] = m;
    if (good) cnt[r % M1]++;
  }
  u64 n = 0;
  for (u32 c = 0; c < M1; c++) n += cnt[c];
  bl_reserve(&BPRE, n + 1);
  u64 pos[64], acc = 0;
  for (u32 c = 0; c < M1; c++) { pos[c] = acc; acc += cnt[c]; }
  for (u64 r = 0; r < W; r++) {
    if (!ok[r]) continue;
    u64 p = pos[r % M1]++;
    BPRE.R[p] = r;
    BPRE.m[p] = mk[r];
    u128 r2 = (u128)r * r;
    BPRE.z2[p] = (u64)((r2 / W) % M);
    u128 r3w = ((u128)r * r % ((u128)W * M)) * r;  // r^3 mod (w*M) suffices: floor(r^3/w) mod M
    BPRE.z3[p] = (u64)((r3w % ((u128)W * M)) / W);
    BPRE.cls[p] = (u8)(r % M1);
  }
  BPRE.n = n;
  free(ok); free(mk);
}

// Extend every entry of P (depth d) by key digit c; keep those whose new digits are fresh.
// Generic: u128 arithmetic, used above the last level.
static void extend_generic(const BList *P, u32 d, u64 c, BList *C) {
  u32 m = KD + J - d;
  u64 M = PB[m];
  u64 bd = PB[d];
  u64 bdm = d < m ? bd % M : 0;
  u64 b2dm = 2 * d < m ? PB[2 * d] % M : 0;
  Div DM = div_new(M);
  bl_reserve(C, P->n + 1);
  u64 n = 0;
  for (u64 i = 0; i < P->n; i++) {
    u64 R = P->R[i];
    u64 Rm = R < M ? R : R % M;
    u64 cm = c % M;
    // floor(R'^2/b^d) mod M = z2 + 2 R c + c^2 b^d
    u128 v2 = (u128)P->z2[i] + 2 * (u128)Rm * cm + (u128)((c * c) % M) * bdm;
    u64 t2;
    div128(v2, M, &t2);
    u64 dg2;
    u64 z2n = divb(t2, &dg2);
    u64 mk = P->m[i];
    if (mk >> dg2 & 1) continue;
    mk |= 1ULL << dg2;
    // floor(R'^3/b^d) mod M = z3 + 3 R^2 c + 3 R c^2 b^d + c^3 b^(2d)
    u64 R2m;
    div128((u128)Rm * Rm, M, &R2m);
    u64 t3a;
    div128((u128)(3 * (u128)Rm % M) * ((c * c) % M), M, &t3a);  // 3 R c^2 mod M
    u64 t3b;
    div128((u128)t3a * bdm, M, &t3b);
    u64 c3 = (u64)((u128)c * c * c % M);
    u64 t3c;
    div128((u128)c3 * b2dm, M, &t3c);
    u128 v3 = (u128)P->z3[i] + 3 * (u128)R2m * cm + t3b + t3c;
    u64 t3;
    div128(v3, M, &t3);
    u64 dg3;
    u64 z3n = divb(t3, &dg3);
    if (mk >> dg3 & 1) continue;
    mk |= 1ULL << dg3;
    C->R[n] = R + c * bd;
    C->m[n] = mk;
    C->z2[n] = z2n;
    C->z3[n] = z3n;
    C->cls[n] = P->cls[i];
    n++;
    (void)DM;
  }
  C->n = n;
}

// The leaf parents (depth k-1) with the per-parent constants of the last step:
// a2 = 2R mod M, a3 = 3R^2 mod M, M = b^(j+1) (needs k-1 >= j+1 so b^(k-1) = 0 mod M).
typedef struct {
  u64 *R, *m;
  u32 *z2, *z3, *a2, *a3, *gx1, *g2j, *g3j;
  u64 *gcx;
  u8 *cls;
  u64 n, cap;
  u32 seg[65];  // class segments
} LeafPar;

static u64 BB2, MB2, MBD;  // b^2; magic for x / b^2 (x < 2^25); magic for x / b (x < b^2)
static inline u64 div_b2(u64 x) { return (x * MB2) >> 42; }
static inline u64 mod_b2(u64 x) { return x - div_b2(x) * BB2; }

static void lp_build(const BList *P, LeafPar *LP) {
  u64 M = PB[J + 1];
  if (LP->cap < P->n + 1) {
    LP->cap = P->n + 1;
    LP->R = realloc(LP->R, 8 * LP->cap);
    LP->m = realloc(LP->m, 8 * LP->cap);
    LP->z2 = realloc(LP->z2, 4 * LP->cap);
    LP->z3 = realloc(LP->z3, 4 * LP->cap);
    LP->a2 = realloc(LP->a2, 4 * LP->cap);
    LP->a3 = realloc(LP->a3, 4 * LP->cap);
    LP->cls = realloc(LP->cls, LP->cap);
    LP->gx1 = realloc(LP->gx1, 4 * LP->cap);
    LP->gcx = realloc(LP->gcx, 8 * LP->cap);
    LP->g2j = realloc(LP->g2j, 4 * LP->cap);
    LP->g3j = realloc(LP->g3j, 4 * LP->cap);
  }
  u32 cnt[64] = {0};
  for (u64 i = 0; i < P->n; i++) {
    u64 R = P->R[i];
    u64 Rm = R % M;
    LP->R[i] = R;
    LP->m[i] = P->m[i];
    LP->z2[i] = (u32)P->z2[i];
    LP->z3[i] = (u32)P->z3[i];
    LP->a2[i] = (u32)((2 * Rm) % M);
    LP->a3[i] = (u32)((3 * (u128)Rm * Rm) % M);
    LP->cls[i] = P->cls[i];
    {
      u64 Rb = R % BB2, G2 = (2 * Rb) % BB2, G3 = (3 * Rb * Rb) % BB2;
      LP->gcx[i] = (G2 << 16) | (G3 << 48);
      LP->gx1[i] = (u32)(((G2 % B) << 8) | ((G3 % B) << 24));
      u64 Rj = R % BJ;
      LP->g2j[i] = (u32)((2 * Rj) % BJ);
      LP->g3j[i] = (u32)((3 * (u128)Rj * Rj) % BJ);
    }
    cnt[P->cls[i]]++;
  }
  LP->n = P->n;
  LP->seg[0] = 0;
  for (u32 c = 0; c < M1; c++) LP->seg[c + 1] = LP->seg[c] + cnt[c];
}

// Bottoms of one key, grouped by class.
typedef struct {
  u64 *R, *m;
  u32 *h2, *h3;   // digits k..k+j-1 of R^2, R^3
  u64 *cx;        // first two cross digits' data, mod b^2: H2 | G2 << 16 | H3 << 32 | G3 << 48
  u32 *x1;        // first cross digit, mod b: h2 | g2 << 8 | h3 << 16 | g3 << 24
  u32 *g2j, *g3j; // 2R mod b^j, 3R^2 mod b^j
  u64 n, cap;
  u32 seg[65];
} Bots;

static Div DIVM1;  // b^(j+1)

static void leaf_step(const LeafPar *LP, u64 c, Bots *Bo) {
  u64 M = PB[J + 1];
  u64 bd = PB[KD - 1];
  if (Bo->cap < LP->n + 16) {
    Bo->cap = LP->n + 16;
    Bo->R = realloc(Bo->R, 8 * Bo->cap);
    Bo->m = realloc(Bo->m, 8 * Bo->cap);
    Bo->h2 = realloc(Bo->h2, 4 * Bo->cap);
    Bo->h3 = realloc(Bo->h3, 4 * Bo->cap);
    Bo->cx = realloc(Bo->cx, 8 * Bo->cap);
    Bo->x1 = realloc(Bo->x1, 4 * Bo->cap);
    Bo->g2j = realloc(Bo->g2j, 4 * Bo->cap);
    Bo->g3j = realloc(Bo->g3j, 4 * Bo->cap);
  }
  // 8 parents per step in double lanes: v = z + a c < 2^37 is exact, as are the products below.
  const __m512d cd = _mm512_set1_pd((double)c), Md = _mm512_set1_pd((double)M), iM = _mm512_set1_pd(1.0 / (double)M);
  const __m512d bdd = _mm512_set1_pd((double)B), ib = _mm512_set1_pd(1.0 / (double)B), zero = _mm512_setzero_pd();
  const __m512i one = _mm512_set1_epi64(1), Rc = _mm512_set1_epi64((long long)(c * bd));
  const __m512i mb2 = _mm512_set1_epi64((long long)MB2), bb2 = _mm512_set1_epi64((long long)BB2), mbd = _mm512_set1_epi64((long long)MBD);
  const __m512i bv = _mm512_set1_epi64(B);
  u64 n = 0;
  for (u32 cl = 0; cl < M1; cl++) {
    Bo->seg[cl] = (u32)n;
    u64 e = LP->seg[cl + 1];
    for (u64 i = LP->seg[cl]; i < e; i += 8) {
      __mmask8 lv = e - i >= 8 ? 0xFF : (__mmask8)((1u << (e - i)) - 1);
#define MODSTEP(zp, ap, hout, dout)                                                              \
      {                                                                                          \
        __m512d z = _mm512_cvtepu32_pd(_mm256_maskz_loadu_epi32(lv, (zp) + i));                \
        __m512d a = _mm512_cvtepu32_pd(_mm256_maskz_loadu_epi32(lv, (ap) + i));                \
        __m512d v = _mm512_fmadd_pd(a, cd, z);                                                   \
        __m512d q = _mm512_roundscale_pd(_mm512_mul_pd(v, iM), _MM_FROUND_TO_NEG_INF | _MM_FROUND_NO_EXC); \
        __m512d r = _mm512_fnmadd_pd(q, Md, v);                                                  \
        r = _mm512_mask_add_pd(r, _mm512_cmp_pd_mask(r, zero, _CMP_LT_OQ), r, Md);               \
        r = _mm512_mask_sub_pd(r, _mm512_cmp_pd_mask(r, Md, _CMP_GE_OQ), r, Md);                \
        __m512d h = _mm512_roundscale_pd(_mm512_mul_pd(r, ib), _MM_FROUND_TO_NEG_INF | _MM_FROUND_NO_EXC); \
        __m512d d = _mm512_fnmadd_pd(h, bdd, r);                                                 \
        __mmask8 lo = _mm512_cmp_pd_mask(d, zero, _CMP_LT_OQ), hi = _mm512_cmp_pd_mask(d, bdd, _CMP_GE_OQ); \
        d = _mm512_mask_add_pd(d, lo, d, bdd); h = _mm512_mask_sub_pd(h, lo, h, _mm512_set1_pd(1.0)); \
        d = _mm512_mask_sub_pd(d, hi, d, bdd); h = _mm512_mask_add_pd(h, hi, h, _mm512_set1_pd(1.0)); \
        hout = _mm512_cvttpd_epi64(h);                                                           \
        dout = _mm512_cvttpd_epi64(d);                                                           \
      }
      __m512i h2, d2, h3, d3;
      MODSTEP(LP->z2, LP->a2, h2, d2);
      MODSTEP(LP->z3, LP->a3, h3, d3);
#undef MODSTEP
      __m512i b2 = _mm512_sllv_epi64(one, d2), b3 = _mm512_sllv_epi64(one, d3);
      __m512i mk = _mm512_maskz_loadu_epi64(lv, LP->m + i);
      __m512i bb = _mm512_or_si512(b2, b3);
      __mmask8 ok = _mm512_testn_epi64_mask(mk, bb) & _mm512_testn_epi64_mask(b2, b3) & lv;
      __m512i R = _mm512_add_epi64(_mm512_maskz_loadu_epi64(lv, LP->R + i), Rc);
      __m512i mo = _mm512_or_si512(mk, bb);
      // H = h mod b^2, H mod b (exact magic multiplies, h < 2^25)
      __m512i H2 = _mm512_sub_epi64(h2, _mm512_mul_epu32(_mm512_srli_epi64(_mm512_mul_epu32(h2, mb2), 42), bb2));
      __m512i H3 = _mm512_sub_epi64(h3, _mm512_mul_epu32(_mm512_srli_epi64(_mm512_mul_epu32(h3, mb2), 42), bb2));
      __m512i e2 = _mm512_sub_epi64(H2, _mm512_mul_epu32(_mm512_srli_epi64(_mm512_mul_epu32(H2, mbd), 20), bv));
      __m512i e3 = _mm512_sub_epi64(H3, _mm512_mul_epu32(_mm512_srli_epi64(_mm512_mul_epu32(H3, mbd), 20), bv));
      __m512i gcx = _mm512_maskz_loadu_epi64(lv, LP->gcx + i);
      __m512i cx = _mm512_or_si512(_mm512_or_si512(H2, _mm512_slli_epi64(H3, 32)), gcx);
      __m512i gx1 = _mm512_cvtepu32_epi64(_mm256_maskz_loadu_epi32(lv, LP->gx1 + i));
      __m512i x1 = _mm512_or_si512(_mm512_or_si512(e2, _mm512_slli_epi64(e3, 16)), gx1);
      _mm512_storeu_si512(Bo->R + n, _mm512_maskz_compress_epi64(ok, R));
      _mm512_storeu_si512(Bo->m + n, _mm512_maskz_compress_epi64(ok, mo));
      _mm512_storeu_si512(Bo->cx + n, _mm512_maskz_compress_epi64(ok, cx));
      _mm256_storeu_si256((__m256i *)(Bo->h2 + n), _mm512_cvtepi64_epi32(_mm512_maskz_compress_epi64(ok, h2)));
      _mm256_storeu_si256((__m256i *)(Bo->h3 + n), _mm512_cvtepi64_epi32(_mm512_maskz_compress_epi64(ok, h3)));
      _mm256_storeu_si256((__m256i *)(Bo->x1 + n), _mm512_cvtepi64_epi32(_mm512_maskz_compress_epi64(ok, x1)));
      _mm256_storeu_si256((__m256i *)(Bo->g2j + n), _mm256_maskz_compress_epi32(ok, _mm256_maskz_loadu_epi32(lv, LP->g2j + i)));
      _mm256_storeu_si256((__m256i *)(Bo->g3j + n), _mm256_maskz_compress_epi32(ok, _mm256_maskz_loadu_epi32(lv, LP->g3j + i)));
      n += (u64)__builtin_popcount(ok);
    }
  }
  Bo->seg[M1] = (u32)n;
  Bo->n = n;
}

// ---------------------------------------------------------------- tops
static u64 *TL;  // prefixes Q (L-k digits) whose block cert passes, in [PMIN/b^o, PMAX/b^o]
static u64 NTL;
static u32 *TLC[64];  // per value c of the top key digit: Q whose prefix (Q, c) passes
static u64 NTLC[64];

static void build_tl(void) {
  u64 qlo = (u64)(PMIN / BO), qhi = (u64)(PMAX / BO);
  NTL = 0;
  TL = malloc(sizeof(u64) * (qhi - qlo + 1));
  for (u64 Q = qlo; Q <= qhi; Q++) {
    u64 m;
    if (topcert(Q, QD, &m)) TL[NTL++] = Q;
  }
  for (u32 c = 0; c < B; c++) { TLC[c] = malloc(4 * (NTL + 1)); NTLC[c] = 0; }
#pragma omp parallel for schedule(static)
  for (u32 c = 0; c < B; c++)
    for (u64 i = 0; i < NTL; i++) {
      u64 m;
      if (topcert(TL[i] * B + c, QD + 1, &m)) TLC[c][NTLC[c]++] = (u32)TL[i];
    }
}

// Digits of X common with Y (top part), at positions pos0.., counted in [MINPOS, lim).
// Same result as common_digits.
static inline int common_digits2(u64 X, u64 Y, u32 nd, u32 pos0, u32 lim, u64 *m) {
  if (X >= PB[nd] || Y >= PB[nd]) return 1;
  u32 h = 0;
  u64 x = X, y = Y, r;
  while (x != y) { x = divb(x, &r); y = divb(y, &r); h++; }
  u32 ilo = h, ihi = nd;
  if (pos0 + ilo < MINPOS) ilo = MINPOS - pos0;
  if (pos0 + ihi > lim) ihi = lim > pos0 ? lim - pos0 : 0;
  if (ilo >= ihi) return 1;
  u64 v = X;
  for (u32 i = 0; i < ilo; i++) v = divb(v, &r);
  u64 mm = *m;
  for (u32 i = ilo; i < ihi; i++) {
    v = divb(v, &r);
    u64 bit = 1ULL << r;
    if (mm & bit) return 0;
    mm |= bit;
  }
  *m = mm;
  return 1;
}

static int FASTCERT;
static double DPBT, DPB3;
static u128 PB3;  // b^(2t-1)

// topcert(P, T) for P < 2^53, with a double estimate corrected exactly.
static int topcert_fast(u64 P, u64 *mask) {
  u64 bT = PB[T];
  u128 P2 = (u128)P * P;
  double dP = (double)P;
  u64 Xh = (u64)(dP * dP / DPBT);
  __int128 r = (__int128)(P2 - (u128)Xh * bT);
  while (r < 0) { Xh--; r += bT; }
  while (r >= (__int128)bT) { Xh++; r -= bT; }
  u128 s = (u128)r + 2 * (u128)P;
  u64 Yh = Xh;
  while (s >= bT) { s -= bT; Yh++; }
  u64 m = 0;
  if (!common_digits2(Xh, Yh, T, 2 * (L - T) + T, S2, &m)) return 0;
  u128 P3 = P2 * P;
  u64 X3 = (u64)(dP * dP * dP / DPB3);
  __int128 r3 = (__int128)(P3 - (u128)X3 * PB3);
  while (r3 < 0) { X3--; r3 += PB3; }
  while (r3 >= (__int128)PB3) { X3++; r3 -= PB3; }
  u128 s3 = (u128)r3 + 3 * P2 + 3 * (u128)P;
  u64 d = (u64)((3.0 * dP * dP + 3.0 * dP) / DPB3);
  __int128 t3 = (__int128)(s3 - (u128)d * PB3);
  while (t3 < 0) { d--; t3 += PB3; }
  while (t3 >= (__int128)PB3) { d++; t3 -= PB3; }
  u64 Y3 = X3 + d;
  if (!common_digits2(X3, Y3, T + 1, 3 * (L - T) + 2 * T - 1, S3, &m)) return 0;
  *mask = m;
  return 1;
}

typedef struct {
  u64 *P, *m;
  u32 *u;   // Q mod b^j
  u16 *U;   // Q mod b^2
  u8 *U0;   // Q mod b
  u64 n;
  u32 seg[65];
  // scratch
  u64 *P2, *m2;
  u8 *c2;
} Tops;

// Vector digit extraction for the top certificate: the 8 low digits of x < b^8 in double lanes.
static __m512d VINV0, VPB0;
static Div DIV8;  // b^8
static u32 CILO2, CIHI2, CILO3, CIHI3;  // digit ranges [ilo, ihi) checked for square and cube
static void vcert_init(void) {
  double inv[8], pb[8];
  for (int i = 0; i < 8; i++) { pb[i] = (double)PB[i]; inv[i] = 1.0 / pb[i]; }
  VINV0 = _mm512_loadu_pd(inv);
  VPB0 = _mm512_loadu_pd(pb);
  DIV8 = div_new(PB[8]);
  u32 p2 = 2 * (L - T) + T, p3 = 3 * (L - T) + 2 * T - 1;
  CILO2 = MINPOS > p2 ? MINPOS - p2 : 0;
  CIHI2 = S2 > p2 ? (S2 - p2 < T ? S2 - p2 : T) : 0;
  CILO3 = MINPOS > p3 ? MINPOS - p3 : 0;
  CIHI3 = S3 > p3 ? (S3 - p3 < T + 1 ? S3 - p3 : T + 1) : 0;
}
// Bits 1 << digit_i of x (x < b^8) for lanes i in [max(h, ilo), ihi), h = digits that differ between x and x + delta.
// Returns -1 in *h when h >= 8 (caller falls back).
static inline __m512i vdigits(u64 x, u64 delta, u32 ilo, u32 ihi, int *hout, __mmask8 *lanes) {
  const __m512d xd = _mm512_set1_pd((double)x), zero = _mm512_setzero_pd(), one = _mm512_set1_pd(1.0);
  __m512d q = _mm512_roundscale_pd(_mm512_mul_pd(xd, VINV0), _MM_FROUND_TO_NEG_INF | _MM_FROUND_NO_EXC);
  __m512d r = _mm512_fnmadd_pd(q, VPB0, xd);
  __mmask8 lo = _mm512_cmp_pd_mask(r, zero, _CMP_LT_OQ);
  q = _mm512_mask_sub_pd(q, lo, q, one); r = _mm512_mask_add_pd(r, lo, r, VPB0);
  __mmask8 hi = _mm512_cmp_pd_mask(r, VPB0, _CMP_GE_OQ);
  q = _mm512_mask_add_pd(q, hi, q, one); r = _mm512_mask_sub_pd(r, hi, r, VPB0);
  __mmask8 hm = _mm512_cmp_pd_mask(_mm512_add_pd(r, _mm512_set1_pd((double)delta)), VPB0, _CMP_LT_OQ);
  if (__builtin_expect(!hm, 0)) { *hout = -1; return _mm512_setzero_si512(); }
  u32 h = (u32)__builtin_ctz(hm);
  *hout = (int)h;
  __m512d q1 = _mm512_maskz_permutexvar_pd(0x7F, _mm512_set_epi64(7, 7, 6, 5, 4, 3, 2, 1), q);
  __m512d d = _mm512_fnmadd_pd(q1, _mm512_set1_pd((double)B), q);
  u32 a = h > ilo ? h : ilo, e = ihi < 8 ? ihi : 8;
  __mmask8 lm = a < e ? (__mmask8)(((1u << e) - 1) & ~((1u << a) - 1)) : 0;
  *lanes = lm;
  return _mm512_maskz_sllv_epi64(lm, _mm512_set1_epi64(1), _mm512_cvttpd_epi64(d));
}
// Digits [max(h,ilo), ihi) of X with X + delta's common-prefix rule; adds bits to *acc (vector) and count.
// Returns 0 when the fallback is needed.
static inline int vpart(u64 X, u64 delta, u32 nd, u32 ilo, u32 ihi, __m512i *acc, u64 *sbits, u32 *cnt) {
  if (X >= PB[nd] || X + delta >= PB[nd]) return 1;
  u64 xh = div_do(X, &DIV8), xl = X - xh * PB[8];
  int h;
  __mmask8 lm;
  __m512i v = vdigits(xl, delta, ilo, ihi, &h, &lm);
  if (h < 0) return 0;
  *acc = _mm512_or_si512(*acc, v);
  *cnt += (u32)__builtin_popcount(lm);
  if (ihi > 8) {
    u32 a = (u32)h > ilo ? (u32)h : ilo;
    if (a < 8) a = 8;
    u64 y = xh, r;
    for (u32 i = 8; i < ihi; i++) {
      y = divb(y, &r);
      if (i >= a) { *sbits |= 1ULL << r; (*cnt)++; }
    }
  }
  return 1;
}
static int VCERT, BATCH;
static int topcert_v(u64 P, u64 *mask) {
  u64 bT = PB[T];
  u128 P2 = (u128)P * P;
  double dP = (double)P;
  u64 Xh = (u64)(dP * dP / DPBT);
  __int128 r = (__int128)(P2 - (u128)Xh * bT);
  while (r < 0) { Xh--; r += bT; }
  while (r >= (__int128)bT) { Xh++; r -= bT; }
  u128 s = (u128)r + 2 * (u128)P;
  u64 d2 = 0;
  while (s >= bT) { s -= bT; d2++; }
  __m512i acc = _mm512_setzero_si512();
  u64 sb = 0;
  u32 cnt = 0;
  if (!vpart(Xh, d2, T, CILO2, CIHI2, &acc, &sb, &cnt)) return topcert_fast(P, mask);
  u128 P3 = P2 * P;
  u64 X3 = (u64)(dP * dP * dP / DPB3);
  __int128 r3 = (__int128)(P3 - (u128)X3 * PB3);
  while (r3 < 0) { X3--; r3 += PB3; }
  while (r3 >= (__int128)PB3) { X3++; r3 -= PB3; }
  u128 s3 = (u128)r3 + 3 * P2 + 3 * (u128)P;
  u64 d = 0;
  while (s3 >= PB3) { s3 -= PB3; d++; }
  if (!vpart(X3, d, T + 1, CILO3, CIHI3, &acc, &sb, &cnt)) return topcert_fast(P, mask);
  u64 m = _mm512_reduce_or_epi64(acc);
  if (m & sb) return 0;
  m |= sb;
  if ((u32)__builtin_popcountll(m) != cnt) return 0;
  *mask = m;
  return 1;
}

// Batched top certificates: phase A (scalar, branch-free) computes the top parts of P^2 and P^3
// and their carries; phase B (vector digits) checks distinctness. Rare cases fall back to topcert.
static double INV_BT, INV_B3;
static int PHASEA;
#define TCH 256
static int tops_chunk(const u32 *lst, u64 nl, u64 K, u64 *Pout, u64 *mout) {
  u64 Pv[TCH], X2[TCH], X3[TCH];
  u8 D2[TCH], D3[TCH], fb[TCH];
  const u64 bT = PB[T];
  const u128 pb3 = PB3, pb3x2 = 2 * PB3;
  for (u64 i = 0; i < nl; i++) {
    u64 P = (u64)lst[i] * BO + K;
    u128 P2 = (u128)P * P;
    double dP = (double)P;
    u64 Xh = (u64)(dP * dP * INV_BT);
    __int128 r = (__int128)(P2 - (u128)Xh * bT);
    u64 neg = r < 0;
    Xh -= neg; r += neg ? (__int128)bT : 0;
    u64 big = r >= (__int128)bT;
    Xh += big; r -= big ? (__int128)bT : 0;
    u8 f = (r < 0) | (r >= (__int128)bT);
    u128 s = (u128)r + 2 * (u128)P;
    u64 d2 = (s >= bT) + (s >= 2 * (u128)bT);
    f |= s >= 3 * (u128)bT;
    u128 P3 = P2 * P;
    u64 X3h = (u64)(dP * dP * dP * INV_B3);
    __int128 r3 = (__int128)(P3 - (u128)X3h * pb3);
    u64 n3 = r3 < 0;
    X3h -= n3; r3 += n3 ? (__int128)pb3 : 0;
    u64 b3 = r3 >= (__int128)pb3;
    X3h += b3; r3 -= b3 ? (__int128)pb3 : 0;
    f |= (r3 < 0) | (r3 >= (__int128)pb3);
    u128 s3 = (u128)r3 + 3 * P2 + 3 * (u128)P;
    u64 d3 = (s3 >= pb3) + (s3 >= pb3x2);
    f |= s3 >= 3 * pb3;
    f |= ((u128)P < PMIN) | ((u128)P > PMAX);
    Pv[i] = P; X2[i] = Xh; X3[i] = X3h; D2[i] = (u8)d2; D3[i] = (u8)d3; fb[i] = f;
  }
  if (PHASEA) { u64 z = 0; for (u64 i = 0; i < nl; i++) z += X2[i] + X3[i] + fb[i] + D2[i] + D3[i]; Pout[0] = z; return 0; }
  int n = 0;
  for (u64 i = 0; i < nl; i++) {
    if (__builtin_expect(fb[i], 0)) {
      u64 P = Pv[i], m;
      if ((u128)P < PMIN || (u128)P > PMAX) continue;
      if (topcert(P, T, &m)) { Pout[n] = P; mout[n] = m; n++; }
      continue;
    }
    __m512i acc = _mm512_setzero_si512();
    u64 sb = 0;
    u32 cnt = 0;
    int good = vpart(X2[i], D2[i], T, CILO2, CIHI2, &acc, &sb, &cnt) && vpart(X3[i], D3[i], T + 1, CILO3, CIHI3, &acc, &sb, &cnt);
    if (__builtin_expect(!good, 0)) {
      u64 m;
      if (topcert(Pv[i], T, &m)) { Pout[n] = Pv[i]; mout[n] = m; n++; }
      continue;
    }
    u64 m = _mm512_reduce_or_epi64(acc);
    u64 ok = ((m & sb) == 0) & ((u32)__builtin_popcountll(m | sb) == cnt);
    Pout[n] = Pv[i];
    mout[n] = m | sb;
    n += (int)ok;
  }
  return n;
}

// Fully vectorized top certificates: 8 candidates per register, exact 52-bit limb arithmetic (IFMA)
// for the top parts X2 = floor(P^2 / b^T), X3 = floor(P^3 / b^(2T-1)) and their carries D2, D3,
// then the digits in double lanes. Lanes with an unexpected case are redone by the exact topcert.
static int VTOPS;
static u64 VT_t0, VT_t1, VT_s0, VT_s1;     // b^T and b^(2T-1) in 52-bit limbs
static double VT_iT, VT_i3, VT_i8;
static __m512d VT_INV[10], VT_PBD[10];
#define M52 ((1ULL << 52) - 1)
static inline __m512i mlo(__m512i a, __m512i b) { return _mm512_madd52lo_epu64(_mm512_setzero_si512(), a, b); }
static inline __m512i mhi(__m512i a, __m512i b) { return _mm512_madd52hi_epu64(_mm512_setzero_si512(), a, b); }
// value r1 * 2^52 + r0 with r0 possibly outside [0, 2^52): bring r0 into range, carrying into r1
static inline void norm2(__m512i *r0, __m512i *r1) {
  __m512i c = _mm512_srai_epi64(*r0, 52);
  *r0 = _mm512_and_si512(*r0, _mm512_set1_epi64(M52));
  *r1 = _mm512_add_epi64(*r1, c);
}
// digits [max(h,ilo), ihi) of X (lanes), h from the carry D; ihi <= 9. ORs bits into *acc, counts into *cnt.
static inline void vt_digits(__m512i X, __m512i D, u32 ilo, u32 ihi, __m512i *acc, __m512i *cnt, __mmask8 *flag) {
  const __m512i one = _mm512_set1_epi64(1);
  const __m512d zero = _mm512_setzero_pd(), oned = _mm512_set1_pd(1.0);
  // q8 = X div b^8, x = X mod b^8
  __m512i b8 = _mm512_set1_epi64((long long)PB[8]);
  __m512i q8 = _mm512_cvttpd_epu64(_mm512_mul_pd(_mm512_cvtepu64_pd(X), _mm512_set1_pd(VT_i8)));
  __m512i x = _mm512_sub_epi64(X, _mm512_mullo_epi64(q8, b8));
  __mmask8 ng = _mm512_cmplt_epi64_mask(x, _mm512_setzero_si512());
  q8 = _mm512_mask_sub_epi64(q8, ng, q8, one); x = _mm512_mask_add_epi64(x, ng, x, b8);
  __mmask8 gt = _mm512_cmpge_epi64_mask(x, b8);
  q8 = _mm512_mask_add_epi64(q8, gt, q8, one); x = _mm512_mask_sub_epi64(x, gt, x, b8);
  __m512d xd = _mm512_cvtepi64_pd(x), Dd = _mm512_cvtepi64_pd(D);
  __m512d q[10], r[10];
  q[0] = xd; r[0] = zero;
  u32 top = ihi < 8 ? ihi : 8;
  for (u32 p = 1; p <= top; p++) {
    if (p == 8) { q[8] = zero; r[8] = xd; break; }
    __m512d qq = _mm512_roundscale_pd(_mm512_mul_pd(xd, VT_INV[p]), _MM_FROUND_TO_NEG_INF | _MM_FROUND_NO_EXC);
    __m512d rr = _mm512_fnmadd_pd(qq, VT_PBD[p], xd);
    __mmask8 lo = _mm512_cmp_pd_mask(rr, zero, _CMP_LT_OQ);
    qq = _mm512_mask_sub_pd(qq, lo, qq, oned); rr = _mm512_mask_add_pd(rr, lo, rr, VT_PBD[p]);
    __mmask8 hi = _mm512_cmp_pd_mask(rr, VT_PBD[p], _CMP_GE_OQ);
    qq = _mm512_mask_add_pd(qq, hi, qq, oned); rr = _mm512_mask_sub_pd(rr, hi, rr, VT_PBD[p]);
    q[p] = qq; r[p] = rr;
  }
  __mmask8 seen = 0;  // lanes where some position <= p has no carry (p >= h)
  const __m512d bd = _mm512_set1_pd((double)B);
  for (u32 p = 0; p < ihi; p++) {
    __mmask8 nc;
    __m512i dg;
    if (p < 8) {
      nc = _mm512_cmp_pd_mask(_mm512_add_pd(r[p], Dd), VT_PBD[p], _CMP_LT_OQ);
      __m512d qn = p + 1 < 8 ? q[p + 1] : zero;
      dg = _mm512_cvttpd_epi64(_mm512_fnmadd_pd(qn, bd, q[p]));
    } else {  // p == 8: no-carry test on X mod b^8 = x; digit = q8 mod b
      nc = _mm512_cmp_pd_mask(_mm512_add_pd(r[8], Dd), VT_PBD[8], _CMP_LT_OQ);
      __m512d q8d = _mm512_cvtepi64_pd(q8);
      __m512d hq = _mm512_roundscale_pd(_mm512_mul_pd(q8d, _mm512_set1_pd(1.0 / B)), _MM_FROUND_TO_NEG_INF | _MM_FROUND_NO_EXC);
      __m512d d8 = _mm512_fnmadd_pd(hq, bd, q8d);
      __mmask8 l8 = _mm512_cmp_pd_mask(d8, zero, _CMP_LT_OQ);
      d8 = _mm512_mask_add_pd(d8, l8, d8, bd);
      __mmask8 h8 = _mm512_cmp_pd_mask(d8, bd, _CMP_GE_OQ);
      d8 = _mm512_mask_sub_pd(d8, h8, d8, bd);
      dg = _mm512_cvttpd_epi64(d8);
    }
    seen |= nc;
    if (p >= ilo) {
      __mmask8 act = seen;
      *acc = _mm512_mask_or_epi64(*acc, act, *acc, _mm512_sllv_epi64(one, dg));
      *cnt = _mm512_mask_add_epi64(*cnt, act, *cnt, one);
    }
  }
  (void)flag;
}
static u64 VT_PMIN, VT_PMAX;
static int VT_CUBE2;          // X3 >= 2^51: divide by b^(2T) first
static u64 VT_W0, VT_W1;
static double VT_iW;
static u32 VT_K2, VT_K3;            // carries D2 <= K2, D3 <= K3
static u64 VT_TM0[8], VT_TM1[8], VT_SM0[8], VT_SM1[8];  // k b^T, k b^(2T-1) in 52-bit limbs
static int tops_vec(const u32 *lst, u64 nl, u64 K, u64 *Pout, u64 *mout) {
  const __m512i m52 = _mm512_set1_epi64(M52), one = _mm512_set1_epi64(1), zero = _mm512_setzero_si512();
  const __m512i t0 = _mm512_set1_epi64(VT_t0), t1 = _mm512_set1_epi64(VT_t1);
  const __m512i s0 = _mm512_set1_epi64(VT_s0), s1 = _mm512_set1_epi64(VT_s1);
  const __m512i BOv = _mm512_set1_epi64(BO), Kv = _mm512_set1_epi64(K);
  const __m512i pmin = _mm512_set1_epi64(VT_PMIN), pmax = _mm512_set1_epi64(VT_PMAX);
  const __m512i bT1 = _mm512_set1_epi64(PB[T]), bT2 = _mm512_set1_epi64(PB[T + 1]);
  const __m512i d0 = _mm512_set1_epi64((2 * VT_s0) & M52), d1 = _mm512_set1_epi64(2 * VT_s1 + ((2 * VT_s0) >> 52));
  const __m512d iT = _mm512_set1_pd(VT_iT), i3 = _mm512_set1_pd(VT_i3);
  int n = 0;
  for (u64 i = 0; i < nl; i += 8) {
    __mmask8 lv = nl - i >= 8 ? 0xFF : (__mmask8)((1u << (nl - i)) - 1);
    __m512i Q = _mm512_cvtepu32_epi64(_mm256_maskz_loadu_epi32(lv, lst + i));
    __m512i P = _mm512_madd52lo_epu64(Kv, Q, BOv);
    lv &= _mm512_cmpge_epu64_mask(P, pmin) & _mm512_cmple_epu64_mask(P, pmax);
    if (!lv) continue;
    __m512d dP = _mm512_cvtepu64_pd(P);
    // ---- square: X2, D2
    __m512i p0 = mlo(P, P), p1 = mhi(P, P);
    __m512d dP2 = _mm512_mul_pd(dP, dP);
    __m512i xe = _mm512_cvttpd_epu64(_mm512_mul_pd(dP2, iT));
    __m512i u0 = mlo(xe, t0), u1 = _mm512_add_epi64(mhi(xe, t0), mlo(xe, t1));
    __m512i r0 = _mm512_sub_epi64(p0, u0), r1 = _mm512_sub_epi64(p1, u1);
    norm2(&r0, &r1);
    __mmask8 lt = _mm512_cmplt_epi64_mask(r1, zero);
    xe = _mm512_mask_sub_epi64(xe, lt, xe, one);
    r0 = _mm512_mask_add_epi64(r0, lt, r0, t0); r1 = _mm512_mask_add_epi64(r1, lt, r1, t1);
    norm2(&r0, &r1);
    __mmask8 ge = _mm512_cmpgt_epi64_mask(r1, t1) | (_mm512_cmpeq_epi64_mask(r1, t1) & _mm512_cmpge_epi64_mask(r0, t0));
    xe = _mm512_mask_add_epi64(xe, ge, xe, one);
    r0 = _mm512_mask_sub_epi64(r0, ge, r0, t0); r1 = _mm512_mask_sub_epi64(r1, ge, r1, t1);
    norm2(&r0, &r1);
    __mmask8 flag = _mm512_cmplt_epi64_mask(r1, zero) | _mm512_cmpgt_epi64_mask(r1, t1) | (_mm512_cmpeq_epi64_mask(r1, t1) & _mm512_cmpge_epi64_mask(r0, t0));
    __m512i w0 = _mm512_add_epi64(r0, _mm512_add_epi64(P, P)), w1 = r1;
    norm2(&w0, &w1);
    __m512i D2 = zero;
    for (u32 k = 1; k <= VT_K2 + 1; k++) {
      __m512i c0 = _mm512_set1_epi64(VT_TM0[k]), c1 = _mm512_set1_epi64(VT_TM1[k]);
      __mmask8 dge = _mm512_cmpgt_epi64_mask(w1, c1) | (_mm512_cmpeq_epi64_mask(w1, c1) & _mm512_cmpge_epi64_mask(w0, c0));
      if (k <= VT_K2) D2 = _mm512_mask_add_epi64(D2, dge, D2, one); else flag |= dge;
    }
    flag |= _mm512_cmpge_epu64_mask(_mm512_add_epi64(xe, D2), bT1);
    __m512i X2 = xe;
    // ---- cube: X3, D3
    __m512i a0 = mlo(p0, P), a1 = mhi(p0, P), b0 = mlo(p1, P), b1 = mhi(p1, P);
    __m512i L0 = a0, L1 = _mm512_add_epi64(a1, b0), L2 = b1;
    norm2(&L1, &L2);
#define GE3(z2, z1, z0, c1, c0) (_mm512_cmpgt_epi64_mask(z2, zero) | (_mm512_cmpeq_epi64_mask(z2, zero) & (_mm512_cmpgt_epi64_mask(z1, c1) | (_mm512_cmpeq_epi64_mask(z1, c1) & _mm512_cmpge_epi64_mask(z0, c0)))))
    // x3 = floor(P^3 / D), (q2, q1, q0) = P^3 - x3 D, for D = (c1, c0) in limbs, then corrected by one
#define DIVSTEP(x3, D1, D0, iD)                                                                                   \
    {                                                                                                             \
      x3 = _mm512_cvttpd_epu64(_mm512_mul_pd(_mm512_mul_pd(dP2, dP), iD));                                        \
      __m512i e00 = mlo(x3, D0), e01 = mhi(x3, D0), e10 = mlo(x3, D1), e11 = mhi(x3, D1);                       \
      __m512i M1v = _mm512_add_epi64(e01, e10), M2v = e11;                                                        \
      norm2(&M1v, &M2v);                                                                                          \
      q0 = _mm512_sub_epi64(L0, e00); q1 = _mm512_sub_epi64(L1, M1v); q2 = _mm512_sub_epi64(L2, M2v);           \
      norm2(&q0, &q1); norm2(&q1, &q2);                                                                           \
      __mmask8 lt_ = _mm512_cmplt_epi64_mask(q2, zero);                                                           \
      x3 = _mm512_mask_sub_epi64(x3, lt_, x3, one);                                                               \
      q0 = _mm512_mask_add_epi64(q0, lt_, q0, D0); q1 = _mm512_mask_add_epi64(q1, lt_, q1, D1);                 \
      norm2(&q0, &q1); norm2(&q1, &q2);                                                                           \
      __mmask8 ge_ = GE3(q2, q1, q0, D1, D0);                                                                     \
      x3 = _mm512_mask_add_epi64(x3, ge_, x3, one);                                                               \
      q0 = _mm512_mask_sub_epi64(q0, ge_, q0, D0); q1 = _mm512_mask_sub_epi64(q1, ge_, q1, D1);                 \
      norm2(&q0, &q1); norm2(&q1, &q2);                                                                           \
      flag |= _mm512_cmplt_epi64_mask(q2, zero) | GE3(q2, q1, q0, D1, D0);                                       \
    }
    __m512i x3, q0, q1, q2;
    if (!VT_CUBE2) {
      DIVSTEP(x3, s1, s0, i3);
    } else {
      // X3 may exceed 2^52: divide by b^(2T) first, then the last digit e = floor(rem / b^(2T-1)) < b
      __m512i xh;
      DIVSTEP(xh, _mm512_set1_epi64(VT_W1), _mm512_set1_epi64(VT_W0), _mm512_set1_pd(VT_iW));
      __m512d rd = _mm512_fmadd_pd(_mm512_cvtepi64_pd(q2), _mm512_set1_pd(20282409603651670423947251286016.0),
                                   _mm512_fmadd_pd(_mm512_cvtepi64_pd(q1), _mm512_set1_pd(4503599627370496.0), _mm512_cvtepi64_pd(q0)));
      __m512i e = _mm512_cvttpd_epi64(_mm512_roundscale_pd(_mm512_mul_pd(rd, i3), _MM_FROUND_TO_NEG_INF | _MM_FROUND_NO_EXC));
      e = _mm512_max_epi64(e, zero);
      __m512i f0 = mlo(e, s0), f1 = _mm512_add_epi64(mhi(e, s0), mlo(e, s1)), f2 = mhi(e, s1);
      norm2(&f1, &f2);
      q0 = _mm512_sub_epi64(q0, f0); q1 = _mm512_sub_epi64(q1, f1); q2 = _mm512_sub_epi64(q2, f2);
      norm2(&q0, &q1); norm2(&q1, &q2);
      __mmask8 lt_ = _mm512_cmplt_epi64_mask(q2, zero);
      e = _mm512_mask_sub_epi64(e, lt_, e, one);
      q0 = _mm512_mask_add_epi64(q0, lt_, q0, s0); q1 = _mm512_mask_add_epi64(q1, lt_, q1, s1);
      norm2(&q0, &q1); norm2(&q1, &q2);
      __mmask8 ge_ = GE3(q2, q1, q0, s1, s0);
      e = _mm512_mask_add_epi64(e, ge_, e, one);
      q0 = _mm512_mask_sub_epi64(q0, ge_, q0, s0); q1 = _mm512_mask_sub_epi64(q1, ge_, q1, s1);
      norm2(&q0, &q1); norm2(&q1, &q2);
      flag |= _mm512_cmplt_epi64_mask(q2, zero) | GE3(q2, q1, q0, s1, s0);
      x3 = _mm512_add_epi64(_mm512_mullo_epi64(xh, _mm512_set1_epi64(B)), e);
    }
#undef DIVSTEP
    // Z = rem3 + 3 P^2 + 3 P
    __m512i z0 = _mm512_add_epi64(q0, _mm512_add_epi64(_mm512_add_epi64(p0, _mm512_add_epi64(p0, p0)), _mm512_add_epi64(P, _mm512_add_epi64(P, P))));
    __m512i z1 = _mm512_add_epi64(q1, _mm512_add_epi64(p1, _mm512_add_epi64(p1, p1))), z2 = q2;
    norm2(&z0, &z1); norm2(&z1, &z2);
    // D3 = floor(Z / B3) by a double estimate corrected exactly
    __m512i D3;
    {
      __m512d zd = _mm512_fmadd_pd(_mm512_cvtepi64_pd(z2), _mm512_set1_pd(20282409603651670423947251286016.0),
                                   _mm512_fmadd_pd(_mm512_cvtepi64_pd(z1), _mm512_set1_pd(4503599627370496.0), _mm512_cvtepi64_pd(z0)));
      D3 = _mm512_max_epi64(_mm512_cvttpd_epi64(_mm512_roundscale_pd(_mm512_mul_pd(zd, i3), _MM_FROUND_TO_NEG_INF | _MM_FROUND_NO_EXC)), zero);
      __m512i f0 = mlo(D3, s0), f1 = _mm512_add_epi64(mhi(D3, s0), mlo(D3, s1)), f2 = mhi(D3, s1);
      norm2(&f1, &f2);
      __m512i y0 = _mm512_sub_epi64(z0, f0), y1 = _mm512_sub_epi64(z1, f1), y2 = _mm512_sub_epi64(z2, f2);
      norm2(&y0, &y1); norm2(&y1, &y2);
      __mmask8 lt_ = _mm512_cmplt_epi64_mask(y2, zero);
      D3 = _mm512_mask_sub_epi64(D3, lt_, D3, one);
      y0 = _mm512_mask_add_epi64(y0, lt_, y0, s0); y1 = _mm512_mask_add_epi64(y1, lt_, y1, s1);
      norm2(&y0, &y1); norm2(&y1, &y2);
      __mmask8 ge_ = GE3(y2, y1, y0, s1, s0);
      D3 = _mm512_mask_add_epi64(D3, ge_, D3, one);
      y0 = _mm512_mask_sub_epi64(y0, ge_, y0, s0); y1 = _mm512_mask_sub_epi64(y1, ge_, y1, s1);
      norm2(&y0, &y1); norm2(&y1, &y2);
      flag |= _mm512_cmplt_epi64_mask(y2, zero) | GE3(y2, y1, y0, s1, s0);
    }
    (void)d0; (void)d1;
    flag |= _mm512_cmpge_epu64_mask(_mm512_add_epi64(x3, D3), bT2);
#undef GE3
    // ---- digits
    __m512i acc = zero, cnt = zero;
    vt_digits(X2, D2, CILO2, CIHI2, &acc, &cnt, &flag);
    vt_digits(x3, D3, CILO3, CIHI3, &acc, &cnt, &flag);
    flag &= lv;
    __mmask8 ok = _mm512_cmpeq_epi64_mask(_mm512_popcnt_epi64(acc), cnt) & lv & ~flag;
    _mm512_storeu_si512(Pout + n, _mm512_maskz_compress_epi64(ok, P));
    _mm512_storeu_si512(mout + n, _mm512_maskz_compress_epi64(ok, acc));
    n += __builtin_popcount(ok);
    while (__builtin_expect(flag != 0, 0)) {
      u32 l = (u32)__builtin_ctz(flag);
      flag &= flag - 1;
      u64 Pl = (u64)lst[i + l] * BO + K, m;
      if (topcert(Pl, T, &m)) { Pout[n] = Pl; mout[n] = m; n++; }
    }
    (void)m52;
  }
  return n;
}

static void tops_build(u64 K, Tops *Tp) {
  u32 cnt[64] = {0};
  u64 n = 0;
  u64 c = K / PB[O - 1];
  const u32 *lst = TLC[c];
  u64 nl = NTLC[c];
  if (VTOPS) {
    n = (u64)tops_vec(lst, nl, K, Tp->P2, Tp->m2);
    for (u64 i = 0; i < n; i++) { u8 cl = (u8)(Tp->P2[i] % M1); Tp->c2[i] = cl; cnt[cl]++; }
    nl = 0;
  } else if (VCERT && BATCH) {
    for (u64 i0 = 0; i0 < nl; i0 += TCH) {
      u64 m_ = nl - i0 < TCH ? nl - i0 : TCH;
      n += (u64)tops_chunk(lst + i0, m_, K, Tp->P2 + n, Tp->m2 + n);
    }
    for (u64 i = 0; i < n; i++) { u8 cl = (u8)(Tp->P2[i] % M1); Tp->c2[i] = cl; cnt[cl]++; }
    nl = 0;
  }
  for (u64 i = 0; i < nl; i++) {
    u64 Q = lst[i];
    u64 P = Q * BO + K;
    if ((u128)P < PMIN || (u128)P > PMAX) continue;
    u64 m;
    if (!(VCERT ? topcert_v(P, &m) : FASTCERT ? topcert_fast(P, &m) : topcert(P, T, &m))) continue;
    Tp->P2[n] = P;
    Tp->m2[n] = m;
    u8 cl = (u8)(P % M1);
    Tp->c2[n] = cl;
    cnt[cl]++;
    n++;
  }
  u32 pos[64];
  Tp->seg[0] = 0;
  for (u32 cl = 0; cl < M1; cl++) { Tp->seg[cl + 1] = Tp->seg[cl] + cnt[cl]; pos[cl] = Tp->seg[cl]; }
  for (u64 i = 0; i < n; i++) {
    u32 p = pos[Tp->c2[i]]++;
    u64 P = Tp->P2[i];
    Tp->P[p] = P;
    Tp->m[p] = Tp->m2[i];
    u64 Q = P / BO;
    Tp->u[p] = (u32)(Q % BJ);
    Tp->U[p] = (u16)(Q % BB2);
    Tp->U0[p] = (u8)(Q % B);
  }
  Tp->n = n;
}

// ---------------------------------------------------------------- join
#ifndef GW
#define GW 6                 // four-Russians group width (bits)
#endif
#define NP (1 << GW)
#define NGMAX ((64 + GW - 1) / GW)
#ifndef WCAP
#define WCAP (1 << 14)
#endif
typedef struct {
  __m512i *tab;     // [NGMAX][NP] for one block of 512 tops
  u64 *planes;      // [80][8]
  u64 *wbuf, *wmeta;   // wmeta: per bottom with survivors: bi << 8 | word mask
  u64 nw, nb, wcap;
  u32 *s2t, *s2b;
  u64 ns2, s2cap;
  u32 *sat, *sab;
  u64 *sa, *sam;    // stage A survivors: ti | bi << 32, and the union mask
  u64 *wrec, *sv;
  u64 svcap;
  u64 pairs, surv, x1, xa, pre, full, hits, nwords, nents;
  u64 cyc_build, cyc_drain, cyc_s2, cyc_st2, cyc_nice, cyc_p1, cyc_p2;
  u128 hitv[64];
  double t_tops, t_bots, t_join, t_surv;
  int record;
  u128 *rec;
  u64 nrec, caprec;
} Scratch;

static u8 MULB[64][64];
static u8 MODB2[256];

static Scratch *new_scratch(u64 maxbots) {
  Scratch *S = calloc(1, sizeof(Scratch));
  S->tab = aligned_alloc(64, sizeof(__m512i) * NGMAX * NP);
  S->planes = aligned_alloc(64, 8 * 8 * 80);
  memset(S->planes, 0, 8 * 8 * 80);
  S->wcap = WCAP;
  S->wbuf = malloc(8 * (S->wcap + 64));
  S->wmeta = malloc(8 * (S->wcap + 64));
  S->s2cap = 1 << 14;
  S->s2t = malloc(4 * (S->s2cap + 128));
  S->s2b = malloc(4 * (S->s2cap + 128));
  S->sat = malloc(4 * (S->s2cap + 128));
  S->wrec = malloc(8 * (S->wcap + 128));
  S->svcap = 2 * S->wcap + 256;
  S->sv = malloc(8 * (S->svcap + 128));
  S->sab = malloc(4 * (S->s2cap + 128));
  S->sa = malloc(8 * (S->svcap + 128));
  S->sam = malloc(8 * (S->svcap + 128));
  (void)maxbots;
  return S;
}

// Stage 2 (vector, 8 pairs per step): all cross digits k..k+j-1 exactly, in double lanes
// (v = h + g u < b^(2j) < 2^50), then the full check on the few that pass.
static Div DIVBJ;
static __m512i VMP[9], VSP[9];  // exact floor(v / b^p) = (v * VMP[p]) >> VSP[p] for v < 2^25
static void stage2v(Scratch *S, const Tops *Tp, const Bots *Bo, u64 na) {
  u64 c0 = __rdtsc(), cn = 0;
  const u64 *restrict sa = S->sa, *restrict sam = S->sam;
  const __m512d BJd = _mm512_set1_pd((double)BJ), iBJ = _mm512_set1_pd(1.0 / (double)BJ);
  const __m512d zero = _mm512_setzero_pd();
  const __m512i lo32 = _mm512_set1_epi64(0xFFFFFFFFLL), onei = _mm512_set1_epi64(1), bvi = _mm512_set1_epi64(B);
  const __m256i z256 = _mm256_setzero_si256();
  for (u64 e = 0; e < na; e += 8) {
    __mmask8 lv = na - e >= 8 ? 0xFF : (__mmask8)((1u << (na - e)) - 1);
    __m512i rec = _mm512_maskz_loadu_epi64(lv, sa + e);
    __m512i mm = _mm512_maskz_loadu_epi64(lv, sam + e);
    __m512i ti = _mm512_and_si512(rec, lo32), bi = _mm512_srli_epi64(rec, 32);
    __m512d u = _mm512_cvtepu32_pd(_mm512_mask_i64gather_epi32(z256, lv, ti, Tp->u, 4));
    __m512d h2 = _mm512_cvtepu32_pd(_mm512_mask_i64gather_epi32(z256, lv, bi, Bo->h2, 4));
    __m512d h3 = _mm512_cvtepu32_pd(_mm512_mask_i64gather_epi32(z256, lv, bi, Bo->h3, 4));
    __m512d g2 = _mm512_cvtepu32_pd(_mm512_mask_i64gather_epi32(z256, lv, bi, Bo->g2j, 4));
    __m512d g3 = _mm512_cvtepu32_pd(_mm512_mask_i64gather_epi32(z256, lv, bi, Bo->g3j, 4));
#define MODQ(v, M_, iM_)                                                                          \
    {                                                                                             \
      __m512d q_ = _mm512_roundscale_pd(_mm512_mul_pd(v, iM_), _MM_FROUND_TO_NEG_INF | _MM_FROUND_NO_EXC); \
      v = _mm512_fnmadd_pd(q_, M_, v);                                                            \
      v = _mm512_mask_add_pd(v, _mm512_cmp_pd_mask(v, zero, _CMP_LT_OQ), v, M_);                 \
      v = _mm512_mask_sub_pd(v, _mm512_cmp_pd_mask(v, M_, _CMP_GE_OQ), v, M_);                   \
    }
    __m512d v2 = _mm512_fmadd_pd(g2, u, h2), v3 = _mm512_fmadd_pd(g3, u, h3);
    MODQ(v2, BJd, iBJ);
    MODQ(v3, BJd, iBJ);
#undef MODQ
    // digit p of v < b^j: floor(v / b^p) by exact magic multiplies (v < 2^25), all independent
    __m512i x2 = _mm512_cvttpd_epi64(v2), x3 = _mm512_cvttpd_epi64(v3);
    __m512i q2[9], q3[9];
    q2[0] = x2; q3[0] = x3;
    for (u32 p = 1; p < J; p++) {
      q2[p] = _mm512_srlv_epi64(_mm512_mul_epu32(x2, VMP[p]), VSP[p]);
      q3[p] = _mm512_srlv_epi64(_mm512_mul_epu32(x3, VMP[p]), VSP[p]);
    }
    q2[J] = _mm512_setzero_si512(); q3[J] = _mm512_setzero_si512();
    __m512i all = _mm512_setzero_si512();
    for (u32 p = 0; p < J; p++) {
      __m512i d2 = _mm512_sub_epi64(q2[p], _mm512_mul_epu32(q2[p + 1], bvi));
      __m512i d3 = _mm512_sub_epi64(q3[p], _mm512_mul_epu32(q3[p + 1], bvi));
      all = _mm512_ternarylogic_epi64(all, _mm512_sllv_epi64(onei, d2), _mm512_sllv_epi64(onei, d3), 0xFE);
    }
    __m512i cnt0 = _mm512_add_epi64(_mm512_popcnt_epi64(mm), _mm512_set1_epi64(2 * J));
    __m512i bad = _mm512_xor_si512(_mm512_popcnt_epi64(_mm512_or_si512(mm, all)), cnt0);
    __mmask8 ok = _mm512_testn_epi64_mask(bad, bad) & lv;
    while (ok) {
      u32 l = (u32)__builtin_ctz(ok);
      ok &= ok - 1;
      u64 r = sa[e + l];
      u32 t = (u32)r, bb = (u32)(r >> 32);
      S->pre++;
      u128 n = (u128)Tp->P[t] * W + (Bo->R[bb] % W);
      S->full++;
      u64 c1 = __rdtsc();
      if (is_nice(n)) {
        if (S->hits < 64) S->hitv[S->hits] = n;
        S->hits++;
      }
      cn += __rdtsc() - c1;
    }
  }
  S->x1 += na;
  S->cyc_st2 += __rdtsc() - c0 - cn;
  S->cyc_nice += cn;
}

// Stage A (vector, 8 pairs per step): first cross digit of square and cube, by small multiplies.
static void stageA(Scratch *S, const Tops *Tp, const Bots *Bo, u64 nsv, u64 *cs) {
  const u64 *restrict sv = S->sv;
  if (S->record)
    for (u64 e = 0; e < nsv; e++) {
      u32 ti = (u32)sv[e], bi = (u32)(sv[e] >> 32);
      if (S->nrec == S->caprec) { S->caprec = S->caprec ? 2 * S->caprec : 1024; S->rec = realloc(S->rec, sizeof(u128) * S->caprec); }
      S->rec[S->nrec++] = (u128)Tp->P[ti] * W + (Bo->R[bi] % W);
    }
  u64 *restrict sa = S->sa, *restrict sam = S->sam;
  const __m512i lo32 = _mm512_set1_epi64(0xFFFFFFFFLL), b255 = _mm512_set1_epi64(255), onei = _mm512_set1_epi64(1);
  const __m512i mbd = _mm512_set1_epi64((long long)MBD), bv = _mm512_set1_epi64(B);
  const __m512i z512 = _mm512_setzero_si512();
  const __m256i z256 = _mm256_setzero_si256();
  u64 na = 0;
  for (u64 e = 0; e < nsv; e += 8) {
    __mmask8 lv = nsv - e >= 8 ? 0xFF : (__mmask8)((1u << (nsv - e)) - 1);
    __m512i rec = _mm512_maskz_loadu_epi64(lv, sv + e);
    __m512i ti = _mm512_and_si512(rec, lo32), bi = _mm512_srli_epi64(rec, 32);
    __m512i bm = _mm512_mask_i64gather_epi64(z512, lv, bi, (const long long *)Bo->m, 8);
    __m512i tm = _mm512_mask_i64gather_epi64(z512, lv, ti, (const long long *)Tp->m, 8);
    __m512i x = _mm512_cvtepu32_epi64(_mm512_mask_i64gather_epi32(z256, lv, bi, Bo->x1, 4));
    __m512i u0 = _mm512_and_si512(_mm512_cvtepu32_epi64(_mm512_mask_i64gather_epi32(z256, lv, ti, Tp->U0, 1)), b255);
    __m512i h2 = _mm512_and_si512(x, b255), g2 = _mm512_and_si512(_mm512_srli_epi64(x, 8), b255);
    __m512i h3 = _mm512_and_si512(_mm512_srli_epi64(x, 16), b255), g3 = _mm512_srli_epi64(x, 24);
    __m512i v2 = _mm512_add_epi64(h2, _mm512_mul_epu32(g2, u0)), v3 = _mm512_add_epi64(h3, _mm512_mul_epu32(g3, u0));
    __m512i d2 = _mm512_sub_epi64(v2, _mm512_mul_epu32(_mm512_srli_epi64(_mm512_mul_epu32(v2, mbd), 20), bv));
    __m512i d3 = _mm512_sub_epi64(v3, _mm512_mul_epu32(_mm512_srli_epi64(_mm512_mul_epu32(v3, mbd), 20), bv));
    __m512i mm = _mm512_or_si512(bm, tm);
    __m512i t = _mm512_or_si512(_mm512_srlv_epi64(mm, d2), _mm512_srlv_epi64(mm, d3));
    __mmask8 ok = _mm512_testn_epi64_mask(t, onei) & _mm512_cmpneq_epi64_mask(d2, d3) & lv;
    _mm512_storeu_si512(sa + na, _mm512_maskz_compress_epi64(ok, rec));
    _mm512_storeu_si512(sam + na, _mm512_maskz_compress_epi64(ok, mm));
    na += (u64)__builtin_popcount(ok);
  }
  S->xa += na;
  u64 a = __rdtsc();
  stage2v(S, Tp, Bo, na);
  *cs += __rdtsc() - a;
}

// Survivor words of the AND -> flat survivor pairs.
static int NODRAIN;
static void drain_words(Scratch *S, const Tops *Tp, const Bots *Bo, u32 tbase) {
  S->nwords += S->nw;
  S->nents += S->nb;
  if (NODRAIN) { S->nw = 0; S->nb = 0; return; }
  u64 c0 = __rdtsc(), cs = 0;
  const u64 *restrict wrec = S->wmeta;  // per stored word: bi << 3 | word index (written by the AND)
  u64 wpos = S->nw;
  u64 cp1 = __rdtsc();
  S->cyc_p1 += cp1 - c0;
  // pass 2 (vector): peel the lowest set bit of 8 words at a time
  u64 *restrict sv = S->sv;
  const u64 *restrict wbuf = S->wbuf;
  u64 nsv = 0;
  const __m512i seven = _mm512_set1_epi64(7), c63 = _mm512_set1_epi64(63), tb = _mm512_set1_epi64(tbase);
  for (u64 i = 0; i < wpos; i += 8) {
    __mmask8 lv = wpos - i >= 8 ? 0xFF : (__mmask8)((1u << (wpos - i)) - 1);
    __m512i w = _mm512_maskz_xor_epi64(lv, _mm512_loadu_si512(wbuf + i), _mm512_set1_epi64(-1));
    __m512i r = _mm512_loadu_si512(wrec + i);
    __m512i base = _mm512_add_epi64(tb, _mm512_slli_epi64(_mm512_and_si512(r, seven), 6));
    __m512i hi = _mm512_slli_epi64(_mm512_srli_epi64(r, 3), 32);
    __m512i hb = _mm512_or_si512(hi, base);
    __mmask8 k = _mm512_test_epi64_mask(w, w);
#define PEEL()                                                                                  \
    {                                                                                           \
      __m512i low = _mm512_and_si512(w, _mm512_sub_epi64(_mm512_setzero_si512(), w));         \
      __m512i tz = _mm512_sub_epi64(c63, _mm512_lzcnt_epi64(low));                             \
      _mm512_storeu_si512(sv + nsv, _mm512_maskz_compress_epi64(k, _mm512_add_epi64(hb, tz))); \
      nsv += (u64)__builtin_popcount(k);                                                        \
      w = _mm512_xor_si512(w, low);                                                             \
      k = _mm512_test_epi64_mask(w, w);                                                         \
    }
    PEEL();
    PEEL();
    while (__builtin_expect(k != 0, 0)) PEEL();
#undef PEEL
    if (__builtin_expect(nsv >= S->svcap - 64 * 8, 0)) { stageA(S, Tp, Bo, nsv, &cs); S->surv += nsv; nsv = 0; }
  }
  S->cyc_p2 += __rdtsc() - cp1;
  stageA(S, Tp, Bo, nsv, &cs);
  S->surv += nsv;
  S->nw = 0;
  S->nb = 0;
  S->cyc_drain += __rdtsc() - c0 - cs;
  S->cyc_s2 += cs;
}

static inline u64 rotr64(u64 x, u32 r) { return (x >> r) | (x << ((64 - r) & 63)); }

static void join_key(Scratch *S, const Tops *Tp, const Bots *Bo) {
  __m512i *tab = S->tab;
  u64 *pl = S->planes;
  for (u32 ct = 0; ct < M1; ct++) {
    u32 t0 = Tp->seg[ct], t1 = Tp->seg[ct + 1];
    if (t0 == t1) continue;
    u32 blo[64], bhi[64], nbc = 0;
    for (u32 rho = 0; rho < M1; rho++)
      if (ROOT[rho]) {
        u32 cb = (rho + M1 - ct) % M1;
        if (Bo->seg[cb] < Bo->seg[cb + 1]) { blo[nbc] = Bo->seg[cb]; bhi[nbc] = Bo->seg[cb + 1]; nbc++; }
      }
    if (!nbc) continue;
    for (u32 tb = t0; tb < t1; tb += 512) {
      u32 nt = t1 - tb < 512 ? t1 - tb : 512;
      u64 cb0 = __rdtsc();
      memset(pl, 0, 8 * 8 * 64);
      for (u32 i = 0; i < nt; i++) {
        u64 m = Tp->m[tb + i];
        u64 bit = 1ULL << (i & 63);
        u32 wq = i >> 6;
        while (m) {
          u32 d = (u32)__builtin_ctzll(m);
          m &= m - 1;
          pl[d * 8 + wq] |= bit;
        }
      }
      __m512i valid;
      {
        u64 vw[8];
        for (u32 q = 0; q < 8; q++) {
          int lo = (int)nt - 64 * (int)q;
          vw[q] = lo >= 64 ? ~0ULL : lo <= 0 ? 0 : ((1ULL << lo) - 1);
        }
        valid = _mm512_loadu_si512(vw);
      }
      for (u32 g = 0; g < NGMAX; g++) {
        __m512i *tg = tab + g * NP;
        tg[0] = g == 0 ? _mm512_andnot_si512(valid, _mm512_set1_epi64(-1)) : _mm512_setzero_si512();
        for (u32 p = 1; p < NP; p++) {
          u32 v = (u32)__builtin_ctz(p);
          tg[p] = _mm512_or_si512(tg[p & (p - 1)], _mm512_load_si512(pl + (GW * g + v) * 8));
        }
      }
      S->cyc_build += __rdtsc() - cb0;
      u64 nw = S->nw, nb = S->nb;
      u64 *restrict wbuf = S->wbuf, *restrict binfo = S->wmeta;
      const u64 *restrict bmv = Bo->m;
      const char *restrict tb8 = (const char *)tab;
      const u64 wcap = S->wcap;
      const __m512i ones = _mm512_set1_epi64(-1), iota8 = _mm512_set_epi64(7, 6, 5, 4, 3, 2, 1, 0);
      for (u32 a = 0; a < nbc; a++) {
        S->pairs += (u64)nt * (bhi[a] - blo[a]);
        for (u32 bi = blo[a]; bi < bhi[a]; bi++) {
          u64 bm = bmv[bi];
#define OFF(g) (rotr64(bm, (u32)(GW * (g) + 58) & 63) & ((NP - 1) << 6))
#define LKB(g) _mm512_load_si512(tb8 + (g) * (NP * 64) + OFF(g))
#if GW == 6
          __m512i acc = _mm512_ternarylogic_epi64(LKB(0), LKB(1), LKB(2), 0xFE);
          acc = _mm512_ternarylogic_epi64(acc, LKB(3), LKB(4), 0xFE);
          acc = _mm512_ternarylogic_epi64(acc, LKB(5), LKB(6), 0xFE);
          acc = _mm512_ternarylogic_epi64(acc, LKB(7), LKB(8), 0xFE);
          acc = _mm512_ternarylogic_epi64(acc, LKB(9), LKB(10), 0xFE);
#elif GW == 5
          __m512i acc = _mm512_ternarylogic_epi64(LKB(0), LKB(1), LKB(2), 0xFE);
          acc = _mm512_ternarylogic_epi64(acc, LKB(3), LKB(4), 0xFE);
          acc = _mm512_ternarylogic_epi64(acc, LKB(5), LKB(6), 0xFE);
          acc = _mm512_ternarylogic_epi64(acc, LKB(7), LKB(8), 0xFE);
          acc = _mm512_ternarylogic_epi64(acc, LKB(9), LKB(10), 0xFE);
          acc = _mm512_ternarylogic_epi64(acc, LKB(11), LKB(12), 0xFE);
#elif GW == 8
          __m512i acc = _mm512_ternarylogic_epi64(LKB(0), LKB(1), LKB(2), 0xFE);
          acc = _mm512_ternarylogic_epi64(acc, LKB(3), LKB(4), 0xFE);
          acc = _mm512_ternarylogic_epi64(acc, LKB(5), LKB(6), 0xFE);
          acc = _mm512_or_si512(acc, LKB(7));
#endif
#undef OFF
#undef LKB
          __mmask8 k = _mm512_cmpneq_epi64_mask(acc, ones);
          _mm512_storeu_si512(wbuf + nw, _mm512_maskz_compress_epi64(k, acc));
          _mm512_storeu_si512(binfo + nw, _mm512_maskz_compress_epi64(k, _mm512_add_epi64(_mm512_set1_epi64((long long)bi << 3), iota8)));
          nw += (u64)__builtin_popcount(k);
          nb += (k != 0);
          if (__builtin_expect(nw >= wcap, 0)) { S->nw = nw; S->nb = nb; drain_words(S, Tp, Bo, tb); nw = 0; nb = 0; }
        }
      }
      S->nb = nb;
      S->nw = nw;
      drain_words(S, Tp, Bo, tb);
    }
  }
}

// ---------------------------------------------------------------- brute force (tests)
static int topcert_big(u128 P, u32 lam, u64 *mask) {
  u32 g = L - lam;
  big p = big_from(P);
  big x2 = big_mul(p, p), y2 = x2;
  u128 add = 2 * P;
  u128 c = 0;
  for (int i = 0; i < 5; i++) {
    u128 cur = (u128)y2.w[i] + (i == 0 ? (u64)add : i == 1 ? (u64)(add >> 64) : 0) + c;
    y2.w[i] = (u64)cur; c = cur >> 64;
  }
  big x3 = big_mul(x2, p);
  big t3 = big_mul(big_from(3), x2);
  big y3 = x3;
  c = 0;
  for (int i = 0; i < 5; i++) { u128 cur = (u128)y3.w[i] + t3.w[i] + c; y3.w[i] = (u64)cur; c = cur >> 64; }
  add = 3 * P; c = 0;
  for (int i = 0; i < 5; i++) {
    u128 cur = (u128)y3.w[i] + (i == 0 ? (u64)add : i == 1 ? (u64)(add >> 64) : 0) + c;
    y3.w[i] = (u64)cur; c = cur >> 64;
  }
  u8 dx[120], dy[120];
  u64 m = 0;
  for (int pw = 0; pw < 2; pw++) {
    big X = pw ? x3 : x2, Y = pw ? y3 : y2;
    u32 off = pw ? 3 * g : 2 * g, lim = pw ? S3 : S2;
    int nx = big_digits(X, B, dx), ny = big_digits(Y, B, dy);
    int nd = (nx > ny ? nx : ny);
    for (int i = nx; i < nd; i++) dx[i] = 0;
    for (int i = ny; i < nd; i++) dy[i] = 0;
    int h = nd - 1;
    while (h >= 0 && dx[h] == dy[h]) h--;
    for (int i = h + 1; i < nd; i++) {
      u32 pos = off + i;
      if (pos < MINPOS || pos >= lim) continue;
      if (m >> dx[i] & 1) return 0;
      m |= 1ULL << dx[i];
    }
  }
  *mask = m;
  return 1;
}
static int botcert_big(u64 R, u64 *mask) {
  big r = big_from(R);
  big sq = big_mul(r, r), cu = big_mul(sq, r);
  u8 d2[120], d3[120];
  int n2 = big_digits(sq, B, d2), n3 = big_digits(cu, B, d3);
  u64 m = 0;
  for (u32 i = 0; i < KD; i++) {
    u8 a = i < (u32)n2 ? d2[i] : 0, c = i < (u32)n3 ? d3[i] : 0;
    if (m >> a & 1) return 0;
    m |= 1ULL << a;
    if (m >> c & 1) return 0;
    m |= 1ULL << c;
  }
  *mask = m;
  return 1;
}

// ---------------------------------------------------------------- the walk
typedef struct {
  BList lv[24];    // lv[i]: depth F0 + i (lv[0] unused: BPRE)
  LeafPar lp;
  Bots bo;
  Tops tp;
  Scratch *S;
  u64 keys;
  u64 ntops, nbots;
  double t_up, t_lp;
} Walker;

static Walker *new_walker(void) {
  Walker *Wk = calloc(1, sizeof(Walker));
  Wk->S = new_scratch(0);
  u64 cap = NTL + 16;
  Wk->tp.P = malloc(8 * cap); Wk->tp.m = malloc(8 * cap); Wk->tp.u = malloc(4 * cap); Wk->tp.U = malloc(2 * cap); Wk->tp.U0 = malloc(cap);
  Wk->tp.P2 = malloc(8 * cap); Wk->tp.m2 = malloc(8 * cap); Wk->tp.c2 = malloc(cap);
  return Wk;
}

static void do_key(Walker *Wk, u64 K, u64 c_last) {
  Scratch *S = Wk->S;
  double a = now();
  tops_build(K, &Wk->tp);
  double b_ = now();
  S->t_tops += b_ - a;
  Wk->ntops += Wk->tp.n;
  Wk->keys++;
  if (!Wk->tp.n) return;
  leaf_step(&Wk->lp, c_last, &Wk->bo);
  double c = now();
  S->t_bots += c - b_;
  Wk->nbots += Wk->bo.n;
  join_key(S, &Wk->tp, &Wk->bo);
  S->t_join += now() - c;
}

// Walk the key digits below the fixed low part: level i has key digits 0..i-1 fixed.
// The leaf parents are at level O-1 (depth k-1); the last digit loops over [c0, c1).
static void walk(Walker *Wk, u32 lvl, u64 Klow, const BList *cur, u64 c0, u64 c1) {
  if (lvl == O - 1) {
    double a = now();
    lp_build(cur, &Wk->lp);
    Wk->t_lp += now() - a;
    for (u64 c = c0; c < c1; c++) do_key(Wk, Klow + c * PB[O - 1], c);
    return;
  }
  BList *nx = &Wk->lv[lvl + 1];
  for (u64 c = 0; c < B; c++) {
    double a = now();
    extend_generic(cur, F0 + lvl, c, nx);
    Wk->t_up += now() - a;
    walk(Wk, lvl + 1, Klow + c * PB[lvl], nx, c0, c1);
  }
}

// ---------------------------------------------------------------- main
static void setup(u32 b, const char *lo, const char *hi, u32 t, u32 k, u32 j) {
  B = b; M1 = b - 1; T = t; KD = k; J = j;
  LO = parse128(lo); HI = parse128(hi);
  PB[0] = 1;
  for (int i = 1; i < 22; i++) PB[i] = ((u128)PB[i - 1] * b >> 64) ? 0 : PB[i - 1] * b;
  L = 0; { u128 x = LO; while (x) { x /= b; L++; } }
  { big a = big_from(LO); big s = big_mul(a, a), c = big_mul(s, a); u8 d[160]; S2 = big_digits(s, b, d); S3 = big_digits(c, b, d); }
  F0 = L - T; O = T + KD - L; QD = L - KD;
  W = PB[F0]; BO = PB[O]; BJ = PB[J];
  MINPOS = KD + J;
  BINV = (u64)(((u128)1 << 64) / b) + 1;
  PMIN = (LO + W - 1) / W;
  PMAX = (HI + 1) / W - 1;
  NROOT = 0;
  for (u32 c = 0; c < M1; c++) {
    u64 c2 = (u64)c * c % M1, c3 = c2 * c % M1;
    ROOT[c] = ((c2 + c3) % M1) == ((u64)b * (b - 1) / 2) % M1;
    NROOT += ROOT[c];
  }
  if (!(O >= 2 && KD > F0 && J <= L - KD && J >= 1 && KD - 1 >= J + 1 && T >= 2 && L - KD >= 1)) {
    fprintf(stderr, "unsupported parameters: L=%u t=%u k=%u o=%u j=%u\n", L, T, KD, O, J);
    exit(1);
  }
  if (!PB[KD + J - F0] || !PB[T + 1] || !PB[KD]) { fprintf(stderr, "powers overflow\n"); exit(1); }
  for (u32 a = 0; a < 64; a++)
    for (u32 u = 0; u < 64; u++) MULB[a][u] = (u8)((a * u) % b);
  for (u32 x = 0; x < 256; x++) MODB2[x] = (u8)(x % b);
  DIVM1 = div_new(PB[J + 1]);
  BB2 = (u64)b * b;
  MB2 = ((u64)1 << 42) / BB2 + 1;
  MBD = ((u64)1 << 20) / b + 1;
  for (u64 x = 0; x < ((u64)1 << 25); x++) if (div_b2(x) != x / BB2) { fprintf(stderr, "bad b^2 magic\n"); exit(1); }
  for (u64 x = 0; x < BB2; x++) if (((x * MBD) >> 20) != x / b) { fprintf(stderr, "bad b magic\n"); exit(1); }
  if (J < 2 || PB[J] >= ((u64)1 << 25)) { fprintf(stderr, "need 2 <= j and b^j < 2^25\n"); exit(1); }
  PB3 = 1;
  for (u32 i = 0; i < 2 * T - 1; i++) PB3 *= b;
  DPBT = (double)PB[T];
  DPB3 = (double)PB3;
  FASTCERT = PMAX < ((u128)1 << 53) && PB[T + 1] != 0;
  VCERT = FASTCERT && PB[8] != 0 && PB[8] < ((u64)1 << 53) && T + 1 <= 16 && !getenv("NOVCERT");
  if (VCERT) vcert_init();
  BATCH = !getenv("NOBATCH");
  PHASEA = getenv("PHASEA") != NULL;
  INV_BT = 1.0 / (double)PB[T];
  {
    // vectorized tops: limits that keep every limb product and double exact
    u128 B3 = PB3, bT = PB[T];
    VTOPS = VCERT && !getenv("NOVTOPS") && PMAX < ((u128)1 << 51) && PB[8] != 0 && PB[T + 1] != 0 &&
            CIHI2 <= 9 && CIHI3 <= 9 && (bT >> 52) < 16 && (B3 >> 104) == 0 &&
            (PMAX * PMAX / bT + 2) * (bT >> 52) < ((u128)1 << 52) && (PMAX * PMAX / bT + 2) < ((u128)1 << 52);
    if (VTOPS) {
      // P^3 / B3 < 2^51 (margin for the estimate) and 3P^2 + 3P < 2 B3 so the carry D3 <= 2
      u128 p2 = PMAX * PMAX;
      double c3 = (double)PMAX * (double)PMAX * (double)PMAX / (double)B3;
      VT_CUBE2 = 0;
      if (!(c3 < 2251799813685248.0)) {
        u128 BW = B3 * B;
        if (B3 >> 100 == 0 && (BW >> 104) == 0 && c3 / B < 2251799813685248.0) {
          VT_CUBE2 = 1;
          VT_W0 = (u64)(BW & M52); VT_W1 = (u64)(BW >> 52); VT_iW = 1.0 / (double)BW;
        } else VTOPS = 0;
      }
      VT_K2 = (u32)(2 * PMAX / bT) + 1;
      VT_K3 = (u32)(((u128)3 * p2 + 3 * PMAX) / B3) + 1;
      if (VT_K2 > 6 || VT_K3 > (1u << 20)) VTOPS = 0;
      for (u32 k = 0; k < 8; k++) {
        u128 a = bT * k, c = B3 * k;
        VT_TM0[k] = (u64)(a & M52); VT_TM1[k] = (u64)(a >> 52);
        VT_SM0[k] = (u64)(c & M52); VT_SM1[k] = (u64)(c >> 52);
        if (k <= VT_K3 + 1 && (c >> 104) != 0) VTOPS = 0;
        if (k <= VT_K2 + 1 && (a >> 104) != 0) VTOPS = 0;
      }
    }
    if (VTOPS) {
      VT_t0 = (u64)(bT & M52); VT_t1 = (u64)(bT >> 52);
      VT_s0 = (u64)(B3 & M52); VT_s1 = (u64)(B3 >> 52);
      VT_iT = 1.0 / (double)PB[T]; VT_i3 = 1.0 / (double)B3; VT_i8 = 1.0 / (double)PB[8];
      for (int p = 0; p <= 9; p++) { VT_PBD[p] = _mm512_set1_pd((double)PB[p]); VT_INV[p] = _mm512_set1_pd(1.0 / (double)PB[p]); }
      VT_PMIN = (u64)PMIN; VT_PMAX = (u64)PMAX;
    }
  }
  INV_B3 = 1.0 / (double)PB3;
  DIVBJ = div_new(BJ);
  if (J > 8) { fprintf(stderr, "j too large\n"); exit(1); }
  for (u32 p = 1; p <= J; p++) {
    u64 d = PB[p];
    u32 lg = 0;
    while (((u64)1 << lg) < d) lg++;
    u32 k = 25 + lg;
    u64 inv = (u64)(((u128)1 << k) / d) + 1;
    if (inv >= ((u64)1 << 32)) { fprintf(stderr, "magic too wide\n"); exit(1); }
    VMP[p] = _mm512_set1_epi64((long long)inv);
    VSP[p] = _mm512_set1_epi64(k);
    for (u64 x = 0; x < ((u64)1 << 25); x += 997) if (((x * inv) >> k) != x / d) { fprintf(stderr, "bad digit magic\n"); exit(1); }
  }
  if ((u128)3 * BJ * BJ >= ((u128)1 << 64) || (u128)BJ * BJ * 2 >= ((u128)1 << 63)) { fprintf(stderr, "b^j too large\n"); exit(1); }
}

static int cmp128(const void *a, const void *b) {
  u128 x = *(const u128 *)a, y = *(const u128 *)b;
  return x < y ? -1 : x > y;
}

int main(int argc, char **argv) {
  if (argc < 7) {
    fprintf(stderr, "usage: keymajor b lo hi t k j [mode] [args]\n"
                    " modes: all                  every key of the range\n"
                    "        sample N seed [nkeys] N random leaf-parent nodes, nkeys keys each (default b)\n"
                    "        brute                compare survivors and prefilter count with brute force (small bases)\n"
                    "        certtest [N]         one-at-a-time top certificate vs the reference\n"
                    "        toptest [N]          vectorized tops of N random keys vs the reference\n"
                    "        nicetest [N]         is_nice vs a plain digit loop; 69 in base 10\n"
                    "        topbench [K]         cycles per top candidate, by code path\n"
                    " env: NOVTOPS, NOBATCH, NOVCERT (slower top paths), NODRAIN (skip survivors)\n");
    return 1;
  }
  setup(atoi(argv[1]), argv[2], argv[3], atoi(argv[4]), atoi(argv[5]), atoi(argv[6]));
  const char *mode = argc > 7 ? argv[7] : "all";
  NODRAIN = getenv("NODRAIN") != NULL;
  double t0 = now();
  build_bpre();
  build_tl();
  double t1 = now();
  { u64 tot = 0; for (u32 c = 0; c < B; c++) tot += NTLC[c]; fprintf(stderr, "avg |TLC| = %.0f\n", (double)tot / B); }
  fprintf(stderr, "b=%u L=%u s2=%u s3=%u t=%u k=%u f0=%u o=%u j=%u keys=%llu |bpre|=%llu |TL|=%llu roots=%d setup %.2fs\n",
          B, L, S2, S3, T, KD, F0, O, J, (unsigned long long)BO, (unsigned long long)BPRE.n, (unsigned long long)NTL, NROOT, t1 - t0);

  if (!strcmp(mode, "all") || !strcmp(mode, "brute")) {
    int brute = !strcmp(mode, "brute");
    u64 pairs = 0, surv = 0, x1 = 0, pre = 0, full = 0, hits = 0, ntops = 0, nbots = 0;
    u128 *rec = NULL;
    u64 nrec = 0;
#pragma omp parallel reduction(+ : pairs, surv, x1, pre, full, hits, ntops, nbots)
    {
      Walker *Wk = new_walker();
      Wk->S->record = brute;
      // parallel over the first key digit
#pragma omp for schedule(dynamic, 1)
      for (u64 c = 0; c < B; c++) {
        BList *nx = &Wk->lv[1];
        extend_generic(&BPRE, F0, c, nx);
        if (O - 1 == 1) {
          lp_build(nx, &Wk->lp);
          for (u64 cl = 0; cl < B; cl++) do_key(Wk, c + cl * PB[O - 1], cl);
        } else
          walk(Wk, 1, c, nx, 0, B);
      }
      Scratch *S = Wk->S;
      pairs += S->pairs; surv += S->surv; x1 += S->x1; pre += S->pre; full += S->full; hits += S->hits;
      ntops += Wk->ntops; nbots += Wk->nbots;
#pragma omp critical
      {
        for (u64 i = 0; i < S->hits && i < 64; i++) { char buf[64]; print128(S->hitv[i], buf); printf("HIT %s\n", buf); }
        if (brute) {
          rec = realloc(rec, sizeof(u128) * (nrec + S->nrec + 1));
          memcpy(rec + nrec, S->rec, sizeof(u128) * S->nrec);
          nrec += S->nrec;
        }
      }
    }
    double t2 = now();
    char a[64], c[64];
    print128(PMIN * W, a);
    print128((PMAX + 1) * W - 1, c);
    printf("range [%s, %s] tops %llu bottoms %llu pairs %llu survivors %llu cross1 %llu prefilter %llu full %llu hits %llu  %.3fs\n", a, c,
           (unsigned long long)ntops, (unsigned long long)nbots, (unsigned long long)pairs, (unsigned long long)surv,
           (unsigned long long)x1, (unsigned long long)pre, (unsigned long long)full, (unsigned long long)hits, t2 - t1);
    if (brute) {
      qsort(rec, nrec, sizeof(u128), cmp128);
      u64 bad = 0, cnt = 0, nicecnt = 0, precnt = 0;
      u128 n0 = PMIN * W, n1 = (PMAX + 1) * W - 1;
      u64 *botmask = malloc(sizeof(u64) * PB[KD]);
      u8 *botok = malloc(PB[KD]);
      for (u64 R = 0; R < PB[KD]; R++) botok[R] = (u8)botcert_big(R, &botmask[R]);
      u64 idx = 0;
      int checknice = (PMAX - PMIN + 1) * W < 200000000;
      for (u128 P = PMIN; P <= PMAX; P++) {
        u64 tm;
        int tok = topcert_big(P, T, &tm);
        for (u64 r = 0; r < W; r++) {
          u128 n = P * W + r;
          if (n < n0 || n > n1) continue;
          u64 R = (u64)(n % PB[KD]);
          int pred = tok && botok[R] && ROOT[(u32)(n % M1)] && !(tm & botmask[R]);
          if (checknice && is_nice(n)) { nicecnt++; if (!pred) { bad++; char buf[64]; print128(n, buf); printf("MISSED NICE %s\n", buf); } }
          if (pred) {
            cnt++;
            {
              big a = big_from(n), sq = big_mul(a, a), cu = big_mul(sq, a);
              u8 d2[160], d3[160];
              int n2 = big_digits(sq, B, d2), n3 = big_digits(cu, B, d3);
              u64 m = tm | botmask[R];
              int ok = 1;
              for (u32 i = KD; i < KD + J && ok; i++) {
                u8 x = i < (u32)n2 ? d2[i] : 0, y = i < (u32)n3 ? d3[i] : 0;
                if (m >> x & 1) ok = 0;
                m |= 1ULL << x;
                if (m >> y & 1) ok = 0;
                m |= 1ULL << y;
              }
              precnt += ok;
            }
            if (idx >= nrec || rec[idx] != n) { if (bad < 10) { char buf[64]; print128(n, buf); printf("MISMATCH at %s\n", buf); } bad++; }
            else idx++;
          }
        }
      }
      if (idx != nrec) { printf("join listed %llu extra\n", (unsigned long long)(nrec - idx)); bad++; }
      if (precnt != pre) { printf("prefilter count %llu, expected %llu\n", (unsigned long long)pre, (unsigned long long)precnt); bad++; }
      printf("brute: predicate %llu, join %llu, nice %llu, mismatches %llu -> %s\n", (unsigned long long)cnt,
             (unsigned long long)nrec, (unsigned long long)nicecnt, (unsigned long long)bad, bad ? "FAIL" : "OK");
      return bad ? 2 : 0;
    }
    return 0;
  }
  if (!strcmp(mode, "sample")) {
    // N random leaf-parent nodes: build the path to depth k-1 (timed as "path"), then all b
    // keys below it. Per-key cost = (leaf-parent build)/b + per-key work (+ upper levels,
    // amortized over b^2 and more keys, reported separately).
    int N = argc > 8 ? atoi(argv[8]) : 2;
    u64 seed = argc > 9 ? strtoull(argv[9], 0, 10) : 1;
    int nkeys = argc > 10 ? atoi(argv[10]) : (int)B;
    u64 pairs = 0, surv = 0, x1 = 0, pre = 0, hits = 0, ntops = 0, nbots = 0, keys = 0;
    double tt = 0, tb = 0, tj = 0, tlp = 0, tup = 0, tpath_last = 0;
    double tk = now();
#pragma omp parallel reduction(+ : pairs, surv, x1, pre, hits, ntops, nbots, keys, tt, tb, tj, tlp, tup, tpath_last)
    {
      Walker *Wk = new_walker();
#pragma omp for schedule(dynamic, 1)
      for (int i = 0; i < N; i++) {
        u64 x = seed * 0x9E3779B97F4A7C15ULL + (u64)i * 0xD1B54A32D192ED03ULL;
        x ^= x >> 31; x *= 0xBF58476D1CE4E5B9ULL; x ^= x >> 29;
        u64 Klow = x % PB[O - 1];
        // path
        const BList *cur = &BPRE;
        double lastlvl = 0;
        for (u32 l = 0; l < O - 1; l++) {
          u64 c = (Klow / PB[l]) % B;
          double a = now();
          extend_generic(cur, F0 + l, c, &Wk->lv[l + 1]);
          double dt = now() - a;
          if (l == O - 2) lastlvl = dt;
          else tup += dt * 0;  // levels above are amortized over >= b^2 keys
          cur = &Wk->lv[l + 1];
        }
        tpath_last += lastlvl;
        double a = now();
        lp_build(cur, &Wk->lp);
        tlp += now() - a;
        u64 off = (x >> 20) % B;
        for (int kk = 0; kk < nkeys; kk++) {
          u64 c = (off + (u64)kk) % B;
          do_key(Wk, Klow + c * PB[O - 1], c);
        }
      }
      Scratch *S = Wk->S;
      pairs += S->pairs; surv += S->surv; x1 += S->x1; pre += S->pre; hits += S->hits;
      ntops += Wk->ntops; nbots += Wk->nbots; keys += Wk->keys;
      tt += S->t_tops; tb += S->t_bots; tj += S->t_join;
#pragma omp critical
      fprintf(stderr, "tsc per key: build %.3g drain %.3g stage2 %.3g (Mcyc); words/key %.3g entries/key %.3g stageA-pass/key %.3g [st2 %.3g nice %.3g p1 %.3g p2 %.3g]\n", S->cyc_build / 1e6 / Wk->keys, S->cyc_drain / 1e6 / Wk->keys, S->cyc_s2 / 1e6 / Wk->keys, (double)S->nwords / Wk->keys, (double)S->nents / Wk->keys, (double)S->xa / Wk->keys, S->cyc_st2 / 1e6 / Wk->keys, S->cyc_nice / 1e6 / Wk->keys, S->cyc_p1 / 1e6 / Wk->keys, S->cyc_p2 / 1e6 / Wk->keys);
    }
    double wall = now() - tk;
    double perkey = (tt + tb + tj) / keys + (tlp + tpath_last) / (N * (double)B);
    printf("per key: tops %.5f bottoms %.5f join %.5f | leafpar/b %.5f lastlevel/b %.5f -> %.5f s/key (1 thread)\n",
           tt / keys, tb / keys, tj / keys, tlp / (N * (double)B), tpath_last / (N * (double)B), perkey);
    printf("keys %llu: tops/key %.0f bottoms/key %.0f pairs/key %.3g surv/key %.3g cross2/key %.3g pre/key %.3g hits %llu wall %.2fs\n",
           (unsigned long long)keys, (double)ntops / keys, (double)nbots / keys, (double)pairs / keys, (double)surv / keys,
           (double)x1 / keys, (double)pre / keys, (unsigned long long)hits, wall);
    double cover = (double)((PMAX - PMIN + 1) * W) / (double)BO;
    printf("numbers/key %.4g -> %.4g numbers/s per thread\n", cover, cover / perkey);
    printf("wall throughput (all threads, keys x numbers/key / wall, path builds included): %.4g numbers/s with %d threads\n", (double)keys * cover / wall, omp_get_max_threads());
    return 0;
  }
  if (!strcmp(mode, "toptest")) {
    // tops of random keys: vectorized path vs the exact reference certificate
    Walker *Wk = new_walker();
    Tops ref = Wk->tp;
    u64 cap = NTL + 16;
    ref.P = malloc(8 * cap); ref.m = malloc(8 * cap); ref.u = malloc(4 * cap); ref.U = malloc(2 * cap); ref.U0 = malloc(cap);
    ref.P2 = malloc(8 * cap); ref.m2 = malloc(8 * cap); ref.c2 = malloc(cap);
    u64 N = argc > 8 ? strtoull(argv[8], 0, 10) : 50, x = 99991, bad = 0, tot = 0;
    int vt = VTOPS, vc = VCERT, bt = BATCH;
    for (u64 it = 0; it < N; it++) {
      x ^= x << 13; x ^= x >> 7; x ^= x << 17;
      u64 K = x % BO;
      if (it == 0) K = 0;
      if (it == 1) K = BO - 1;
      VTOPS = vt; VCERT = vc; BATCH = bt;
      tops_build(K, &Wk->tp);
      VTOPS = 0; VCERT = 0; BATCH = 0;
      tops_build(K, &ref);
      tot += ref.n;
      int same = ref.n == Wk->tp.n;
      for (u64 i = 0; same && i < ref.n; i++) same = ref.P[i] == Wk->tp.P[i] && ref.m[i] == Wk->tp.m[i];
      if (!same) { if (bad < 5) printf("DIFF K=%llu: ref %llu tops, fast %llu\n", (unsigned long long)K, (unsigned long long)ref.n, (unsigned long long)Wk->tp.n); bad++; }
    }
    printf("toptest: %llu keys, %llu tops, %llu differ -> %s (vtops=%d)\n", (unsigned long long)N, (unsigned long long)tot, (unsigned long long)bad, bad ? "FAIL" : "OK", vt);
    return 0;
  }
  if (!strcmp(mode, "topbench")) {
    Walker *Wk = new_walker();
    u64 K = (u64)strtoull(argc > 8 ? argv[8] : "123456789", 0, 10) % BO;
    u64 c = K / PB[O - 1];
    int vt_save = VTOPS;
    for (int v = 0; v < 4; v++) {
      if (v == 3) VTOPS = vt_save;
      int vt0 = VTOPS;
      VCERT = v >= 1; BATCH = v >= 2; VTOPS = v >= 3 ? vt0 : 0;
      if (v >= 1 && !FASTCERT) break;
      if (v == 3 && !vt0) break;
      u64 t0 = __rdtsc();
      for (int r = 0; r < 10; r++) tops_build(K, &Wk->tp);
      u64 t1 = __rdtsc();
      printf("variant %d (vcert %d batch %d vtops %d): %llu candidates, %llu tops, %.1f cycles/candidate\n", v, VCERT, BATCH, VTOPS, (unsigned long long)NTLC[c], (unsigned long long)Wk->tp.n, (double)(t1 - t0) / 10 / NTLC[c]);
    }
    return 0;
  }
  if (!strcmp(mode, "nicetest")) {
    // the fast is_nice against the plain digit loop, on random n in [LO, HI] and on 69 in base 10
    u64 x = 777, bad = 0, N = argc > 8 ? strtoull(argv[8], 0, 10) : 200000;
    for (u64 i = 0; i < N; i++) {
      x ^= x << 13; x ^= x >> 7; x ^= x << 17;
      u128 n = LO + (((u128)x << 32) ^ (x >> 7)) % (HI - LO + 1);
      big a = big_from(n);
      big sq = big_mul(a, a), cu = big_mul(sq, a);
      u8 d2[80], d3[120];
      int n2 = big_digits(sq, B, d2), n3 = big_digits(cu, B, d3);
      u64 seen = 0; int ok = (u32)(n2 + n3) == B, dist = 0;
      for (int k = 0; k < n2 && ok; k++) { if (seen >> d2[k] & 1) ok = 0; seen |= 1ULL << d2[k]; }
      for (int k = 0; k < n3 && ok; k++) { if (seen >> d3[k] & 1) ok = 0; seen |= 1ULL << d3[k]; }
      (void)dist;
      if (ok != is_nice(n)) bad++;
    }
    u32 b0 = B; u64 bi0 = BINV; B = 10; BINV = (u64)(((u128)1 << 64) / 10) + 1; NICE_BC = 0; int t69 = is_nice(69), t68 = is_nice(68); B = b0; BINV = bi0; NICE_BC = 0;
    printf("nicetest: %llu random n, %llu differ; base 10: is_nice(69)=%d is_nice(68)=%d -> %s\n", (unsigned long long)N, (unsigned long long)bad, t69, t68, (!bad && t69 && !t68) ? "OK" : "FAIL");
    return 0;
  }
  if (!strcmp(mode, "certtest")) {
    // fast top certificate vs the reference one on random P in [PMIN, PMAX]
    u64 N = argc > 8 ? strtoull(argv[8], 0, 10) : 1000000;
    u64 x = 12345, bad = 0, pass = 0;
    for (u64 i = 0; i < N; i++) {
      x ^= x << 13; x ^= x >> 7; x ^= x << 17;
      u64 P = (u64)(PMIN + (u128)x % (PMAX - PMIN + 1));
      if (i < 1000) P = (u64)PMIN + i;  // the low edge
      if (i >= 1000 && i < 2000) P = (u64)PMAX - (i - 1000);
      u64 m1 = 0, m2 = 0;
      int a = topcert(P, T, &m1), c = VCERT ? topcert_v(P, &m2) : topcert_fast(P, &m2);
      pass += a;
      if (a != c || (a && m1 != m2)) { if (bad < 5) printf("DIFF P=%llu ref %d %llx fast %d %llx\n", (unsigned long long)P, a, (unsigned long long)m1, c, (unsigned long long)m2); bad++; }
    }
    printf("certtest: %llu samples, %llu pass, %llu differ -> %s (fastcert=%d vcert=%d)\n", (unsigned long long)N, (unsigned long long)pass, (unsigned long long)bad, bad ? "FAIL" : "OK", FASTCERT, VCERT);
    return bad ? 2 : 0;
  }
  fprintf(stderr, "unknown mode\n");
  return 1;
}
