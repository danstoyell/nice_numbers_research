// Count strictly pandigital cubes in base b (n^3 has exactly b digits, each 0..b-1 once)
// and near misses with 1-3 repeated digits (def1..def3 = b minus distinct digit count).
// Exhaustive over n with n^3 in [b^(b-1), b^b), restricted to residues r mod (b-1)
// with r^3 == b(b-1)/2 (mod b-1): exact for hits; near misses are counted only in
// these same residue classes, which is what conjectures/first-pass/cube_model_nearmiss.py
// predicts. Prints one JSON line.
// Build: clang -O3 -o pc pandigital_cubes.c -lpthread -lm     Run: ./pc B THREADS  (B <= 26)
#include <stdio.h>
#include <stdlib.h>
#include <pthread.h>
typedef unsigned __int128 u128;
typedef unsigned long long u64;
static unsigned B, NT;
static u64 lo, hi;            // inclusive range of n
static unsigned res[64], nres; // allowed residues mod (b-1)
static u64 cnt[64]; static u64 hist[64][4]; static u64 found[64][4096]; static unsigned nf[64];

static u64 icbrt_ceil(u128 x) { // smallest n with n^3 >= x
    u64 n = (u64)__builtin_cbrt((double)x); if (n < 1) n = 1;
    while (n > 1 && (u128)(n-1)*(n-1)*(n-1) >= x) n--;
    while ((u128)n*n*n < x) n++;
    return n;
}
static int is_pan(u64 n) {
    u128 c = (u128)n*n*n; unsigned long long seen = 0; unsigned k = 0;
    while (c) { unsigned d = (unsigned)(c % B); c /= B; if (seen >> d & 1) return 0; seen |= 1ULL << d; k++; }
    return k == B;
}
static int ndist(u64 n) {
    u128 c = (u128)n*n*n; unsigned long long seen = 0; unsigned k = 0;
    while (c) { unsigned d = (unsigned)(c % B); c /= B; seen |= 1ULL << d; k++; }
    return k == B ? __builtin_popcountll(seen) : -1;
}
static void *work(void *arg) {
    unsigned id = (unsigned)(size_t)arg; u64 m = B - 1;
    for (unsigned ri = 0; ri < nres; ri++) {
        u64 r = res[ri];
        u64 start = lo + ((r + m - lo % m) % m);
        // stride over n == r mod m, split among threads by index
        u64 idx = 0;
        for (u64 n = start; n <= hi; n += m, idx++) {
            if (idx % NT != id) continue;
            int D = ndist(n); if (D >= (int)B - 3) hist[id][B - D]++; if (D == (int)B) { cnt[id]++; if (nf[id] < 4096) found[id][nf[id]++] = n; }
        }
    }
    return NULL;
}
int main(int argc, char **argv) {
    B = atoi(argv[1]); NT = argc > 2 ? atoi(argv[2]) : 4;
    u128 bb1 = 1; for (unsigned i = 0; i < B - 1; i++) bb1 *= B; u128 bb = bb1 * B;
    lo = icbrt_ceil(bb1); hi = icbrt_ceil(bb) - 1;
    u64 m = B - 1; u64 T = ((u64)B * (B - 1) / 2) % m;
    nres = 0; for (u64 r = 0; r < m; r++) if ((u128)r*r*r % m == T) res[nres++] = (unsigned)r;
    pthread_t th[64]; for (unsigned i = 0; i < NT; i++) pthread_create(&th[i], NULL, work, (void*)(size_t)i);
    u64 tot = 0; for (unsigned i = 0; i < NT; i++) { pthread_join(th[i], NULL); tot += cnt[i]; }
    printf("{\"base\":%u,\"lo\":%llu,\"hi\":%llu,\"N\":%llu,\"residues\":%u,\"count\":%llu,\"examples\":[", B,
           (u64)lo, (u64)hi, (u64)(hi - lo + 1), nres, (u64)tot);
    unsigned printed = 0;
    for (unsigned i = 0; i < NT; i++) for (unsigned j = 0; j < nf[i] && printed < 5; j++, printed++)
        printf("%s%llu", printed ? "," : "", (u64)found[i][j]);
    u64 h[4]={0,0,0,0}; for (unsigned i=0;i<NT;i++) for(int j=0;j<4;j++) h[j]+=hist[i][j];
    printf("],\"def0\":%llu,\"def1\":%llu,\"def2\":%llu,\"def3\":%llu}\n",h[0],h[1],h[2],h[3]);
    return 0;
}
