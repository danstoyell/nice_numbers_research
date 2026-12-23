// Finite check of Q_0 and Q_1 at b=8 and 32. This is not part of a proof.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Wide = __uint128_t;
using Nat = std::uint64_t;

template <unsigned K>
void checkBase() {
    constexpr Nat b = Nat{1} << K;
    constexpr Nat L = (b + 3) / 5;
    constexpr Nat N = Nat{1} << (K * L);
    static_assert(K * L * 3 < 128 && b <= 32);
    auto length = [](Wide n) {
        Nat a = 0;
        while (n) { n >>= K; ++a; }
        return a;
    };
    auto digits = [=](Wide n) { return length(n * n) + length(n * n * n); };
    auto lower = [=](Nat l) {
        Nat lo = 0, hi = N;
        while (lo < hi) {
            Nat n = (lo + hi) / 2;
            if (digits(n) < l) lo = n + 1;
            else hi = n;
        }
        return lo;
    };
    Nat lo = lower(b), hi = lower(b+1), population = 0, q0 = 0, q1 = 0;
    std::vector<Nat> sieve;
    for (Nat r=0; r < b-1; ++r)
        if ((r*r*(r+1))%(b-1) == (b*(b-1)/2)%(b-1)) sieve.push_back(r);
    for (auto r : sieve) {
        for (Nat n=lo+(r+b-1-lo%(b-1))%(b-1); n<hi; n+=b-1) {
            ++population;
            Wide square=Wide(n)*n;
            Nat seen=0, twice=0;
            auto read = [&](Wide x) {
                while (x) {
                    Nat mask = Nat{1} << (unsigned(x)&(b-1));
                    if (seen&mask) {
                        if ((twice&mask) || __builtin_popcountll(twice)==2) return false;
                        twice |= mask;
                    }
                    seen |= mask;
                    x >>= K;
                }
                return true;
            };
            if (!read(square) || !read(square*n)) continue;
            if (!twice) {
                assert(__builtin_popcountll(seen)==b);
                ++q0;
                continue;
            }
            Nat ev=0, od=0;
            bool ok=true;
            for (Nat i=0; i<b; i+=2) {
                Nat e=((seen>>i)&1)+((twice>>i)&1);
                Nat o=((seen>>(i+1))&1)+((twice>>(i+1))&1);
                if (e+o != 2) { ok=false; break; }
                ev += e==2; od += o==2;
            }
            q1 += ok && ev==1 && od==1;
        }
    }
    std::cout << b << "  " << lo << "  " << hi << "  " << population << "  " << q0 << "  " << q1 << "\n";
}
int main() {
    std::cout << "b  start  end_exclusive  A  Q0  Q1\n";
    checkBase<3>();
    checkBase<5>();
}
