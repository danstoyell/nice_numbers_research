#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string_view>

using U64 = std::uint64_t;
using U128 = unsigned __int128;

template <class Predicate>
U64 first_true(U64 lo, U64 hi, Predicate test) {
    while (lo < hi) {
        U64 mid = lo + (hi - lo) / 2;
        if (test(mid)) hi = mid;
        else lo = mid + 1;
    }
    return lo;
}

U128 ipow(unsigned base, unsigned exponent) {
    U128 value = 1;
    for (unsigned i = 0; i < exponent; ++i) value *= base;
    return value;
}

struct DigitCounts {
    U64 pairs_seen = 0;
    U64 pairs_seen_twice = 0;
    U64 labels_seen = 0;

    template <unsigned Base, class Integer>
    bool add(Integer value, unsigned width) {
        for (unsigned i = 0; i < width; ++i, value /= Base) {
            unsigned digit = static_cast<unsigned>(value % Base);
            U64 pair = U64{1} << (digit / 2);
            if (pairs_seen_twice & pair) return false;
            pairs_seen_twice |= pairs_seen & pair;
            pairs_seen |= pair;
            labels_seen |= U64{1} << digit;
        }
        return true;
    }
};

void square_cube_base32() {
    const U64 lo = U64{1} << 30;
    const U128 cube_limit = U128{1} << 95;
    const U64 hi = first_true(lo, U64{1} << 32, [cube_limit](U64 n) {
        return U128{n} * n * n >= cube_limit;
    });
    for (U64 rem : {U64{0}, U64{30}}) {
        for (U64 n = lo + (rem + 31 - lo % 31) % 31; n < hi; n += 31) {
            DigitCounts h;
            U64 square = n * n;  // n is strictly below 2^32.
            if (h.add<32>(square, 13) && h.add<32>(U128{square} * n, 19))
                std::cout << "base32_root " << n << " missing "
                          << 32 - std::popcount(h.labels_seen) << '\n';
        }
    }
}

template <unsigned Base>
void root_square_control() {
    static_assert(Base % 2 == 0 && Base % 3 != 1 && Base <= 30);
    constexpr unsigned root_width = (Base + 1) / 3;
    constexpr unsigned square_width = Base - root_width;
    const U64 root_lo = static_cast<U64>(ipow(Base, root_width - 1));
    const U64 root_hi = static_cast<U64>(ipow(Base, root_width));
    auto boundary = [root_lo, root_hi](U128 square_bound) {
        return first_true(root_lo, root_hi, [square_bound](U64 n) {
            return U128{n} * n >= square_bound;
        });
    };
    const U64 lo = boundary(ipow(Base, square_width - 1));
    const U64 hi = boundary(ipow(Base, square_width));
    const unsigned mod = Base - 1;
    U64 q0 = 0, q1 = 0;
    for (unsigned rem = 0; rem < mod; ++rem) {
        if ((rem * (rem + 1)) % mod != (Base * mod / 2) % mod) continue;
        for (U64 n = lo + (rem + mod - lo % mod) % mod; n < hi; n += mod) {
            DigitCounts h;
            if (!h.add<Base>(n, root_width)) continue;
            if (!h.add<Base>(U128{n} * n, square_width)) continue;
            unsigned missing = Base - std::popcount(h.labels_seen);
            q0 += missing == 0;
            q1 += missing == 2;
        }
    }
    std::cout << "control " << Base << " Q0 " << q0 << " Q1 " << q1 << '\n';
}

int main(int argc, char** argv) {
    if (argc == 1) {
        square_cube_base32();
        root_square_control<12>();
        root_square_control<14>();
        root_square_control<18>();
        root_square_control<20>();
        return 0;
    }
    if (argc == 2) {
        std::string_view base = argv[1];
        if (base == "24") { root_square_control<24>(); return 0; }
        if (base == "26") { root_square_control<26>(); return 0; }
        if (base == "30") { root_square_control<30>(); return 0; }
    }
    std::cerr << "Usage: pair_counts [24|26|30]\n";
    return 2;
}
