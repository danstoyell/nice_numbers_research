// Exhaust the positive roots written with exactly two different digits.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <vector>
#include <gmpxx.h>
extern "C" {
#include "nice.h"
}

using Mask = __uint128_t;

struct Pattern {
    mpz_class value;
    int ones;
};

// A pattern in digits 0,1 selects the occurrences of the larger digit.
static std::vector<Pattern> patterns(int b, int length) {
    std::vector<Pattern> rows{{0, 0}};
    for (int i = 0; i < length; ++i) {
        std::vector<Pattern> next;
        next.reserve(2*rows.size());
        for (const auto &row : rows) {
            mpz_class shifted = row.value*b;
            next.push_back({shifted, row.ones});
            next.push_back({shifted+1, row.ones+1});
        }
        rows.swap(next);
    }
    return rows;
}

// Read exactly length positions, including any zero inside a suffix.
static bool insert_digits(Mask &mask, mpz_class value, int length, int b) {
    for (int i = 0; i < length; ++i) {
        auto digit = mpz_tdiv_q_ui(value.get_mpz_t(), value.get_mpz_t(), b);
        Mask bit = Mask(1) << digit;
        if (mask & bit) return false;
        mask |= bit;
    }
    return true;
}

// All roots in [lo, hi] share the retained prefix of the specified power.
static bool insert_prefix(Mask &mask, const mpz_class &lo, const mpz_class &hi,
                          int power, int length, int depth, const std::vector<mpz_class> &place, int b) {
    mpz_class left, right;
    mpz_pow_ui(left.get_mpz_t(), lo.get_mpz_t(), power);
    mpz_pow_ui(right.get_mpz_t(), hi.get_mpz_t(), power);
    left /= place[length-depth];
    right /= place[length-depth];
    while (left != right) {
        left /= b;
        right /= b;
        --depth;
    }
    return insert_digits(mask, left, depth, b);
}

struct Suffix {
    mpz_class value;
    Mask used;
};

static void search(int b, nice_workspace &work) {
    mpz_class lo, hi;
    unsigned long square_length, cube_length;
    if (b % 4 == 3 || !nice_bounds(lo.get_mpz_t(), hi.get_mpz_t(), b, &square_length, &cube_length)) return;
    const int length = (b+3)/5;
    if (length < 2) return;
    const int low = length/2, high = length-low;
    std::vector<mpz_class> place(cube_length+1, 1);
    for (size_t i = 1; i < place.size(); ++i) place[i] = place[i-1]*b;
    const mpz_class low_unit = (place[low]-1)/(b-1), high_unit = (place[high]-1)/(b-1);
    const auto low_words = patterns(b, low), high_words = patterns(b, high);
    const int first_min = mpz_class(lo/place[length-1]).get_si();
    const int first_max = mpz_class(hi/place[length-1]).get_si();
    uint64_t tested = 0;
    for (int a = 0; a < b; ++a) {
        for (int c = a+1; c < b; ++c) {
            bool first_a = first_min <= a && a <= first_max;
            bool first_c = first_min <= c && c <= first_max;
            if (!first_a && !first_c) continue;
            std::vector<int> totals;
            for (int count = 1; count < length; ++count) {
                int x = (a*length+(c-a)*count) % (b-1);
                if ((x*x*(x+1)-b*(b-1)/2) % (b-1) == 0) totals.push_back(count);
            }
            if (totals.empty()) continue;
            const mpz_class min_suffix = a*low_unit, max_suffix = c*low_unit;
            std::vector<std::vector<Suffix>> groups(low+1);
            for (const auto &word : low_words) {
                mpz_class n = min_suffix+(c-a)*word.value;
                mpz_class square = n*n;
                Mask used = 0;
                if (insert_digits(used, square, low, b) && insert_digits(used, square*n, low, b)) {
                    groups[word.ones].push_back({n, used});
                }
            }
            // patterns() orders words lexicographically. Each half has the same first digit.
            size_t start = first_a ? 0 : high_words.size()/2;
            size_t end = first_c ? high_words.size() : high_words.size()/2;
            for (size_t index = start; index < end; ++index) {
                const auto &word = high_words[index];
                mpz_class prefix = (a*high_unit+(c-a)*word.value)*place[low];
                mpz_class left = prefix+min_suffix, right = prefix+max_suffix;
                left = std::max(left, lo);
                right = std::min(right, hi);
                if (left > right) continue;
                Mask used = 0;
                if (!insert_prefix(used, left, right, 2, square_length,
                                   std::min(high+1, int(square_length)-low), place, b)) continue;
                if (!insert_prefix(used, left, right, 3, cube_length,
                                   std::min(high+1, int(cube_length)-low), place, b)) continue;
                for (int total : totals) {
                    int count = total-word.ones;
                    if (count < 0 || count > low) continue;
                    for (const auto &suffix : groups[count]) {
                        if (used & suffix.used) continue;
                        mpz_class n = prefix+suffix.value;
                        if (n < left || n > right) continue;
                        ++tested;
                        if (nice_check(&work, n.get_mpz_t(), b)) {
                            std::cout << "witness " << b << " " << n << std::endl;
                        }
                    }
                }
            }
        }
    }
    uint64_t words = uint64_t(b-1)*(b-1)*((uint64_t(1) << (length-1))-1);
    std::cout << "base " << b << " words " << words << " full_checks " << tested << std::endl;
}

int main(int argc, char **argv) {
    if (argc != 3) nice_die("usage: two-digit-roots FIRST_BASE LAST_BASE (2..128)");
    int first = nice_parse_ulong(argv[1], 2, 128, "first base");
    int last = nice_parse_ulong(argv[2], first, 128, "last base");
    nice_workspace work;
    nice_init(&work, last);
    for (int b = first; b <= last; ++b) search(b, work);
    nice_clear(&work);
}
