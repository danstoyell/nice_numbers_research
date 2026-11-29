# Roots using exactly two different digits through base 128

**Result.** Among positive integers written with exactly two distinct digits in their own base, the only nice pair in bases 2 through 128 is $(69,10)$. The digits may occur in any order and with any positive multiplicities. The alphabet may include zero.

The search covers 1,936,510,122,667 root words of the required input length in the 73 admissible bases with input length at least two. Exact filters leave 368,895 individual roots for a full square-and-cube check. At base 128 alone the filters account for 541,199,417,599 words and leave 4,969 individual checks. [Per-base results](../results/two-digit-roots-through-128.txt) · [Enumerator](../native/two_digit_roots.cpp)

## Coverage

The digit-count and parity conditions exclude bases congruent to 1 modulo 5 or 3 modulo 4. For every other base the input length is $L=\lfloor(b+3)/5\rfloor$. Intersecting the square and cube length intervals gives inclusive integer bounds for the root. Before applying these bounds there are $(b-1)^2(2^{L-1}-1)$ length-$L$ root words containing exactly two symbols. To see this, choose the nonzero first digit, choose the other digit, and choose a nonempty subset of the last $L-1$ positions for that other digit.

Choose the two digits $a<c$, put $k=\lfloor L/2\rfloor$, and split a root as $n=P b^k+S$. The program enumerates every prefix and suffix over the two-symbol alphabet. Three filters preserve every possible witness.

1. If $t$ positions are occupied by $c$, the digit sum of the root gives $n\equiv La+(c-a)t\pmod{b-1}$. The output digit sum requires $n^2(n+1)\equiv b(b-1)/2\pmod{b-1}$. Grouping suffixes by their number of occurrences of $c$ enforces this equation exactly.
2. The lowest $k$ digits of both powers are fixed by $S$, including any interior zeros. A suffix is discarded when a digit appears twice in those positions.
3. For a fixed prefix the possible suffixes lie between $a(b^k-1)/(b-1)$ and $c(b^k-1)/(b-1)$. Clip the resulting root interval to the exact length bounds. Since both powers are increasing, any common leading digits of the endpoint squares are forced throughout the interval, and likewise for the cubes. The search inspects up to $L-k+1$ leading positions per power, shortened where necessary to stay disjoint from the suffix. A repeated forced digit rejects that prefix or prefix–suffix combination.

Every surviving root is checked using its full integer powers. An independent Python enumeration over every pair of digits and every word in bases 2 through 35 reproduced the full-check count in every eligible base. The known witness gives $69^2=4761$ and $69^3=328509$.

## Reproduction

From the repository root, on the local macOS Homebrew installation with GMP and a C++17 compiler, run

```sh
cc -O3 -std=c11 -I/opt/homebrew/include -c native/nice.c -o /tmp/nice-two-core.o
c++ -O3 -std=c++17 -I/opt/homebrew/include native/two_digit_roots.cpp /tmp/nice-two-core.o -L/opt/homebrew/lib -lgmpxx -lgmp -o /tmp/nice-two-digits
/tmp/nice-two-digits 2 128
```

The first and last bases are inclusive. The two-digit masks support bases through 128. The [repdigit proof](repdigit-all-bases.md) covers single-symbol roots separately in every base.
