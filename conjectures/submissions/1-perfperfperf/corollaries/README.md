# Corollaries of the Conjecture 1 package: ¬conj2, and nice numbers exist

[`Corollaries.lean`](Corollaries.lean) was written here on 24 December 2026. It sits on
top of @perfperfperf's package in [`../Niceness-1-Lean-494/`](../Niceness-1-Lean-494/)
and proves:

```lean
example : ¬ Niceness.conj2 := Niceness.Audit.Corollaries.not_conj2

example : ∀ B : ℕ, ∃ b ≥ B, ∃ n ≥ B,
    (Nat.digits b (n ^ 2) ++ Nat.digits b (n ^ 3)).Perm (List.range b) :=
  Niceness.Audit.Corollaries.nice_numbers_unbounded
```

The second statement uses only Mathlib's `Nat.digits` and `List.Perm`, not this
repository's definitions. It also gives `exists_other_nice : ∃ b n, Nice b n ∧ b ≠ 10`.

## How

The package's `conjecture_one` builds, unconditionally, the finite bounds
`Joint.Bounds p b t` for every large base b in the family, and only at the last step
turns them into `conj1` with `Joint.fixed_accuracy`. The file:

1. `eventual_bounds`: repeats the body of `of_original_products` and
   `all_but_coefficient` (with `actual_many_localized` and `Core.actual_far`, as in
   `conjecture_one`), stopping before `fixed_accuracy`.
2. `many_nice`: feeds those bounds to `Joint.finite_bounds` and
   `Joint.observed_ordinary`, giving 11·M ≤ 25·#(nice numbers of base b), where M is
   the random-digit main term.
3. `growth`: with `big_square_base` and `mainTerm_lower`, gets #nice ≥ b^{2L/3} in
   arbitrarily large bases. The package's own conditional `growth_of_uniform` uses the
   exponent 3/4. The unconditional bound gives only (22/25)·b^{3L/4}, so the exponent
   here is 2/3.
4. `not_conj2` and `nice_numbers_unbounded`: the package's `not_conj2_of_growth` and
   `unbounded_roots_of_growth`, with the exponent changed to 2/3. Conjecture 2 fails
   because a program that lists the nice numbers spends at least one step per number
   (`niceList_length_le_cost`), and there are more of them than conj2's cost allows.

No explicit second nice number is produced. The bases are large powers of 2, with no
explicit threshold.

The existence result is for arbitrarily large bases: the bases b = 2^(4t+2) from
`big_square_base`, where |A_b| ≥ b^(L−2). `many_nice` holds in every large base of the
family. Turning it into "every large enough base of the family has a nice number" also
needs M > 0, that is |A_b| > 0, in each of those bases, which is not proved here.

## Checks

| Check | Result |
|---|---|
| `lake env lean Corollaries.lean` inside the built package (see [`../build-2026-12-23/`](../build-2026-12-23/)) | Compiles ([`compile.log`](compile.log)). `#print axioms` for `not_conj2`, `nice_numbers_unbounded` and `exists_other_nice`: only `propext`, `Classical.choice` and `Quot.sound`. No `sorry`. |
| `leanchecker Corollaries` | Accepted |
| `leanchecker --fresh Corollaries`, which replays every declaration from Lean core and Mathlib up, from scratch | **Accepted** in 35 minutes, single-threaded ([`fresh-check.log`](fresh-check.log)). This covers Lean core, all of Mathlib, and every package module that `Corollaries` imports, `conjecture_one` included. |

To reproduce: build the package as in [`../build-2026-12-23/`](../build-2026-12-23/),
copy `Corollaries.lean` into the package directory, then run:

```sh
mkdir -p out
lake env lean -o out/Corollaries.olean Corollaries.lean
lake env bash -c 'LEAN_PATH="$PWD/out:$LEAN_PATH" leanchecker --fresh Corollaries'
```

Everything here rests on the package's roughly 100,000 lines of Lean, and on Lean's
kernel.
