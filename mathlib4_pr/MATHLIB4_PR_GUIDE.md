# Preparing the rational quartic reciprocity proofs for Mathlib

The [standalone Lean file](RationalQuarticReciprocityAndHolonomy.lean) is the single proof source.
RC3 tests against Lean 4.34.1 and [Mathlib `d13f23b7`](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612).
The combined file exceeds Mathlib's 1,500-line module limit. The [staging script](check_standalone.py)
derives three files from it and compiles each one with the pinned compiler and linter settings.
A submission still needs an upstream build, review of the public API and Mathlib CI.

## Reproduce the checks

From the Shtarki checkout with the pinned dependencies built or cached, run

```bash
lake env python3 mathlib4_pr/check_standalone.py
```

The script rejects imports outside Mathlib and lines over 100 characters. It removes the
Shtarki library from `LEAN_PATH` and compiles a temporary copy with `-DwarningAsError=true`.
It then stages the split alongside the cached Mathlib modules in a temporary directory.
The new files use `module`, public imports and `@[expose] public section`.
Four helpers used across file boundaries become public. Review their names and visibility
before submission. All other proof bodies come directly from the standalone file.

To keep the three compiled sources for inspection, choose an unused directory name and run

```bash
lake env python3 mathlib4_pr/check_standalone.py --export /tmp/quartic-staged
```

The output is under `Mathlib/NumberTheory/LegendreSymbol/`. Each row imports the preceding
module, starting with the six Mathlib imports of the combined file.

| File | Main result |
| --- | --- |
| `GaussianPlaceReciprocity.lean` | `GaussianInt.quadratic_reciprocity_of_even_im` compares both place characters with Mathlib's `jacobiSym` at the dot product. It assumes distinct primes congruent to 1 modulo 4, norm equalities and even imaginary parts. |
| `RationalQuarticReciprocity.lean` | `GaussianInt.universal_quartic_pair_law` uses finite convolution. `Nat.Prime.burde_rational_quartic_reciprocity` adds one Euler square hypothesis and identifies the product of rational quartic signs with the place score and Jacobi symbol. |
| `NonsquareQuarticHolonomy.lean` | `Nat.Prime.nonsquare_cycle_quartic_holonomy` works on `ZMod (n + 1)` with distinct adjacent primes and nonsquare edges. The two neighbors of a visit have square product there. Nonadjacent visits can repeat. |

`quarticSign` is a total function. Its interpretation as the rational quartic symbol with
values ±1 requires a nonzero square modulo a prime congruent to 1 modulo 4.

## Dependency scope

The Gauss and Jacobi sum argument works in the finite convolution ring
`GaussianInt.QuarticConvAlg p R`. The surrounding Mathlib reciprocity results reach
`AlgebraicClosure`, cyclotomic constructions and Zorn's lemma transitively.
The standalone theorems use the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. This compilation is separate from the 19-module Shtarki audit.
The four zero counts in [MARK_XIII.md](../MARK_XIII.md) apply to that audit's project roots.

## Validate in an upstream checkout

Use a clean Mathlib checkout, check the target names for collisions and copy only the three
generated Lean files into the corresponding directory. On the pinned revision, the relevant
commands are

```bash
lake exe mk_all
lake exe mk_all --check
lake build Mathlib.NumberTheory.LegendreSymbol.NonsquareQuarticHolonomy --wfail
lake exe lint-style
lake lint
git diff --check
```

Check the generated `Mathlib.lean` imports, new files and style diagnostics. Recheck the
toolchain, imports, module names and lint options against the actual upstream target if it
has advanced. The Shtarki staging test exercises the Lean frontend and module linters.
The commands above also cover integration with Mathlib's generated imports and project linters.

## Upstream API adjustments before opening a Mathlib PR

Before opening an upstream PR against `leanprover-community/mathlib4`, review three Mathlib API
conventions on top of the three-file split produced by `check_standalone.py`:

1. **Namespace of `quarticSign`:** Move `quarticSign` (and its basic lemmas) out of the root
   namespace into an appropriate Mathlib namespace such as `ZMod` or `GaussianInt`.
2. **Dot-notation arguments on `Nat.Prime.*`:** Replace `[Fact p.Prime]` / `[Fact q.Prime]` on
   the `Nat.Prime.*` theorems (`Nat.Prime.burde_rational_quartic_reciprocity`,
   `Nat.Prime.nonsquare_cycle_quartic_holonomy`, `Nat.Prime.nonsquare_triangle_quartic_holonomy`)
   with explicit `(hp : p.Prime)` hypotheses (deriving local `Fact` instances inside the proof)
   so `hp.burde_rational_quartic_reciprocity` dot-notation works idiomatic to Mathlib.
3. **Relation to Mathlib's `jacobiSum`:** Evaluate whether `GaussianInt.QuarticConvAlg`'s finite
   convolution calculation should be bridged to or expressed via Mathlib's existing Jacobi-sum
   definitions (`Mathlib.NumberTheory.JacobiSum`) while preserving the mod-2 primary-sign argument.

## Suggested submission summary

**feat(NumberTheory/LegendreSymbol) — rational biquadratic reciprocity and nonsquare cycles**

This change compares quadratic evaluations at conjugate Gaussian places via `jacobiSym`.
A finite convolution calculation proves a quartic pair identity, giving Burde's rational
biquadratic law on square pairs. On a closed walk of nonsquare pairs, regrouping at each
visit expresses the score product in terms of rational quartic symbols of the neighboring
prime products. The [two-field note](../paper/two_field_cycle_holonomy_note.pdf) gives the
mathematical argument and references to Fröhlich, Burde and Williams.
