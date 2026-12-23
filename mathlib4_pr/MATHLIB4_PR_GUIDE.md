# Upstream `Mathlib4` Pull Request Guide: Rational Biquadratic Reciprocity & Nonsquare Cycle Holonomy

This directory contains a self-contained, zero-`Shtarki`-dependency Lean 4 module ready to drop directly into `leanprover-community/mathlib4`:

- **Standalone source:** `RationalQuarticReciprocityAndHolonomy.lean`
- **Target path in `mathlib4`:** `Mathlib/NumberTheory/LegendreSymbol/RationalQuarticReciprocity.lean`
- **Verified against:** `leanprover/lean4:v4.34.1`, `mathlib4` commit `d13f23b723b8a846827a245b89c10fc7d3f11612`
- **Compiler flags:** `-DwarningAsError=true`, `set_option autoImplicit false`
- **Axioms (`#print axioms`):** `[propext, Classical.choice, Quot.sound]` (`0` `sorryAx`, `0` custom axioms)

---

## 1. Step-by-Step Commands to Open the PR Against `leanprover-community/mathlib4`

> **Prerequisite (`mathlib4` branch access):** `mathlib4` CI only downloads precompiled `.olean` caches for branches pushed directly to `leanprover-community/mathlib4` (not personal forks). If you do not yet have non-`master` push permission, post your GitHub username in `#new-members` or `#mathlib4` on [Lean Zulip](https://leanprover.zulipchat.com/) requesting write access to non-master branches of `mathlib4`.

```bash
# 1. Clone mathlib4 and fetch the precompiled olean cache
git clone https://github.com/leanprover-community/mathlib4.git
cd mathlib4
lake exe cache get

# 2. Create a feature branch
git checkout -b therbin/rational-quartic-reciprocity

# 3. Copy the standalone module into Mathlib/NumberTheory/LegendreSymbol/
cp /path/to/RationalQuarticReciprocityAndHolonomy.lean \
   Mathlib/NumberTheory/LegendreSymbol/RationalQuarticReciprocity.lean
```

### Adapting to `mathlib4` `master`'s Lean 4 Module System (`module` / `public import`)
On current `mathlib4` `master` (which uses Lean 4's `module` header inside the `Mathlib` package), prepend `module`, change `import` to `public import`, and add `@[expose] public section` right after the module docstring:

```lean
module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Ring.MinimalAxioms
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
```
*(When compiling standalone outside the `Mathlib` package via `lake env lean`, standard `import`—as written in `RationalQuarticReciprocityAndHolonomy.lean`—compiles directly without warnings.)*

```bash
# 4. Regenerate Mathlib.lean root imports and build with warnings-as-errors
lake exe mk_all
lake build Mathlib.NumberTheory.LegendreSymbol.RationalQuarticReciprocity -DwarningAsError=true

# 5. Run Mathlib style and environment linters
python3 scripts/lint-style.py
lake env lean --run scripts/lint-all.lean   # or run `#lint` at the bottom during local testing

# 6. Commit, push to leanprover-community/mathlib4, and open the PR via gh CLI
git add Mathlib/NumberTheory/LegendreSymbol/RationalQuarticReciprocity.lean Mathlib.lean
git commit -m "feat(NumberTheory/LegendreSymbol): rational biquadratic reciprocity and nonsquare cycle holonomy"
git push -u origin therbin/rational-quartic-reciprocity
gh pr create --repo leanprover-community/mathlib4 --fill
```

*(Note on PR sizing: `mathlib4` reviewers often prefer PRs under ~400–500 lines. If requested during review, this 1,762-line file splits cleanly along its three `/-! ### ... -/` section boundaries into PR 1: `GaussianInt.quadratic_reciprocity_of_even_im` (~440 lines), PR 2: `QuarticConvAlg` + `Nat.Prime.burde_rational_quartic_reciprocity` (~1,150 lines, or `QuarticConvAlg` + Gauss–Jacobi sum + Burde), and PR 3: `Nat.Prime.nonsquare_cycle_quartic_holonomy` (~170 lines).)*

---

## 2. Ready-to-Paste `Mathlib4` GitHub PR Title & Description

**PR Title:**
```text
feat(NumberTheory/LegendreSymbol): rational biquadratic reciprocity and nonsquare cycle holonomy
```

**PR Description:**
```markdown
This PR adds `Mathlib.NumberTheory.LegendreSymbol.RationalQuarticReciprocity`, proving Gaussian quadratic reciprocity for even-imaginary-part generators, Burde's (1969) rational biquadratic reciprocity law, and the closed-form rational quartic holonomy theorem for closed nonsquare cycles of primes `≡ 1 (mod 4)`.

### Main definitions
* `quarticSign (x : ℤ) (r : ℕ) : ℤ`: the rational quartic residue sign `(x / r)₄ ∈ {-1, 0, 1}` modulo `r`.
* `GaussianInt.evalMod` / `GaussianInt.liftMod`: evaluation `(z.re : ZMod q) + t * (z.im : ZMod q)` of `z : GaussianInt` at `t : ZMod q` (and the ring homomorphism `GaussianInt →+* ZMod q` when `t ^ 2 = -1`).
* `GaussianInt.splitRoot`: the canonical root `-(b.re : ZMod q) / (b.im : ZMod q)` of `-1` in `ZMod q` attached to a split Gaussian prime generator `b` of norm `q`.
* `GaussianInt.QuarticConvAlg`: finite additive group convolution algebra on `ZMod p → R` used to compute fourth powers and `q`-Frobenius powers of quartic Gauss/Jacobi elements without cyclotomic extensions.

### Main results
* `GaussianInt.quadratic_reciprocity_of_even_im`: for distinct primes `p, q ≡ 1 (mod 4)` and `a, b : GaussianInt` with `a.re ^ 2 + a.im ^ 2 = p`, `b.re ^ 2 + b.im ^ 2 = q`, `2 ∣ a.im`, `2 ∣ b.im`, the quadratic characters of `a` modulo `b` and `b` modulo `a` both equal `jacobiSym (a.re * b.re + a.im * b.im) q = jacobiSym (a.re * b.re + a.im * b.im) p`.
* `GaussianInt.universal_quartic_pair_law` & `Nat.Prime.burde_rational_quartic_reciprocity`: proves `(jacobi4Sum p a) ^ 2 = a ^ 2` via `QuarticConvAlg p GaussianInt` and mod-2 parity, deduces the universal split-prime pair law, and recovers Fröhlich (1959) / Burde (1969) rational biquadratic reciprocity `quarticSign p q * quarticSign q p = jacobiSym (a.re * b.re + a.im * b.im) q` when `(p : ZMod q) ^ ((q - 1) / 2) = 1`.
* `GaussianInt.nonsquare_quartic_pair_law` & `Nat.Prime.nonsquare_cycle_quartic_holonomy` (plus `Nat.Prime.nonsquare_triangle_quartic_holonomy`): on closed nonsquare cycles `P : ZMod (n + 1) → ℕ` of primes `≡ 1 (mod 4)` with `(P i : ZMod (P (i + 1))) ^ ((P (i + 1) - 1) / 2) = -1`, the cyclic product of quadratic place-matching characters equals `∏ i, quarticSign ((P (i - 1) * P (i + 1) : ℕ) : ℤ) (P i)`.

### Implementation notes
Rather than adjoining `p`-th roots of unity in `ℚ(ζ_p, i)` to evaluate quartic Gauss sums, all Gauss-power identities take place inside the finite convolution ring `QuarticConvAlg p R` (`ZMod p → R` with additive convolution), keeping the import footprint minimal (`GaussianInt`, `JacobiSymbol`, `Polynomial.Roots`, `CharP.Frobenius`).

### References
* A. Fröhlich (1959), *The restricted biquadratic residue symbol*, Proc. London Math. Soc. (3) **9**, 189–207.
* K. Burde (1969), *Ein rationales biquadratisches Reziprozitätsgesetz*, J. Reine Angew. Math. **235**, 175–184.
* K. S. Williams (1977), *Note on Burde's rational biquadratic reciprocity law*, Canad. Math. Bull. **20**, 145–146.
* K. Ireland and M. Rosen (1990), *A Classical Introduction to Modern Number Theory*, 2nd ed., Springer.
* F. Lemmermeyer (2000), *Reciprocity Laws: From Euler to Eisenstein*, Springer.

---
<!-- The text above the `---` will become the commit message when your
PR is merged. Please leave a blank newline before the `---`, otherwise
GitHub will format the text above it as a title. -->
```

*(After opening the PR on GitHub, add the `awaiting-review` and `t-number-theory` labels via Zulipbot comment `awaiting-review` `t-number-theory` or the GitHub UI.)*

---

## 3. Ready-to-Paste `#PR reviews` Lean Zulip Post Template

**Stream:** `#PR reviews` (or `#number-theory`)  
**Topic:** `#XXXX Rational biquadratic reciprocity (Burde 1969) & nonsquare cycle holonomy`

```markdown
#XXXX adds `Mathlib.NumberTheory.LegendreSymbol.RationalQuarticReciprocity` (self-contained, minimal imports on top of `JacobiSymbol` and `GaussianInt`), proving:

1. **Gaussian quadratic reciprocity for even-imaginary generators** (`GaussianInt.quadratic_reciprocity_of_even_im`): equates both directed place quadratic characters `quadraticChar (ZMod q) (a.evalMod (b.splitRoot q))` and `quadraticChar (ZMod p) (b.evalMod (a.splitRoot p))` to `jacobiSym (a.re * b.re + a.im * b.im) q` (`= jacobiSym (a.re * b.re + a.im * b.im) p`), using `jacobiSym.mod_left'`, `jacobiSym.sq_one'`, and `jacobiSym.quadratic_reciprocity_one_mod_four`.
2. **Burde's (1969) rational biquadratic reciprocity law** (`Nat.Prime.burde_rational_quartic_reciprocity`) and the **universal split-prime quartic pair law** (`GaussianInt.universal_quartic_pair_law`), proved via a small finite convolution ring `QuarticConvAlg p R` on `ZMod p → R` (`sum_pow_char`) so no cyclotomic fields or `AlgebraicClosure` imports are needed.
3. **Closed nonsquare-cycle rational quartic holonomy** (`Nat.Prime.nonsquare_cycle_quartic_holonomy` and `Nat.Prime.nonsquare_triangle_quartic_holonomy`): around any closed nonsquare cycle `P : ZMod (n + 1) → ℕ` of primes `≡ 1 (mod 4)`, the cyclic product of quadratic place-matching characters equals `∏ i, quarticSign ((P (i - 1) * P (i + 1) : ℕ) : ℤ) (P i)`.

Happy to split this into 2–3 smaller PRs (quadratic reciprocity → `QuarticConvAlg` + Burde's law → nonsquare cycle holonomy) if reviewers prefer!
```
