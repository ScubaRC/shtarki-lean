import ShtarkiGaussianQuadraticReciprocity
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.CharP.Frobenius

/-!
# `ShtarkiQuarticTriangleHolonomy` (Module 27 — `Mark XII` Centerpiece & Compounding Cycle Laws)

Clean-room `0`-`zorn`, `0`-`AlgebraicClosure`, `0`-`Ultrafilter` `Lean 4.34.1` formalization of
the **closed-form rational quartic cycle & triangle holonomy law**, **Burde's rational quartic
reciprocity corollary**, **sparse-graph walk & orientation certificates**, **two-sheeted path-memory
orientation relay**, and **Witt-cube commuting-Frobenius compatibility obstruction** (`CHARLIE` &
`DELTA` specification):

1. **`CHARLIE` Abstract 4-Symbol Quartic Reciprocity Cancellation (`charlie_quartic_reciprocity_cancellation`):**
   Proves in `ℤ[i]` that for fourth-root symbols `A, B, C, D ∈ {1, -1, i, -i}` satisfying
   `A = ε * C` and `B = ε * star D` (`ε ∈ {1, -1}`), `(A * B) * (C * D) = C^2 = A^2`, yielding
   `A^2 = -(λ_p * λ_q)` whenever `A * B = λ_q * i` and `C * D = λ_p * i`.
2. **Root-of-Unity-Free Finite Convolution Gauss–Jacobi Sum Proof (`universal_quartic_pair_law`):**
   Builds the finite convolution algebra `ConvAlg p R` on `ZMod p → R` without cyclotomic fields,
   roots of unity, or `AlgebraicClosure`, proves `(jacobi4G p a)^2 = a^2` and
   `g₁^q = ((p : ℤ[i]) * a^2)^((q-1)/4) • g₁`, and proves in closed form for **all**
   distinct split primes `p ≠ q` (`p % 4 = 1`, `q % 4 = 1`):
   - **Nonsquare Pair Identity (`nonsquare_burde_pair_law`):**
     `unitSignZMod (value a (root q b)) = -(quarticRootSign p a q * quarticRootSign q b p)`
     when `(p : ZMod q)^((q - 1) / 2) = -1`;
   - **Square-Edge Rational Quartic Reciprocity (`burde_rational_quartic_reciprocity_square_edge`,
     Klaus Burde 1969, *J. Reine Angew. Math.* 235:175–184; cf. Albrecht Fröhlich & Franz
     Lemmermeyer):**
     `quarticRat p q * quarticRat q p = unitSignZMod (value a (root q b)) = legendreInt q (dotInt a b)`
     when `(p : ZMod q)^((q - 1) / 2) = 1`.
3. **Closed-Form Arbitrary `k`-Cycle & Triangle Rational Quartic Holonomy (`CHARLIE` Module 29 &
   `DELTA` Hub C — `arbitrary_cycle_rational_quartic_holonomy`, `triangle_rational_quartic_holonomy`):**
   Proves for **every** closed nonsquare cycle `P : ZMod (n + 1) → ℕ` of split
   primes (where classical Rédei / Milnor triple link invariants are undefined because pairwise
   Legendre symbols are `-1` rather than `+1`; no prior statement found for the nonsquare cycle
   formula):
   `∏ i, m(P i, P (i + 1)) = ∏ i, ((P (i - 1) * P (i + 1)) / P i)₄`.
   Includes concrete verified regressions on `{5, 13, 37}` (`c = -1`), `{5, 13, 73}` (`c = -1`) vs.
   `{5, 13, 97}` (`c = +1`, proving mod-8 residue classes `(5, 5, 1)` do not determine `c`), and
   `CHARLIE`'s **chordless 4-cycle `5 → 13 → 41 → 17 → 5`** (`C = -1`, all 4 edges nonsquare, both
   diagonals `(5, 41)` and `(13, 17)` square, zero triangles in the induced subgraph).
   *(Scope guardrail per `DELTA`: this formula governs the primary-normalized quadratic character
   rule specifically; archimedean rules such as `sign(Im)` have trivial holonomy using `i ∈ ℂ`.)*
4. **Compounding Orientation Certificate, Two-Sheeted Relay, & Witt-Cube Comparison (`CHARLIE`
   Modules 30–32):**
   - **Sparse-Graph Walk Obstruction & Global Orientation Uniqueness (`global_orientation_unique_up_to_conjugation`,
     `closed_walk_neg_holonomy_refutes_global_section`, `anchor_coboundary_alters_matching_5_13_37`)**;
   - **Two-Sheeted Orientation Relay (`two_sheeted_relay_loop_flip_and_double_restore`)**: one loop
     around a `C = -1` cycle flips the orientation sheet (`!sheet`) and two traversals restore it;
   - **Witt-Cube Commuting-Frobenius Incompatibility (`witt_cube_commuting_frobenius_relay_incompatibility`)**:
     any map into a target with commuting direct/composed Frobenius operators that intertwines a
     `c = -1` relay triangle necessarily collapses opposite conjugate orientations.
-/

set_option autoImplicit false
noncomputable section

namespace ShtarkiQuarticTriangleHolonomy

open Finset MarkXI.Orientation ShtarkiGaussianQuadraticReciprocity

/-! ## Section 1: Fourth Roots in `ℤ[i]` & `CHARLIE`'s Abstract 4-Symbol Cancellation Lemma -/

/-- Fourth roots of unity `{1, -1, i, -i}` inside `ℤ[i]`. -/
def IsFourthUnit (u : G) : Prop :=
  u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩

/-- `{0, 1, -1, i, -i}` inside `ℤ[i]`. -/
def IsFourthOrZero (u : G) : Prop :=
  u = 0 ∨ IsFourthUnit u

theorem isFourthUnit_mul_star {u : G} (hu : IsFourthUnit u) : u * star u = 1 := by
  rcases hu with rfl | rfl | rfl | rfl <;> decide

theorem isFourthOrZero_mul {u v : G} (hu : IsFourthOrZero u) (hv : IsFourthOrZero v) :
    IsFourthOrZero (u * v) := by
  rcases hu with rfl | rfl | rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl | rfl | rfl <;>
    [left; left; left; left; left;
     left; (right; left); (right; right; left); (right; right; right; left); (right; right; right; right);
     left; (right; right; left); (right; left); (right; right; right; right); (right; right; right; left);
     left; (right; right; right; left); (right; right; right; right); (right; right; left); (right; left);
     left; (right; right; right; right); (right; right; right; left); (right; left); (right; right; left)] <;>
    decide

theorem isFourthOrZero_pow_mod4 {u : G} (hu : IsFourthOrZero u) {q : ℕ}
    (hq1 : 1 ≤ q) (hq4 : q % 4 = 1) : u ^ q = u := by
  have hexp : q = 4 * ((q - 1) / 4) + 1 := by omega
  rcases hu with rfl | hu4
  · exact zero_pow (by omega)
  · have h4 : u ^ 4 = 1 := by
      rcases hu4 with rfl | rfl | rfl | rfl <;> decide
    rw [hexp, pow_add, pow_mul, h4, one_pow, pow_one, one_mul]

/-- **`CHARLIE` Abstract 4-Symbol Gaussian Quartic Reciprocity Cancellation Lemma:**
    If `A, B, C, D ∈ {1, -1, i, -i} ⊂ ℤ[i]` satisfy `A = ε * C` and `B = ε * star D` with
    `ε ∈ {1, -1}` (representing `A = χ₄(α; β)`, `B = χ₄(conj α; β)`, `C = χ₄(β; α)`,
    `D = χ₄(conj β; α)`), then `(A * B) * (C * D) = C^2` and `C^2 = A^2`; moreover, on a
    nonsquare edge where `A * B = λ_q * i` and `C * D = λ_p * i`, `A^2 = -(λ_p * λ_q : ℤ)`. -/
theorem charlie_quartic_reciprocity_cancellation
    {A B C D : G} {ε : ℤ} (hD : IsFourthUnit D) (hε : ε = 1 ∨ ε = -1)
    (hA : A = (ε : G) * C) (hB : B = (ε : G) * star D) :
    (A * B) * (C * D) = C ^ 2 ∧
    C ^ 2 = A ^ 2 ∧
    (∀ lp lq : ℤ, A * B = (lq : G) * ⟨0, 1⟩ → C * D = (lp : G) * ⟨0, 1⟩ →
      A ^ 2 = (-(lp * lq) : ℤ)) := by
  have hε2 : (ε : G) * (ε : G) = 1 := by
    rcases hε with rfl | rfl <;> decide
  have hD1 : star D * D = 1 := by
    rw [mul_comm]; exact isFourthUnit_mul_star hD
  have hprod : (A * B) * (C * D) = C ^ 2 := by
    calc (A * B) * (C * D)
        = ((ε : G) * (ε : G)) * (C * C) * (star D * D) := by rw [hA, hB]; ring
      _ = C ^ 2 := by rw [hε2, hD1]; ring
  have hsq : C ^ 2 = A ^ 2 := by
    calc C ^ 2 = ((ε : G) * (ε : G)) * C ^ 2 := by rw [hε2, one_mul]
      _ = A ^ 2 := by rw [hA]; ring
  refine ⟨hprod, hsq, ?_⟩
  intro lp lq hAB hCD
  have hi2 : (⟨0, 1⟩ : G) * ⟨0, 1⟩ = -1 := by decide
  rw [← hsq, ← hprod, hAB, hCD]
  calc ((lq : G) * ⟨0, 1⟩) * ((lp : G) * ⟨0, 1⟩)
      = ((lp : G) * (lq : G)) * ((⟨0, 1⟩ : G) * ⟨0, 1⟩) := by ring
    _ = (-(lp * lq) : ℤ) := by rw [hi2]; push_cast; ring

/-! ## Section 2: Root-of-Unity-Free Finite Convolution Gauss–Jacobi Proof of the Pair Laws -/

/-- Rational quartic residue sign `(x / r)₄ ∈ {1, -1, 0}` on `ℤ` (`+1` when `x^((r-1)/4) = 1`,
    `-1` when `x ≠ 0` and `x^((r-1)/4) ≠ 1`; valid as a `±1` quartic character whenever `x` is a
    quadratic residue mod `r`, including `x = p * q` when both `p` and `q` are nonresidues mod `r`). -/
def quarticRat (x : ℤ) (r : ℕ) : ℤ :=
  if (x : ZMod r) = 0 then 0
  else if (x : ZMod r) ^ ((r - 1) / 4) = 1 then 1 else -1

/-- Directed normalized quartic root sign `λ_p(q) ∈ {1, -1}` at an oriented split prime `(p, a)`:
    equals `+1` if `(q : ZMod p)^((p - 1) / 4) = root p a`, and `-1` otherwise (on a nonsquare edge
    `(q / p) = -1`, `(q : ZMod p)^((p - 1) / 4) = (quarticRootSign p a q : ZMod p) * root p a`). -/
def quarticRootSign (p : ℕ) [Fact p.Prime] (a : G) (q : ℕ) : ℤ :=
  if (q : ZMod p) ^ ((p - 1) / 4) = root p a then 1 else -1

/-- `ℤ[i]`-valued quartic residue character `χ_{p,a} : ZMod p → ℤ[i]` associated to `(p, a)`,
    characterized by `atRoot htp (chi4G p a x) = x^((p - 1) / 4)`. -/
def chi4G (p : ℕ) [Fact p.Prime] (a : G) (x : ZMod p) : G :=
  if x = 0 then 0
  else
    let u := x ^ ((p - 1) / 4)
    if u = 1 then 1
    else if u = -1 then -1
    else if u = root p a then ⟨0, 1⟩
    else ⟨0, -1⟩

/-- Quartic Jacobi sum `J(χ_{p,a}, χ_{p,a}) = ∑_{x ∈ 𝔽_p} χ_{p,a}(x) χ_{p,a}(1 - x) ∈ ℤ[i]`. -/
def jacobi4G (p : ℕ) [Fact p.Prime] (a : G) : G :=
  ∑ x : ZMod p, chi4G p a x * chi4G p a (1 - x)

private theorem root_spec_even {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {a : G} (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : a.im % 2 = 0) :
    (root p a) ^ 2 = -1 ∧ value a (root p a) = 0 ∧ (root p a) ≠ -(root p a) := by
  obtain ⟨_, _, him⟩ := even_im_implies_odd_re_and_im_ne_zero hp4 ha_norm ha_even
  have hp2 : p ≠ 2 := by omega
  have e : (a.re : ZMod p) ^ 2 + (a.im : ZMod p) ^ 2 = 0 := by
    have he := congrArg (Int.cast : ℤ → ZMod p) ha_norm
    simpa using he
  have hs : (root p a) ^ 2 = -1 := by
    rw [root, div_pow, neg_sq, div_eq_iff (pow_ne_zero 2 him)]
    linear_combination e
  have hz : value a (root p a) = 0 := by
    rw [value, root, div_mul_cancel₀ _ him, add_neg_cancel]
  have hne : root p a ≠ -root p a := by
    intro h0
    have ht0 : (2 : ZMod p) * root p a = 0 := by linear_combination h0
    rcases mul_eq_zero.mp ht0 with h2 | hr0
    · exact two_ne hp2 h2
    · rw [hr0, zero_pow (by decide : 2 ≠ 0)] at hs
      exact (neg_ne_zero.mpr one_ne_zero) hs.symm
  exact ⟨hs, hz, hne⟩

private theorem quartic_pow_four_cases {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {t : ZMod p} (ht : t ^ 2 = -1) {x : ZMod p} (hx : x ≠ 0) :
    let u := x ^ ((p - 1) / 4)
    u = 1 ∨ u = -1 ∨ u = t ∨ u = -t := by
  have hp2 : p ≠ 2 := by omega
  let u := x ^ ((p - 1) / 4)
  have hu2 : u ^ 2 = x ^ ((p - 1) / 2) := by
    dsimp [u]; rw [← pow_mul, show ((p - 1) / 4) * 2 = (p - 1) / 2 by omega]
  rcases euler_pow_dichotomy hp2 hx with h1 | hm1
  · have hsq : u ^ 2 = 1 ^ 2 := by rw [hu2, h1, one_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with ha | hb
    · exact Or.inl ha
    · exact Or.inr (Or.inl hb)
  · have hsq : u ^ 2 = t ^ 2 := by rw [hu2, hm1, ht]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with ha | hb
    · exact Or.inr (Or.inr (Or.inl ha))
    · exact Or.inr (Or.inr (Or.inr hb))

theorem quarticRootSign_spec {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {a : G} (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : a.im % 2 = 0)
    {q : ℕ} (hχ : (q : ZMod p) ^ ((p - 1) / 2) = -1) :
    (quarticRootSign p a q = 1 ∨ quarticRootSign p a q = -1) ∧
    (q : ZMod p) ^ ((p - 1) / 4) = (quarticRootSign p a q : ZMod p) * root p a := by
  obtain ⟨ht, _, _⟩ := root_spec_even hp4 ha_norm ha_even
  have hu2 : ((q : ZMod p) ^ ((p - 1) / 4)) ^ 2 = (root p a) ^ 2 := by
    rw [← pow_mul, show ((p - 1) / 4) * 2 = (p - 1) / 2 by omega, hχ, ht]
  unfold quarticRootSign
  by_cases hpos : (q : ZMod p) ^ ((p - 1) / 4) = root p a
  · simp [hpos]
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu2 with ha | hb
    · exact (hpos ha).elim
    · simp only [hpos, ↓reduceIte]
      exact ⟨by decide, by rw [hb]; ring⟩

private theorem chi4G_isFourthOrZero (p : ℕ) [Fact p.Prime] (a : G) (x : ZMod p) :
    IsFourthOrZero (chi4G p a x) := by
  unfold chi4G
  dsimp only
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private theorem chi4G_isFourthUnit {p : ℕ} [Fact p.Prime] {a : G} {x : ZMod p} (hx : x ≠ 0) :
    IsFourthUnit (chi4G p a x) := by
  unfold chi4G
  simp only [hx, ↓reduceIte]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private theorem atRoot_chi4G {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {a : G} (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : a.im % 2 = 0) (x : ZMod p) :
    let htp := (root_spec_even hp4 ha_norm ha_even).1
    atRoot htp (chi4G p a x) = x ^ ((p - 1) / 4) := by
  intro htp
  have hp5 : 5 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  by_cases hx : x = 0
  · subst hx
    simp [chi4G, zero_pow (show (p - 1) / 4 ≠ 0 by omega)]
  · have hcases := quartic_pow_four_cases hp4 htp hx
    unfold chi4G
    simp only [hx, ↓reduceIte]
    split_ifs with h1 hm1 ht
    · rw [h1, map_one]
    · rw [hm1, map_neg, map_one]
    · rw [ht, atRoot_apply]; simp [value]
    · rcases hcases with c1 | cm1 | ct | cmt
      · exact (h1 c1).elim
      · exact (hm1 cm1).elim
      · exact (ht ct).elim
      · rw [cmt, atRoot_apply]; simp [value]

private theorem atRoot_inj_on_fourthOrZero {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {t : ZMod p} (ht : t ^ 2 = -1) {u v : G}
    (hu : IsFourthOrZero u) (hv : IsFourthOrZero v)
    (heq : atRoot ht u = atRoot ht v) : u = v := by
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := two_ne hp2
  have h1m1 : (1 : ZMod p) ≠ -1 := fun h => h2 (by linear_combination h)
  have ht0 : t ≠ 0 := fun h => by
    rw [h, zero_pow (by decide : 2 ≠ 0)] at ht
    exact (neg_ne_zero.mpr one_ne_zero) ht.symm
  have ht1 : t ≠ 1 := fun h => by rw [h, one_pow] at ht; exact h1m1 ht
  have htm1 : t ≠ -1 := fun h => by rw [h, neg_sq, one_pow] at ht; exact h1m1 ht
  have htmt : t ≠ -t := fun h => (mul_ne_zero h2 ht0) (by linear_combination h)
  have ev0 : atRoot ht (0 : G) = 0 := map_zero _
  have ev1 : atRoot ht (1 : G) = 1 := map_one _
  have evm1 : atRoot ht (-1 : G) = -1 := by rw [map_neg, map_one]
  have evi : atRoot ht (⟨0, 1⟩ : G) = t := by rw [atRoot_apply]; simp [value]
  have evmi : atRoot ht (⟨0, -1⟩ : G) = -t := by rw [atRoot_apply]; simp [value]
  rcases hu with rfl | rfl | rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl | rfl | rfl
  all_goals (try rfl)
  all_goals (exfalso; simp only [ev0, ev1, evm1, evi, evmi] at heq)
  · exact one_ne_zero heq.symm
  · exact (neg_ne_zero.mpr one_ne_zero) heq.symm
  · exact ht0 heq.symm
  · exact (neg_ne_zero.mpr ht0) heq.symm
  · exact one_ne_zero heq
  · exact h1m1 heq
  · exact ht1 heq.symm
  · exact htm1 (by linear_combination heq)
  · exact (neg_ne_zero.mpr one_ne_zero) heq
  · exact h1m1 heq.symm
  · exact htm1 heq.symm
  · exact ht1 (by linear_combination heq)
  · exact ht0 heq
  · exact ht1 heq
  · exact htm1 heq
  · exact htmt heq
  · exact (neg_ne_zero.mpr ht0) heq
  · exact htm1 (by linear_combination -heq)
  · exact ht1 (by linear_combination -heq)
  · exact htmt heq.symm

private theorem chi4G_mul {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {a : G} (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : a.im % 2 = 0)
    (x y : ZMod p) :
    chi4G p a (x * y) = chi4G p a x * chi4G p a y := by
  have htp := (root_spec_even hp4 ha_norm ha_even).1
  apply atRoot_inj_on_fourthOrZero hp4 htp (chi4G_isFourthOrZero p a (x * y))
    (isFourthOrZero_mul (chi4G_isFourthOrZero p a x) (chi4G_isFourthOrZero p a y))
  rw [map_mul, atRoot_chi4G hp4 ha_norm ha_even, atRoot_chi4G hp4 ha_norm ha_even,
      atRoot_chi4G hp4 ha_norm ha_even, mul_pow]

private theorem chi4G_sq_eq_unitSign {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {a : G} (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : a.im % 2 = 0)
    (x : ZMod p) :
    (chi4G p a x) ^ 2 = (unitSignZMod x : G) := by
  have hp2 : p ≠ 2 := by omega
  have htp := (root_spec_even hp4 ha_norm ha_even).1
  have hrhs_fourth : IsFourthOrZero (unitSignZMod x : G) := by
    by_cases hx : x = 0
    · left; simp [unitSignZMod, hx]
    · rcases unitSignZMod_pm_one hx with h1 | hm1
      · right; left; simp [h1]
      · right; right; left; simp [hm1]
  apply atRoot_inj_on_fourthOrZero hp4 htp
    (by rw [sq]; exact isFourthOrZero_mul (chi4G_isFourthOrZero p a x) (chi4G_isFourthOrZero p a x))
    hrhs_fourth
  rw [map_pow, atRoot_chi4G hp4 ha_norm ha_even, ← pow_mul,
      show ((p - 1) / 4) * 2 = (p - 1) / 2 by omega, map_intCast, unitSignZMod_cast_eq hp2]

private theorem chi4G_one {p : ℕ} [Fact p.Prime] (a : G) :
    chi4G p a 1 = 1 := by
  unfold chi4G
  simp

private theorem chi4G_inv_eq_star {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {a : G} (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : a.im % 2 = 0)
    {x : ZMod p} (hx : x ≠ 0) :
    chi4G p a x⁻¹ = star (chi4G p a x) := by
  have hprod : chi4G p a x * chi4G p a x⁻¹ = 1 := by
    rw [← chi4G_mul hp4 ha_norm ha_even, mul_inv_cancel₀ hx, chi4G_one]
  have hstar : star (chi4G p a x) * chi4G p a x = 1 := by
    rw [mul_comm]; exact isFourthUnit_mul_star (chi4G_isFourthUnit hx)
  calc chi4G p a x⁻¹
      = (star (chi4G p a x) * chi4G p a x) * chi4G p a x⁻¹ := by rw [hstar, one_mul]
    _ = star (chi4G p a x) * (chi4G p a x * chi4G p a x⁻¹) := by ring
    _ = star (chi4G p a x) := by rw [hprod, mul_one]

private theorem exists_non_mth_power_zmod {p m : ℕ} [Fact p.Prime]
    (hm1 : 1 ≤ m) (hmlt : m < p - 1) :
    ∃ c : ZMod p, c ≠ 0 ∧ c ^ m ≠ 1 := by
  let P : Polynomial (ZMod p) := Polynomial.X ^ m - 1
  have hm0 : m ≠ 0 := by omega
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : Polynomial (ZMod p) => f.coeff m) h0
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte,
      Polynomial.coeff_one, hm0, sub_zero, Polynomial.coeff_zero] at hc
    exact one_ne_zero hc
  have hdeg : P.natDegree ≤ m := by
    calc P.natDegree
        ≤ max (Polynomial.X ^ m : Polynomial (ZMod p)).natDegree
            (1 : Polynomial (ZMod p)).natDegree := Polynomial.natDegree_sub_le _ _
      _ = m := by simp
  let R : Finset (ZMod p) := P.roots.toFinset
  let U : Finset (ZMod p) := (univ : Finset (ZMod p)).erase 0
  have hR_card : R.card ≤ m :=
    (Multiset.toFinset_card_le P.roots).trans ((Polynomial.card_roots' P).trans hdeg)
  have hU_card : U.card = p - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  have hnot_sub : ¬ (U ⊆ R) := by
    intro hsub
    have := card_le_card hsub
    omega
  obtain ⟨c, hcU, hcR⟩ := not_subset.mp hnot_sub
  refine ⟨c, (mem_erase.mp hcU).1, ?_⟩
  intro hcm
  apply hcR
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
  change Polynomial.eval c (Polynomial.X ^ m - 1) = 0
  simp [hcm]

private theorem sum_pow_zmod_eq_zero {p m : ℕ} [Fact p.Prime]
    (hm1 : 1 ≤ m) (hmlt : m < p - 1) :
    (∑ x : ZMod p, x ^ m) = 0 := by
  obtain ⟨c, hc0, hcm⟩ := exists_non_mth_power_zmod hm1 hmlt
  have hbij : (∑ x : ZMod p, (c * x) ^ m) = ∑ x : ZMod p, x ^ m :=
    Fintype.sum_equiv (Equiv.mulLeft₀ c hc0) _ _ (fun _ => rfl)
  have hpull : (∑ x : ZMod p, (c * x) ^ m) = c ^ m * (∑ x : ZMod p, x ^ m) := by
    simp only [mul_pow, ← mul_sum]
  have hzero : (c ^ m - 1) * (∑ x : ZMod p, x ^ m) = 0 := by
    linear_combination hpull.symm.trans hbij
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hcm)

private theorem sum_chi4G_eq_zero {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {a : G} (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : a.im % 2 = 0) :
    (∑ x : ZMod p, chi4G p a x) = 0 ∧
    (∑ x : ZMod p, (unitSignZMod x : G)) = 0 := by
  have hp5 : 5 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hp2 : p ≠ 2 := by omega
  obtain ⟨c, hc0, hcm⟩ := exists_non_mth_power_zmod (p := p) (m := (p - 1) / 2)
    (by omega) (by omega)
  have hsign_c : unitSignZMod c = -1 := by
    rcases euler_pow_dichotomy hp2 hc0 with h1 | hm1
    · exact (hcm h1).elim
    · exact (unitSignZMod_eq_neg_one_iff hp2 hc0).mpr hm1
  have hchi_sq : (chi4G p a c) ^ 2 = -1 := by
    rw [chi4G_sq_eq_unitSign hp4 ha_norm ha_even, hsign_c]; rfl
  have hchi_i : chi4G p a c = ⟨0, 1⟩ ∨ chi4G p a c = ⟨0, -1⟩ := by
    rcases chi4G_isFourthUnit (a := a) hc0 with h1 | hm1 | hi | hmi
    · exact ((by decide : (1 : G) ^ 2 ≠ -1) (h1 ▸ hchi_sq)).elim
    · exact ((by decide : (-1 : G) ^ 2 ≠ -1) (hm1 ▸ hchi_sq)).elim
    · exact Or.inl hi
    · exact Or.inr hmi
  let S1 := ∑ x : ZMod p, chi4G p a x
  have hS1_eq : chi4G p a c * S1 = S1 := by
    dsimp [S1]
    rw [mul_sum]
    simp_rw [← chi4G_mul hp4 ha_norm ha_even]
    exact Fintype.sum_equiv (Equiv.mulLeft₀ c hc0) _ _ (fun _ => rfl)
  have hS1 : S1 = 0 := by
    have hkill : (chi4G p a c - 1) * S1 = 0 := by linear_combination hS1_eq
    rcases hchi_i with hi | hmi
    · rw [hi] at hkill
      have hre : ((0 : ℤ) - 1) * S1.re + (-1) * ((1 : ℤ) - 0) * S1.im = 0 :=
        congrArg Zsqrtd.re hkill
      have him : ((0 : ℤ) - 1) * S1.im + ((1 : ℤ) - 0) * S1.re = 0 :=
        congrArg Zsqrtd.im hkill
      exact Zsqrtd.ext (show S1.re = 0 by linarith) (show S1.im = 0 by linarith)
    · rw [hmi] at hkill
      have hre : ((0 : ℤ) - 1) * S1.re + (-1) * ((-1 : ℤ) - 0) * S1.im = 0 :=
        congrArg Zsqrtd.re hkill
      have him : ((0 : ℤ) - 1) * S1.im + ((-1 : ℤ) - 0) * S1.re = 0 :=
        congrArg Zsqrtd.im hkill
      exact Zsqrtd.ext (show S1.re = 0 by linarith) (show S1.im = 0 by linarith)
  let S2 := ∑ x : ZMod p, (unitSignZMod x : G)
  have hS2_eq : (-1 : G) * S2 = S2 := by
    have h1 : ((unitSignZMod c : ℤ) : G) * S2 = S2 := by
      dsimp [S2]
      rw [mul_sum]
      have hcong : ∀ x : ZMod p, ((unitSignZMod c : ℤ) : G) * (unitSignZMod x : G) =
          (unitSignZMod (c * x) : G) := fun x => by
        rw [unitSignZMod_mul hp2, Int.cast_mul]
      simp_rw [hcong]
      exact Fintype.sum_equiv (Equiv.mulLeft₀ c hc0) _ _ (fun _ => rfl)
    rwa [hsign_c, Int.cast_neg, Int.cast_one] at h1
  have hS2 : S2 = 0 := by
    have hkill2 : (⟨-2, 0⟩ : G) * S2 = 0 := by
      have h2 : (-1 : G) - 1 = ⟨-2, 0⟩ := by decide
      calc (⟨-2, 0⟩ : G) * S2 = ((-1 : G) - 1) * S2 := by rw [← h2]
        _ = (-1 : G) * S2 - S2 := by ring
        _ = 0 := sub_eq_zero.mpr hS2_eq
    have hre : (-2 : ℤ) * S2.re + (-1) * 0 * S2.im = 0 := congrArg Zsqrtd.re hkill2
    have him : (-2 : ℤ) * S2.im + 0 * S2.re = 0 := congrArg Zsqrtd.im hkill2
    exact Zsqrtd.ext (show S2.re = 0 by linarith) (show S2.im = 0 by linarith)
  exact ⟨hS1, hS2⟩

/-! ### Finite Group Convolution Algebra `ConvAlg p R` (Zero Cyclotomic Fields) -/

@[ext] structure ConvAlg (p : ℕ) (R : Type) where
  coeff : ZMod p → R

namespace ConvAlg

variable {p : ℕ} {R S : Type} [CommRing R] [CommRing S]

instance : Zero (ConvAlg p R) := ⟨⟨fun _ => 0⟩⟩
instance : One (ConvAlg p R) := ⟨⟨fun z => if z = 0 then 1 else 0⟩⟩
instance : Add (ConvAlg p R) := ⟨fun f g => ⟨fun z => f.coeff z + g.coeff z⟩⟩
instance : Neg (ConvAlg p R) := ⟨fun f => ⟨fun z => -f.coeff z⟩⟩
instance [NeZero p] : Mul (ConvAlg p R) :=
  ⟨fun f g => ⟨fun z => ∑ x : ZMod p, f.coeff x * g.coeff (z - x)⟩⟩

instance [NeZero p] : CommRing (ConvAlg p R) :=
  CommRing.ofMinimalAxioms
    (fun f g h => by ext z; exact add_assoc (f.coeff z) (g.coeff z) (h.coeff z))
    (fun f => by ext z; exact zero_add (f.coeff z))
    (fun f => by ext z; exact neg_add_cancel (f.coeff z))
    (fun f g h => by
      ext z
      change (∑ x : ZMod p, (∑ u : ZMod p, f.coeff u * g.coeff (x - u)) * h.coeff (z - x)) =
        ∑ u : ZMod p, f.coeff u * (∑ y : ZMod p, g.coeff y * h.coeff (z - u - y))
      simp_rw [sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      refine Fintype.sum_equiv (Equiv.subRight u) _ _ fun x => ?_
      change _ = f.coeff u * (g.coeff (x - u) * h.coeff (z - u - (x - u)))
      rw [show z - u - (x - u) = z - x by ring]
      ring)
    (fun f g => by
      ext z
      change (∑ x : ZMod p, f.coeff x * g.coeff (z - x)) =
        ∑ y : ZMod p, g.coeff y * f.coeff (z - y)
      refine Fintype.sum_equiv (Equiv.subLeft z) _ _ fun x => ?_
      change _ = g.coeff (z - x) * f.coeff (z - (z - x))
      rw [show z - (z - x) = x by ring, mul_comm])
    (fun f => by
      ext z
      change (∑ x : ZMod p, (if x = 0 then (1 : R) else 0) * f.coeff (z - x)) = f.coeff z
      rw [sum_eq_single 0 (fun b _ hb => by simp [hb]) (fun h => (h (mem_univ 0)).elim)]
      simp)
    (fun f g h => by
      ext z
      change (∑ x : ZMod p, f.coeff x * (g.coeff (z - x) + h.coeff (z - x))) =
        (∑ x : ZMod p, f.coeff x * g.coeff (z - x)) + (∑ x : ZMod p, f.coeff x * h.coeff (z - x))
      simp_rw [mul_add]
      exact sum_add_distrib)

@[simp] theorem zero_coeff (z : ZMod p) : (0 : ConvAlg p R).coeff z = 0 := rfl
@[simp] theorem one_coeff (z : ZMod p) : (1 : ConvAlg p R).coeff z = if z = 0 then 1 else 0 := rfl
@[simp] theorem add_coeff (f g : ConvAlg p R) (z : ZMod p) : (f + g).coeff z = f.coeff z + g.coeff z := rfl
@[simp] theorem neg_coeff (f : ConvAlg p R) (z : ZMod p) : (-f).coeff z = -f.coeff z := rfl
@[simp] theorem sub_coeff [NeZero p] (f g : ConvAlg p R) (z : ZMod p) :
    (f - g).coeff z = f.coeff z - g.coeff z := by
  change f.coeff z + -g.coeff z = f.coeff z - g.coeff z
  ring
@[simp] theorem mul_coeff [NeZero p] (f g : ConvAlg p R) (z : ZMod p) :
    (f * g).coeff z = ∑ x : ZMod p, f.coeff x * g.coeff (z - x) := rfl

def scalar [NeZero p] : R →+* ConvAlg p R where
  toFun r := ⟨fun z => if z = 0 then r else 0⟩
  map_one' := rfl
  map_zero' := by ext z; change (if z = 0 then (0 : R) else 0) = 0; simp
  map_add' r s := by
    ext z
    change (if z = 0 then r + s else 0) = (if z = 0 then r else 0) + (if z = 0 then s else 0)
    by_cases hz : z = 0 <;> simp [hz]
  map_mul' r s := by
    ext z
    change (if z = 0 then r * s else 0) =
      ∑ x : ZMod p, (if x = 0 then r else 0) * (if z - x = 0 then s else 0)
    rw [sum_eq_single 0 (fun b _ hb => by simp [hb]) (fun h => (h (mem_univ 0)).elim)]
    by_cases hz : z = 0 <;> simp [hz]

@[simp] theorem scalar_coeff [NeZero p] (r : R) (z : ZMod p) :
    (scalar r).coeff z = if z = 0 then r else 0 := rfl

theorem scalar_mul_coeff [NeZero p] (r : R) (f : ConvAlg p R) (z : ZMod p) :
    (scalar r * f).coeff z = r * f.coeff z := by
  change (∑ x : ZMod p, (if x = 0 then r else 0) * f.coeff (z - x)) = r * f.coeff z
  rw [sum_eq_single 0 (fun b _ hb => by simp [hb]) (fun h => (h (mem_univ 0)).elim)]
  simp

def basis (a : ZMod p) : ConvAlg p R :=
  ⟨fun z => if z = a then 1 else 0⟩

theorem basis_mul [NeZero p] (a b : ZMod p) :
    (basis a : ConvAlg p R) * basis b = basis (a + b) := by
  ext z
  change (∑ x : ZMod p, (if x = a then (1 : R) else 0) * (if z - x = b then 1 else 0)) =
    if z = a + b then 1 else 0
  rw [sum_eq_single a (fun x _ hx => by simp [hx]) (fun h => (h (mem_univ a)).elim)]
  simp only [↓reduceIte, one_mul]
  by_cases h : z - a = b
  · have hz : z = a + b := by linear_combination h
    simp [hz]
  · have hz : z ≠ a + b := fun he => h (by linear_combination he)
    simp [h, hz]

theorem basis_pow [NeZero p] (a : ZMod p) (n : ℕ) :
    (basis a : ConvAlg p R) ^ n = basis ((n : ZMod p) * a) := by
  induction n with
  | zero =>
    rw [pow_zero]
    ext z
    simp [basis]
  | succ m ih =>
    rw [pow_succ, ih, basis_mul, Nat.cast_succ]
    congr 1
    ring

theorem eq_sum_scalar_basis [NeZero p] (f : ConvAlg p R) :
    f = ∑ x : ZMod p, scalar (f.coeff x) * basis x := by
  ext z
  have hcoeff (F : ZMod p → ConvAlg p R) :
      (∑ x : ZMod p, F x).coeff z = ∑ x : ZMod p, (F x).coeff z := by
    let evZ : ConvAlg p R →+ R :=
      { toFun := fun g => g.coeff z, map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact map_sum evZ F univ
  rw [hcoeff]
  simp_rw [scalar_mul_coeff]
  change f.coeff z = ∑ x : ZMod p, f.coeff x * (if z = x then 1 else 0)
  rw [sum_eq_single z (fun x _ hx => by have hzx : z ≠ x := hx.symm; simp [hzx])
    (fun h => (h (mem_univ z)).elim)]
  simp

def map [NeZero p] (φ : R →+* S) : ConvAlg p R →+* ConvAlg p S where
  toFun f := ⟨fun z => φ (f.coeff z)⟩
  map_one' := by
    ext z
    change φ (if z = 0 then 1 else 0) = if z = 0 then 1 else 0
    by_cases hz : z = 0 <;> simp [hz]
  map_zero' := by ext z; exact map_zero φ
  map_add' f g := by ext z; exact map_add φ _ _
  map_mul' f g := by
    ext z
    change φ (∑ x : ZMod p, f.coeff x * g.coeff (z - x)) =
      ∑ x : ZMod p, φ (f.coeff x) * φ (g.coeff (z - x))
    simp [map_sum, map_mul]

theorem natCast_eq_scalar [NeZero p] (n : ℕ) :
    (n : ConvAlg p R) = scalar (n : R) := by
  rw [← map_natCast (scalar (p := p) (R := R)) n]

instance instCharP [NeZero p] (q : ℕ) [CharP R q] : CharP (ConvAlg p R) q := by
  refine ⟨fun n => ?_⟩
  rw [natCast_eq_scalar]
  constructor
  · intro h0
    have hc : (n : R) = 0 := by
      have h := congrFun (congrArg ConvAlg.coeff h0) 0
      simp only [scalar_coeff, zero_coeff, ↓reduceIte] at h
      exact h
    exact (CharP.cast_eq_zero_iff R q n).mp hc
  · intro hdvd
    have hc : (n : R) = 0 := (CharP.cast_eq_zero_iff R q n).mpr hdvd
    rw [hc, map_zero]

end ConvAlg

section GaussJacobiEngine

variable {p : ℕ} [Fact p.Prime]

private def g1Elem (p : ℕ) [Fact p.Prime] (a : G) : ConvAlg p G :=
  ⟨fun x => chi4G p a x⟩

private def gBarElem (p : ℕ) [Fact p.Prime] (a : G) : ConvAlg p G :=
  ⟨fun x => star (chi4G p a x)⟩

private def g2Elem (p : ℕ) : ConvAlg p G :=
  ⟨fun x => (unitSignZMod x : G)⟩

private def unifElem (p : ℕ) : ConvAlg p G :=
  ⟨fun _ => 1⟩

private theorem unif_mul_g1 (hp4 : p % 4 = 1) {a : G}
    (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : a.im % 2 = 0) :
    unifElem p * g1Elem p a = 0 := by
  apply ConvAlg.ext; funext z
  simp only [ConvAlg.mul_coeff, ConvAlg.zero_coeff, unifElem, g1Elem, one_mul]
  have hbij : (∑ x : ZMod p, chi4G p a (z - x)) = ∑ y : ZMod p, chi4G p a y :=
    Fintype.sum_equiv (Equiv.subLeft z) _ _ (fun _ => rfl)
  rw [hbij, (sum_chi4G_eq_zero hp4 ha_norm ha_even).1]

private theorem g1_sq_eq (hp4 : p % 4 = 1) {a : G}
    (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : a.im % 2 = 0) :
    g1Elem p a * g1Elem p a = ConvAlg.scalar (jacobi4G p a) * g2Elem p := by
  apply ConvAlg.ext; funext z
  rw [ConvAlg.scalar_mul_coeff, ConvAlg.mul_coeff]
  dsimp only [g1Elem, g2Elem]
  by_cases hz : z = 0
  · subst hz
    have h0 : (unitSignZMod (0 : ZMod p) : G) = 0 := by simp [unitSignZMod]
    rw [h0, mul_zero]
    have hrew : (∑ x : ZMod p, chi4G p a x * chi4G p a (0 - x)) =
        chi4G p a (-1) * (∑ x : ZMod p, (unitSignZMod x : G)) := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [show (0 : ZMod p) - x = (-1) * x by ring, chi4G_mul hp4 ha_norm ha_even,
          ← chi4G_sq_eq_unitSign hp4 ha_norm ha_even]
      ring
    rw [hrew, (sum_chi4G_eq_zero hp4 ha_norm ha_even).2, mul_zero]
  · have hbij : (∑ x : ZMod p, chi4G p a x * chi4G p a (z - x)) =
        ∑ u : ZMod p, chi4G p a (z * u) * chi4G p a (z - z * u) :=
      (Fintype.sum_equiv (Equiv.mulLeft₀ z hz) _ _ (fun _ => rfl)).symm
    rw [hbij]
    have hpull : (∑ u : ZMod p, chi4G p a (z * u) * chi4G p a (z - z * u)) =
        (chi4G p a z) ^ 2 * jacobi4G p a := by
      unfold jacobi4G
      rw [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [show z - z * u = z * (1 - u) by ring, chi4G_mul hp4 ha_norm ha_even,
          chi4G_mul hp4 ha_norm ha_even]
      ring
    rw [hpull, chi4G_sq_eq_unitSign hp4 ha_norm ha_even, mul_comm]

private theorem inv_sub_one_sum_eq {f : ZMod p → G}
    (hsum0 : (∑ x : ZMod p, f x) = 0) :
    (∑ u : ZMod p, if u = 0 then (0 : G) else f (u⁻¹ - 1)) = -f (-1) := by
  let U0 := (univ : Finset (ZMod p)).erase 0
  let Um1 := (univ : Finset (ZMod p)).erase (-1)
  have h1 : (∑ u : ZMod p, if u = 0 then (0 : G) else f (u⁻¹ - 1)) =
      ∑ u ∈ U0, f (u⁻¹ - 1) := by
    have herase := Finset.sum_erase_add (univ : Finset (ZMod p))
      (fun u : ZMod p => if u = 0 then (0 : G) else f (u⁻¹ - 1))
      (mem_univ (0 : ZMod p))
    rw [← herase]
    simp only [↓reduceIte, add_zero]
    apply Finset.sum_congr rfl
    intro u hu
    simp [(mem_erase.mp hu).1]
  have hbij : (∑ u ∈ U0, f (u⁻¹ - 1)) = ∑ v ∈ Um1, f v := by
    refine Finset.sum_bij (s := U0) (t := Um1) (f := fun u => f (u⁻¹ - 1)) (g := f)
      (fun u _ => u⁻¹ - 1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro u hu
      rw [mem_erase] at hu ⊢
      refine ⟨fun h => inv_ne_zero hu.1 (by linear_combination h), mem_univ _⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have hinv : u₁⁻¹ = u₂⁻¹ := by linear_combination heq
      exact inv_injective hinv
    · intro v hv
      have hv1 : v + 1 ≠ 0 := fun h => (mem_erase.mp hv).1 (by linear_combination h)
      refine ⟨(v + 1)⁻¹, mem_erase.mpr ⟨inv_ne_zero hv1, mem_univ _⟩, ?_⟩
      rw [inv_inv]
      ring
  have h2 : (∑ v ∈ Um1, f v) + f (-1) = 0 := by
    rw [sum_erase_add univ _ (mem_univ (-1 : ZMod p))]
    exact hsum0
  rw [h1, hbij]
  linear_combination h2

private theorem g2_sq_eq (hp4 : p % 4 = 1) {a : G}
    (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : a.im % 2 = 0) :
    g2Elem p * g2Elem p = ConvAlg.scalar (p : G) - unifElem p := by
  have hp2 : p ≠ 2 := by omega
  have hm1 : unitSignZMod (-1 : ZMod p) = 1 := by
    simpa [legendreInt] using legendreInt_neg_one_of_mod4 hp4
  apply ConvAlg.ext; funext z
  simp only [ConvAlg.mul_coeff, ConvAlg.sub_coeff, ConvAlg.scalar_coeff, g2Elem, unifElem]
  by_cases hz : z = 0
  · subst hz
    simp only [↓reduceIte]
    have hrew : (∑ x : ZMod p, (unitSignZMod x : G) * (unitSignZMod (0 - x) : G)) =
        ∑ x : ZMod p, if x = 0 then (0 : G) else 1 := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x = 0
      · simp [unitSignZMod, hx]
      · simp only [hx, ↓reduceIte]
        rw [show (0 : ZMod p) - x = (-1) * x by ring,
            unitSignZMod_mul hp2, hm1, one_mul]
        rcases unitSignZMod_pm_one hx with h1 | hneg
        · simp [h1]
        · simp [hneg]
    rw [hrew, ← sum_erase_add univ _ (mem_univ (0 : ZMod p))]
    simp only [↓reduceIte, add_zero]
    have hcon : (∑ x ∈ univ.erase (0 : ZMod p), if x = 0 then (0 : G) else 1) =
        ∑ _x ∈ univ.erase (0 : ZMod p), (1 : G) :=
      sum_congr rfl fun x hx => by simp [(mem_erase.mp hx).1]
    rw [hcon, sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, nsmul_eq_mul,
        mul_one, Nat.cast_sub (Fact.out : p.Prime).pos, Nat.cast_one]
  · simp only [hz, ↓reduceIte, zero_sub]
    have hbij : (∑ x : ZMod p, (unitSignZMod x : G) * (unitSignZMod (z - x) : G)) =
        ∑ u : ZMod p, (unitSignZMod (z * u) : G) * (unitSignZMod (z - z * u) : G) :=
      (Fintype.sum_equiv (Equiv.mulLeft₀ z hz) _ _ (fun _ => rfl)).symm
    rw [hbij]
    have hsq1 : (unitSignZMod z : G) * (unitSignZMod z : G) = 1 := by
      rcases unitSignZMod_pm_one hz with h1 | hneg
      · rw [h1]; decide
      · rw [hneg]; decide
    have hrew : (∑ u : ZMod p, (unitSignZMod (z * u) : G) * (unitSignZMod (z - z * u) : G)) =
        ∑ u : ZMod p, if u = 0 then (0 : G) else (unitSignZMod (u⁻¹ - 1) : G) := by
      refine sum_congr rfl fun u _ => ?_
      by_cases hu : u = 0
      · simp [unitSignZMod, hu]
      · simp only [hu, ↓reduceIte]
        rw [show z - z * u = z * (1 - u) by ring,
            unitSignZMod_mul hp2, unitSignZMod_mul hp2, Int.cast_mul, Int.cast_mul]
        have hu_inv : (unitSignZMod u : G) = (unitSignZMod u⁻¹ : G) := by
          have hmul1 : unitSignZMod u * unitSignZMod u⁻¹ = 1 := by
            rw [← unitSignZMod_mul hp2, mul_inv_cancel₀ hu]
            simp [unitSignZMod]
          rcases unitSignZMod_pm_one hu with h1 | hneg <;>
            rcases unitSignZMod_pm_one (inv_ne_zero hu) with k1 | kneg
          · rw [h1, k1]
          · rw [h1, kneg] at hmul1; norm_num at hmul1
          · rw [hneg, k1] at hmul1; norm_num at hmul1
          · rw [hneg, kneg]
        have hstep : ((unitSignZMod z : G) * (unitSignZMod u : G)) *
            ((unitSignZMod z : G) * (unitSignZMod (1 - u) : G)) =
            ((unitSignZMod z : G) * (unitSignZMod z : G)) *
              ((unitSignZMod u : G) * (unitSignZMod (1 - u) : G)) := by ring
        rw [hstep, hsq1, one_mul, hu_inv, ← Int.cast_mul, ← unitSignZMod_mul hp2,
            show u⁻¹ * (1 - u) = u⁻¹ - 1 by rw [mul_sub, mul_one, inv_mul_cancel₀ hu]]
    rw [hrew, inv_sub_one_sum_eq (sum_chi4G_eq_zero hp4 ha_norm ha_even).2,
        hm1, Int.cast_one]

private theorem g1_mul_gBar_eq (hp4 : p % 4 = 1) {a : G}
    (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : a.im % 2 = 0) :
    g1Elem p a * gBarElem p a =
      ConvAlg.scalar (star (chi4G p a (-1))) * (ConvAlg.scalar (p : G) - unifElem p) := by
  apply ConvAlg.ext; funext z
  rw [ConvAlg.scalar_mul_coeff]
  simp only [ConvAlg.mul_coeff, ConvAlg.sub_coeff, ConvAlg.scalar_coeff, g1Elem, gBarElem, unifElem]
  by_cases hz : z = 0
  · subst hz
    simp only [↓reduceIte]
    have hrew : (∑ x : ZMod p, chi4G p a x * star (chi4G p a (0 - x))) =
        star (chi4G p a (-1)) * (∑ x : ZMod p, if x = 0 then (0 : G) else 1) := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x = 0
      · simp [chi4G, hx]
      · simp only [hx, ↓reduceIte]
        rw [show (0 : ZMod p) - x = (-1) * x by ring,
            chi4G_mul hp4 ha_norm ha_even, star_mul,
            show chi4G p a x * (star (chi4G p a x) * star (chi4G p a (-1))) =
              star (chi4G p a (-1)) * (chi4G p a x * star (chi4G p a x)) by ring,
            isFourthUnit_mul_star (chi4G_isFourthUnit hx)]
    rw [hrew, ← sum_erase_add univ _ (mem_univ (0 : ZMod p))]
    simp only [↓reduceIte, add_zero]
    have hcon : (∑ x ∈ univ.erase (0 : ZMod p), if x = 0 then (0 : G) else 1) =
        ∑ _x ∈ univ.erase (0 : ZMod p), (1 : G) :=
      sum_congr rfl fun x hx => by simp [(mem_erase.mp hx).1]
    rw [hcon, sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, nsmul_eq_mul,
        mul_one, Nat.cast_sub (Fact.out : p.Prime).pos, Nat.cast_one]
  · simp only [hz, ↓reduceIte, zero_sub, mul_neg, mul_one]
    have hbij : (∑ x : ZMod p, chi4G p a x * star (chi4G p a (z - x))) =
        ∑ u : ZMod p, chi4G p a (z * u) * star (chi4G p a (z - z * u)) :=
      (Fintype.sum_equiv (Equiv.mulLeft₀ z hz) _ _ (fun _ => rfl)).symm
    rw [hbij]
    have hz1 : chi4G p a z * star (chi4G p a z) = 1 :=
      isFourthUnit_mul_star (chi4G_isFourthUnit hz)
    have hrew : (∑ u : ZMod p, chi4G p a (z * u) * star (chi4G p a (z - z * u))) =
        ∑ u : ZMod p, if u = 0 then (0 : G) else star (chi4G p a (u⁻¹ - 1)) := by
      refine sum_congr rfl fun u _ => ?_
      by_cases hu : u = 0
      · simp [chi4G, hu]
      · simp only [hu, ↓reduceIte]
        rw [show z - z * u = z * (1 - u) by ring,
            chi4G_mul hp4 ha_norm ha_even, chi4G_mul hp4 ha_norm ha_even, star_mul,
            show (chi4G p a z * chi4G p a u) * (star (chi4G p a (1 - u)) * star (chi4G p a z)) =
              (chi4G p a z * star (chi4G p a z)) *
                (chi4G p a u * star (chi4G p a (1 - u))) by ring,
            hz1, one_mul]
        have hu_inv : chi4G p a u = star (chi4G p a u⁻¹) := by
          simpa using congrArg star (chi4G_inv_eq_star hp4 ha_norm ha_even hu).symm
        rw [hu_inv, mul_comm (star (chi4G p a u⁻¹)), ← star_mul,
            ← chi4G_mul hp4 ha_norm ha_even,
            show u⁻¹ * (1 - u) = u⁻¹ - 1 by rw [mul_sub, mul_one, inv_mul_cancel₀ hu]]
    have hsum_star : (∑ x : ZMod p, star (chi4G p a x)) = 0 := by
      have hc := congrArg (starRingEnd G) (sum_chi4G_eq_zero hp4 ha_norm ha_even).1
      simpa only [map_sum, map_zero, starRingEnd_apply] using hc
    rw [hrew, inv_sub_one_sum_eq hsum_star]

private theorem mul_star_eq_norm_cast (w : G) :
    w * star w = ((w.re ^ 2 + w.im ^ 2 : ℤ) : G) := by
  apply Zsqrtd.ext
  · change w.re * w.re + (-1) * w.im * (-w.im) = w.re ^ 2 + w.im ^ 2
    ring
  · change w.re * (-w.im) + w.im * w.re = 0
    ring

private theorem jacobi4G_norm_eq_p (hp4 : p % 4 = 1) {a : G}
    (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : a.im % 2 = 0) :
    jacobi4G p a * star (jacobi4G p a) = (p : G) ∧
    (jacobi4G p a).re ^ 2 + (jacobi4G p a).im ^ 2 = p := by
  have hp5 : 5 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  let J := jacobi4G p a
  have hBar_map : gBarElem p a = ConvAlg.map (starRingEnd G) (g1Elem p a) := rfl
  have hg2_map : ConvAlg.map (starRingEnd G) (g2Elem p) = g2Elem p := by
    apply ConvAlg.ext; funext z
    change star (unitSignZMod z : G) = (unitSignZMod z : G)
    exact Zsqrtd.ext (by simp) (by simp)
  have hgBar_sq : gBarElem p a * gBarElem p a = ConvAlg.scalar (star J) * g2Elem p := by
    rw [hBar_map, ← map_mul, g1_sq_eq hp4 ha_norm ha_even, map_mul, hg2_map]
    congr 1
    apply ConvAlg.ext; funext z
    change star (if z = 0 then J else 0) = if z = 0 then star J else 0
    by_cases hz : z = 0 <;> simp [hz]
  have hway1 : ((g1Elem p a * g1Elem p a) * (gBarElem p a * gBarElem p a)).coeff 0 =
      (J * star J) * ((p : G) - 1) := by
    rw [g1_sq_eq hp4 ha_norm ha_even, hgBar_sq,
        show (ConvAlg.scalar J * g2Elem p) * (ConvAlg.scalar (star J) * g2Elem p) =
          ConvAlg.scalar (J * star J) * (g2Elem p * g2Elem p) by
          rw [map_mul]; ring,
        g2_sq_eq hp4 ha_norm ha_even, ConvAlg.scalar_mul_coeff]
    simp only [ConvAlg.sub_coeff, ConvAlg.scalar_coeff, unifElem, ↓reduceIte]
  have hcm1_pm : chi4G p a (-1) = 1 ∨ chi4G p a (-1) = -1 := by
    have hm1_sign : unitSignZMod (-1 : ZMod p) = 1 := by
      simpa [legendreInt] using legendreInt_neg_one_of_mod4 hp4
    have hsq1 : (chi4G p a (-1)) ^ 2 = 1 := by
      rw [chi4G_sq_eq_unitSign hp4 ha_norm ha_even, hm1_sign]
      rfl
    rcases chi4G_isFourthUnit (a := a) (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0)) with
      h1 | hm1 | hi | hmi
    · exact Or.inl h1
    · exact Or.inr hm1
    · exact ((by decide : (⟨0, 1⟩ : G) ^ 2 ≠ 1) (hi ▸ hsq1)).elim
    · exact ((by decide : (⟨0, -1⟩ : G) ^ 2 ≠ 1) (hmi ▸ hsq1)).elim
  have hcm1_star_sq : star (chi4G p a (-1)) * star (chi4G p a (-1)) = 1 := by
    rcases hcm1_pm with h1 | hm1
    · rw [h1]; decide
    · rw [hm1]; decide
  have hunif_sq : unifElem p * unifElem p = ConvAlg.scalar (p : G) * unifElem p := by
    apply ConvAlg.ext; funext z
    rw [ConvAlg.scalar_mul_coeff, ConvAlg.mul_coeff]
    simp [unifElem, ZMod.card]
  have hway2 : ((g1Elem p a * gBarElem p a) * (g1Elem p a * gBarElem p a)).coeff 0 =
      (p : G) * ((p : G) - 1) := by
    rw [g1_mul_gBar_eq hp4 ha_norm ha_even]
    have hring : (ConvAlg.scalar (star (chi4G p a (-1))) * (ConvAlg.scalar (p : G) - unifElem p)) *
        (ConvAlg.scalar (star (chi4G p a (-1))) * (ConvAlg.scalar (p : G) - unifElem p)) =
        ConvAlg.scalar (star (chi4G p a (-1)) * star (chi4G p a (-1))) *
          ((ConvAlg.scalar (p : G) - unifElem p) * (ConvAlg.scalar (p : G) - unifElem p)) := by
      rw [map_mul]; ring
    rw [hring, hcm1_star_sq, map_one, one_mul]
    have hsub_sq : (ConvAlg.scalar (p : G) - unifElem p) * (ConvAlg.scalar (p : G) - unifElem p) =
        ConvAlg.scalar (p : G) * (ConvAlg.scalar (p : G) - unifElem p) := by
      calc (ConvAlg.scalar (p : G) - unifElem p) * (ConvAlg.scalar (p : G) - unifElem p)
          = ConvAlg.scalar (p : G) * ConvAlg.scalar (p : G) -
              2 * ConvAlg.scalar (p : G) * unifElem p + unifElem p * unifElem p := by ring
        _ = ConvAlg.scalar (p : G) * (ConvAlg.scalar (p : G) - unifElem p) := by
              rw [hunif_sq]; ring
    rw [hsub_sq, ConvAlg.scalar_mul_coeff]
    simp only [ConvAlg.sub_coeff, ConvAlg.scalar_coeff, unifElem, ↓reduceIte]
  have heq : (J * star J) * ((p : G) - 1) = (p : G) * ((p : G) - 1) := by
    rw [← hway1, ← hway2]
    congr 1
    ring
  have hnorm_re : (J.re ^ 2 + J.im ^ 2) * ((p : ℤ) - 1) = (p : ℤ) * ((p : ℤ) - 1) := by
    have heq_cast : ((((J.re ^ 2 + J.im ^ 2) * ((p : ℤ) - 1) : ℤ)) : G) =
        (((p : ℤ) * ((p : ℤ) - 1) : ℤ) : G) := by
      rw [mul_star_eq_norm_cast J] at heq
      push_cast at heq ⊢
      exact heq
    exact congrArg Zsqrtd.re heq_cast
  have hnorm : J.re ^ 2 + J.im ^ 2 = p :=
    mul_right_cancel₀ (by omega : (p : ℤ) - 1 ≠ 0) hnorm_re
  have hJ_prod : J * star J = (p : G) := by
    rw [mul_star_eq_norm_cast J, hnorm, Int.cast_natCast]
  exact ⟨hJ_prod, hnorm⟩

private theorem jacobi4G_atRoot_zero (hp4 : p % 4 = 1) {a : G}
    (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : a.im % 2 = 0) :
    value (jacobi4G p a) (root p a) = 0 := by
  have hp5 : 5 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have htp := (root_spec_even hp4 ha_norm ha_even).1
  rw [← atRoot_apply htp]
  unfold jacobi4G
  rw [map_sum]
  let k := (p - 1) / 4
  have h1 : (∑ x : ZMod p, atRoot htp (chi4G p a x * chi4G p a (1 - x))) =
      ∑ x : ZMod p, x ^ k * (1 - x) ^ k := by
    refine sum_congr rfl fun x _ => ?_
    rw [map_mul, atRoot_chi4G hp4 ha_norm ha_even, atRoot_chi4G hp4 ha_norm ha_even]
  rw [h1]
  have hbin : (∑ x : ZMod p, x ^ k * (1 - x) ^ k) =
      ∑ j ∈ range (k + 1), ((-1 : ZMod p) ^ j * (k.choose j : ZMod p)) *
        (∑ x : ZMod p, x ^ (k + j)) := by
    calc (∑ x : ZMod p, x ^ k * (1 - x) ^ k)
        = ∑ x : ZMod p, ∑ j ∈ range (k + 1),
            ((-1 : ZMod p) ^ j * (k.choose j : ZMod p)) * x ^ (k + j) := by
          refine sum_congr rfl fun x _ => ?_
          rw [show (1 : ZMod p) - x = (-x) + 1 by ring, add_pow, mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [one_pow, mul_one, show (-x) ^ j = (-1 : ZMod p) ^ j * x ^ j by
            rw [← mul_pow]; congr 1; ring, pow_add]
          ring
      _ = _ := by
          rw [sum_comm]
          refine sum_congr rfl fun j _ => by rw [← mul_sum]
  rw [hbin]
  apply sum_eq_zero
  intro j hj
  have hj_le : j ≤ k := by have := mem_range.mp hj; omega
  have hzero := sum_pow_zmod_eq_zero (p := p) (m := k + j)
    (by dsimp [k]; omega) (by dsimp [k] at hj_le ⊢; omega)
  rw [hzero, mul_zero]

private theorem jacobi4G_im_even (hp4 : p % 4 = 1) {a : G} :
    (jacobi4G p a).im % 2 = 0 := by
  have hp2 : p ≠ 2 := by omega
  let f : ZMod p → G := fun x => chi4G p a x * chi4G p a (1 - x)
  have hf_sym (x : ZMod p) : f (1 - x) = f x := by
    dsimp [f]; rw [show 1 - (1 - x) = x by ring, mul_comm]
  let x0 : ZMod p := (2 : ZMod p)⁻¹
  have hx0_fix : 1 - x0 = x0 := by
    have h2 : (2 : ZMod p) * x0 = 1 := mul_inv_cancel₀ (two_ne hp2)
    linear_combination -h2
  have hne_fix {x : ZMod p} (hx : x ≠ x0) : x ≠ 1 - x := by
    intro heq
    apply hx
    have h2x : (2 : ZMod p) * x = 1 := by linear_combination heq
    calc x = x0 * ((2 : ZMod p) * x) := by
          dsimp [x0]; rw [← mul_assoc, inv_mul_cancel₀ (two_ne hp2), one_mul]
      _ = x0 := by rw [h2x, mul_one]
  let U' := (univ : Finset (ZMod p)).erase x0
  let Half := U'.filter (fun x => x.val < (1 - x).val)
  let Other := U'.filter (fun x => ¬ (x.val < (1 - x).val))
  have hdisj : Disjoint Half Other :=
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hunion : Half ∪ Other = U' := by
    ext y; simp only [mem_union, mem_filter, Half, Other]; tauto
  have himg : Half.image (fun x => 1 - x) = Other := by
    ext y
    simp only [mem_image, mem_filter, mem_erase, mem_univ, and_true, Half, Other, U']
    constructor
    · rintro ⟨x, ⟨hx, hlt⟩, rfl⟩
      have h11 : 1 - (1 - x) = x := by ring
      refine ⟨fun h => hx (by linear_combination hx0_fix - h), ?_⟩
      rw [h11]
      omega
    · rintro ⟨hy, hnot⟩
      have hne_val : y.val ≠ (1 - y).val := fun hv => hne_fix hy (ZMod.val_injective p hv)
      have h11 : 1 - (1 - y) = y := by ring
      refine ⟨1 - y, ⟨fun h => hy (by linear_combination hx0_fix - h), ?_⟩, h11⟩
      rw [h11]
      omega
  have hinj : Function.Injective (fun x : ZMod p => 1 - x) := fun u v h => by
    linear_combination -h
  have hsplit : jacobi4G p a = f x0 + 2 * (∑ x ∈ Half, f x) := by
    unfold jacobi4G
    change (∑ x : ZMod p, f x) = _
    rw [← sum_erase_add univ _ (mem_univ x0)]
    change (∑ x ∈ U', f x) + f x0 = _
    rw [← hunion, sum_union hdisj, ← himg, sum_image (fun u _ v _ h => hinj h)]
    have hsym_sum : (∑ x ∈ Half, f (1 - x)) = ∑ x ∈ Half, f x :=
      sum_congr rfl fun x _ => hf_sym x
    rw [hsym_sum]
    ring
  have hfx0_im : (f x0).im = 0 := by
    have hsq : f x0 = (chi4G p a x0) ^ 2 := by
      dsimp [f]; rw [hx0_fix, sq]
    rw [hsq]
    by_cases h0 : x0 = 0
    · have hc0 : chi4G p a x0 = 0 := by simp [chi4G, h0]
      rw [hc0]; rfl
    · rcases chi4G_isFourthUnit (a := a) h0 with h1 | hm1 | hi | hmi <;>
        [rw [h1]; rw [hm1]; rw [hi]; rw [hmi]] <;> decide
  have him_add : (f x0 + 2 * (∑ x ∈ Half, f x)).im =
      (f x0).im + 2 * (∑ x ∈ Half, f x).im := by
    change (f x0).im + (2 * (∑ x ∈ Half, f x).im + 0 * (∑ x ∈ Half, f x).re) = _
    ring
  rw [hsplit, him_add, hfx0_im]
  omega

/-- **Jacobi-Sum Square Identity (`jacobi4G_sq_eq_gen_sq`):**
    For every prime `p % 4 = 1` and generator `a ∈ ℤ[i]` with `a.re^2 + a.im^2 = p` and
    `a.im % 2 = 0`, `jacobi4G p a = a ∨ jacobi4G p a = -a`, and therefore `(jacobi4G p a)^2 = a^2`
    (proved without mod-`(2 + 2i)` congruence via `MarkXI.Orientation.split_dvd` and mod-2 parity). -/
theorem jacobi4G_sq_eq_gen_sq (hp4 : p % 4 = 1) {a : G}
    (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : a.im % 2 = 0) :
    (jacobi4G p a = a ∨ jacobi4G p a = -a) ∧ (jacobi4G p a) ^ 2 = a ^ 2 := by
  have hp : p.Prime := Fact.out
  obtain ⟨ha_odd, _, _⟩ := even_im_implies_odd_re_and_im_ne_zero hp4 ha_norm ha_even
  obtain ⟨htp, ha_zero, htp_ne⟩ := root_spec_even hp4 ha_norm ha_even
  let J := jacobi4G p a
  have hJ_zero : value J (root p a) = 0 := jacobi4G_atRoot_zero hp4 ha_norm ha_even
  obtain ⟨hJ_prod, hJ_norm⟩ := jacobi4G_norm_eq_p hp4 ha_norm ha_even
  have hdvd : (p : G) ∣ J * star a := by
    apply split_dvd htp_ne
    · rw [← atRoot_apply htp, map_mul, atRoot_apply, hJ_zero, zero_mul]
    · have hmt : (-root p a) ^ 2 = -1 := by rw [neg_sq, htp]
      rw [← atRoot_apply hmt, map_mul, atRoot_apply, atRoot_apply]
      have hstar_a : value (star a) (-root p a) = value a (root p a) := by
        change (a.re : ZMod p) + (-root p a) * ((-a.im : ℤ) : ZMod p) =
          (a.re : ZMod p) + root p a * (a.im : ZMod p)
        push_cast; ring
      rw [hstar_a, ha_zero, mul_zero]
  obtain ⟨u, hu⟩ := hdvd
  have ha_prod : a * star a = (p : G) := by
    rw [mul_star_eq_norm_cast a, ha_norm, Int.cast_natCast]
  have hpJ : (p : G) * J = (p : G) * (u * a) := by
    calc (p : G) * J = J * (a * star a) := by rw [ha_prod, mul_comm]
      _ = (J * star a) * a := by ring
      _ = ((p : G) * u) * a := by rw [hu]
      _ = (p : G) * (u * a) := by ring
  have hJ_ua : J = u * a := by
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hre : (p : ℤ) * J.re = (p : ℤ) * (u * a).re := by
      simpa using congrArg Zsqrtd.re hpJ
    have him : (p : ℤ) * J.im = (p : ℤ) * (u * a).im := by
      simpa using congrArg Zsqrtd.im hpJ
    exact Zsqrtd.ext (mul_left_cancel₀ hp0 hre) (mul_left_cancel₀ hp0 him)
  have hu_norm1 : u.re ^ 2 + u.im ^ 2 = 1 := by
    have hmul_norm : J.re ^ 2 + J.im ^ 2 = (u.re ^ 2 + u.im ^ 2) * (a.re ^ 2 + a.im ^ 2) := by
      rw [hJ_ua]
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
      ring
    rw [hJ_norm, ha_norm] at hmul_norm
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact mul_right_cancel₀ hp0 (by linarith)
  have hu_im0 : u.im = 0 := by
    have hJ_ev : J.im % 2 = 0 := jacobi4G_im_even hp4
    rw [hJ_ua] at hJ_ev
    simp only [Zsqrtd.im_mul] at hJ_ev
    by_contra hu_im_ne
    have him2_ge : (1 : ℤ) ≤ u.im ^ 2 := sq_pos_of_ne_zero hu_im_ne
    have hre2_nonneg : (0 : ℤ) ≤ u.re ^ 2 := sq_nonneg u.re
    have hu_re0 : u.re = 0 := by
      by_contra hre_ne
      have : (1 : ℤ) ≤ u.re ^ 2 := sq_pos_of_ne_zero hre_ne
      linarith
    have him_pm : u.im = 1 ∨ u.im = -1 := by
      rw [hu_re0] at hu_norm1
      have : u.im ^ 2 = 1 ^ 2 := by linarith
      exact sq_eq_sq_iff_eq_or_eq_neg.mp this
    rw [hu_re0, zero_mul, zero_add] at hJ_ev
    rcases him_pm with h1 | hm1
    · rw [h1, one_mul] at hJ_ev; exact ha_odd hJ_ev
    · rw [hm1, neg_one_mul] at hJ_ev; exact ha_odd (by omega)
  rw [hu_im0] at hu_norm1
  have hu_re_pm : u.re = 1 ∨ u.re = -1 := by
    have : u.re ^ 2 = 1 ^ 2 := by linarith
    exact sq_eq_sq_iff_eq_or_eq_neg.mp this
  rcases hu_re_pm with h1 | hm1
  · have hu1 : u = 1 := Zsqrtd.ext h1 hu_im0
    dsimp [J] at hJ_ua
    rw [hu1, one_mul] at hJ_ua
    exact ⟨Or.inl hJ_ua, by rw [hJ_ua]⟩
  · have hum1 : u = -1 := Zsqrtd.ext hm1 hu_im0
    dsimp [J] at hJ_ua
    rw [hum1, neg_one_mul] at hJ_ua
    exact ⟨Or.inr hJ_ua, by rw [hJ_ua, neg_sq]⟩

/-- **Universal Split-Prime Quartic Pair Law (`universal_quartic_pair_law`):**
    For **all** distinct split primes `p ≠ q` (`p % 4 = 1`, `q % 4 = 1`) and even-imaginary-part
    generators `a, b ∈ ℤ[i]` (`a.re^2 + a.im^2 = p`, `b.re^2 + b.im^2 = q`):
    `atRoot htq (chi4G p a (q : ZMod p)) * (p : ZMod q)^((q - 1) / 4) * value a (root q b)^((q - 1) / 2) = 1`. -/
theorem universal_quartic_pair_law {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) (hpq : p ≠ q)
    {a b : G} (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : a.im % 2 = 0)
    (hb_norm : b.re ^ 2 + b.im ^ 2 = q) (hb_even : b.im % 2 = 0) :
    let htq := (root_spec_even hq4 hb_norm hb_even).1
    atRoot htq (chi4G p a (q : ZMod p)) *
      (p : ZMod q) ^ ((q - 1) / 4) *
      (value a (root q b)) ^ ((q - 1) / 2) = 1 := by
  intro htq
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hJ2 : (jacobi4G p a) ^ 2 = a ^ 2 := (jacobi4G_sq_eq_gen_sq hp4 ha_norm ha_even).2
  have hg1_4 : (g1Elem p a) ^ 4 =
      ConvAlg.scalar (a ^ 2) * (ConvAlg.scalar (p : G) - unifElem p) := by
    calc (g1Elem p a) ^ 4
        = (g1Elem p a * g1Elem p a) * (g1Elem p a * g1Elem p a) := by ring
      _ = (ConvAlg.scalar (jacobi4G p a) * g2Elem p) *
            (ConvAlg.scalar (jacobi4G p a) * g2Elem p) := by rw [g1_sq_eq hp4 ha_norm ha_even]
      _ = ConvAlg.scalar ((jacobi4G p a) ^ 2) * (g2Elem p * g2Elem p) := by
            rw [sq, map_mul]; ring
      _ = ConvAlg.scalar (a ^ 2) * (ConvAlg.scalar (p : G) - unifElem p) := by
            rw [hJ2, g2_sq_eq hp4 ha_norm ha_even]
  have hg1_5 : (g1Elem p a) ^ 4 * g1Elem p a =
      ConvAlg.scalar ((p : G) * a ^ 2) * g1Elem p a := by
    rw [hg1_4, mul_assoc, sub_mul, unif_mul_g1 hp4 ha_norm ha_even, sub_zero,
        ← mul_assoc, ← map_mul, mul_comm (a ^ 2) (p : G)]
  have hg1_4m1 : ∀ m : ℕ, (g1Elem p a) ^ (4 * m + 1) =
      ConvAlg.scalar (((p : G) * a ^ 2) ^ m) * g1Elem p a := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 4 * (m + 1) + 1 = (4 * m + 1) + 4 by omega, pow_add, ih,
          show (ConvAlg.scalar (((p : G) * a ^ 2) ^ m) * g1Elem p a) * (g1Elem p a) ^ 4 =
            ConvAlg.scalar (((p : G) * a ^ 2) ^ m) * ((g1Elem p a) ^ 4 * g1Elem p a) by ring,
          hg1_5, ← mul_assoc, ← map_mul, ← pow_succ]
  have hexp_q : 4 * ((q - 1) / 4) + 1 = q := by omega
  have hg1_q_G : (g1Elem p a) ^ q =
      ConvAlg.scalar (((p : G) * a ^ 2) ^ ((q - 1) / 4)) * g1Elem p a := by
    have hg := hg1_4m1 ((q - 1) / 4)
    rwa [hexp_q] at hg
  let φq : G →+* ZMod q := atRoot htq
  let gq : ConvAlg p (ZMod q) := ConvAlg.map φq (g1Elem p a)
  have hrhs_1 : (gq ^ q).coeff 1 =
      (p : ZMod q) ^ ((q - 1) / 4) * (value a (root q b)) ^ ((q - 1) / 2) := by
    have hmap := congrArg (ConvAlg.map φq) hg1_q_G
    rw [map_pow, map_mul] at hmap
    have hc1 := congrFun (congrArg ConvAlg.coeff hmap) (1 : ZMod p)
    have hsc_map : ConvAlg.map φq (ConvAlg.scalar (p := p) (((p : G) * a ^ 2) ^ ((q - 1) / 4))) =
        ConvAlg.scalar (p := p) (φq (((p : G) * a ^ 2) ^ ((q - 1) / 4))) := by
      apply ConvAlg.ext; funext z
      change φq (if z = 0 then _ else 0) = if z = 0 then φq _ else 0
      by_cases hz : z = 0 <;> simp [hz]
    change (gq ^ q).coeff 1 = _ at hc1
    rw [hsc_map, ConvAlg.scalar_mul_coeff] at hc1
    have hgq1 : gq.coeff 1 = 1 := by
      change φq (chi4G p a 1) = 1
      rw [chi4G_one, map_one]
    rw [hgq1, mul_one, map_pow, map_mul, map_natCast, map_pow, mul_pow, ← pow_mul,
        show 2 * ((q - 1) / 4) = (q - 1) / 2 by omega, atRoot_apply] at hc1
    exact hc1
  have hlhs_1 : (gq ^ q).coeff 1 = φq (chi4G p a ((q : ZMod p)⁻¹)) := by
    have hq_nz_p : (q : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hp hq]
      exact hpq
    have : CharP (ConvAlg p (ZMod q)) q := ConvAlg.instCharP q
    conv_lhs => rw [ConvAlg.eq_sum_scalar_basis gq]
    rw [sum_pow_char]
    have hcoeff (F : ZMod p → ConvAlg p (ZMod q)) :
        (∑ x : ZMod p, F x).coeff 1 = ∑ x : ZMod p, (F x).coeff 1 := by
      let ev1 : ConvAlg p (ZMod q) →+ ZMod q :=
        { toFun := fun f => f.coeff 1, map_zero' := rfl, map_add' := fun _ _ => rfl }
      exact map_sum ev1 F univ
    rw [hcoeff]
    have hterm (x : ZMod p) :
        ((ConvAlg.scalar (gq.coeff x) * ConvAlg.basis x) ^ q).coeff 1 =
          if (1 : ZMod p) = (q : ZMod p) * x then φq (chi4G p a x) else 0 := by
      rw [mul_pow, ← map_pow, ConvAlg.basis_pow, ConvAlg.scalar_mul_coeff]
      have hpow_x : (gq.coeff x) ^ q = φq (chi4G p a x) := by
        change (φq (chi4G p a x)) ^ q = φq (chi4G p a x)
        rw [← map_pow, isFourthOrZero_pow_mod4 (chi4G_isFourthOrZero p a x) hq.pos hq4]
      rw [hpow_x]
      change φq (chi4G p a x) * (if (1 : ZMod p) = (q : ZMod p) * x then 1 else 0) = _
      by_cases h1x : (1 : ZMod p) = (q : ZMod p) * x <;> simp [h1x]
    simp_rw [hterm]
    rw [sum_eq_single ((q : ZMod p)⁻¹)
      (fun x _ hx => by
        have hnot : (1 : ZMod p) ≠ (q : ZMod p) * x := fun h => hx <| by
          calc x = (q : ZMod p)⁻¹ * ((q : ZMod p) * x) := by
                rw [← mul_assoc, inv_mul_cancel₀ hq_nz_p, one_mul]
            _ = (q : ZMod p)⁻¹ := by rw [← h, mul_one]
        simp [hnot])
      (fun h => (h (mem_univ _)).elim)]
    simp [mul_inv_cancel₀ hq_nz_p]
  have hq_nz_p : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hp hq]
    exact hpq
  have hinv_mul : φq (chi4G p a (q : ZMod p)) * φq (chi4G p a ((q : ZMod p)⁻¹)) = 1 := by
    rw [← map_mul, ← chi4G_mul hp4 ha_norm ha_even, mul_inv_cancel₀ hq_nz_p, chi4G_one, map_one]
  calc φq (chi4G p a (q : ZMod p)) * (p : ZMod q) ^ ((q - 1) / 4) *
        (value a (root q b)) ^ ((q - 1) / 2)
      = φq (chi4G p a (q : ZMod p)) *
          ((p : ZMod q) ^ ((q - 1) / 4) * (value a (root q b)) ^ ((q - 1) / 2)) := by ring
    _ = φq (chi4G p a (q : ZMod p)) * (gq ^ q).coeff 1 := by rw [← hrhs_1]
    _ = φq (chi4G p a (q : ZMod p)) * φq (chi4G p a ((q : ZMod p)⁻¹)) := by rw [hlhs_1]
    _ = 1 := hinv_mul

private theorem pm_one_eq_of_cast_zmod_q {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    {s₁ s₂ : ℤ} (h₁ : s₁ = 1 ∨ s₁ = -1) (h₂ : s₂ = 1 ∨ s₂ = -1)
    (heq : (s₁ : ZMod ℓ) = (s₂ : ZMod ℓ)) : s₁ = s₂ := by
  have h1m1 : (1 : ZMod ℓ) ≠ -1 := fun h => two_ne hℓ2 (by linear_combination h)
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · rfl
  · exfalso; apply h1m1; simpa using heq
  · exfalso; apply h1m1; simpa using heq.symm
  · rfl

/-- **Closed-Form Nonsquare Pair Law (`nonsquare_burde_pair_law`):**
    For **every** nonsquare pair of split primes `p ≠ q` (`p % 4 = 1`, `q % 4 = 1`,
    `(p : ZMod q)^((q - 1) / 2) = -1`) and even-imaginary-part generators `a, b ∈ ℤ[i]`,
    `unitSignZMod (value a (root q b)) = -(quarticRootSign p a q * quarticRootSign q b p)`. -/
theorem nonsquare_burde_pair_law {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) (hpq : p ≠ q)
    {a b : G} (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : a.im % 2 = 0)
    (hb_norm : b.re ^ 2 + b.im ^ 2 = q) (hb_even : b.im % 2 = 0)
    (hχ_pq : (p : ZMod q) ^ ((q - 1) / 2) = -1) :
    unitSignZMod (value a (root q b)) = -(quarticRootSign p a q * quarticRootSign q b p) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have hχ_qp : (q : ZMod p) ^ ((p - 1) / 2) = -1 :=
    (ShtarkiTwoLegExtensions.split_prime_quadratic_reciprocity_symmetry
      hp2 hq2 hpq (Or.inl hp4)).1.mp hχ_pq
  obtain ⟨hlp_pm, hlp_eq⟩ := quarticRootSign_spec hp4 ha_norm ha_even hχ_qp
  obtain ⟨hlq_pm, hlq_eq⟩ := quarticRootSign_spec hq4 hb_norm hb_even hχ_pq
  obtain ⟨htp, _, _⟩ := root_spec_even hp4 ha_norm ha_even
  obtain ⟨htq, _, _⟩ := root_spec_even hq4 hb_norm hb_even
  have hchi_qp : chi4G p a (q : ZMod p) = (quarticRootSign p a q : G) * ⟨0, 1⟩ := by
    have hrhs_4 : IsFourthOrZero ((quarticRootSign p a q : G) * ⟨0, 1⟩) := by
      rcases hlp_pm with h1 | hm1
      · right; right; right; left; rw [h1]; decide
      · right; right; right; right; rw [hm1]; decide
    apply atRoot_inj_on_fourthOrZero hp4 htp (chi4G_isFourthOrZero p a (q : ZMod p)) hrhs_4
    rw [atRoot_chi4G hp4 ha_norm ha_even, hlp_eq, map_mul, map_intCast, atRoot_apply]
    simp [value]
  have huniv := universal_quartic_pair_law hp4 hq4 hpq ha_norm ha_even hb_norm hb_even
  dsimp only at huniv
  rw [hchi_qp, map_mul, map_intCast, hlq_eq] at huniv
  have hat_i : atRoot htq (⟨0, 1⟩ : G) = root q b := by rw [atRoot_apply]; simp [value]
  rw [hat_i, ← unitSignZMod_cast_eq hq2 (value a (root q b))] at huniv
  have hva_nz : value a (root q b) ≠ 0 := by
    intro h0
    rw [h0] at huniv
    simp [unitSignZMod] at huniv
  have hm_pm := unitSignZMod_pm_one hva_nz
  have hprod_pm : -(quarticRootSign p a q * quarticRootSign q b p) = 1 ∨
      -(quarticRootSign p a q * quarticRootSign q b p) = -1 := by
    rcases hlp_pm with h1 | h1 <;> rcases hlq_pm with h2 | h2 <;> (rw [h1, h2]; decide)
  have hprod_sq : (-(quarticRootSign p a q * quarticRootSign q b p) : ZMod q) *
      (-(quarticRootSign p a q * quarticRootSign q b p) : ZMod q) = 1 := by
    have hcast_sq : ((-(quarticRootSign p a q * quarticRootSign q b p) : ℤ) : ZMod q) *
        ((-(quarticRootSign p a q * quarticRootSign q b p) : ℤ) : ZMod q) = 1 := by
      rcases hprod_pm with h1 | hm1
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    simpa using hcast_sq
  have hcast_eq : ((unitSignZMod (value a (root q b)) : ℤ) : ZMod q) =
      ((-(quarticRootSign p a q * quarticRootSign q b p) : ℤ) : ZMod q) := by
    have hstep : ((-(quarticRootSign p a q * quarticRootSign q b p) : ℤ) : ZMod q) *
        ((unitSignZMod (value a (root q b)) : ℤ) : ZMod q) = 1 := by
      calc ((-(quarticRootSign p a q * quarticRootSign q b p) : ℤ) : ZMod q) *
            ((unitSignZMod (value a (root q b)) : ℤ) : ZMod q)
          = ((quarticRootSign p a q : ZMod q) * root q b) *
              ((quarticRootSign q b p : ZMod q) * root q b) *
              ((unitSignZMod (value a (root q b)) : ℤ) : ZMod q) := by
            push_cast
            linear_combination -(quarticRootSign p a q : ZMod q) *
              (quarticRootSign q b p : ZMod q) *
              ((unitSignZMod (value a (root q b)) : ℤ) : ZMod q) * htq
        _ = 1 := huniv
    calc ((unitSignZMod (value a (root q b)) : ℤ) : ZMod q)
        = ((-(quarticRootSign p a q * quarticRootSign q b p) : ℤ) : ZMod q) *
            (((-(quarticRootSign p a q * quarticRootSign q b p) : ℤ) : ZMod q) *
              ((unitSignZMod (value a (root q b)) : ℤ) : ZMod q)) := by
          push_cast at hprod_sq ⊢
          calc ((unitSignZMod (value a (root q b)) : ℤ) : ZMod q)
              = 1 * ((unitSignZMod (value a (root q b)) : ℤ) : ZMod q) := (one_mul _).symm
            _ = _ := by rw [← hprod_sq]; ring
      _ = ((-(quarticRootSign p a q * quarticRootSign q b p) : ℤ) : ZMod q) := by
          rw [hstep, mul_one]
  exact pm_one_eq_of_cast_zmod_q hq2 hm_pm hprod_pm hcast_eq

theorem quarticRat_spec_of_sq {x : ℤ} {r : ℕ} [Fact r.Prime] (hr4 : r % 4 = 1)
    (hx_sq : (x : ZMod r) ^ ((r - 1) / 2) = 1) :
    (quarticRat x r = 1 ∨ quarticRat x r = -1) ∧
    (x : ZMod r) ^ ((r - 1) / 4) = (quarticRat x r : ZMod r) := by
  have hr5 : 5 ≤ r := by have := (Fact.out : r.Prime).two_le; omega
  have hx_nz : (x : ZMod r) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : (r - 1) / 2 ≠ 0)] at hx_sq
    exact one_ne_zero hx_sq.symm
  have hu2 : ((x : ZMod r) ^ ((r - 1) / 4)) ^ 2 = 1 ^ 2 := by
    rw [← pow_mul, show ((r - 1) / 4) * 2 = (r - 1) / 2 by omega, hx_sq, one_pow]
  unfold quarticRat
  simp only [hx_nz, ↓reduceIte]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu2 with h1 | hm1
  · simp [h1]
  · have h1m1 : (-1 : ZMod r) ≠ 1 := fun h =>
      two_ne (by omega : r ≠ 2) (by linear_combination -h)
    simp [hm1, h1m1]

/-- **Burde (1969) Rational Quartic Reciprocity on Square Edges:**
    Whenever `p ≠ q` (`p % 4 = 1`, `q % 4 = 1`) satisfy `(p : ZMod q)^((q - 1) / 2) = 1` and
    `a, b ∈ ℤ[i]` are even-imaginary-part generators (`a.re^2 + a.im^2 = p`, `b.re^2 + b.im^2 = q`),
    `quarticRat p q * quarticRat q p = unitSignZMod (value a (root q b)) = legendreInt q (dotInt a b)`. -/
theorem burde_rational_quartic_reciprocity_square_edge {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) (hpq : p ≠ q)
    {a b : G} (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : a.im % 2 = 0)
    (hb_norm : b.re ^ 2 + b.im ^ 2 = q) (hb_even : b.im % 2 = 0)
    (hχ_pq : (p : ZMod q) ^ ((q - 1) / 2) = 1) :
    quarticRat (p : ℤ) q * quarticRat (q : ℤ) p = unitSignZMod (value a (root q b)) ∧
    quarticRat (p : ℤ) q * quarticRat (q : ℤ) p = legendreInt q (dotInt a b) := by
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have hχ_qp : (q : ZMod p) ^ ((p - 1) / 2) = 1 :=
    (ShtarkiTwoLegExtensions.split_prime_quadratic_reciprocity_symmetry
      hp2 hq2 hpq (Or.inl hp4)).2.mp hχ_pq
  have hχ_qp_int : (((q : ℤ) : ZMod p)) ^ ((p - 1) / 2) = 1 := by simpa using hχ_qp
  have hχ_pq_int : (((p : ℤ) : ZMod q)) ^ ((q - 1) / 2) = 1 := by simpa using hχ_pq
  obtain ⟨hqp_pm, hqp_eq⟩ := quarticRat_spec_of_sq hp4 hχ_qp_int
  obtain ⟨hpq_pm, hpq_eq⟩ := quarticRat_spec_of_sq hq4 hχ_pq_int
  obtain ⟨htp, _, _⟩ := root_spec_even hp4 ha_norm ha_even
  have hchi_qp : chi4G p a (q : ZMod p) = (quarticRat (q : ℤ) p : G) := by
    have hrhs_4 : IsFourthOrZero (quarticRat (q : ℤ) p : G) := by
      rcases hqp_pm with h1 | hm1
      · right; left; rw [h1]; rfl
      · right; right; left; rw [hm1]; rfl
    apply atRoot_inj_on_fourthOrZero hp4 htp (chi4G_isFourthOrZero p a (q : ZMod p)) hrhs_4
    rw [atRoot_chi4G hp4 ha_norm ha_even, map_intCast]
    simpa using hqp_eq
  have huniv := universal_quartic_pair_law hp4 hq4 hpq ha_norm ha_even hb_norm hb_even
  dsimp only at huniv
  rw [hchi_qp, map_intCast, show (p : ZMod q) ^ ((q - 1) / 4) = (quarticRat (p : ℤ) q : ZMod q)
    by simpa using hpq_eq, ← unitSignZMod_cast_eq hq2 (value a (root q b))] at huniv
  have hrec := even_im_gaussian_quadratic_reciprocity hp4 hq4 hpq ha_norm ha_even hb_norm hb_even
  have hva_nz : value a (root q b) ≠ 0 := by
    intro h0; rw [h0] at huniv; simp [unitSignZMod] at huniv
  have hm_pm := unitSignZMod_pm_one hva_nz
  have hprod_pm : quarticRat (p : ℤ) q * quarticRat (q : ℤ) p = 1 ∨
      quarticRat (p : ℤ) q * quarticRat (q : ℤ) p = -1 := by
    rcases hpq_pm with h1 | h1 <;> rcases hqp_pm with h2 | h2 <;> (rw [h1, h2]; decide)
  have hm_sq : ((unitSignZMod (value a (root q b)) : ℤ) : ZMod q) *
      ((unitSignZMod (value a (root q b)) : ℤ) : ZMod q) = 1 := by
    rcases hm_pm with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  have heq : quarticRat (p : ℤ) q * quarticRat (q : ℤ) p = unitSignZMod (value a (root q b)) := by
    apply pm_one_eq_of_cast_zmod_q hq2 hprod_pm hm_pm
    calc ((quarticRat (p : ℤ) q * quarticRat (q : ℤ) p : ℤ) : ZMod q)
        = (((quarticRat (q : ℤ) p : ZMod q) * (quarticRat (p : ℤ) q : ZMod q) *
            ((unitSignZMod (value a (root q b)) : ℤ) : ZMod q))) *
            ((unitSignZMod (value a (root q b)) : ℤ) : ZMod q) := by
          push_cast
          calc (quarticRat (p : ℤ) q : ZMod q) * (quarticRat (q : ℤ) p : ZMod q)
              = (quarticRat (p : ℤ) q : ZMod q) * (quarticRat (q : ℤ) p : ZMod q) * 1 :=
                  (mul_one _).symm
            _ = _ := by rw [← hm_sq]; ring
      _ = ((unitSignZMod (value a (root q b)) : ℤ) : ZMod q) := by rw [huniv, one_mul]
  exact ⟨heq, heq.trans hrec.1⟩

end GaussJacobiEngine

/-! ## Section 3: Closed-Form Arbitrary `k`-Cycle & Triangle Rational Quartic Holonomy -/

private theorem vertex_quartic_regroup {r p_prev p_next : ℕ} [Fact r.Prime]
    (hr4 : r % 4 = 1)
    {c : G} (hc_norm : c.re ^ 2 + c.im ^ 2 = r) (hc_even : c.im % 2 = 0)
    (hχ1 : (p_prev : ZMod r) ^ ((r - 1) / 2) = -1)
    (hχ2 : (p_next : ZMod r) ^ ((r - 1) / 2) = -1) :
    -(quarticRootSign r c p_prev * quarticRootSign r c p_next) =
      quarticRat ((p_prev * p_next : ℕ) : ℤ) r := by
  have hr2 : r ≠ 2 := by omega
  obtain ⟨h1_pm, h1_eq⟩ := quarticRootSign_spec hr4 hc_norm hc_even hχ1
  obtain ⟨h2_pm, h2_eq⟩ := quarticRootSign_spec hr4 hc_norm hc_even hχ2
  obtain ⟨htr, _, _⟩ := root_spec_even hr4 hc_norm hc_even
  have hprod_sq : (((p_prev * p_next : ℕ) : ℤ) : ZMod r) ^ ((r - 1) / 2) = 1 := by
    rw [Int.cast_natCast, Nat.cast_mul, mul_pow, hχ1, hχ2]
    ring
  obtain ⟨hq_pm, hq_eq⟩ := quarticRat_spec_of_sq hr4 hprod_sq
  have hlhs_pm : -(quarticRootSign r c p_prev * quarticRootSign r c p_next) = 1 ∨
      -(quarticRootSign r c p_prev * quarticRootSign r c p_next) = -1 := by
    rcases h1_pm with a1 | a1 <;> rcases h2_pm with a2 | a2 <;> (rw [a1, a2]; decide)
  apply pm_one_eq_of_cast_zmod_q hr2 hlhs_pm hq_pm
  rw [← hq_eq, Int.cast_natCast, Nat.cast_mul, mul_pow, h1_eq, h2_eq]
  push_cast
  linear_combination -(quarticRootSign r c p_prev : ZMod r) *
    (quarticRootSign r c p_next : ZMod r) * htr

/-- **Closed-Form Arbitrary `k`-Cycle Rational Quartic Holonomy Theorem (`CHARLIE` Module 29 &
    `DELTA` Hub C — `arbitrary_cycle_rational_quartic_holonomy`):**
    For **every** closed nonsquare cycle `P : ZMod (n + 1) → ℕ` of split primes (`P i % 4 = 1`,
    `P i ≠ P (i + 1)`, `(P i : ZMod (P (i + 1)))^((P (i + 1) - 1) / 2) = -1`) and even-`im`
    Gaussian generators `gen : ZMod (n + 1) → ℤ[i]`, the product of the quadratic place-matching
    signs around the cycle equals the cyclic product of one rational quartic residue symbol per
    vertex:
    `∏ i, unitSignZMod (value (gen i) (root (P (i + 1)) (gen (i + 1)))) =
     ∏ i, quarticRat (P (i - 1) * P (i + 1)) (P i)`. -/
theorem arbitrary_cycle_rational_quartic_holonomy {n : ℕ}
    (P : ZMod (n + 1) → ℕ) [∀ i, Fact (P i).Prime]
    (gen : ZMod (n + 1) → G)
    (hmod4 : ∀ i, P i % 4 = 1)
    (hne : ∀ i, P i ≠ P (i + 1))
    (hnorm : ∀ i, (gen i).re ^ 2 + (gen i).im ^ 2 = P i)
    (heven : ∀ i, (gen i).im % 2 = 0)
    (hnonsq : ∀ i, (P i : ZMod (P (i + 1))) ^ ((P (i + 1) - 1) / 2) = -1) :
    (∏ i : ZMod (n + 1),
      unitSignZMod (value (gen i) (root (P (i + 1)) (gen (i + 1))))) =
    ∏ i : ZMod (n + 1),
      quarticRat ((P (i - 1) * P (i + 1) : ℕ) : ℤ) (P i) := by
  have hedge (i : ZMod (n + 1)) :
      unitSignZMod (value (gen i) (root (P (i + 1)) (gen (i + 1)))) =
        (-1 : ℤ) * quarticRootSign (P i) (gen i) (P (i + 1)) *
          quarticRootSign (P (i + 1)) (gen (i + 1)) (P i) := by
    rw [nonsquare_burde_pair_law (hmod4 i) (hmod4 (i + 1)) (hne i)
      (hnorm i) (heven i) (hnorm (i + 1)) (heven (i + 1)) (hnonsq i)]
    ring
  simp_rw [hedge]
  rw [prod_mul_distrib, prod_mul_distrib]
  have hshift : (∏ i : ZMod (n + 1), quarticRootSign (P (i + 1)) (gen (i + 1)) (P i)) =
      ∏ i : ZMod (n + 1), quarticRootSign (P i) (gen i) (P (i - 1)) := by
    refine Fintype.prod_equiv (Equiv.addRight (1 : ZMod (n + 1))) _ _ fun i => ?_
    change _ = quarticRootSign (P (i + 1)) (gen (i + 1)) (P (i + 1 - 1))
    rw [add_sub_cancel_right]
  rw [hshift, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hχ_prev : (P (i - 1) : ZMod (P i)) ^ ((P i - 1) / 2) = -1 := by
    have h := hnonsq (i - 1)
    rwa [sub_add_cancel] at h
  have hχ_next : (P (i + 1) : ZMod (P i)) ^ ((P i - 1) / 2) = -1 := by
    have hp2 : P i ≠ 2 := by have := hmod4 i; omega
    have hq2 : P (i + 1) ≠ 2 := by have := hmod4 (i + 1); omega
    exact (ShtarkiTwoLegExtensions.split_prime_quadratic_reciprocity_symmetry
      hp2 hq2 (hne i) (Or.inl (hmod4 i))).1.mp (hnonsq i)
  have hv := vertex_quartic_regroup (hmod4 i) (hnorm i) (heven i) hχ_prev hχ_next
  rw [← hv]
  ring

/-- **Closed-Form `DELTA` Rational Quartic Triangle Holonomy Theorem (`triangle_rational_quartic_holonomy`):**
    Specializing `arbitrary_cycle_rational_quartic_holonomy` to `3`-cycles (`ZMod 3`), for **every**
    pairwise-nonsquare triple of distinct split primes `(p, q, r)` (`p % 4 = 1`, `q % 4 = 1`,
    `r % 4 = 1`) and even-`im` Gaussian generators `(a, b, c)`:
    `m(p, q) * m(q, r) * m(p, r) = ((p * q) / r)₄ * ((q * r) / p)₄ * ((p * r) / q)₄`. -/
theorem triangle_rational_quartic_holonomy {p q r : ℕ}
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) (hr4 : r % 4 = 1)
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r)
    {a b c : G}
    (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : a.im % 2 = 0)
    (hb_norm : b.re ^ 2 + b.im ^ 2 = q) (hb_even : b.im % 2 = 0)
    (hc_norm : c.re ^ 2 + c.im ^ 2 = r) (hc_even : c.im % 2 = 0)
    (hχ_pq : (p : ZMod q) ^ ((q - 1) / 2) = -1)
    (hχ_qr : (q : ZMod r) ^ ((r - 1) / 2) = -1)
    (hχ_rp : (r : ZMod p) ^ ((p - 1) / 2) = -1) :
    unitSignZMod (value a (root q b)) *
      unitSignZMod (value b (root r c)) *
      unitSignZMod (value a (root r c)) =
      quarticRat ((p * q : ℕ) : ℤ) r *
        quarticRat ((q * r : ℕ) : ℤ) p *
        quarticRat ((p * r : ℕ) : ℤ) q := by
  let P : ZMod 3 → ℕ := ![p, q, r]
  let gen : ZMod 3 → G := ![a, b, c]
  have instP : ∀ i : ZMod 3, Fact (P i).Prime := by
    intro i
    fin_cases i
    · dsimp [P]; infer_instance
    · dsimp [P]; infer_instance
    · dsimp [P]; infer_instance
  have hcyc := arbitrary_cycle_rational_quartic_holonomy (n := 2) P gen
    (fun i => by fin_cases i <;> [exact hp4; exact hq4; exact hr4])
    (fun i => by fin_cases i <;> [exact hpq; exact hqr; exact hpr.symm])
    (fun i => by fin_cases i <;> [exact ha_norm; exact hb_norm; exact hc_norm])
    (fun i => by fin_cases i <;> [exact ha_even; exact hb_even; exact hc_even])
    (fun i => by fin_cases i <;> [exact hχ_pq; exact hχ_qr; exact hχ_rp])
  have hsym_rp : unitSignZMod (value c (root p a)) = unitSignZMod (value a (root r c)) :=
    (even_im_gaussian_quadratic_reciprocity hr4 hp4 hpr.symm hc_norm hc_even ha_norm ha_even).2.2.2.1
  have hlhs : (∏ i : ZMod 3, unitSignZMod (value (gen i) (root (P (i + 1)) (gen (i + 1))))) =
      unitSignZMod (value a (root q b)) *
        unitSignZMod (value b (root r c)) *
        unitSignZMod (value c (root p a)) :=
    Fin.prod_univ_three _
  have hrhs : (∏ i : ZMod 3, quarticRat ((P (i - 1) * P (i + 1) : ℕ) : ℤ) (P i)) =
      quarticRat ((r * q : ℕ) : ℤ) p *
        quarticRat ((p * r : ℕ) : ℤ) q *
        quarticRat ((q * p : ℕ) : ℤ) r :=
    Fin.prod_univ_three _
  rw [hlhs, hsym_rp, hrhs, Nat.mul_comm r q, Nat.mul_comm q p] at hcyc
  linarith [show quarticRat ((q * r : ℕ) : ℤ) p * quarticRat ((p * r : ℕ) : ℤ) q *
      quarticRat ((p * q : ℕ) : ℤ) r =
    quarticRat ((p * q : ℕ) : ℤ) r * quarticRat ((q * r : ℕ) : ℤ) p *
      quarticRat ((p * r : ℕ) : ℤ) q by ring]

/-! ## Section 4: Concrete Triangle, Mod-8 Independence, & Chordless 4-Cycle Regressions -/

def g73 : G := ⟨-3, 8⟩
def g97 : G := ⟨9, 4⟩

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance : Fact (Nat.Prime 37) := ⟨by decide⟩
local instance : Fact (Nat.Prime 41) := ⟨by decide⟩
local instance : Fact (Nat.Prime 73) := ⟨by decide⟩
local instance : Fact (Nat.Prime 97) := ⟨by decide⟩

/-- **Concrete Triangle Regressions & Mod-8 Independence (`{5, 13, 37}`, `{5, 13, 73}`, `{5, 13, 97}`):**
    - `{5, 13, 37}`: `(65/37)₄ * (481/5)₄ * (185/13)₄ = (-1) * 1 * 1 = -1`;
    - `{5, 13, 73}` (`mod 8 = (5, 5, 1)`): `(65/73)₄ * (949/5)₄ * (365/13)₄ = (-1) * 1 * 1 = -1`;
    - `{5, 13, 97}` (identical `mod 8 = (5, 5, 1)`): `(65/97)₄ * (1261/5)₄ * (485/13)₄ = (-1) * 1 * (-1) = +1`,
      proving that `(p mod 8, q mod 8, r mod 8)` does **not** determine the triangle holonomy `c(p, q, r)`. -/
theorem triangle_witnesses_37_73_97_and_mod8_independence :
    (quarticRat 65 37 = -1 ∧ quarticRat 481 5 = 1 ∧ quarticRat 185 13 = 1 ∧
      quarticRat 65 37 * quarticRat 481 5 * quarticRat 185 13 = -1) ∧
    ((5 % 8, 13 % 8, 73 % 8) = (5 % 8, 13 % 8, 97 % 8)) ∧
    ((5 : ZMod 13) ^ 6 = -1 ∧ (13 : ZMod 73) ^ 36 = -1 ∧ (73 : ZMod 5) ^ 2 = -1 ∧
      quarticRat (5 * 13) 73 * quarticRat (13 * 73) 5 * quarticRat (5 * 73) 13 = -1) ∧
    ((5 : ZMod 13) ^ 6 = -1 ∧ (13 : ZMod 97) ^ 48 = -1 ∧ (97 : ZMod 5) ^ 2 = -1 ∧
      quarticRat (5 * 13) 97 * quarticRat (13 * 97) 5 * quarticRat (5 * 97) 13 = 1) := by
  decide

/-- **`CHARLIE` Chordless 4-Cycle Holonomy Regression (`5 → 13 → 41 → 17 → 5`):**
    1. All four cycle edges `(5, 13)`, `(13, 41)`, `(41, 17)`, `(17, 5)` are quadratic nonsquares;
    2. **Both** diagonals `(5, 41)` and `(13, 17)` are quadratic squares (`+1`), so the induced
       nonsquare subgraph on `{5, 13, 41, 17}` contains **zero triangles** (a chordless 4-cycle);
    3. Both the direct product of the four Gaussian quadratic matching signs `[+1, +1, +1, -1]`
       and the cyclic product of the four rational vertex quartic symbols
       `[(17*13/5)₄, (5*41/13)₄, (13*17/41)₄, (41*5/17)₄] = [+1, -1, +1, +1]` equal **`-1`**,
       proving why a triangle-only test is insufficient on the incomplete nonsquare prime graph. -/
theorem chordless_four_cycle_5_13_41_17_holonomy :
    ((5 : ZMod 13) ^ 6 = -1 ∧ (13 : ZMod 41) ^ 20 = -1 ∧
      (41 : ZMod 17) ^ 8 = -1 ∧ (17 : ZMod 5) ^ 2 = -1) ∧
    ((5 : ZMod 41) ^ 20 = 1 ∧ (13 : ZMod 17) ^ 8 = 1) ∧
    (quarticRat (17 * 13) 5 = 1 ∧ quarticRat (5 * 41) 13 = -1 ∧
      quarticRat (13 * 17) 41 = 1 ∧ quarticRat (41 * 5) 17 = 1 ∧
      quarticRat (17 * 13) 5 * quarticRat (5 * 41) 13 *
        quarticRat (13 * 17) 41 * quarticRat (41 * 5) 17 = -1) ∧
    (unitSignZMod (value ShtarkiTwoLegExtensions.g5 (5 : ZMod 13)) = 1 ∧
      unitSignZMod (value ShtarkiTwoLegExtensions.g13 (9 : ZMod 41)) = 1 ∧
      unitSignZMod (value ShtarkiGaussianQuadraticReciprocity.g41 (4 : ZMod 17)) = 1 ∧
      unitSignZMod (value ShtarkiTwoLegExtensions.g17 (3 : ZMod 5)) = -1) := by
  decide

/-! ## Section 5: Compounding Cycle-Space Certificate, Two-Sheeted Relay, & Cube Comparison -/

/-- Sign `±1` encoding of `Bool` (`true ↦ 1`, `false ↦ -1`). -/
def boolSign (b : Bool) : ℤ := if b then 1 else -1

/-- Product of edge signs along a walk `u :: v :: rest` starting from `u` and ending at `last`. -/
def walkSign {V : Type*} (m : V → V → ℤ) : V → List V → ℤ
  | _, [] => 1
  | u, v :: rest => m u v * walkSign m v rest

/-- Single-hop transition on the 2-sheeted orientation double cover `V × Bool`. -/
def relayStep {V : Type*} (m : V → V → ℤ) (u v : V) (sheet : Bool) : Bool :=
  if m u v = 1 then sheet else !sheet

/-- Multi-hop orientation relay along a walk `u :: rest`. -/
def relayWalk {V : Type*} (m : V → V → ℤ) : V → List V → Bool → Bool
  | _, [], sheet => sheet
  | u, v :: rest, sheet => relayWalk m v rest (relayStep m u v sheet)

theorem walkSign_append {V : Type*} (m : V → V → ℤ) :
    ∀ (L₁ L₂ : List V) (u : V),
      walkSign m u (L₁ ++ L₂) = walkSign m u L₁ * walkSign m (L₁.getLastD u) L₂
  | [], L₂, u => by simp [walkSign]
  | v :: rest, L₂, u => by
    have hlast : (v :: rest).getLastD u = rest.getLastD v := by
      cases rest <;> rfl
    simp only [List.cons_append, walkSign, walkSign_append m rest L₂ v, hlast]
    ring

theorem relayWalk_append {V : Type*} (m : V → V → ℤ) :
    ∀ (L₁ L₂ : List V) (u : V) (sheet : Bool),
      relayWalk m u (L₁ ++ L₂) sheet =
        relayWalk m (L₁.getLastD u) L₂ (relayWalk m u L₁ sheet)
  | [], L₂, u, sheet => rfl
  | v :: rest, L₂, u, sheet => by
    have hlast : (v :: rest).getLastD u = rest.getLastD v := by
      cases rest <;> rfl
    simp only [List.cons_append, relayWalk, relayWalk_append m rest L₂ v, hlast]

theorem boolSign_relayWalk {V : Type*} (m : V → V → ℤ) :
    ∀ (L : List V) (u : V) (sheet : Bool),
      (∀ a b : V, m a b = 1 ∨ m a b = -1) →
      boolSign (relayWalk m u L sheet) = boolSign sheet * walkSign m u L
  | [], u, sheet, _ => by simp [relayWalk, walkSign]
  | v :: rest, u, sheet, hpm => by
    simp only [relayWalk, walkSign]
    rw [boolSign_relayWalk m rest v _ hpm]
    have hstep : boolSign (relayStep m u v sheet) = boolSign sheet * m u v := by
      rcases hpm u v with h1 | hm1
      · cases sheet <;> simp [relayStep, boolSign, h1]
      · cases sheet <;> simp [relayStep, boolSign, hm1]
    rw [hstep]
    ring

/-- Predicate asserting that the walk starting at `u` and visiting `L` traverses only edges of `E`. -/
def walkInGraph {V : Type*} (E : V → V → Prop) : V → List V → Prop
  | _, [] => True
  | u, v :: rest => E u v ∧ walkInGraph E v rest

/-- **`CHARLIE` Module 30A — Sparse-Graph Closed-Walk Negative Holonomy Refutes Global Single-Sheet Section:**
    On **any** sparse or complete graph `(V, E)` (including incomplete subgraphs and chordless
    cycles with zero triangles), if an `E`-walk `L` from `u₀` back to `u₀` (`walkInGraph E u₀ L`,
    `L.getLastD u₀ = u₀`) has `walkSign m u₀ L = -1`, then **no** global orientation section
    `σ : V → Bool` satisfies `m a b = boolSign (σ a) * boolSign (σ b)` across the graph edges `E a b`. -/
theorem closed_walk_neg_holonomy_refutes_global_section {V : Type*}
    (E : V → V → Prop) (m : V → V → ℤ)
    (u₀ : V) (L : List V) (hwalk : walkInGraph E u₀ L) (hclosed : L.getLastD u₀ = u₀)
    (hneg : walkSign m u₀ L = -1) :
    ¬ ∃ σ : V → Bool, ∀ (a b : V), E a b → m a b = boolSign (σ a) * boolSign (σ b) := by
  rintro ⟨σ, hσ⟩
  have htele : ∀ (W : List V) (u : V), walkInGraph E u W →
      walkSign m u W = boolSign (σ u) * boolSign (σ (W.getLastD u)) := by
    intro W
    induction W with
    | nil =>
      intro u _
      rcases Bool.eq_false_or_eq_true (σ u) with h | h <;> simp [walkSign, boolSign, h]
    | cons v rest ih =>
      intro u hw
      have hlast : (v :: rest).getLastD u = rest.getLastD v := by
        cases rest <;> rfl
      have hsq : boolSign (σ v) * boolSign (σ v) = 1 := by
        rcases Bool.eq_false_or_eq_true (σ v) with h | h <;> simp [boolSign, h]
      simp only [walkSign, hσ u v hw.1, ih v hw.2, hlast]
      calc (boolSign (σ u) * boolSign (σ v)) * (boolSign (σ v) * boolSign (σ (rest.getLastD v)))
          = boolSign (σ u) * (boolSign (σ v) * boolSign (σ v)) *
              boolSign (σ (rest.getLastD v)) := by ring
        _ = boolSign (σ u) * boolSign (σ (rest.getLastD v)) := by rw [hsq, mul_one]
  have h1 := htele L u₀ hwalk
  rw [hclosed, hneg] at h1
  rcases Bool.eq_false_or_eq_true (σ u₀) with h | h <;> simp [boolSign, h] at h1

/-- **`CHARLIE` Module 30B — Global Orientation Uniqueness Up to Global Conjugation:**
    On any connected graph `(V, E)` (connected to a base vertex `u₀` via `E`-walks), if a
    consistent global orientation `σ₁ : V → Bool` exists for `m`, then **every** consistent global
    orientation `σ₂ : V → Bool` equals either `σ₁` everywhere or `fun v => !(σ₁ v)` everywhere
    (at most two global sections, differing by global conjugation). -/
theorem global_orientation_unique_up_to_conjugation {V : Type*}
    (E : V → V → Prop) (m : V → V → ℤ) (u₀ : V)
    (hconn : ∀ v : V, Relation.ReflTransGen E u₀ v)
    {σ₁ σ₂ : V → Bool}
    (h₁ : ∀ a b, E a b → m a b = boolSign (σ₁ a) * boolSign (σ₁ b))
    (h₂ : ∀ a b, E a b → m a b = boolSign (σ₂ a) * boolSign (σ₂ b)) :
    (∀ v : V, σ₂ v = σ₁ v) ∨ (∀ v : V, σ₂ v = !(σ₁ v)) := by
  have hstep_bool (x1 y1 x2 y2 : Bool)
      (heq : boolSign x1 * boolSign y1 = boolSign x2 * boolSign y2) :
      (x2 == x1) = (y2 == y1) := by
    cases x1 <;> cases y1 <;> cases x2 <;> cases y2 <;> revert heq <;> decide
  have hneg_bool (x1 x2 : Bool) (h : (x2 == x1) = false) : x2 = !x1 := by
    cases x1 <;> cases x2 <;> revert h <;> decide
  have hedge_ratio : ∀ a b, E a b →
      (σ₂ a == σ₁ a) = (σ₂ b == σ₁ b) :=
    fun a b hab => hstep_bool _ _ _ _ ((h₁ a b hab).symm.trans (h₂ a b hab))
  have hconst : ∀ v : V, (σ₂ v == σ₁ v) = (σ₂ u₀ == σ₁ u₀) := by
    intro v
    induction hconn v with
    | refl => rfl
    | tail _ hab ih => exact (hedge_ratio _ _ hab).symm.trans ih
  by_cases h0 : σ₂ u₀ = σ₁ u₀
  · left
    intro v
    have hv := hconst v
    rw [h0, beq_self_eq_true] at hv
    exact eq_of_beq hv
  · right
    intro v
    have hv := hconst v
    rw [beq_eq_false_iff_ne.mpr h0] at hv
    exact hneg_bool (σ₁ v) (σ₂ v) hv

/-- **Anchor Star Coboundary Alters Matching Rather Than Repairing `m` (`CHARLIE` Scope Note):**
    Choosing `p₀ = 5` as an anchor on `{5, 13, 37}` and defining `m_anchor(13, 37) := m(5, 13) * m(5, 37)`
    produces `(+1) * (-1) = -1 ≠ +1 = m(13, 37)` — silently replacing the quadratic matching on
    `13 ↔ 37` with the opposite conjugate rather than repairing `m`. -/
theorem anchor_coboundary_alters_matching_5_13_37 :
    let m_5_13 := unitSignZMod (value ShtarkiTwoLegExtensions.g5 (5 : ZMod 13))
    let m_5_37 := unitSignZMod (value ShtarkiTwoLegExtensions.g5 (31 : ZMod 37))
    let m_13_37 := unitSignZMod (value ShtarkiTwoLegExtensions.g13 (31 : ZMod 37))
    m_5_13 = 1 ∧ m_5_37 = -1 ∧ m_13_37 = 1 ∧ m_5_13 * m_5_37 ≠ m_13_37 := by
  decide

/-- **`CHARLIE` Module 31 — Two-Sheeted Orientation Relay Loop-Flip & Double-Traversal Theorem:**
    For any `±1`-valued edge matching `m` and closed route `L` from `u₀` back to `u₀` (`L.getLastD u₀ = u₀`):
    1. If `walkSign m u₀ L = -1`, one traversal around `L` **flips the sheet** (`!sheet`);
    2. **Two** traversals (`L ++ L`) **always restore the original sheet** (`sheet`), regardless of
       whether `walkSign m u₀ L` is `+1` or `-1`. -/
theorem two_sheeted_relay_loop_flip_and_double_restore {V : Type*} (m : V → V → ℤ)
    (hpm : ∀ a b : V, m a b = 1 ∨ m a b = -1)
    (u₀ : V) (L : List V) (hclosed : L.getLastD u₀ = u₀) (sheet : Bool) :
    (walkSign m u₀ L = -1 → relayWalk m u₀ L sheet = !sheet) ∧
    relayWalk m u₀ (L ++ L) sheet = sheet := by
  have hbs_inj {b₁ b₂ : Bool} (h : boolSign b₁ = boolSign b₂) : b₁ = b₂ := by
    cases b₁ <;> cases b₂ <;> simp [boolSign] at h ⊢
  refine ⟨?_, ?_⟩
  · intro hneg
    apply hbs_inj
    rw [boolSign_relayWalk m L u₀ sheet hpm, hneg]
    cases sheet <;> simp [boolSign]
  · apply hbs_inj
    rw [relayWalk_append, hclosed,
        boolSign_relayWalk m L u₀ _ hpm, boolSign_relayWalk m L u₀ sheet hpm]
    have hloop_pm : walkSign m u₀ L = 1 ∨ walkSign m u₀ L = -1 := by
      have hb := boolSign_relayWalk m L u₀ true hpm
      simp only [boolSign, ↓reduceIte, one_mul] at hb
      cases h : relayWalk m u₀ L true
      · rw [h] at hb; exact Or.inr hb.symm
      · rw [h] at hb; exact Or.inl hb.symm
    rcases hloop_pm with h1 | hm1
    · rw [h1]; ring
    · rw [hm1]; ring

/-- **`CHARLIE` Module 32 — Witt-Cube Commuting-Frobenius vs. Negative-Holonomy Relay Obstruction:**
    Suppose `T₁₂ : X₁ → X₂`, `T₂₃ : X₂ → X₃`, `T₁₃ : X₁ → X₃` are transition maps satisfying
    commuting triangle composition `∀ x, T₂₃ (T₁₂ x) = T₁₃ x` (as satisfied by the 3-prime cube's
    commuting truncated Frobenius maps in `ShtarkiThreePrimeBigWittCube.cube_frobenius_commute`),
    while `m : Fin 3 → Fin 3 → ℤ` has negative triangle holonomy `m 0 1 * m 1 2 * m 0 2 = -1`
    (as on `{5, 13, 37}`). Then **no** comparison `Φ : (i : Fin 3) → Bool → Xᵢ` can simultaneously:
    1. Intertwine the orientation relay along `(0 → 1)`, `(1 → 2)`, and `(0 → 2)`, AND
    2. Distinguish opposite conjugate orientations at vertex `2` (`Φ 2 true ≠ Φ 2 false`). -/
theorem witt_cube_commuting_frobenius_relay_incompatibility
    {X : Fin 3 → Type*}
    (T01 : X 0 → X 1) (T12 : X 1 → X 2) (T02 : X 0 → X 2)
    (hcomm : ∀ x : X 0, T12 (T01 x) = T02 x)
    (m : Fin 3 → Fin 3 → ℤ)
    (hpm : ∀ i j, m i j = 1 ∨ m i j = -1)
    (hneg : m 0 1 * m 1 2 * m 0 2 = -1)
    (Φ : (i : Fin 3) → Bool → X i)
    (h01 : ∀ s, Φ 1 (relayStep m 0 1 s) = T01 (Φ 0 s))
    (h12 : ∀ s, Φ 2 (relayStep m 1 2 s) = T12 (Φ 1 s))
    (h02 : ∀ s, Φ 2 (relayStep m 0 2 s) = T02 (Φ 0 s)) :
    Φ 2 true = Φ 2 false := by
  have hopp : relayStep m 1 2 (relayStep m 0 1 true) = !(relayStep m 0 2 true) := by
    unfold relayStep
    generalize hm01 : m 0 1 = s01 at hneg ⊢
    generalize hm12 : m 1 2 = s12 at hneg ⊢
    generalize hm02 : m 0 2 = s02 at hneg ⊢
    have hs01 : s01 = 1 ∨ s01 = -1 := hm01 ▸ hpm 0 1
    have hs12 : s12 = 1 ∨ s12 = -1 := hm12 ▸ hpm 1 2
    have hs02 : s02 = 1 ∨ s02 = -1 := hm02 ▸ hpm 0 2
    rcases hs01 with rfl | rfl <;> rcases hs12 with rfl | rfl <;> rcases hs02 with rfl | rfl
    all_goals (first | decide | (exfalso; omega))
  have heq : Φ 2 (relayStep m 1 2 (relayStep m 0 1 true)) = Φ 2 (relayStep m 0 2 true) := by
    rw [h12, h01, hcomm, ← h02]
  rw [hopp] at heq
  cases h : relayStep m 0 2 true <;> rw [h] at heq
  · exact heq
  · exact heq.symm

/-- **Three-Leg `[0, 1]` Scalar Continuous Balance Independence (`three_leg_continuous_balance_independent_of_holonomy`):**
    Normalizing any three primes `p, q, r ≥ 2` by `L = min(log p, min(log q, log r))` gives three
    weights `w_p, w_q, w_r ∈ [0, 1]` achieving exact scalar balance `w_p * log p = w_q * log q = w_r * log r = L`
    independently of discrete `ℤ/2ℤ` place-matching holonomy. -/
theorem three_leg_continuous_balance_independent_of_holonomy {p q r : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) :
    let L := min (Real.log p) (min (Real.log q) (Real.log r))
    let wp := L / Real.log p
    let wq := L / Real.log q
    let wr := L / Real.log r
    0 ≤ wp ∧ wp ≤ 1 ∧ 0 ≤ wq ∧ wq ≤ 1 ∧ 0 ≤ wr ∧ wr ≤ 1 ∧
    wp * Real.log p = L ∧ wq * Real.log q = L ∧ wr * Real.log r = L := by
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hlr : 0 < Real.log r := Real.log_pos (by exact_mod_cast (by omega : 1 < r))
  intro L wp wq wr
  have hL_pos : 0 ≤ L := le_min hlp.le (le_min hlq.le hlr.le)
  have hL_p : L ≤ Real.log p := min_le_left _ _
  have hL_q : L ≤ Real.log q := (min_le_right _ _).trans (min_le_left _ _)
  have hL_r : L ≤ Real.log r := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨div_nonneg hL_pos hlp.le, (div_le_one hlp).mpr hL_p,
    div_nonneg hL_pos hlq.le, (div_le_one hlq).mpr hL_q,
    div_nonneg hL_pos hlr.le, (div_le_one hlr).mpr hL_r,
    div_mul_cancel₀ L hlp.ne', div_mul_cancel₀ L hlq.ne', div_mul_cancel₀ L hlr.ne'⟩

/-! ## Section 6: `DELTA` Imaginary-Quadratic `4 = 2 · 2` Dichotomy & `CHARLIE` Graph Frustration Index -/

/-- **`DELTA` Imaginary-Quadratic Roots-of-Unity `4 = 2 · 2` Dichotomy (`imaginary_quadratic_fourth_root_dichotomy`):**
    Bars **this specific `χ_4^2 = χ_2` fourth-root cancellation mechanism** outside `ℚ(i)`
    (`|μ(ℚ(i))| = 4`) among imaginary quadratic fields (`|μ(ℚ(√-3))| = 6`, `|μ(ℚ(√d))| = 2` for
    `d < -3`), without claiming to rule out every conceivable alternative reciprocity law: in any
    commutative ring `R` where `(-1 : R) ≠ 1`, no element of order dividing `2` (`u^2 = 1`) or `6`
    (`u^6 = 1`) can square to `-1` (`u^2 = -1 ⟹ u^6 = (-1)^3 = -1 ≠ 1`), whereas `i ∈ ℤ[i]`
    satisfies `i^4 = 1` and `i^2 = -1`. -/
theorem imaginary_quadratic_fourth_root_dichotomy :
    (∀ {R : Type*} [CommRing R], (-1 : R) ≠ 1 →
      (∀ u : R, u ^ 2 = 1 → u ^ 2 ≠ -1) ∧
      (∀ u : R, u ^ 6 = 1 → u ^ 2 ≠ -1)) ∧
    ((⟨0, 1⟩ : G) ^ 4 = 1 ∧ (⟨0, 1⟩ : G) ^ 2 = -1) := by
  refine ⟨fun {R} _ hne => ⟨fun u hu2 hneg => hne (hneg.symm.trans hu2), fun u hu6 hneg => ?_⟩,
    by decide, by decide⟩
  have h6 : u ^ 6 = -1 := by
    calc u ^ 6 = (u ^ 2) ^ 3 := by ring
      _ = (-1 : R) ^ 3 := by rw [hneg]
      _ = -1 := by ring
  exact hne (h6.symm.trans hu6)

/-- **`CHARLIE` Conjugate-Relabeling Invariance & Abstract Edge-Disjoint Negative-Walk Frustration Bound:**
    1. Relabeling conjugate orientations at any subset of primes `f : V → Bool` (`σ' v = (f v == σ v)`,
       `m' u v = boolSign (f u) * boolSign (f v) * m u v`) leaves edge satisfaction strictly invariant;
    2. Every closed `E`-walk of negative holonomy (`walkInGraph E u₀ L`, `walkSign m u₀ L = -1`)
       contains at least one violated graph edge `E a b` under **every** global orientation `σ : V → Bool`;
    3. Any `k` pairwise-disjoint violated-edge witnesses in a finite edge set `violated` force
       `k ≤ violated.card` *(abstract finite-set injection principle underlying external/probe
       edge-disjoint negative-triangle packings such as `CHARLIE`'s `5,273` packing bound on the
       `269`-prime nonsquare graph `≤ 4,000`, which is computed externally / in `Probe 17` rather
       than instantiated inside the Lean kernel)*. -/
theorem frustration_relabeling_invariance_and_disjoint_cycle_lower_bound :
    (∀ {V : Type*} (m : V → V → ℤ) (f σ : V → Bool) (u v : V),
      let m' := fun a b => boolSign (f a) * boolSign (f b) * m a b
      let σ' := fun a => (f a == σ a)
      (boolSign (σ' u) * boolSign (σ' v) = m' u v ↔
        boolSign (σ u) * boolSign (σ v) = m u v)) ∧
    (∀ {V : Type*} (E : V → V → Prop) (m : V → V → ℤ) (σ : V → Bool) (u₀ : V) (L : List V),
      walkInGraph E u₀ L → L.getLastD u₀ = u₀ → walkSign m u₀ L = -1 →
      ∃ a b : V, E a b ∧ m a b ≠ boolSign (σ a) * boolSign (σ b)) ∧
    (∀ {E : Type*} [DecidableEq E] {k : ℕ} (violated : Finset E) (witness : Fin k → E),
      (∀ i, witness i ∈ violated) → Function.Injective witness → k ≤ violated.card) := by
  refine ⟨?_, ?_, ?_⟩
  · intro V m f σ u v
    dsimp only
    have hbeq (x y : Bool) : boolSign (x == y) = boolSign x * boolSign y := by
      cases x <;> cases y <;> decide
    have hsq (x : Bool) : boolSign x * boolSign x = 1 := by
      cases x <;> decide
    rw [hbeq (f u) (σ u), hbeq (f v) (σ v)]
    constructor
    · intro h
      calc boolSign (σ u) * boolSign (σ v)
          = (boolSign (f u) * boolSign (f u)) * (boolSign (f v) * boolSign (f v)) *
              (boolSign (σ u) * boolSign (σ v)) := by rw [hsq, hsq]; ring
        _ = boolSign (f u) * boolSign (f v) *
              ((boolSign (f u) * boolSign (σ u)) * (boolSign (f v) * boolSign (σ v))) := by ring
        _ = boolSign (f u) * boolSign (f v) *
              (boolSign (f u) * boolSign (f v) * m u v) := by rw [h]
        _ = (boolSign (f u) * boolSign (f u)) * (boolSign (f v) * boolSign (f v)) * m u v := by ring
        _ = m u v := by rw [hsq, hsq]; ring
    · intro h
      rw [← h]; ring
  · intro V E m σ u₀ L hwalk hclosed hneg
    by_contra hnone
    exact closed_walk_neg_holonomy_refutes_global_section E m u₀ L hwalk hclosed hneg
      ⟨σ, fun a b hab => Decidable.byContradiction fun hne => hnone ⟨a, b, hab, hne⟩⟩
  · intro E _ k violated witness hmem hinj
    have hsub : univ.image witness ⊆ violated := by
      intro e he
      rcases mem_image.mp he with ⟨i, _, rfl⟩
      exact hmem i
    have hcard := card_le_card hsub
    rwa [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at hcard

def g89 : G := ⟨5, 8⟩
local instance : Fact (Nat.Prime 89) := ⟨by decide⟩

/-- The 11 split primes `p ≤ 97` (`p % 4 = 1`). -/
def primes11 (i : Fin 11) : ℕ :=
  match i.val with
  | 0 => 5 | 1 => 13 | 2 => 17 | 3 => 29 | 4 => 37 | 5 => 41
  | 6 => 53 | 7 => 61 | 8 => 73 | 9 => 89 | _ => 97

/-- Primary Gaussian generators `π_p` (`a^2 + b^2 = p`, `2 ∣ b`, `a + b ≡ 1 (mod 4)`) for `primes11`. -/
def gens11 (i : Fin 11) : G :=
  match i.val with
  | 0 => ⟨-1, 2⟩ | 1 => ⟨3, 2⟩ | 2 => ⟨1, 4⟩ | 3 => ⟨-5, 2⟩ | 4 => ⟨-1, 6⟩ | 5 => ⟨5, 4⟩
  | 6 => ⟨7, 2⟩ | 7 => ⟨-5, 6⟩ | 8 => ⟨-3, 8⟩ | 9 => ⟨5, 8⟩ | _ => ⟨9, 4⟩

local instance instFactPrime11 (i : Fin 11) : Fact (primes11 i).Prime := by
  fin_cases i <;> exact ⟨by decide⟩

/-- Direct arithmetic generation of the 11-prime nonsquare edge table `(i, j, m(p_i, p_j) == +1)`
    from `primes11` and `gens11` across all pairs `i < j` in `Fin 11` (where `legendreInt (primes11 j)
    (dotInt (gens11 i) (gens11 j))` equals `unitSignZMod (value (gens11 i) (root (primes11 j) (gens11 j)))`
    by `even_im_gaussian_quadratic_reciprocity`). -/
def generatedEdges11 : List (Fin 11 × Fin 11 × Bool) :=
  (List.finRange 11).flatMap fun i =>
    ((List.finRange 11).filter fun j =>
      decide (i < j) &&
      decide (((primes11 i : ZMod (primes11 j)) ^ ((primes11 j - 1) / 2)) = -1)).map fun j =>
      (i, j, decide (legendreInt (primes11 j) (dotInt (gens11 i) (gens11 j)) = 1))

/-- The 32 undirected nonsquare edges `(i, j, m_ij == +1)` on the 11 split primes `≤ 97`:
    `![5, 13, 17, 29, 37, 41, 53, 61, 73, 89, 97]` (certified equal to `generatedEdges11` in
    `eleven_prime_nonsquare_frustration_exact_seven`). -/
def edges32_eleven_primes : List (Fin 11 × Fin 11 × Bool) :=
  [(0, 1, true), (0, 2, false), (0, 4, false), (0, 6, false), (0, 8, true), (0, 10, true),
   (1, 4, true), (1, 5, true), (1, 8, false), (1, 9, false), (1, 10, true), (2, 3, false),
   (2, 4, false), (2, 5, true), (2, 7, true), (2, 8, false), (2, 10, true), (3, 4, false),
   (3, 5, false), (3, 7, false), (3, 8, false), (3, 9, true), (3, 10, false), (4, 7, true),
   (4, 9, false), (4, 10, false), (5, 6, true), (5, 9, true), (5, 10, true), (6, 7, false),
   (6, 8, false), (7, 9, false)]

/-- Mismatch count on `edges32_eleven_primes` for a vertex orientation `σ : Fin 11 → Bool`. -/
def mismatchCount11 (σ : Fin 11 → Bool) : ℕ :=
  (edges32_eleven_primes.filter (fun e => (σ e.1 == σ e.2.1) != e.2.2)).length

private def allVecsGe7 : (n : ℕ) → (List Bool → Bool) → Bool
  | 0, k => k []
  | n + 1, k => allVecsGe7 n (fun xs => k (false :: xs)) && allVecsGe7 n (fun xs => k (true :: xs))

private theorem allVecsGe7_sound :
    ∀ (n : ℕ) (k : List Bool → Bool),
      allVecsGe7 n k = true → ∀ (xs : List Bool), xs.length = n → k xs = true
  | 0, k, h, [], _ => h
  | n + 1, k, h, b :: xs, hlen => by
    simp only [allVecsGe7, Bool.and_eq_true] at h
    have hlen' : xs.length = n := Nat.succ.inj hlen
    cases b
    · exact allVecsGe7_sound n _ h.1 xs hlen'
    · exact allVecsGe7_sound n _ h.2 xs hlen'

private def assignFromList (xs : List Bool) (i : Fin 11) : Bool :=
  match i.val with
  | 0 => true
  | k + 1 => xs.getD k true

private def optList11 : List Bool :=
  [false, false, true, false, false, false, false, true, true, false]

/-- **`CHARLIE` & `DELTA` Exact 11-Prime (`p ≤ 97`) Nonsquare Frustration Optimum (`7 / 32` Edges,
    Kernel-Certified Table Derivation & Uniqueness Up to Global Conjugation):**
    1. **Certified Table Provenance (`CHARLIE` RC2):** `List.ofFn primes11` is the complete list of
       all primes `p ≤ 97` with `p % 4 = 1`, each `gens11 i` satisfies `Generator (primes11 i) (gens11 i)`
       (primary of norm `primes11 i`), and `edges32_eleven_primes = generatedEdges11` (`32` edges,
       derived directly by filtering nonsquare pairs `i < j` and computing
       `unitSignZMod (value (gens11 i) (root (primes11 j) (gens11 j))) = 1`);
    2. Both `assignFromList optList11`
       (`[(5,+1), (13,-1), (17,-1), (29,+1), (37,-1), (41,-1), (53,-1), (61,-1), (73,+1), (89,+1), (97,-1)]`)
       and its global conjugate `fun i => !(assignFromList optList11 i)` achieve **exactly `7`
       mismatched edges** out of `32`;
    3. Exhaustive pure-kernel check over all `2^11 = 2,048` unconstrained orientations `σ : Fin 11 → Bool`:
       **every** global orientation violates **at least `7` edges**, and the minimizer is **unique up
       to global conjugation** (`mismatchCount11 σ = 7 ↔ (∀ i, σ i = opt i) ∨ (∀ i, σ i = !(opt i))`,
       i.e. `2` minimizers out of `2,048`). -/
theorem eleven_prime_nonsquare_frustration_exact_seven :
    ((List.range 98).filter fun p => decide (Nat.Prime p ∧ p % 4 = 1)) = List.ofFn primes11 ∧
    (∀ i : Fin 11, Generator (primes11 i) (gens11 i)) ∧
    (∀ i j : Fin 11, i ≠ j →
      unitSignZMod (value (gens11 i) (root (primes11 j) (gens11 j))) =
        legendreInt (primes11 j) (dotInt (gens11 i) (gens11 j))) ∧
    edges32_eleven_primes = generatedEdges11 ∧
    edges32_eleven_primes.length = 32 ∧
    mismatchCount11 (assignFromList optList11) = 7 ∧
    mismatchCount11 (fun i => !(assignFromList optList11 i)) = 7 ∧
    (∀ σ : Fin 11 → Bool,
      7 ≤ mismatchCount11 σ ∧
      (mismatchCount11 σ = 7 ↔
        (∀ i : Fin 11, σ i = assignFromList optList11 i) ∨
        (∀ i : Fin 11, σ i = !(assignFromList optList11 i)))) := by
  have hgens : ∀ i : Fin 11, Generator (primes11 i) (gens11 i) := by
    intro i; fin_cases i <;> (refine ⟨by decide, ?_, by decide⟩; rw [primary_iff]; decide)
  have hdot : ∀ i j : Fin 11, i ≠ j →
      unitSignZMod (value (gens11 i) (root (primes11 j) (gens11 j))) =
        legendreInt (primes11 j) (dotInt (gens11 i) (gens11 j)) := by
    intro i j hij
    have hmod4 (k : Fin 11) : primes11 k % 4 = 1 := by fin_cases k <;> decide
    have hnorm (k : Fin 11) : (gens11 k).re ^ 2 + (gens11 k).im ^ 2 = primes11 k := by
      fin_cases k <;> decide
    have heven (k : Fin 11) : (gens11 k).im % 2 = 0 := by fin_cases k <;> decide
    have hne : primes11 i ≠ primes11 j := by
      intro heq; apply hij
      revert heq; fin_cases i <;> fin_cases j <;> decide
    exact (even_im_gaussian_quadratic_reciprocity (hmod4 i) (hmod4 j) hne
      (hnorm i) (heven i) (hnorm j) (heven j)).1
  have htree : allVecsGe7 10 (fun xs =>
      decide (7 ≤ mismatchCount11 (assignFromList xs)) &&
      decide (mismatchCount11 (assignFromList xs) = 7 → xs = optList11)) = true := by
    decide
  have hnorm : ∀ τ : Fin 11 → Bool, τ 0 = true →
      7 ≤ mismatchCount11 τ ∧
      (mismatchCount11 τ = 7 → ∀ i : Fin 11, τ i = assignFromList optList11 i) := by
    intro τ hτ0
    let xs : List Bool := [τ 1, τ 2, τ 3, τ 4, τ 5, τ 6, τ 7, τ 8, τ 9, τ 10]
    have hlen : xs.length = 10 := rfl
    have heq_τ : assignFromList xs = τ := by
      funext i; fin_cases i
      · exact hτ0.symm
      all_goals rfl
    have hres := allVecsGe7_sound 10 _ htree xs hlen
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hres
    rw [heq_τ] at hres
    refine ⟨hres.1, fun h7 i => ?_⟩
    have hxs := hres.2 h7
    rw [← heq_τ, hxs]
  have hflip (σ : Fin 11 → Bool) :
      mismatchCount11 (fun i => !(σ i)) = mismatchCount11 σ := by
    have hnot (x y c : Bool) : (((!x) == (!y)) != c) = ((x == y) != c) := by
      cases x <;> cases y <;> rfl
    simp only [mismatchCount11, hnot]
  have hopt7 : mismatchCount11 (assignFromList optList11) = 7 := by decide
  refine ⟨by decide, hgens, hdot, by decide, by decide, hopt7, by rw [hflip, hopt7], fun σ => ?_⟩
  cases h0 : σ 0
  · have h0' : (fun i => !(σ i)) 0 = true := by simp [h0]
    obtain ⟨hge, huniq⟩ := hnorm (fun i => !(σ i)) h0'
    rw [hflip] at hge huniq
    refine ⟨hge, ⟨fun h7 => Or.inr fun i => ?_, ?_⟩⟩
    · have hi : (!(σ i)) = assignFromList optList11 i := huniq h7 i
      rw [← hi, Bool.not_not]
    · rintro (hpos | hneg)
      · have h0t : σ 0 = true := hpos 0
        exact Bool.false_ne_true (h0.symm.trans h0t) |>.elim
      · have hfn : σ = fun i => !(assignFromList optList11 i) := funext hneg
        rw [hfn, hflip, hopt7]
  · obtain ⟨hge, huniq⟩ := hnorm σ h0
    refine ⟨hge, ⟨fun h7 => Or.inl (huniq h7), ?_⟩⟩
    rintro (hpos | hneg)
    · have hfn : σ = assignFromList optList11 := funext hpos
      rw [hfn, hopt7]
    · have h0f : σ 0 = false := hneg 0
      exact Bool.false_ne_true (h0f.symm.trans h0) |>.elim

end ShtarkiQuarticTriangleHolonomy
end
