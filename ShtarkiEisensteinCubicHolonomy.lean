import ShtarkiQuarticTriangleHolonomy

/-!
# `ShtarkiEisensteinCubicHolonomy` (Post-`v3.0.0` Tandem Extension — Two-Field Cycle Holonomy)

Clean-room `0`-sorry, `0`-`AlgebraicClosure`, `0`-`Ultrafilter` `Lean 4.34.1` formalization of:

1. **Shared Abstract Binary Signed-Transport Regrouping (`abstract_signed_cycle_regroup`):**
   Universal cyclic regrouping identity factoring `∏ i, -(ε(P_i, P_{i+1}) * ε(P_{i+1}, P_i))`
   into the vertex product `∏ i, -(ε(P_i, P_{i-1}) * ε(P_i, P_{i+1}))`.
2. **`ℤ[i]` All-Cycle Master Score-Product Identity & Conjugation-Multiplicity Rule
   (`gaussian_universal_pair_chi4_eq`, `gaussian_all_cycle_score_product`,
   `gaussian_score_conj_laws`, `repeated_walk_5_13_5_41_5_invariant`):**
   Proves `chi4G p a q * chi4G q b p = (unitSignZMod (value a (root q b)) : ℤ[i])` across **every**
   distinct split-prime pair `p ≠ q` (`p % 4 = 1`, `q % 4 = 1`) without square/nonsquare
   restrictions, deduces the all-cycle score-product identity
   `((∏ i, m_2(π_i, π_{i+1})) : ℤ[i]) = ∏ i, χ_4(P_{i-1} P_{i+1}; π_i)` mixing square and
   nonsquare edges freely, proves endpoint conjugation laws, and certifies prime-multiplicity
   invariance on the mixed repeated-vertex closed walk `5 → 13 → 5 → 41 → 5`.
3. **Full Eisenstein `ℤ[ω]` Cubic Reciprocity & Arbitrary-Cycle Rational Cubic Holonomy
   (`EisensteinInt`, `jacobi3E_eq_gen`, `eisenstein_universal_cubic_pair_law`,
   `eisenstein_cubic_reciprocity`, `eisenstein_mutual_cubic_nonresidue_iff_reversible_match`,
   `eisenstein_pair_sign_factorization`, `eisenstein_arbitrary_cycle_rational_cubic_holonomy`,
   `eisenstein_triangle_rational_cubic_holonomy`,
   `eisenstein_minimal_witnesses_13_19_43_and_7_37_13_61`):**
   Builds `EisensteinInt` (`ℤ[ω]`, `ω^2 + ω + 1 = 0`), proves `jacobi3E p π = π` in
   `ConvAlg p EisensteinInt` without cyclotomic fields, derives Eisenstein cubic reciprocity,
   proves that reversible `ℤ/2ℤ` cubic place-matching holds iff `p` and `q` are mutually cubic
   nonresidues, proves the closed-form rational cubic cycle holonomy law
   `∏ i, m_3(π_i, π_{i+1}) = ∏ i, ρ_3(P_{i-1} P_{i+1}; P_i)`, and certifies the minimal negative
   triangle `{13, 19, 43}` and minimal chordless negative `4`-cycle `7 → 37 → 13 → 61 → 7`.
-/

set_option autoImplicit false
noncomputable section

namespace ShtarkiEisensteinCubicHolonomy

open Finset MarkXI.Orientation ShtarkiGaussianQuadraticReciprocity ShtarkiQuarticTriangleHolonomy

/-! ## Section 1: Shared Abstract Binary Signed-Transport Cycle Regrouping -/

/-- **Shared Abstract Binary Signed-Transport Regrouping (`abstract_signed_cycle_regroup`):**
    For any closed walk `P : ZMod (n + 1) → V` whose directed edge signs factor as
    `m (P i) (P (i + 1)) = -(ε (P i) (P (i + 1)) * ε (P (i + 1)) (P i))`, the cyclic edge product
    regroups into the vertex-local product `∏ i, -(ε (P i) (P (i - 1)) * ε (P i) (P (i + 1)))`. -/
theorem abstract_signed_cycle_regroup {V : Type*} {n : ℕ}
    (P : ZMod (n + 1) → V) (m ε : V → V → ℤ)
    (hedge : ∀ i : ZMod (n + 1),
      m (P i) (P (i + 1)) = -(ε (P i) (P (i + 1)) * ε (P (i + 1)) (P i))) :
    (∏ i : ZMod (n + 1), m (P i) (P (i + 1))) =
      ∏ i : ZMod (n + 1), -(ε (P i) (P (i - 1)) * ε (P i) (P (i + 1))) := by
  have h1 (i : ZMod (n + 1)) :
      m (P i) (P (i + 1)) = (-1 : ℤ) * ε (P i) (P (i + 1)) * ε (P (i + 1)) (P i) := by
    rw [hedge i]; ring
  simp_rw [h1]
  rw [prod_mul_distrib, prod_mul_distrib]
  have hshift : (∏ i : ZMod (n + 1), ε (P (i + 1)) (P i)) =
      ∏ i : ZMod (n + 1), ε (P i) (P (i - 1)) := by
    refine Fintype.prod_equiv (Equiv.addRight (1 : ZMod (n + 1))) _ _ fun i => ?_
    change _ = ε (P (i + 1)) (P (i + 1 - 1))
    rw [add_sub_cancel_right]
  rw [hshift, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => by ring

/-! ## Section 2: `ℤ[i]` All-Cycle Master Score-Product Identity & Conjugation-Multiplicity Laws -/

private theorem root_sq_neg_one_even {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {a : G} (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : a.im % 2 = 0) :
    (root p a) ^ 2 = -1 := by
  obtain ⟨_, _, him⟩ := even_im_implies_odd_re_and_im_ne_zero hp4 ha_norm ha_even
  have e : (a.re : ZMod p) ^ 2 + (a.im : ZMod p) ^ 2 = 0 := by
    have he := congrArg (Int.cast : ℤ → ZMod p) ha_norm
    simpa using he
  rw [root, div_pow, neg_sq, div_eq_iff (pow_ne_zero 2 him)]
  linear_combination e

private theorem chi4G_mem_fourthOrZero (p : ℕ) [Fact p.Prime] (a : G) (x : ZMod p) :
    IsFourthOrZero (chi4G p a x) := by
  unfold chi4G
  dsimp only
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private theorem atRoot_chi4G_eq {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {a : G} (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : a.im % 2 = 0) (x : ZMod p) :
    atRoot (root_sq_neg_one_even hp4 ha_norm ha_even) (chi4G p a x) = x ^ ((p - 1) / 4) := by
  have hp5 : 5 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hp2 : p ≠ 2 := by omega
  have htp := root_sq_neg_one_even hp4 ha_norm ha_even
  by_cases hx : x = 0
  · subst hx
    simp [chi4G, zero_pow (show (p - 1) / 4 ≠ 0 by omega)]
  · have hcases : x ^ ((p - 1) / 4) = 1 ∨ x ^ ((p - 1) / 4) = -1 ∨
        x ^ ((p - 1) / 4) = root p a ∨ x ^ ((p - 1) / 4) = -root p a := by
      have hu2 : (x ^ ((p - 1) / 4)) ^ 2 = x ^ ((p - 1) / 2) := by
        rw [← pow_mul, show ((p - 1) / 4) * 2 = (p - 1) / 2 by omega]
      rcases euler_pow_dichotomy hp2 hx with h1 | hm1
      · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [hu2, h1, one_pow] :
            (x ^ ((p - 1) / 4)) ^ 2 = 1 ^ 2) with ha | hb
        · exact Or.inl ha
        · exact Or.inr (Or.inl hb)
      · have hsq : (x ^ ((p - 1) / 4)) ^ 2 = (root p a) ^ 2 := by rw [hu2, hm1, ← htp]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with ha | hb
        · exact Or.inr (Or.inr (Or.inl ha))
        · exact Or.inr (Or.inr (Or.inr hb))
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

private theorem atRoot_inj_fourthOrZero {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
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

private theorem chi4G_mul_eq {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {a : G} (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : a.im % 2 = 0)
    (x y : ZMod p) :
    chi4G p a (x * y) = chi4G p a x * chi4G p a y := by
  have htp := root_sq_neg_one_even hp4 ha_norm ha_even
  apply atRoot_inj_fourthOrZero hp4 htp (chi4G_mem_fourthOrZero p a (x * y))
    (isFourthOrZero_mul (chi4G_mem_fourthOrZero p a x) (chi4G_mem_fourthOrZero p a y))
  rw [map_mul, atRoot_chi4G_eq hp4 ha_norm ha_even, atRoot_chi4G_eq hp4 ha_norm ha_even,
      atRoot_chi4G_eq hp4 ha_norm ha_even, mul_pow]

/-- **Universal `ℤ[i]`-Valued Quartic Pair Identity (`gaussian_universal_pair_chi4_eq`):**
    For **every** distinct pair of split primes `p ≠ q` (`p % 4 = 1`, `q % 4 = 1`) and even-`im`
    Gaussian generators `a, b ∈ ℤ[i]` (whether `(p / q) = +1` or `(p / q) = -1`),
    `chi4G p a (q : ZMod p) * chi4G q b (p : ZMod q) = (unitSignZMod (value a (root q b)) : ℤ[i])`. -/
theorem gaussian_universal_pair_chi4_eq {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) (hpq : p ≠ q)
    {a b : G} (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : a.im % 2 = 0)
    (hb_norm : b.re ^ 2 + b.im ^ 2 = q) (hb_even : b.im % 2 = 0) :
    chi4G p a (q : ZMod p) * chi4G q b (p : ZMod q) =
      (unitSignZMod (value a (root q b)) : G) := by
  have hq2 : q ≠ 2 := by omega
  have htq := root_sq_neg_one_even hq4 hb_norm hb_even
  have huniv : atRoot htq (chi4G p a (q : ZMod p)) *
      (p : ZMod q) ^ ((q - 1) / 4) *
      (value a (root q b)) ^ ((q - 1) / 2) = 1 :=
    universal_quartic_pair_law hp4 hq4 hpq ha_norm ha_even hb_norm hb_even
  rw [← atRoot_chi4G_eq hq4 hb_norm hb_even (p : ZMod q),
      ← unitSignZMod_cast_eq hq2 (value a (root q b))] at huniv
  have hva_nz : value a (root q b) ≠ 0 := by
    intro h0; rw [h0] at huniv; simp [unitSignZMod] at huniv
  have hs_pm := unitSignZMod_pm_one hva_nz
  have hs_fourth : IsFourthOrZero (unitSignZMod (value a (root q b)) : G) := by
    rcases hs_pm with h1 | hm1
    · right; left; rw [h1]; rfl
    · right; right; left; rw [hm1]; rfl
  have hs_sq : ((unitSignZMod (value a (root q b)) : ℤ) : ZMod q) *
      ((unitSignZMod (value a (root q b)) : ℤ) : ZMod q) = 1 := by
    rcases hs_pm with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> norm_num
  apply atRoot_inj_fourthOrZero hq4 htq
    (isFourthOrZero_mul (chi4G_mem_fourthOrZero p a (q : ZMod p))
      (chi4G_mem_fourthOrZero q b (p : ZMod q)))
    hs_fourth
  rw [map_mul, map_intCast]
  calc atRoot htq (chi4G p a (q : ZMod p)) * atRoot htq (chi4G q b (p : ZMod q))
      = (atRoot htq (chi4G p a (q : ZMod p)) * atRoot htq (chi4G q b (p : ZMod q))) * 1 :=
          (mul_one _).symm
    _ = (atRoot htq (chi4G p a (q : ZMod p)) * atRoot htq (chi4G q b (p : ZMod q)) *
          ((unitSignZMod (value a (root q b)) : ℤ) : ZMod q)) *
          ((unitSignZMod (value a (root q b)) : ℤ) : ZMod q) := by
          rw [← hs_sq]; ring
    _ = ((unitSignZMod (value a (root q b)) : ℤ) : ZMod q) := by rw [huniv, one_mul]

/-- **`ℤ[i]` All-Cycle Master Score-Product Identity (`gaussian_all_cycle_score_product`):**
    For **any** closed cycle or closed walk `P : ZMod (n + 1) → ℕ` of adjacent-distinct split primes
    (`P i % 4 = 1`, `P i ≠ P (i + 1)`, freely mixing square edges, nonsquare edges, and repeated
    vertices) and any even-`im` Gaussian generators `gen : ZMod (n + 1) → ℤ[i]`:
    `((∏ i, unitSignZMod (value (gen i) (root (P (i + 1)) (gen (i + 1))))) : ℤ[i]) =
     ∏ i, chi4G (P i) (gen i) ((P (i - 1) * P (i + 1) : ℕ) : ZMod (P i))`. -/
theorem gaussian_all_cycle_score_product {n : ℕ}
    (P : ZMod (n + 1) → ℕ) [∀ i, Fact (P i).Prime]
    (gen : ZMod (n + 1) → G)
    (hmod4 : ∀ i, P i % 4 = 1)
    (hne : ∀ i, P i ≠ P (i + 1))
    (hnorm : ∀ i, (gen i).re ^ 2 + (gen i).im ^ 2 = P i)
    (heven : ∀ i, (gen i).im % 2 = 0) :
    (((∏ i : ZMod (n + 1),
      unitSignZMod (value (gen i) (root (P (i + 1)) (gen (i + 1))))) : ℤ) : G) =
    ∏ i : ZMod (n + 1),
      chi4G (P i) (gen i) ((P (i - 1) * P (i + 1) : ℕ) : ZMod (P i)) := by
  push_cast
  have hedge (i : ZMod (n + 1)) :
      (unitSignZMod (value (gen i) (root (P (i + 1)) (gen (i + 1)))) : G) =
        chi4G (P i) (gen i) (P (i + 1) : ZMod (P i)) *
          chi4G (P (i + 1)) (gen (i + 1)) (P i : ZMod (P (i + 1))) :=
    (gaussian_universal_pair_chi4_eq (hmod4 i) (hmod4 (i + 1)) (hne i)
      (hnorm i) (heven i) (hnorm (i + 1)) (heven (i + 1))).symm
  simp_rw [hedge]
  rw [prod_mul_distrib]
  have hshift :
      (∏ i : ZMod (n + 1), chi4G (P (i + 1)) (gen (i + 1)) (P i : ZMod (P (i + 1)))) =
        ∏ i : ZMod (n + 1), chi4G (P i) (gen i) (P (i - 1) : ZMod (P i)) := by
    refine Fintype.prod_equiv (Equiv.addRight (1 : ZMod (n + 1))) _ _ fun i => ?_
    change _ = chi4G (P (i + 1)) (gen (i + 1)) (P (i + 1 - 1) : ZMod (P (i + 1)))
    rw [add_sub_cancel_right]
  rw [hshift, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [chi4G_mul_eq (hmod4 i) (hnorm i) (heven i), mul_comm]

/-- **`ℤ[i]` Endpoint Conjugation Laws (`gaussian_score_conj_laws`):**
    For distinct split primes `p ≠ q` (`p % 4 = 1`, `q % 4 = 1`) and even-`im` generators `a, b`:
    1. Conjugating `a ↦ star a` multiplies `unitSignZMod (value a (root q b))` by `(p / q)₂`;
    2. Conjugating `b ↦ star b` multiplies `unitSignZMod (value a (root q b))` by `(p / q)₂`;
    3. Conjugating both endpoints preserves `unitSignZMod (value a (root q b))`;
    4. Conjugating `a ↦ star a` conjugates the local quartic character `chi4G p (star a) x = star (chi4G p a x)`. -/
theorem gaussian_score_conj_laws {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) (hpq : p ≠ q)
    {a b : G} (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : a.im % 2 = 0)
    (hb_norm : b.re ^ 2 + b.im ^ 2 = q) (hb_even : b.im % 2 = 0) :
    unitSignZMod (value (star a) (root q b)) =
      unitSignZMod (p : ZMod q) * unitSignZMod (value a (root q b)) ∧
    unitSignZMod (value a (root q (star b))) =
      unitSignZMod (p : ZMod q) * unitSignZMod (value a (root q b)) ∧
    unitSignZMod (value (star a) (root q (star b))) =
      unitSignZMod (value a (root q b)) ∧
    (∀ x : ZMod p, chi4G p (star a) x = star (chi4G p a x)) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hq2 : q ≠ 2 := by omega
  have htq := root_sq_neg_one_even hq4 hb_norm hb_even
  have hprod_val : value a (root q b) * value (star a) (root q b) = (p : ZMod q) := by
    have hn : (a.re : ZMod q) ^ 2 + (a.im : ZMod q) ^ 2 = (p : ZMod q) := by
      simpa only [Int.cast_add, Int.cast_pow, Int.cast_natCast] using
        congrArg (Int.cast : ℤ → ZMod q) ha_norm
    rw [ShtarkiArtinReciprocityOrientation.value_star]
    unfold value
    linear_combination hn - (a.im : ZMod q) ^ 2 * htq
  have hp_nz : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hq hp]
    exact fun h => hpq h.symm
  have hva_nz : value a (root q b) ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at hprod_val; exact hp_nz hprod_val.symm
  have hm_prod : unitSignZMod (value a (root q b)) * unitSignZMod (value (star a) (root q b)) =
      unitSignZMod (p : ZMod q) := by
    rw [← unitSignZMod_mul hq2, hprod_val]
  have hva_sq : unitSignZMod (value a (root q b)) * unitSignZMod (value a (root q b)) = 1 := by
    rcases unitSignZMod_pm_one hva_nz with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> decide
  have hconj_a : unitSignZMod (value (star a) (root q b)) =
      unitSignZMod (p : ZMod q) * unitSignZMod (value a (root q b)) := by
    calc unitSignZMod (value (star a) (root q b))
        = (unitSignZMod (value a (root q b)) * unitSignZMod (value a (root q b))) *
            unitSignZMod (value (star a) (root q b)) := by rw [hva_sq, one_mul]
      _ = (unitSignZMod (value a (root q b)) * unitSignZMod (value (star a) (root q b))) *
            unitSignZMod (value a (root q b)) := by ring
      _ = unitSignZMod (p : ZMod q) * unitSignZMod (value a (root q b)) := by rw [hm_prod]
  have hval_b : value a (root q (star b)) = value (star a) (root q b) := by
    rw [ShtarkiArtinReciprocityOrientation.conjugate_root,
        ShtarkiArtinReciprocityOrientation.value_star]
  have hval_ab : value (star a) (root q (star b)) = value a (root q b) := by
    rw [ShtarkiArtinReciprocityOrientation.conjugate_root,
        ShtarkiArtinReciprocityOrientation.value_star, neg_neg]
  refine ⟨hconj_a, by rw [hval_b, hconj_a], by rw [hval_ab], fun x => ?_⟩
  have hstar_norm : (star a).re ^ 2 + (star a).im ^ 2 = p := by
    simpa [Zsqrtd.re_star, Zsqrtd.im_star, neg_sq] using ha_norm
  have hstar_even : (star a).im % 2 = 0 := by
    rw [Zsqrtd.im_star]; omega
  have htp_star := root_sq_neg_one_even hp4 hstar_norm hstar_even
  have hstar_fourth : IsFourthOrZero (star (chi4G p a x)) := by
    rcases chi4G_mem_fourthOrZero p a x with h0 | h1 | hm1 | hi | hmi
    · left; rw [h0]; rfl
    · right; left; rw [h1]; rfl
    · right; right; left; rw [hm1]; rfl
    · right; right; right; right; rw [hi]; rfl
    · right; right; right; left; rw [hmi]; rfl
  apply atRoot_inj_fourthOrZero hp4 htp_star
    (chi4G_mem_fourthOrZero p (star a) x) hstar_fourth
  rw [atRoot_chi4G_eq hp4 hstar_norm hstar_even]
  have hat_star (z : G) :
      atRoot htp_star (star z) = atRoot (root_sq_neg_one_even hp4 ha_norm ha_even) z := by
    rw [atRoot_apply, atRoot_apply, ShtarkiArtinReciprocityOrientation.conjugate_root,
        ShtarkiArtinReciprocityOrientation.value_star, neg_neg]
  rw [hat_star, atRoot_chi4G_eq hp4 ha_norm ha_even]

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

/-- Mixed repeated-vertex closed walk `5 → 13 → 5 → 41 → 5` (`ZMod 4 → ℕ`). -/
def walk5_13_5_41 : ZMod 4 → ℕ := ![5, 13, 5, 41]

local instance instFactPrimeWalk4 (i : ZMod 4) : Fact (walk5_13_5_41 i).Prime := by
  fin_cases i <;> exact ⟨by decide⟩

private theorem root_eq_of_mul {q : ℕ} [Fact q.Prime] {b : G} {r : ZMod q}
    (him : (b.im : ZMod q) ≠ 0) (heq : -(b.re : ZMod q) = r * (b.im : ZMod q)) :
    root q b = r := by
  rw [root, div_eq_iff him, heq]

/-- **Mixed Repeated-Vertex Closed Walk `5 → 13 → 5 → 41 → 5` Invariance (`repeated_walk_5_13_5_41_5_invariant`):**
    On the closed walk `walk5_13_5_41 = ![5, 13, 5, 41] : ZMod 4 → ℕ` mixing two nonsquare edges
    `(5, 13)` (`(5 / 13)₂ = -1`) with two square edges `(5, 41)` (`(5 / 41)₂ = +1`), prime `5` is
    visited twice (each visit meeting one nonsquare edge and one square edge, so flipping a single
    visit negates the score product to `-1`), whereas conjugating `g5 ↦ star g5` globally at prime
    `5` (across both visits `0` and `2`, total nonsquare incidence multiplicity `1 + 1 = 2` even)
    leaves the 4-edge score product strictly invariant (`= +1`). -/
theorem repeated_walk_5_13_5_41_5_invariant :
    let genBase : ZMod 4 → G :=
      ![ShtarkiTwoLegExtensions.g5, ShtarkiTwoLegExtensions.g13,
        ShtarkiTwoLegExtensions.g5, ShtarkiGaussianQuadraticReciprocity.g41]
    let genConj5 : ZMod 4 → G :=
      ![star ShtarkiTwoLegExtensions.g5, ShtarkiTwoLegExtensions.g13,
        star ShtarkiTwoLegExtensions.g5, ShtarkiGaussianQuadraticReciprocity.g41]
    let genFlipOneVisit : ZMod 4 → G :=
      ![star ShtarkiTwoLegExtensions.g5, ShtarkiTwoLegExtensions.g13,
        ShtarkiTwoLegExtensions.g5, ShtarkiGaussianQuadraticReciprocity.g41]
    ((5 : ZMod 13) ^ 6 = -1 ∧ (5 : ZMod 41) ^ 20 = 1) ∧
    (∏ i : ZMod 4,
      unitSignZMod (value (genBase i) (root (walk5_13_5_41 (i + 1)) (genBase (i + 1))))) = 1 ∧
    (∏ i : ZMod 4,
      unitSignZMod (value (genConj5 i) (root (walk5_13_5_41 (i + 1)) (genConj5 (i + 1))))) = 1 ∧
    (∏ i : ZMod 4,
      unitSignZMod
        (value (genFlipOneVisit i) (root (walk5_13_5_41 (i + 1)) (genFlipOneVisit (i + 1))))) = -1 := by
  let genBase : ZMod 4 → G :=
    ![ShtarkiTwoLegExtensions.g5, ShtarkiTwoLegExtensions.g13,
      ShtarkiTwoLegExtensions.g5, ShtarkiGaussianQuadraticReciprocity.g41]
  let genConj5 : ZMod 4 → G :=
    ![star ShtarkiTwoLegExtensions.g5, ShtarkiTwoLegExtensions.g13,
      star ShtarkiTwoLegExtensions.g5, ShtarkiGaussianQuadraticReciprocity.g41]
  let genFlipOneVisit : ZMod 4 → G :=
    ![star ShtarkiTwoLegExtensions.g5, ShtarkiTwoLegExtensions.g13,
      ShtarkiTwoLegExtensions.g5, ShtarkiGaussianQuadraticReciprocity.g41]
  have hr5 : root 5 ShtarkiTwoLegExtensions.g5 = (3 : ZMod 5) :=
    root_eq_of_mul (by decide) (by decide)
  have hr5c : root 5 (star ShtarkiTwoLegExtensions.g5) = (2 : ZMod 5) :=
    root_eq_of_mul (by decide) (by decide)
  have hr13 : root 13 ShtarkiTwoLegExtensions.g13 = (5 : ZMod 13) :=
    root_eq_of_mul (by decide) (by decide)
  have hr41 : root 41 ShtarkiGaussianQuadraticReciprocity.g41 = (9 : ZMod 41) :=
    root_eq_of_mul (by decide) (by decide)
  have hp1 :
      (∏ i : ZMod 4,
        unitSignZMod (value (genBase i) (root (walk5_13_5_41 (i + 1)) (genBase (i + 1))))) =
        unitSignZMod (value ShtarkiTwoLegExtensions.g5 (root 13 ShtarkiTwoLegExtensions.g13)) *
          unitSignZMod (value ShtarkiTwoLegExtensions.g13 (root 5 ShtarkiTwoLegExtensions.g5)) *
          unitSignZMod
            (value ShtarkiTwoLegExtensions.g5 (root 41 ShtarkiGaussianQuadraticReciprocity.g41)) *
          unitSignZMod
            (value ShtarkiGaussianQuadraticReciprocity.g41 (root 5 ShtarkiTwoLegExtensions.g5)) :=
    Fin.prod_univ_four _
  have hp2 :
      (∏ i : ZMod 4,
        unitSignZMod (value (genConj5 i) (root (walk5_13_5_41 (i + 1)) (genConj5 (i + 1))))) =
        unitSignZMod
            (value (star ShtarkiTwoLegExtensions.g5) (root 13 ShtarkiTwoLegExtensions.g13)) *
          unitSignZMod
            (value ShtarkiTwoLegExtensions.g13 (root 5 (star ShtarkiTwoLegExtensions.g5))) *
          unitSignZMod
            (value (star ShtarkiTwoLegExtensions.g5)
              (root 41 ShtarkiGaussianQuadraticReciprocity.g41)) *
          unitSignZMod
            (value ShtarkiGaussianQuadraticReciprocity.g41
              (root 5 (star ShtarkiTwoLegExtensions.g5))) :=
    Fin.prod_univ_four _
  have hp3 :
      (∏ i : ZMod 4,
        unitSignZMod
          (value (genFlipOneVisit i) (root (walk5_13_5_41 (i + 1)) (genFlipOneVisit (i + 1))))) =
        unitSignZMod
            (value (star ShtarkiTwoLegExtensions.g5) (root 13 ShtarkiTwoLegExtensions.g13)) *
          unitSignZMod (value ShtarkiTwoLegExtensions.g13 (root 5 ShtarkiTwoLegExtensions.g5)) *
          unitSignZMod
            (value ShtarkiTwoLegExtensions.g5 (root 41 ShtarkiGaussianQuadraticReciprocity.g41)) *
          unitSignZMod
            (value ShtarkiGaussianQuadraticReciprocity.g41
              (root 5 (star ShtarkiTwoLegExtensions.g5))) :=
    Fin.prod_univ_four _
  change ((5 : ZMod 13) ^ 6 = -1 ∧ (5 : ZMod 41) ^ 20 = 1) ∧
    (∏ i : ZMod 4,
      unitSignZMod (value (genBase i) (root (walk5_13_5_41 (i + 1)) (genBase (i + 1))))) = 1 ∧
    (∏ i : ZMod 4,
      unitSignZMod (value (genConj5 i) (root (walk5_13_5_41 (i + 1)) (genConj5 (i + 1))))) = 1 ∧
    (∏ i : ZMod 4,
      unitSignZMod
        (value (genFlipOneVisit i) (root (walk5_13_5_41 (i + 1)) (genFlipOneVisit (i + 1))))) = -1
  rw [hp1, hp2, hp3, hr13, hr5, hr41, hr5c]
  decide

/-! ## Section 3: Eisenstein Integers `ℤ[ω]`, Finite Convolution Jacobi Sum `J(χ₃, χ₃) = π`, & Cubic Reciprocity -/

/-- Eisenstein integers `ℤ[ω]` represented in basis `a + b * ω` with `ω^2 + ω + 1 = 0`. -/
@[ext] structure EisensteinInt where
  a : ℤ
  b : ℤ
  deriving DecidableEq

namespace EisensteinInt

instance : Zero EisensteinInt := ⟨⟨0, 0⟩⟩
instance : One EisensteinInt := ⟨⟨1, 0⟩⟩
instance : Add EisensteinInt := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg EisensteinInt := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Mul EisensteinInt :=
  ⟨fun x y => ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩⟩

@[simp] theorem zero_a : (0 : EisensteinInt).a = 0 := rfl
@[simp] theorem zero_b : (0 : EisensteinInt).b = 0 := rfl
@[simp] theorem one_a : (1 : EisensteinInt).a = 1 := rfl
@[simp] theorem one_b : (1 : EisensteinInt).b = 0 := rfl
@[simp] theorem add_a (x y : EisensteinInt) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : EisensteinInt) : (x + y).b = x.b + y.b := rfl
@[simp] theorem neg_a (x : EisensteinInt) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : EisensteinInt) : (-x).b = -x.b := rfl
@[simp] theorem mul_a (x y : EisensteinInt) : (x * y).a = x.a * y.a - x.b * y.b := rfl
@[simp] theorem mul_b (x y : EisensteinInt) :
    (x * y).b = x.a * y.b + x.b * y.a - x.b * y.b := rfl

instance : CommRing EisensteinInt :=
  CommRing.ofMinimalAxioms
    (fun x y z => by ext <;> simp <;> ring)
    (fun x => by ext <;> simp)
    (fun x => by ext <;> simp)
    (fun x y z => by ext <;> simp <;> ring)
    (fun x y => by ext <;> simp <;> ring)
    (fun x => by ext <;> simp)
    (fun x y z => by ext <;> simp <;> ring)

@[simp] theorem sub_a (x y : EisensteinInt) : (x - y).a = x.a - y.a := by
  change (x + -y).a = x.a - y.a; simp; ring

@[simp] theorem sub_b (x y : EisensteinInt) : (x - y).b = x.b - y.b := by
  change (x + -y).b = x.b - y.b; simp; ring

@[simp] theorem natCast_a (n : ℕ) : (n : EisensteinInt).a = (n : ℤ) := by
  induction n with
  | zero => rfl
  | succ m ih => rw [Nat.cast_succ, add_a, ih, one_a, Nat.cast_succ]

@[simp] theorem natCast_b (n : ℕ) : (n : EisensteinInt).b = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => rw [Nat.cast_succ, add_b, ih, one_b, add_zero]

@[simp] theorem intCast_a (z : ℤ) : (z : EisensteinInt).a = z := by
  cases z with
  | ofNat n => exact natCast_a n
  | negSucc n =>
    change (-((n + 1 : ℕ) : EisensteinInt)).a = Int.negSucc n
    rw [neg_a, natCast_a]
    rfl

@[simp] theorem intCast_b (z : ℤ) : (z : EisensteinInt).b = 0 := by
  cases z with
  | ofNat n => exact natCast_b n
  | negSucc n =>
    change (-((n + 1 : ℕ) : EisensteinInt)).b = 0
    rw [neg_b, natCast_b, neg_zero]

end EisensteinInt

/-- Complex conjugation `a + b * ω ↦ a + b * ω^2 = (a - b) - b * ω` on `ℤ[ω]`. -/
def conjE : EisensteinInt →+* EisensteinInt where
  toFun z := ⟨z.a - z.b, -z.b⟩
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp <;> ring
  map_mul' x y := by ext <;> simp <;> ring

/-- Primitive cube root of unity `ω = ⟨0, 1⟩ ∈ ℤ[ω]`. -/
def omegaE : EisensteinInt := ⟨0, 1⟩

/-- Algebraic norm `N(a + b * ω) = a^2 - a * b + b^2` on `ℤ[ω]`. -/
def normE (z : EisensteinInt) : ℤ := z.a ^ 2 - z.a * z.b + z.b ^ 2

/-- Primary Eisenstein normalization `z ≡ -1 (mod 3)`, i.e. `z.b % 3 = 0 ∧ z.a % 3 = 2`
    (Ireland & Rosen Ch. 9; preserved by complex conjugation `conjE`). -/
def IsPrimaryE (z : EisensteinInt) : Prop :=
  z.b % 3 = 0 ∧ z.a % 3 = 2

instance instDecidableIsPrimaryE (z : EisensteinInt) : Decidable (IsPrimaryE z) :=
  inferInstanceAs (Decidable (z.b % 3 = 0 ∧ z.a % 3 = 2))

theorem omegaE_sq_add_omegaE_add_one : omegaE ^ 2 + omegaE + 1 = 0 := by decide

theorem omegaE_cube : omegaE ^ 3 = 1 := by decide

theorem conjE_involutive (z : EisensteinInt) : conjE (conjE z) = z := by
  ext <;> simp [conjE]

theorem mul_conjE_eq_normE (z : EisensteinInt) : z * conjE z = (normE z : EisensteinInt) := by
  apply EisensteinInt.ext
  · rw [EisensteinInt.intCast_a]
    change z.a * (z.a - z.b) - z.b * (-z.b) = z.a ^ 2 - z.a * z.b + z.b ^ 2
    ring
  · rw [EisensteinInt.intCast_b]
    change z.a * (-z.b) + z.b * (z.a - z.b) - z.b * (-z.b) = 0
    ring

theorem normE_mul (z w : EisensteinInt) : normE (z * w) = normE z * normE w := by
  unfold normE; simp; ring

theorem normE_conjE (z : EisensteinInt) : normE (conjE z) = normE z := by
  unfold normE; simp [conjE]; ring

theorem four_mul_normE (z : EisensteinInt) :
    4 * normE z = (2 * z.a - z.b) ^ 2 + 3 * z.b ^ 2 := by
  unfold normE; ring

theorem isPrimaryE_conjE_iff (z : EisensteinInt) :
    IsPrimaryE (conjE z) ↔ IsPrimaryE z := by
  unfold IsPrimaryE conjE
  dsimp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  omega

private theorem eisenstein_units_six {u : EisensteinInt} (hu : normE u = 1) :
    u = ⟨1, 0⟩ ∨ u = ⟨-1, 0⟩ ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩ ∨ u = ⟨-1, -1⟩ ∨ u = ⟨1, 1⟩ := by
  have h4 := four_mul_normE u
  rw [hu] at h4
  have hb_bound : -1 ≤ u.b ∧ u.b ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (2 * u.a - u.b)]
  have ha_bound : -1 ≤ u.a ∧ u.a ≤ 1 := by
    have : (2 * u.a - u.b) ^ 2 ≤ 4 := by nlinarith [sq_nonneg u.b]
    constructor <;> nlinarith
  rcases u with ⟨ua, ub⟩
  change -1 ≤ ub ∧ ub ≤ 1 at hb_bound
  change -1 ≤ ua ∧ ua ≤ 1 at ha_bound
  obtain ⟨hb1, hb2⟩ := hb_bound
  obtain ⟨ha1, ha2⟩ := ha_bound
  interval_cases ub <;> interval_cases ua <;> first | decide | (exfalso; norm_num at h4)

private theorem primaryE_unit_eq_one {u π : EisensteinInt}
    (hu : normE u = 1) (hπ : IsPrimaryE π) (huπ : IsPrimaryE (u * π)) :
    u = 1 := by
  rcases eisenstein_units_six hu with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  all_goals
    exfalso
    unfold IsPrimaryE at hπ huπ
    simp only [EisensteinInt.mul_a, EisensteinInt.mul_b] at huπ
    omega

/-- Cube roots of unity `{1, ω, ω^2}` inside `ℤ[ω]`, where `ω^2 = -(1 + ω) = ⟨-1, -1⟩`. -/
def IsThirdUnitE (u : EisensteinInt) : Prop :=
  u = 1 ∨ u = omegaE ∨ u = -(1 + omegaE)

/-- `{0, 1, ω, ω^2}` inside `ℤ[ω]`. -/
def IsThirdOrZeroE (u : EisensteinInt) : Prop :=
  u = 0 ∨ IsThirdUnitE u

private theorem isThirdUnitE_mul_conjE {u : EisensteinInt} (hu : IsThirdUnitE u) :
    u * conjE u = 1 := by
  rcases hu with rfl | rfl | rfl <;> decide

private theorem isThirdUnitE_cube {u : EisensteinInt} (hu : IsThirdUnitE u) :
    u ^ 3 = 1 := by
  rcases hu with rfl | rfl | rfl <;> decide

private theorem isThirdOrZeroE_sq_eq_conjE {u : EisensteinInt} (hu : IsThirdOrZeroE u) :
    u ^ 2 = conjE u := by
  rcases hu with rfl | rfl | rfl | rfl <;> decide

private theorem isThirdOrZeroE_mul {u v : EisensteinInt}
    (hu : IsThirdOrZeroE u) (hv : IsThirdOrZeroE v) :
    IsThirdOrZeroE (u * v) := by
  rcases hu with rfl | rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl | rfl <;>
    [left; left; left; left;
     left; (right; left); (right; right; left); (right; right; right);
     left; (right; right; left); (right; right; right); (right; left);
     left; (right; right; right); (right; left); (right; right; left)] <;>
    decide

private theorem isThirdOrZeroE_pow_mod3 {u : EisensteinInt} (hu : IsThirdOrZeroE u)
    {q : ℕ} (hq1 : 1 ≤ q) (hq3 : q % 3 = 1) : u ^ q = u := by
  have hexp : q = 3 * ((q - 1) / 3) + 1 := by omega
  rcases hu with rfl | hu3
  · exact zero_pow (by omega)
  · rw [hexp, pow_add, pow_mul, isThirdUnitE_cube hu3, one_pow, pow_one, one_mul]

/-- Evaluation `a + w * b ∈ ZMod q` of `z = ⟨a, b⟩ ∈ ℤ[ω]` at `w ∈ ZMod q`. -/
def valueE {q : ℕ} (z : EisensteinInt) (w : ZMod q) : ZMod q :=
  (z.a : ZMod q) + w * (z.b : ZMod q)

/-- Ring homomorphism `ℤ[ω] →+* ZMod q` sending `ω ↦ w` for any `w` satisfying `w^2 + w + 1 = 0`. -/
def evalE {q : ℕ} {w : ZMod q} (hw : w ^ 2 + w + 1 = 0) : EisensteinInt →+* ZMod q where
  toFun z := valueE z w
  map_one' := by simp [valueE]
  map_zero' := by simp [valueE]
  map_add' x y := by simp [valueE]; ring
  map_mul' x y := by
    simp only [valueE, EisensteinInt.mul_a, EisensteinInt.mul_b]
    push_cast
    linear_combination -(x.b : ZMod q) * (y.b : ZMod q) * hw

theorem evalE_apply {q : ℕ} {w : ZMod q} (hw : w ^ 2 + w + 1 = 0) (z : EisensteinInt) :
    evalE hw z = valueE z w := rfl

/-- Target residue image `w_p = -a / b ∈ ZMod p` of `ω` modulo `π = ⟨a, b⟩ ∈ ℤ[ω]`. -/
def wRoot (p : ℕ) [Fact p.Prime] (π : EisensteinInt) : ZMod p :=
  -(π.a : ZMod p) / (π.b : ZMod p)

private theorem three_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1) :
    (3 : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have h : (↑(3 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)]
    omega
  simpa using h

/-- Exact place properties of `wRoot p π` for any prime `p % 3 = 1` and `normE π = p`. -/
theorem wRoot_spec {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    {π : EisensteinInt} (hnorm : normE π = p) :
    (π.b : ZMod p) ≠ 0 ∧
    (wRoot p π) ^ 2 + wRoot p π + 1 = 0 ∧
    (wRoot p π) ^ 3 = 1 ∧
    wRoot p π ≠ 1 ∧
    valueE π (wRoot p π) = 0 := by
  have hp : p.Prime := Fact.out
  have hp7 : 7 ≤ p := by
    have h2 := hp.two_le
    rcases hp.eq_two_or_odd with rfl | hodd <;> omega
  have hb_ne : π.b ≠ 0 := by
    intro hb0
    have hsq : (p : ℤ) = (π.a.natAbs : ℤ) ^ 2 := by
      unfold normE at hnorm
      rw [← hnorm, hb0]
      cases Int.natAbs_eq π.a with
      | inl h => (conv_lhs => rw [h]); ring
      | inr h => (conv_lhs => rw [h]); ring
    have hnat : p = π.a.natAbs * π.a.natAbs := by
      have : p = π.a.natAbs ^ 2 := by exact_mod_cast hsq
      linarith [sq π.a.natAbs]
    rcases hp.eq_one_or_self_of_dvd π.a.natAbs ⟨π.a.natAbs, hnat⟩ with h1 | hself
    · rw [h1, mul_one] at hnat; exact hp.ne_one hnat
    · nlinarith
  have hb_zmod : (π.b : ZMod p) ≠ 0 := by
    intro hz0
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd π.b p).mp hz0
    have hk0 : k = 0 := by
      by_contra hknz
      have hk2 : (1 : ℤ) ≤ k ^ 2 := sq_pos_of_ne_zero hknz
      have h4 := four_mul_normE π
      rw [hnorm, hk] at h4
      have hp_int : (7 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp7
      have hpk_ge : 3 * (p : ℤ) ^ 2 ≤ 3 * ((p : ℤ) * k) ^ 2 := by
        have hmul_sq : ((p : ℤ) * k) ^ 2 = (p : ℤ) ^ 2 * k ^ 2 := by ring
        rw [hmul_sq]
        nlinarith [sq_nonneg (p : ℤ)]
      nlinarith [sq_nonneg (2 * π.a - (p : ℤ) * k), hpk_ge]
    exact hb_ne (by rw [hk, hk0, mul_zero])
  have he : (π.a : ZMod p) ^ 2 - (π.a : ZMod p) * (π.b : ZMod p) + (π.b : ZMod p) ^ 2 = 0 := by
    have hc := congrArg (Int.cast : ℤ → ZMod p) hnorm
    unfold normE at hc
    simpa using hc
  have hw_quad : (wRoot p π) ^ 2 + wRoot p π + 1 = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hb_zmod)
    rw [zero_mul, add_mul, add_mul, one_mul, wRoot, div_pow, neg_sq,
        div_mul_cancel₀ _ (pow_ne_zero 2 hb_zmod),
        show (-(π.a : ZMod p) / (π.b : ZMod p)) * (π.b : ZMod p) ^ 2 =
          (-(π.a : ZMod p) / (π.b : ZMod p) * (π.b : ZMod p)) * (π.b : ZMod p) by ring,
        div_mul_cancel₀ _ hb_zmod]
    linear_combination he
  have hw_cube : (wRoot p π) ^ 3 = 1 := by
    have h0 : (wRoot p π) ^ 3 - 1 = 0 := by
      linear_combination (wRoot p π - 1) * hw_quad
    exact sub_eq_zero.mp h0
  have hw_ne1 : wRoot p π ≠ 1 := by
    intro h1
    rw [h1] at hw_quad
    exact three_ne_zero_zmod hp3 (by linear_combination hw_quad)
  have hval0 : valueE π (wRoot p π) = 0 := by
    rw [valueE, wRoot, div_mul_cancel₀ _ hb_zmod, add_neg_cancel]
  exact ⟨hb_zmod, hw_quad, hw_cube, hw_ne1, hval0⟩

theorem wRoot_conjE {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    {π : EisensteinInt} (hnorm : normE π = p) :
    wRoot p (conjE π) = -1 - wRoot p π ∧
    wRoot p (conjE π) = (wRoot p π) ^ 2 := by
  obtain ⟨hb_zmod, hw_quad, _, _, _⟩ := wRoot_spec hp3 hnorm
  have h1 : wRoot p (conjE π) = -1 - wRoot p π := by
    have hneg_b : ((-π.b : ℤ) : ZMod p) ≠ 0 := by
      rw [Int.cast_neg]; exact neg_ne_zero.mpr hb_zmod
    unfold wRoot conjE
    dsimp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [div_eq_iff hneg_b]
    push_cast
    calc -((π.a : ZMod p) - (π.b : ZMod p))
        = (π.b : ZMod p) + (-(π.a : ZMod p)) := by ring
      _ = (π.b : ZMod p) + (-(π.a : ZMod p) / (π.b : ZMod p)) * (π.b : ZMod p) := by
            rw [div_mul_cancel₀ _ hb_zmod]
      _ = (-1 - -(π.a : ZMod p) / (π.b : ZMod p)) * -(π.b : ZMod p) := by ring
  refine ⟨h1, ?_⟩
  rw [h1]
  linear_combination -hw_quad

private theorem valueE_conjE {q : ℕ} (z : EisensteinInt) (w : ZMod q) :
    valueE (conjE z) w = valueE z (-1 - w) := by
  unfold valueE conjE
  dsimp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  push_cast
  ring

/-- `ℤ[ω]`-valued Eisenstein cubic residue character `χ_{3,π} : ZMod p → ℤ[ω]`,
    characterized by `evalE hw (chi3E p π x) = x^((p - 1) / 3)`. -/
def chi3E (p : ℕ) [Fact p.Prime] (π : EisensteinInt) (x : ZMod p) : EisensteinInt :=
  if x = 0 then 0
  else if x ^ ((p - 1) / 3) = 1 then 1
  else if x ^ ((p - 1) / 3) = wRoot p π then omegaE
  else -(1 + omegaE)

/-- Cubic Jacobi sum `J(χ_{3,π}, χ_{3,π}) = ∑_{x ∈ 𝔽_p} χ_{3,π}(x) χ_{3,π}(1 - x) ∈ ℤ[ω]`. -/
def jacobi3E (p : ℕ) [Fact p.Prime] (π : EisensteinInt) : EisensteinInt :=
  ∑ x : ZMod p, chi3E p π x * chi3E p π (1 - x)

private theorem chi3E_isThirdOrZero (p : ℕ) [Fact p.Prime] (π : EisensteinInt) (x : ZMod p) :
    IsThirdOrZeroE (chi3E p π x) := by
  unfold chi3E
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private theorem chi3E_isThirdUnit {p : ℕ} [Fact p.Prime] {π : EisensteinInt}
    {x : ZMod p} (hx : x ≠ 0) :
    IsThirdUnitE (chi3E p π x) := by
  unfold chi3E
  simp only [hx, ↓reduceIte]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private theorem cubic_pow_three_cases {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    {w : ZMod p} (hw : w ^ 2 + w + 1 = 0) {x : ZMod p} (hx : x ≠ 0) :
    let u := x ^ ((p - 1) / 3)
    u = 1 ∨ u = w ∨ u = -1 - w := by
  let u := x ^ ((p - 1) / 3)
  have hu3 : u ^ 3 = 1 := by
    dsimp [u]
    rw [← pow_mul, show ((p - 1) / 3) * 3 = p - 1 by omega]
    exact MarkXI.Witt.fermat hx
  have hfac : (u - 1) * ((u - w) * (u - (-1 - w))) = 0 := by
    linear_combination hu3 - (u - 1) * hw
  rcases mul_eq_zero.mp hfac with h1 | h23
  · exact Or.inl (sub_eq_zero.mp h1)
  · rcases mul_eq_zero.mp h23 with h2 | h3
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
    · exact Or.inr (Or.inr (sub_eq_zero.mp h3))

theorem evalE_chi3E {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    {π : EisensteinInt} (hnorm : normE π = p) (x : ZMod p) :
    evalE (wRoot_spec hp3 hnorm).2.1 (chi3E p π x) = x ^ ((p - 1) / 3) := by
  have hp : p.Prime := Fact.out
  have hp7 : 7 ≤ p := by
    have := hp.two_le
    rcases hp.eq_two_or_odd with rfl | hodd <;> omega
  have hw := (wRoot_spec hp3 hnorm).2.1
  by_cases hx : x = 0
  · subst hx
    simp [chi3E, zero_pow (show (p - 1) / 3 ≠ 0 by omega)]
  · have hcases := cubic_pow_three_cases hp3 hw hx
    unfold chi3E
    simp only [hx, ↓reduceIte]
    split_ifs with h1 h2
    · rw [h1, map_one]
    · rw [h2, evalE_apply]; simp [valueE, omegaE]
    · rcases hcases with c1 | c2 | c3
      · exact (h1 c1).elim
      · exact (h2 c2).elim
      · rw [c3, evalE_apply]
        change ((-1 : ℤ) : ZMod p) + wRoot p π * ((-1 : ℤ) : ZMod p) = -1 - wRoot p π
        push_cast; ring

private theorem evalE_inj_on_thirdOrZero {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    {w : ZMod p} (hw : w ^ 2 + w + 1 = 0) {u v : EisensteinInt}
    (hu : IsThirdOrZeroE u) (hv : IsThirdOrZeroE v)
    (heq : evalE hw u = evalE hw v) : u = v := by
  have hw3 : w ^ 3 = 1 := sub_eq_zero.mp (by linear_combination (w - 1) * hw)
  have hw1 : w ≠ 1 := fun h => three_ne_zero_zmod hp3 (by rw [h] at hw; linear_combination hw)
  have hw0 : w ≠ 0 := fun h => one_ne_zero (by rw [h] at hw; linear_combination hw)
  have hw2_0 : -1 - w ≠ 0 := fun h => by
    have hm1 : w = -1 := by linear_combination -h
    rw [hm1] at hw
    exact one_ne_zero (by linear_combination hw)
  have hw2_1 : -1 - w ≠ 1 := fun h => by
    have hsq : -1 - w = w ^ 2 := by linear_combination -hw
    rw [hsq] at h
    apply hw1
    calc w = w * 1 := (mul_one w).symm
      _ = w * w ^ 2 := by rw [← h]
      _ = w ^ 3 := by ring
      _ = 1 := hw3
  have hww2 : w ≠ -1 - w := fun h => by
    have hsq : -1 - w = w ^ 2 := by linear_combination -hw
    rw [hsq] at h
    apply hw1
    calc w = w * w ^ 3 := by rw [hw3, mul_one]
      _ = w ^ 2 * w ^ 2 := by ring
      _ = w * w ^ 2 := by rw [← h]
      _ = 1 := by rw [show w * w ^ 2 = w ^ 3 by ring, hw3]
  have ev0 : evalE hw 0 = 0 := map_zero _
  have ev1 : evalE hw 1 = 1 := map_one _
  have evw : evalE hw omegaE = w := by rw [evalE_apply]; simp [valueE, omegaE]
  have evw2 : evalE hw (-(1 + omegaE)) = -1 - w := by
    rw [evalE_apply]
    change ((-1 : ℤ) : ZMod p) + w * ((-1 : ℤ) : ZMod p) = -1 - w
    push_cast; ring
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
  all_goals (try rfl)
  all_goals (exfalso; simp only [ev0, ev1, evw, evw2] at heq)
  · exact one_ne_zero heq.symm
  · exact hw0 heq.symm
  · exact hw2_0 heq.symm
  · exact one_ne_zero heq
  · exact hw1 heq.symm
  · exact hw2_1 heq.symm
  · exact hw0 heq
  · exact hw1 heq
  · exact hww2 heq
  · exact hw2_0 heq
  · exact hw2_1 heq
  · exact hww2 heq.symm

theorem chi3E_mul {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    {π : EisensteinInt} (hnorm : normE π = p) (x y : ZMod p) :
    chi3E p π (x * y) = chi3E p π x * chi3E p π y := by
  have hw := (wRoot_spec hp3 hnorm).2.1
  apply evalE_inj_on_thirdOrZero hp3 hw (chi3E_isThirdOrZero p π (x * y))
    (isThirdOrZeroE_mul (chi3E_isThirdOrZero p π x) (chi3E_isThirdOrZero p π y))
  rw [map_mul, evalE_chi3E hp3 hnorm, evalE_chi3E hp3 hnorm, evalE_chi3E hp3 hnorm, mul_pow]

private theorem chi3E_one {p : ℕ} [Fact p.Prime] (π : EisensteinInt) :
    chi3E p π 1 = 1 := by
  unfold chi3E; simp

private theorem chi3E_neg_one {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1) (π : EisensteinInt) :
    chi3E p π (-1) = 1 := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h <;> omega
  have hexp : (p - 1) / 3 = 2 * ((p - 1) / 6) := by omega
  have hpow : (-1 : ZMod p) ^ ((p - 1) / 3) = 1 := by
    rw [hexp, pow_mul, show (-1 : ZMod p) ^ 2 = 1 by ring, one_pow]
  have hnz : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  unfold chi3E
  simp [hnz, hpow]

private theorem chi3E_inv_eq_conjE {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    {π : EisensteinInt} (hnorm : normE π = p) {x : ZMod p} (hx : x ≠ 0) :
    chi3E p π x⁻¹ = conjE (chi3E p π x) := by
  have hprod : chi3E p π x * chi3E p π x⁻¹ = 1 := by
    rw [← chi3E_mul hp3 hnorm, mul_inv_cancel₀ hx, chi3E_one]
  have hconj : conjE (chi3E p π x) * chi3E p π x = 1 := by
    rw [mul_comm]; exact isThirdUnitE_mul_conjE (chi3E_isThirdUnit hx)
  calc chi3E p π x⁻¹
      = (conjE (chi3E p π x) * chi3E p π x) * chi3E p π x⁻¹ := by rw [hconj, one_mul]
    _ = conjE (chi3E p π x) * (chi3E p π x * chi3E p π x⁻¹) := by ring
    _ = conjE (chi3E p π x) := by rw [hprod, mul_one]

private theorem chi3E_conjE_gen {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    {π : EisensteinInt} (hnorm : normE π = p) (x : ZMod p) :
    chi3E p (conjE π) x = conjE (chi3E p π x) := by
  have hnorm_c : normE (conjE π) = p := by rw [normE_conjE, hnorm]
  have hw_c := (wRoot_spec hp3 hnorm_c).2.1
  have hw := (wRoot_spec hp3 hnorm).2.1
  have hconj_third : IsThirdOrZeroE (conjE (chi3E p π x)) := by
    rcases chi3E_isThirdOrZero p π x with h0 | h1 | hw1 | hw2
    · left; rw [h0]; rfl
    · right; left; rw [h1]; rfl
    · right; right; right; rw [hw1]; decide
    · right; right; left; rw [hw2]; decide
  apply evalE_inj_on_thirdOrZero hp3 hw_c (chi3E_isThirdOrZero p (conjE π) x) hconj_third
  rw [evalE_chi3E hp3 hnorm_c]
  have hev_c (z : EisensteinInt) : evalE hw_c (conjE z) = evalE hw z := by
    rw [evalE_apply, evalE_apply, (wRoot_conjE hp3 hnorm).1, valueE_conjE]
    congr 1; ring
  rw [hev_c, evalE_chi3E hp3 hnorm]

private theorem exists_non_mth_power_zmod_e {p m : ℕ} [Fact p.Prime]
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
    intro hsub; have := card_le_card hsub; omega
  obtain ⟨c, hcU, hcR⟩ := not_subset.mp hnot_sub
  refine ⟨c, (mem_erase.mp hcU).1, fun hcm => hcR ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
  change Polynomial.eval c (Polynomial.X ^ m - 1) = 0
  simp [hcm]

private theorem sum_pow_zmod_eq_zero_e {p m : ℕ} [Fact p.Prime]
    (hm1 : 1 ≤ m) (hmlt : m < p - 1) :
    (∑ x : ZMod p, x ^ m) = 0 := by
  obtain ⟨c, hc0, hcm⟩ := exists_non_mth_power_zmod_e hm1 hmlt
  have hbij : (∑ x : ZMod p, (c * x) ^ m) = ∑ x : ZMod p, x ^ m :=
    Fintype.sum_equiv (Equiv.mulLeft₀ c hc0) _ _ (fun _ => rfl)
  have hpull : (∑ x : ZMod p, (c * x) ^ m) = c ^ m * (∑ x : ZMod p, x ^ m) := by
    simp only [mul_pow, ← mul_sum]
  have hzero : (c ^ m - 1) * (∑ x : ZMod p, x ^ m) = 0 := by
    linear_combination hpull.symm.trans hbij
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hcm)

private theorem sum_chi3E_eq_zero {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    {π : EisensteinInt} (hnorm : normE π = p) :
    (∑ x : ZMod p, chi3E p π x) = 0 ∧
    (∑ x : ZMod p, conjE (chi3E p π x)) = 0 := by
  have hp : p.Prime := Fact.out
  have hp7 : 7 ≤ p := by
    have := hp.two_le
    rcases hp.eq_two_or_odd with rfl | hodd <;> omega
  obtain ⟨c, hc0, hcm⟩ := exists_non_mth_power_zmod_e (p := p) (m := (p - 1) / 3)
    (by omega) (by omega)
  have hchi_c : chi3E p π c = omegaE ∨ chi3E p π c = -(1 + omegaE) := by
    unfold chi3E
    simp only [hc0, hcm, ↓reduceIte]
    split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  let S := ∑ x : ZMod p, chi3E p π x
  have hS_eq : chi3E p π c * S = S := by
    dsimp [S]
    rw [mul_sum]
    simp_rw [← chi3E_mul hp3 hnorm]
    exact Fintype.sum_equiv (Equiv.mulLeft₀ c hc0) _ _ (fun _ => rfl)
  have hS : S = 0 := by
    have hkill : (chi3E p π c - 1) * S = 0 := by linear_combination hS_eq
    rcases hchi_c with hw1 | hw2
    · have h3 : (⟨-2, -1⟩ : EisensteinInt) * (omegaE - 1) = ⟨3, 0⟩ := by decide
      have h3S : (⟨3, 0⟩ : EisensteinInt) * S = 0 := by
        rw [← h3, mul_assoc, ← hw1, hkill, mul_zero]
      have ha0 : ((⟨3, 0⟩ : EisensteinInt) * S).a = 0 := congrArg EisensteinInt.a h3S
      have hb0 : ((⟨3, 0⟩ : EisensteinInt) * S).b = 0 := congrArg EisensteinInt.b h3S
      change 3 * S.a - 0 * S.b = 0 at ha0
      change 3 * S.b + 0 * S.a - 0 * S.b = 0 at hb0
      exact EisensteinInt.ext (by change S.a = 0; omega) (by change S.b = 0; omega)
    · have h3 : (⟨-1, 1⟩ : EisensteinInt) * (-(1 + omegaE) - 1) = ⟨3, 0⟩ := by decide
      have h3S : (⟨3, 0⟩ : EisensteinInt) * S = 0 := by
        rw [← h3, mul_assoc, ← hw2, hkill, mul_zero]
      have ha0 : ((⟨3, 0⟩ : EisensteinInt) * S).a = 0 := congrArg EisensteinInt.a h3S
      have hb0 : ((⟨3, 0⟩ : EisensteinInt) * S).b = 0 := congrArg EisensteinInt.b h3S
      change 3 * S.a - 0 * S.b = 0 at ha0
      change 3 * S.b + 0 * S.a - 0 * S.b = 0 at hb0
      exact EisensteinInt.ext (by change S.a = 0; omega) (by change S.b = 0; omega)
  have hSc : (∑ x : ZMod p, conjE (chi3E p π x)) = 0 := by
    have hc := congrArg conjE (show (∑ x : ZMod p, chi3E p π x) = 0 from hS)
    simpa only [map_sum, map_zero] using hc
  exact ⟨hS, hSc⟩

/-! ### Finite Convolution Gauss–Jacobi Engine in `ConvAlg p EisensteinInt` -/

section EisensteinGaussJacobi

variable {p : ℕ} [Fact p.Prime]

private def g1E (p : ℕ) [Fact p.Prime] (π : EisensteinInt) : ConvAlg p EisensteinInt :=
  ⟨fun x => chi3E p π x⟩

private def gBarE (p : ℕ) [Fact p.Prime] (π : EisensteinInt) : ConvAlg p EisensteinInt :=
  ⟨fun x => conjE (chi3E p π x)⟩

private def unifE (p : ℕ) : ConvAlg p EisensteinInt :=
  ⟨fun _ => 1⟩

private theorem unifE_mul_g1E (hp3 : p % 3 = 1) {π : EisensteinInt} (hnorm : normE π = p) :
    unifE p * g1E p π = 0 := by
  apply ConvAlg.ext; funext z
  simp only [ConvAlg.mul_coeff, ConvAlg.zero_coeff, unifE, g1E, one_mul]
  have hbij : (∑ x : ZMod p, chi3E p π (z - x)) = ∑ y : ZMod p, chi3E p π y :=
    Fintype.sum_equiv (Equiv.subLeft z) _ _ (fun _ => rfl)
  rw [hbij, (sum_chi3E_eq_zero hp3 hnorm).1]

private theorem g1E_sq_eq (hp3 : p % 3 = 1) {π : EisensteinInt} (hnorm : normE π = p) :
    g1E p π * g1E p π = ConvAlg.scalar (jacobi3E p π) * gBarE p π := by
  apply ConvAlg.ext; funext z
  rw [ConvAlg.scalar_mul_coeff, ConvAlg.mul_coeff]
  dsimp only [g1E, gBarE]
  by_cases hz : z = 0
  · subst hz
    have h0 : conjE (chi3E p π 0) = 0 := by simp [chi3E]
    rw [h0, mul_zero]
    have hrew : (∑ x : ZMod p, chi3E p π x * chi3E p π (0 - x)) =
        chi3E p π (-1) * (∑ x : ZMod p, conjE (chi3E p π x)) := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [show (0 : ZMod p) - x = (-1) * x by ring, chi3E_mul hp3 hnorm,
          ← isThirdOrZeroE_sq_eq_conjE (chi3E_isThirdOrZero p π x)]
      ring
    rw [hrew, (sum_chi3E_eq_zero hp3 hnorm).2, mul_zero]
  · have hbij : (∑ x : ZMod p, chi3E p π x * chi3E p π (z - x)) =
        ∑ u : ZMod p, chi3E p π (z * u) * chi3E p π (z - z * u) :=
      (Fintype.sum_equiv (Equiv.mulLeft₀ z hz) _ _ (fun _ => rfl)).symm
    rw [hbij]
    have hpull : (∑ u : ZMod p, chi3E p π (z * u) * chi3E p π (z - z * u)) =
        (chi3E p π z) ^ 2 * jacobi3E p π := by
      unfold jacobi3E
      rw [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [show z - z * u = z * (1 - u) by ring, chi3E_mul hp3 hnorm, chi3E_mul hp3 hnorm]
      ring
    rw [hpull, isThirdOrZeroE_sq_eq_conjE (chi3E_isThirdOrZero p π z), mul_comm]

private theorem inv_sub_one_sum_e {f : ZMod p → EisensteinInt}
    (hsum0 : (∑ x : ZMod p, f x) = 0) :
    (∑ u : ZMod p, if u = 0 then (0 : EisensteinInt) else f (u⁻¹ - 1)) = -f (-1) := by
  let U0 := (univ : Finset (ZMod p)).erase 0
  let Um1 := (univ : Finset (ZMod p)).erase (-1)
  have h1 : (∑ u : ZMod p, if u = 0 then (0 : EisensteinInt) else f (u⁻¹ - 1)) =
      ∑ u ∈ U0, f (u⁻¹ - 1) := by
    have herase := Finset.sum_erase_add (univ : Finset (ZMod p))
      (fun u : ZMod p => if u = 0 then (0 : EisensteinInt) else f (u⁻¹ - 1))
      (mem_univ (0 : ZMod p))
    rw [← herase]
    simp only [↓reduceIte, add_zero]
    exact Finset.sum_congr rfl fun u hu => by simp [(mem_erase.mp hu).1]
  have hbij : (∑ u ∈ U0, f (u⁻¹ - 1)) = ∑ v ∈ Um1, f v := by
    refine Finset.sum_bij (s := U0) (t := Um1) (f := fun u => f (u⁻¹ - 1)) (g := f)
      (fun u _ => u⁻¹ - 1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro u hu
      rw [mem_erase] at hu ⊢
      refine ⟨fun h => inv_ne_zero hu.1 (by linear_combination h), mem_univ _⟩
    · intro u₁ _ u₂ _ heq
      exact inv_injective (by linear_combination heq)
    · intro v hv
      have hv1 : v + 1 ≠ 0 := fun h => (mem_erase.mp hv).1 (by linear_combination h)
      refine ⟨(v + 1)⁻¹, mem_erase.mpr ⟨inv_ne_zero hv1, mem_univ _⟩, ?_⟩
      rw [inv_inv]; ring
  have h2 : (∑ v ∈ Um1, f v) + f (-1) = 0 := by
    rw [sum_erase_add univ _ (mem_univ (-1 : ZMod p))]
    exact hsum0
  rw [h1, hbij]
  linear_combination h2

private theorem g1E_mul_gBarE_eq (hp3 : p % 3 = 1) {π : EisensteinInt} (hnorm : normE π = p) :
    g1E p π * gBarE p π = ConvAlg.scalar (p : EisensteinInt) - unifE p := by
  have hcm1 : conjE (chi3E p π (-1)) = 1 := by rw [chi3E_neg_one hp3, map_one]
  apply ConvAlg.ext; funext z
  simp only [ConvAlg.mul_coeff, ConvAlg.sub_coeff, ConvAlg.scalar_coeff, g1E, gBarE, unifE]
  by_cases hz : z = 0
  · subst hz
    simp only [↓reduceIte]
    have hrew : (∑ x : ZMod p, chi3E p π x * conjE (chi3E p π (0 - x))) =
        ∑ x : ZMod p, if x = 0 then (0 : EisensteinInt) else 1 := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x = 0
      · simp [chi3E, hx]
      · simp only [hx, ↓reduceIte]
        rw [show (0 : ZMod p) - x = (-1) * x by ring, chi3E_mul hp3 hnorm, map_mul, hcm1, one_mul]
        exact isThirdUnitE_mul_conjE (chi3E_isThirdUnit hx)
    rw [hrew, ← sum_erase_add univ _ (mem_univ (0 : ZMod p))]
    simp only [↓reduceIte, add_zero]
    have hcon : (∑ x ∈ univ.erase (0 : ZMod p), if x = 0 then (0 : EisensteinInt) else 1) =
        ∑ _x ∈ univ.erase (0 : ZMod p), (1 : EisensteinInt) :=
      sum_congr rfl fun x hx => by simp [(mem_erase.mp hx).1]
    rw [hcon, sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, nsmul_eq_mul,
        mul_one, Nat.cast_sub (Fact.out : p.Prime).pos, Nat.cast_one]
  · simp only [hz, ↓reduceIte, zero_sub]
    have hbij : (∑ x : ZMod p, chi3E p π x * conjE (chi3E p π (z - x))) =
        ∑ u : ZMod p, chi3E p π (z * u) * conjE (chi3E p π (z - z * u)) :=
      (Fintype.sum_equiv (Equiv.mulLeft₀ z hz) _ _ (fun _ => rfl)).symm
    rw [hbij]
    have hz1 : chi3E p π z * conjE (chi3E p π z) = 1 :=
      isThirdUnitE_mul_conjE (chi3E_isThirdUnit hz)
    have hrew : (∑ u : ZMod p, chi3E p π (z * u) * conjE (chi3E p π (z - z * u))) =
        ∑ u : ZMod p, if u = 0 then (0 : EisensteinInt) else conjE (chi3E p π (u⁻¹ - 1)) := by
      refine sum_congr rfl fun u _ => ?_
      by_cases hu : u = 0
      · simp [chi3E, hu]
      · simp only [hu, ↓reduceIte]
        rw [show z - z * u = z * (1 - u) by ring, chi3E_mul hp3 hnorm, chi3E_mul hp3 hnorm,
            map_mul,
            show (chi3E p π z * chi3E p π u) * (conjE (chi3E p π z) * conjE (chi3E p π (1 - u))) =
              (chi3E p π z * conjE (chi3E p π z)) *
                (chi3E p π u * conjE (chi3E p π (1 - u))) by ring,
            hz1, one_mul]
        have hu_inv : chi3E p π u = conjE (chi3E p π u⁻¹) := by
          rw [chi3E_inv_eq_conjE hp3 hnorm hu, conjE_involutive]
        rw [hu_inv, ← map_mul, ← chi3E_mul hp3 hnorm,
            show u⁻¹ * (1 - u) = u⁻¹ - 1 by rw [mul_sub, mul_one, inv_mul_cancel₀ hu]]
    rw [hrew, inv_sub_one_sum_e (sum_chi3E_eq_zero hp3 hnorm).2, hcm1]

private theorem jacobi3E_norm_eq_p (hp3 : p % 3 = 1) {π : EisensteinInt} (hnorm : normE π = p) :
    normE (jacobi3E p π) = p := by
  have hp : p.Prime := Fact.out
  have hp7 : 7 ≤ p := by
    have := hp.two_le
    rcases hp.eq_two_or_odd with rfl | hodd <;> omega
  let J := jacobi3E p π
  have hBar_map : gBarE p π = ConvAlg.map conjE (g1E p π) := rfl
  have hg1_map : ConvAlg.map conjE (gBarE p π) = g1E p π := by
    apply ConvAlg.ext; funext z; exact conjE_involutive _
  have hgBar_sq : gBarE p π * gBarE p π = ConvAlg.scalar (conjE J) * g1E p π := by
    rw [hBar_map, ← map_mul, g1E_sq_eq hp3 hnorm, map_mul, hg1_map]
    congr 1
    apply ConvAlg.ext; funext z
    change conjE (if z = 0 then J else 0) = if z = 0 then conjE J else 0
    by_cases hz : z = 0 <;> simp [hz]
  have hway1 : ((g1E p π * g1E p π) * (gBarE p π * gBarE p π)).coeff 0 =
      (J * conjE J) * ((p : EisensteinInt) - 1) := by
    rw [g1E_sq_eq hp3 hnorm, hgBar_sq,
        show (ConvAlg.scalar J * gBarE p π) * (ConvAlg.scalar (conjE J) * g1E p π) =
          ConvAlg.scalar (J * conjE J) * (g1E p π * gBarE p π) by rw [map_mul]; ring,
        g1E_mul_gBarE_eq hp3 hnorm, ConvAlg.scalar_mul_coeff]
    simp only [ConvAlg.sub_coeff, ConvAlg.scalar_coeff, unifE, ↓reduceIte]
  have hunif_sq : unifE p * unifE p = ConvAlg.scalar (p : EisensteinInt) * unifE p := by
    apply ConvAlg.ext; funext z
    rw [ConvAlg.scalar_mul_coeff, ConvAlg.mul_coeff]
    simp [unifE, ZMod.card]
  have hway2 : ((g1E p π * gBarE p π) * (g1E p π * gBarE p π)).coeff 0 =
      (p : EisensteinInt) * ((p : EisensteinInt) - 1) := by
    rw [g1E_mul_gBarE_eq hp3 hnorm]
    have hsub_sq : (ConvAlg.scalar (p : EisensteinInt) - unifE p) *
        (ConvAlg.scalar (p : EisensteinInt) - unifE p) =
        ConvAlg.scalar (p : EisensteinInt) * (ConvAlg.scalar (p : EisensteinInt) - unifE p) := by
      calc (ConvAlg.scalar (p : EisensteinInt) - unifE p) *
            (ConvAlg.scalar (p : EisensteinInt) - unifE p)
          = ConvAlg.scalar (p : EisensteinInt) * ConvAlg.scalar (p : EisensteinInt) -
              2 * ConvAlg.scalar (p : EisensteinInt) * unifE p + unifE p * unifE p := by ring
        _ = ConvAlg.scalar (p : EisensteinInt) *
              (ConvAlg.scalar (p : EisensteinInt) - unifE p) := by rw [hunif_sq]; ring
    rw [hsub_sq, ConvAlg.scalar_mul_coeff]
    simp only [ConvAlg.sub_coeff, ConvAlg.scalar_coeff, unifE, ↓reduceIte]
  have heq : (J * conjE J) * ((p : EisensteinInt) - 1) =
      (p : EisensteinInt) * ((p : EisensteinInt) - 1) := by
    rw [← hway1, ← hway2]; congr 1; ring
  rw [mul_conjE_eq_normE J] at heq
  have ha_eq : normE J * ((p : ℤ) - 1) = (p : ℤ) * ((p : ℤ) - 1) := by
    simpa using congrArg EisensteinInt.a heq
  exact mul_right_cancel₀ (by omega : (p : ℤ) - 1 ≠ 0) ha_eq

/-- Characteristic-3 quotient `ℤ[ω] / (3) = (ZMod 3)[ω]` used to certify `jacobi3E p π ≡ -1 (mod 3)`
    via Frobenius `(∑ c_x e_x)^3 = ∑ c_x^3 e_{3x}` in `ConvAlg p EisensteinMod3`. -/
@[ext] private structure EisensteinMod3 where
  a : ZMod 3
  b : ZMod 3

namespace EisensteinMod3

private instance : Zero EisensteinMod3 := ⟨⟨0, 0⟩⟩
private instance : One EisensteinMod3 := ⟨⟨1, 0⟩⟩
private instance : Add EisensteinMod3 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
private instance : Neg EisensteinMod3 := ⟨fun x => ⟨-x.a, -x.b⟩⟩
private instance : Mul EisensteinMod3 :=
  ⟨fun x y => ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩⟩

private theorem zero_a : (0 : EisensteinMod3).a = 0 := rfl
private theorem zero_b : (0 : EisensteinMod3).b = 0 := rfl
private theorem one_a : (1 : EisensteinMod3).a = 1 := rfl
private theorem one_b : (1 : EisensteinMod3).b = 0 := rfl
private theorem add_a (x y : EisensteinMod3) : (x + y).a = x.a + y.a := rfl
private theorem add_b (x y : EisensteinMod3) : (x + y).b = x.b + y.b := rfl
private theorem neg_a (x : EisensteinMod3) : (-x).a = -x.a := rfl
private theorem neg_b (x : EisensteinMod3) : (-x).b = -x.b := rfl
private theorem mul_a (x y : EisensteinMod3) : (x * y).a = x.a * y.a - x.b * y.b := rfl
private theorem mul_b (x y : EisensteinMod3) :
    (x * y).b = x.a * y.b + x.b * y.a - x.b * y.b := rfl

private instance : CommRing EisensteinMod3 :=
  CommRing.ofMinimalAxioms
    (fun x y z => by ext <;> simp only [add_a, add_b] <;> ring)
    (fun x => by ext <;> simp only [add_a, add_b, zero_a, zero_b] <;> ring)
    (fun x => by ext <;> simp only [add_a, add_b, neg_a, neg_b, zero_a, zero_b] <;> ring)
    (fun x y z => by ext <;> simp only [mul_a, mul_b] <;> ring)
    (fun x y => by ext <;> simp only [mul_a, mul_b] <;> ring)
    (fun x => by ext <;> simp only [mul_a, mul_b, one_a, one_b] <;> ring)
    (fun x y z => by ext <;> simp only [mul_a, mul_b, add_a, add_b] <;> ring)

private theorem natCast_eq (n : ℕ) : (n : EisensteinMod3) = ⟨(n : ZMod 3), 0⟩ := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Nat.cast_succ, ih]
    ext
    · change (m : ZMod 3) + 1 = ((m + 1 : ℕ) : ZMod 3); push_cast; rfl
    · change (0 : ZMod 3) + 0 = 0; ring

private instance : CharP EisensteinMod3 3 := by
  refine ⟨fun n => ?_⟩
  rw [natCast_eq]
  constructor
  · intro h0
    have ha : (n : ZMod 3) = 0 := congrArg EisensteinMod3.a h0
    exact (ZMod.natCast_eq_zero_iff n 3).mp ha
  · intro hdvd
    have ha : (n : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff n 3).mpr hdvd
    ext
    · exact ha
    · rfl

end EisensteinMod3

private def mod3Hom : EisensteinInt →+* EisensteinMod3 where
  toFun z := ⟨(z.a : ZMod 3), (z.b : ZMod 3)⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' x y := by
    ext
    · change ((x.a + y.a : ℤ) : ZMod 3) = (x.a : ZMod 3) + (y.a : ZMod 3); push_cast; rfl
    · change ((x.b + y.b : ℤ) : ZMod 3) = (x.b : ZMod 3) + (y.b : ZMod 3); push_cast; rfl
  map_mul' x y := by
    ext
    · change ((x.a * y.a - x.b * y.b : ℤ) : ZMod 3) =
        (x.a : ZMod 3) * (y.a : ZMod 3) - (x.b : ZMod 3) * (y.b : ZMod 3)
      push_cast; rfl
    · change ((x.a * y.b + x.b * y.a - x.b * y.b : ℤ) : ZMod 3) =
        (x.a : ZMod 3) * (y.b : ZMod 3) + (x.b : ZMod 3) * (y.a : ZMod 3) -
          (x.b : ZMod 3) * (y.b : ZMod 3)
      push_cast; rfl

private theorem g1E_cube_eq (hp3 : p % 3 = 1) {π : EisensteinInt} (hnorm : normE π = p) :
    (g1E p π) ^ 3 =
      ConvAlg.scalar (jacobi3E p π) * (ConvAlg.scalar (p : EisensteinInt) - unifE p) := by
  calc (g1E p π) ^ 3
      = (g1E p π * g1E p π) * g1E p π := by ring
    _ = ConvAlg.scalar (jacobi3E p π) * (g1E p π * gBarE p π) := by
          rw [g1E_sq_eq hp3 hnorm]; ring
    _ = ConvAlg.scalar (jacobi3E p π) * (ConvAlg.scalar (p : EisensteinInt) - unifE p) := by
          rw [g1E_mul_gBarE_eq hp3 hnorm]

private theorem jacobi3E_isPrimaryE (hp3 : p % 3 = 1) {π : EisensteinInt} (hnorm : normE π = p) :
    IsPrimaryE (jacobi3E p π) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : CharP (ConvAlg p EisensteinMod3) 3 := ConvAlg.instCharP 3
  let J := jacobi3E p π
  have hc1_int : ((g1E p π) ^ 3).coeff 1 = -J := by
    rw [g1E_cube_eq hp3 hnorm, ConvAlg.scalar_mul_coeff]
    simp only [ConvAlg.sub_coeff, ConvAlg.scalar_coeff, unifE, one_ne_zero, ↓reduceIte,
      zero_sub, mul_neg, mul_one]
    rfl
  let g3 : ConvAlg p EisensteinMod3 := ConvAlg.map mod3Hom (g1E p π)
  have hrhs_mod3 : (g3 ^ 3).coeff 1 = mod3Hom (-J) := by
    rw [← hc1_int]
    have hm := congrFun (congrArg ConvAlg.coeff (map_pow (ConvAlg.map (p := p) mod3Hom) (g1E p π) 3)) 1
    exact hm.symm
  have h3_nz : (3 : ZMod p) ≠ 0 := three_ne_zero_zmod hp3
  have hlhs_mod3 : (g3 ^ 3).coeff 1 = 1 := by
    conv_lhs => rw [ConvAlg.eq_sum_scalar_basis g3]
    rw [sum_pow_char]
    have hcoeff (F : ZMod p → ConvAlg p EisensteinMod3) :
        (∑ x : ZMod p, F x).coeff 1 = ∑ x : ZMod p, (F x).coeff 1 := by
      let ev1 : ConvAlg p EisensteinMod3 →+ EisensteinMod3 :=
        { toFun := fun f => f.coeff 1, map_zero' := rfl, map_add' := fun _ _ => rfl }
      exact map_sum ev1 F univ
    rw [hcoeff]
    have hterm (x : ZMod p) :
        ((ConvAlg.scalar (g3.coeff x) * ConvAlg.basis x) ^ 3).coeff 1 =
          if (1 : ZMod p) = (3 : ZMod p) * x then (mod3Hom (chi3E p π x)) ^ 3 else 0 := by
      rw [mul_pow, ← map_pow, ConvAlg.basis_pow, ConvAlg.scalar_mul_coeff]
      change (mod3Hom (chi3E p π x)) ^ 3 * (if (1 : ZMod p) = (3 : ZMod p) * x then 1 else 0) = _
      by_cases h1x : (1 : ZMod p) = (3 : ZMod p) * x <;> simp [h1x]
    simp_rw [hterm]
    rw [sum_eq_single ((3 : ZMod p)⁻¹)
      (fun x _ hx => by
        have hnot : (1 : ZMod p) ≠ (3 : ZMod p) * x := fun h => hx <| by
          calc x = (3 : ZMod p)⁻¹ * ((3 : ZMod p) * x) := by
                rw [← mul_assoc, inv_mul_cancel₀ h3_nz, one_mul]
            _ = (3 : ZMod p)⁻¹ := by rw [← h, mul_one]
        simp [hnot])
      (fun h => (h (mem_univ _)).elim)]
    simp only [mul_inv_cancel₀ h3_nz, ↓reduceIte, ← map_pow]
    rw [isThirdUnitE_cube (chi3E_isThirdUnit (inv_ne_zero h3_nz)), map_one]
  have hmod3_eq : mod3Hom (-J) = 1 := hrhs_mod3.symm.trans hlhs_mod3
  have ha3 : ((-J.a : ℤ) : ZMod 3) = 1 := congrArg EisensteinMod3.a hmod3_eq
  have hb3 : ((-J.b : ℤ) : ZMod 3) = 0 := congrArg EisensteinMod3.b hmod3_eq
  have ha_zero : (((J.a - 2 : ℤ)) : ZMod 3) = 0 := by
    push_cast at ha3 ⊢
    have h2 : (-1 : ZMod 3) - 2 = 0 := by decide
    calc (J.a : ZMod 3) - 2 = -(-(J.a : ZMod 3)) - 2 := by ring
      _ = (-1 : ZMod 3) - 2 := by rw [ha3]
      _ = 0 := h2
  have hb_zero : (J.b : ZMod 3) = 0 := by
    push_cast at hb3
    exact neg_eq_zero.mp hb3
  obtain ⟨ka, hka⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (J.a - 2) 3).mp ha_zero
  obtain ⟨kb, hkb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd J.b 3).mp hb_zero
  unfold IsPrimaryE
  dsimp only [J] at hka hkb
  push_cast at hka hkb
  exact ⟨by omega, by omega⟩

private theorem jacobi3E_evalE_zero (hp3 : p % 3 = 1) {π : EisensteinInt} (hnorm : normE π = p) :
    valueE (jacobi3E p π) (wRoot p π) = 0 := by
  have hp : p.Prime := Fact.out
  have hp7 : 7 ≤ p := by
    have := hp.two_le
    rcases hp.eq_two_or_odd with rfl | hodd <;> omega
  have hw := (wRoot_spec hp3 hnorm).2.1
  rw [← evalE_apply hw]
  unfold jacobi3E
  rw [map_sum]
  let k := (p - 1) / 3
  have h1 : (∑ x : ZMod p, evalE hw (chi3E p π x * chi3E p π (1 - x))) =
      ∑ x : ZMod p, x ^ k * (1 - x) ^ k := by
    refine sum_congr rfl fun x _ => ?_
    rw [map_mul, evalE_chi3E hp3 hnorm, evalE_chi3E hp3 hnorm]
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
  have hzero := sum_pow_zmod_eq_zero_e (p := p) (m := k + j)
    (by dsimp [k]; omega) (by dsimp [k] at hj_le ⊢; omega)
  rw [hzero, mul_zero]

private theorem split_dvd_eisenstein {w₁ w₂ : ZMod p} (hne : w₁ ≠ w₂) {z : EisensteinInt}
    (h1 : valueE z w₁ = 0) (h2 : valueE z w₂ = 0) :
    (p : EisensteinInt) ∣ z := by
  unfold valueE at h1 h2
  have hb0 : (z.b : ZMod p) = 0 :=
    (mul_eq_zero.mp (show (w₁ - w₂) * (z.b : ZMod p) = 0 by
      linear_combination h1 - h2)).resolve_left (sub_ne_zero.mpr hne)
  have ha0 : (z.a : ZMod p) = 0 := by simpa only [hb0, mul_zero, add_zero] using h1
  obtain ⟨ua, hua⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.a p).mp ha0
  obtain ⟨ub, hub⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.b p).mp hb0
  refine ⟨⟨ua, ub⟩, ?_⟩
  ext <;> simp [hua, hub]

/-- **Exact Cubic Jacobi-Sum Theorem (`jacobi3E_eq_gen`, Ireland & Rosen Ch. 9):**
    For every prime `p % 3 = 1` and primary Eisenstein prime `π ∈ ℤ[ω]` (`normE π = p`,
    `IsPrimaryE π`), `jacobi3E p π = π`. -/
theorem jacobi3E_eq_gen (hp3 : p % 3 = 1) {π : EisensteinInt}
    (hnorm : normE π = p) (hprim : IsPrimaryE π) :
    jacobi3E p π = π := by
  have hp : p.Prime := Fact.out
  obtain ⟨_, hw1, hw3, hw_ne1, hπ_zero⟩ := wRoot_spec hp3 hnorm
  have hnorm_c : normE (conjE π) = p := by rw [normE_conjE, hnorm]
  have hw2 := (wRoot_spec hp3 hnorm_c).2.1
  have hne_roots : wRoot p π ≠ wRoot p (conjE π) := by
    rw [(wRoot_conjE hp3 hnorm).2]
    intro h
    apply hw_ne1
    calc wRoot p π = wRoot p π * (wRoot p π) ^ 3 := by rw [hw3, mul_one]
      _ = (wRoot p π) ^ 2 * (wRoot p π) ^ 2 := by ring
      _ = wRoot p π * (wRoot p π) ^ 2 := by rw [← h]
      _ = 1 := by rw [show wRoot p π * (wRoot p π) ^ 2 = (wRoot p π) ^ 3 by ring, hw3]
  let J := jacobi3E p π
  have hdvd : (p : EisensteinInt) ∣ J * conjE π := by
    have hc_zero : valueE (conjE π) (wRoot p (conjE π)) = 0 := by
      rw [(wRoot_conjE hp3 hnorm).1, valueE_conjE,
          show -1 - (-1 - wRoot p π) = wRoot p π by ring, hπ_zero]
    apply split_dvd_eisenstein hne_roots
    · rw [← evalE_apply hw1, map_mul, evalE_apply, jacobi3E_evalE_zero hp3 hnorm, zero_mul]
    · rw [← evalE_apply hw2, map_mul, evalE_apply hw2 (conjE π), hc_zero, mul_zero]
  obtain ⟨u, hu⟩ := hdvd
  have hπ_prod : π * conjE π = (p : EisensteinInt) := by
    rw [mul_conjE_eq_normE, hnorm, Int.cast_natCast]
  have hpJ : (p : EisensteinInt) * J = (p : EisensteinInt) * (u * π) := by
    calc (p : EisensteinInt) * J = J * (π * conjE π) := by rw [hπ_prod, mul_comm]
      _ = (J * conjE π) * π := by ring
      _ = ((p : EisensteinInt) * u) * π := by rw [hu]
      _ = (p : EisensteinInt) * (u * π) := by ring
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hJ_uπ : J = u * π := by
    have ha : (p : ℤ) * J.a = (p : ℤ) * (u * π).a := by
      simpa using congrArg EisensteinInt.a hpJ
    have hb : (p : ℤ) * J.b = (p : ℤ) * (u * π).b := by
      simpa using congrArg EisensteinInt.b hpJ
    exact EisensteinInt.ext (mul_left_cancel₀ hp0 ha) (mul_left_cancel₀ hp0 hb)
  have hu_norm1 : normE u = 1 := by
    have hmul : normE J = normE u * normE π := by rw [hJ_uπ, normE_mul]
    rw [jacobi3E_norm_eq_p hp3 hnorm, hnorm] at hmul
    exact mul_right_cancel₀ hp0 (by linarith)
  have hJ_prim : IsPrimaryE J := jacobi3E_isPrimaryE hp3 hnorm
  rw [hJ_uπ] at hJ_prim
  have hu1 : u = 1 := primaryE_unit_eq_one hu_norm1 hprim hJ_prim
  dsimp [J] at hJ_uπ
  rw [hJ_uπ, hu1, one_mul]

/-- **Universal Eisenstein Cubic Pair Identity (`eisenstein_universal_cubic_pair_law`):**
    For all distinct primes `p ≠ q` (`p % 3 = 1`, `q % 3 = 1`), primary `π_p` (`normE π_p = p`,
    `IsPrimaryE π_p`), and `π_q` (`normE π_q = q`),
    `chi3E p π_p (q : ZMod p) * chi3E q π_q (p : ZMod q) * chi3E q π_q (evalE hw_q π_p) = 1`. -/
theorem eisenstein_universal_cubic_pair_law {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp3 : p % 3 = 1) (hq3 : q % 3 = 1) (hpq : p ≠ q)
    {π_p π_q : EisensteinInt}
    (hp_norm : normE π_p = p) (hp_prim : IsPrimaryE π_p)
    (hq_norm : normE π_q = q) :
    chi3E p π_p (q : ZMod p) *
      chi3E q π_q (p : ZMod q) *
      chi3E q π_q (evalE (wRoot_spec hq3 hq_norm).2.1 π_p) = 1 := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hJ : jacobi3E p π_p = π_p := jacobi3E_eq_gen hp3 hp_norm hp_prim
  have hg1_4 : (g1E p π_p) ^ 3 * g1E p π_p =
      ConvAlg.scalar ((p : EisensteinInt) * π_p) * g1E p π_p := by
    rw [g1E_cube_eq hp3 hp_norm, hJ, mul_assoc, sub_mul, unifE_mul_g1E hp3 hp_norm,
        sub_zero, ← mul_assoc, ← map_mul, mul_comm π_p (p : EisensteinInt)]
  have hg1_3m1 : ∀ m : ℕ, (g1E p π_p) ^ (3 * m + 1) =
      ConvAlg.scalar (((p : EisensteinInt) * π_p) ^ m) * g1E p π_p := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 3 * (m + 1) + 1 = (3 * m + 1) + 3 by omega, pow_add, ih,
          show (ConvAlg.scalar (((p : EisensteinInt) * π_p) ^ m) * g1E p π_p) * (g1E p π_p) ^ 3 =
            ConvAlg.scalar (((p : EisensteinInt) * π_p) ^ m) *
              ((g1E p π_p) ^ 3 * g1E p π_p) by ring,
          hg1_4, ← mul_assoc, ← map_mul, ← pow_succ]
  have hexp_q : 3 * ((q - 1) / 3) + 1 = q := by omega
  have hg1_q : (g1E p π_p) ^ q =
      ConvAlg.scalar (((p : EisensteinInt) * π_p) ^ ((q - 1) / 3)) * g1E p π_p := by
    have hg := hg1_3m1 ((q - 1) / 3)
    rwa [hexp_q] at hg
  have hw_q := (wRoot_spec hq3 hq_norm).2.1
  let φq : EisensteinInt →+* ZMod q := evalE hw_q
  let gq : ConvAlg p (ZMod q) := ConvAlg.map φq (g1E p π_p)
  have hrhs_1 : (gq ^ q).coeff 1 =
      (p : ZMod q) ^ ((q - 1) / 3) * (φq π_p) ^ ((q - 1) / 3) := by
    have hmap := congrArg (ConvAlg.map φq) hg1_q
    rw [map_pow, map_mul] at hmap
    have hc1 := congrFun (congrArg ConvAlg.coeff hmap) (1 : ZMod p)
    have hsc_map :
        ConvAlg.map φq (ConvAlg.scalar (p := p) (((p : EisensteinInt) * π_p) ^ ((q - 1) / 3))) =
          ConvAlg.scalar (p := p) (φq (((p : EisensteinInt) * π_p) ^ ((q - 1) / 3))) := by
      apply ConvAlg.ext; funext z
      change φq (if z = 0 then _ else 0) = if z = 0 then φq _ else 0
      by_cases hz : z = 0 <;> simp [hz]
    change (gq ^ q).coeff 1 = _ at hc1
    rw [hsc_map, ConvAlg.scalar_mul_coeff] at hc1
    have hgq1 : gq.coeff 1 = 1 := by
      change φq (chi3E p π_p 1) = 1
      rw [chi3E_one, map_one]
    rw [hgq1, mul_one, map_pow, map_mul, map_natCast, mul_pow] at hc1
    exact hc1
  have hq_nz_p : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hp hq]
    exact hpq
  have hlhs_1 : (gq ^ q).coeff 1 = φq (chi3E p π_p ((q : ZMod p)⁻¹)) := by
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
          if (1 : ZMod p) = (q : ZMod p) * x then φq (chi3E p π_p x) else 0 := by
      rw [mul_pow, ← map_pow, ConvAlg.basis_pow, ConvAlg.scalar_mul_coeff]
      have hpow_x : (gq.coeff x) ^ q = φq (chi3E p π_p x) := by
        change (φq (chi3E p π_p x)) ^ q = φq (chi3E p π_p x)
        rw [← map_pow, isThirdOrZeroE_pow_mod3 (chi3E_isThirdOrZero p π_p x) hq.pos hq3]
      rw [hpow_x]
      change φq (chi3E p π_p x) * (if (1 : ZMod p) = (q : ZMod p) * x then 1 else 0) = _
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
  apply evalE_inj_on_thirdOrZero hq3 hw_q
    (isThirdOrZeroE_mul
      (isThirdOrZeroE_mul (chi3E_isThirdOrZero p π_p (q : ZMod p))
        (chi3E_isThirdOrZero q π_q (p : ZMod q)))
      (chi3E_isThirdOrZero q π_q (φq π_p)))
    (Or.inr (Or.inl rfl))
  rw [map_mul, map_mul, map_one]
  change φq (chi3E p π_p (q : ZMod p)) * φq (chi3E q π_q (p : ZMod q)) *
      φq (chi3E q π_q (φq π_p)) = 1
  rw [evalE_chi3E hq3 hq_norm (p : ZMod q), evalE_chi3E hq3 hq_norm (φq π_p)]
  calc φq (chi3E p π_p (q : ZMod p)) * (p : ZMod q) ^ ((q - 1) / 3) *
        (φq π_p) ^ ((q - 1) / 3)
      = φq (chi3E p π_p (q : ZMod p)) *
          ((p : ZMod q) ^ ((q - 1) / 3) * (φq π_p) ^ ((q - 1) / 3)) := by ring
    _ = φq (chi3E p π_p (q : ZMod p)) * (gq ^ q).coeff 1 := by rw [← hrhs_1]
    _ = φq (chi3E p π_p (q : ZMod p)) * φq (chi3E p π_p ((q : ZMod p)⁻¹)) := by rw [hlhs_1]
    _ = 1 := by
          rw [← map_mul, ← chi3E_mul hp3 hp_norm, mul_inv_cancel₀ hq_nz_p, chi3E_one, map_one]

/-- **Eisenstein Cubic Reciprocity (`eisenstein_cubic_reciprocity`, Eisenstein 1844;
    Ireland & Rosen Ch. 9):**
    For all distinct primes `p ≠ q` (`p % 3 = 1`, `q % 3 = 1`) and primary Eisenstein primes
    `π_p, π_q ∈ ℤ[ω]` (`normE π_p = p`, `IsPrimaryE π_p`, `normE π_q = q`, `IsPrimaryE π_q`),
    `chi3E q π_q (evalE hw_q π_p) = chi3E p π_p (evalE hw_p π_q)`. -/
theorem eisenstein_cubic_reciprocity {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp3 : p % 3 = 1) (hq3 : q % 3 = 1) (hpq : p ≠ q)
    {π_p π_q : EisensteinInt}
    (hp_norm : normE π_p = p) (hp_prim : IsPrimaryE π_p)
    (hq_norm : normE π_q = q) (hq_prim : IsPrimaryE π_q) :
    chi3E q π_q (evalE (wRoot_spec hq3 hq_norm).2.1 π_p) =
      chi3E p π_p (evalE (wRoot_spec hp3 hp_norm).2.1 π_q) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have h1 := eisenstein_universal_cubic_pair_law hp3 hq3 hpq hp_norm hp_prim hq_norm
  have h2 := eisenstein_universal_cubic_pair_law hq3 hp3 hpq.symm hq_norm hq_prim hp_norm
  have hq_nz_p : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hp hq]; exact hpq
  have hp_nz_q : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hq hp]; exact hpq.symm
  let A := chi3E p π_p (q : ZMod p)
  let B := chi3E q π_q (p : ZMod q)
  have hAB_inv : conjE (A * B) * (A * B) = 1 := by
    rw [map_mul, show conjE A * conjE B * (A * B) =
      (A * conjE A) * (B * conjE B) by ring,
      isThirdUnitE_mul_conjE (chi3E_isThirdUnit hq_nz_p),
      isThirdUnitE_mul_conjE (chi3E_isThirdUnit hp_nz_q), mul_one]
  calc chi3E q π_q (evalE (wRoot_spec hq3 hq_norm).2.1 π_p)
      = conjE (A * B) * ((A * B) * chi3E q π_q (evalE (wRoot_spec hq3 hq_norm).2.1 π_p)) := by
          rw [← mul_assoc, hAB_inv, one_mul]
    _ = conjE (A * B) * 1 := by rw [h1]
    _ = conjE (A * B) * ((B * A) * chi3E p π_p (evalE (wRoot_spec hp3 hp_norm).2.1 π_q)) := by
          rw [h2]
    _ = (conjE (A * B) * (A * B)) * chi3E p π_p (evalE (wRoot_spec hp3 hp_norm).2.1 π_q) := by
          ring
    _ = chi3E p π_p (evalE (wRoot_spec hp3 hp_norm).2.1 π_q) := by rw [hAB_inv, one_mul]

end EisensteinGaussJacobi

/-! ## Section 4: Mutual Cubic-Nonresidue Criterion & Closed-Form Rational Cubic Cycle Holonomy -/

/-- Local cubic residuacity sign in `{-1, 0, 1} ⊂ ℤ` on `ZMod q` (`+1` when `u^((q-1)/3) = 1`,
    `-1` when `u ≠ 0` and `u^((q-1)/3) ≠ 1`). -/
def cubicUnitSign {q : ℕ} (u : ZMod q) : ℤ :=
  if u = 0 then 0 else if u ^ ((q - 1) / 3) = 1 then 1 else -1

/-- Rational cubic residuacity sign `ρ_3(x; r) ∈ {-1, 0, 1}` (`+1` iff `x^((r-1)/3) ≡ 1 (mod r)`
    for `r ∤ x`). -/
def rho3Rat (x : ℤ) (r : ℕ) : ℤ :=
  cubicUnitSign (x : ZMod r)

/-- Directed Eisenstein cubic place-matching sign `m_3(π_p, π_q) ∈ {±1}` at target modulus `q`:
    equals `+1` when `χ_3(π_p; π_q) = 1` (`valueE π_p (wRoot q π_q) ^ ((q-1)/3) = 1`) and `-1`
    otherwise. -/
def m3 (q : ℕ) [Fact q.Prime] (π_p π_q : EisensteinInt) : ℤ :=
  cubicUnitSign (valueE π_p (wRoot q π_q))

/-- Directed normalized cubic root sign `μ_p(q) ∈ {+1, -1}` at an oriented split prime `(p, π)`:
    equals `+1` if `(q : ZMod p)^((p-1)/3) = wRoot p π` (`χ_3(q; π) = ω`), and `-1` otherwise
    (`χ_3(q; π) = ω^2` on a cubic-nonresidue edge). -/
def cubicRootSign (p : ℕ) [Fact p.Prime] (π : EisensteinInt) (q : ℕ) : ℤ :=
  if (q : ZMod p) ^ ((p - 1) / 3) = wRoot p π then 1 else -1

private theorem chi3E_eq_one_iff {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    {π : EisensteinInt} (hnorm : normE π = p) {x : ZMod p} (hx : x ≠ 0) :
    chi3E p π x = 1 ↔ x ^ ((p - 1) / 3) = 1 := by
  constructor
  · intro h1
    rw [← evalE_chi3E hp3 hnorm x, h1, map_one]
  · intro hpow
    unfold chi3E
    simp [hx, hpow]

private theorem evalE_prime_ne_zero {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) {π_p : EisensteinInt} (hp_norm : normE π_p = p)
    {w : ZMod q} (hw : w ^ 2 + w + 1 = 0) :
    evalE hw π_p ≠ 0 ∧ evalE hw (conjE π_p) ≠ 0 ∧ (p : ZMod q) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hp_nz : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hq hp]
    exact hpq.symm
  have hprod : evalE hw π_p * evalE hw (conjE π_p) = (p : ZMod q) := by
    rw [← map_mul, mul_conjE_eq_normE, hp_norm, map_intCast, Int.cast_natCast]
  refine ⟨fun h0 => hp_nz (by rw [h0, zero_mul] at hprod; exact hprod.symm),
    fun h0 => hp_nz (by rw [h0, mul_zero] at hprod; exact hprod.symm), hp_nz⟩

private theorem nine_third_unit_pairs_classification {u v : EisensteinInt}
    (hu : IsThirdUnitE u) (hv : IsThirdUnitE v) :
    ((u = 1 ∧ v ≠ 1) ∨ (u ≠ 1 ∧ v = 1)) ↔ (u * v ≠ 1 ∧ u * conjE v ≠ 1) := by
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> decide

/-- **Rational Criterion for Reversible Eisenstein Cubic Place-Matching
    (`eisenstein_mutual_cubic_nonresidue_iff_reversible_match`):**
    For distinct primes `p ≠ q` (`p % 3 = 1`, `q % 3 = 1`) and primary Eisenstein primes
    `π_p, π_q ∈ ℤ[ω]` (`normE π_p = p`, `IsPrimaryE π_p`, `normE π_q = q`, `IsPrimaryE π_q`),
    exactly one of the two conjugate places `{π_q, conjE π_q}` satisfies `χ_3(π_p; ·) = 1`
    (and likewise in the reverse direction `q → p`) **if and only if** `p` and `q` are
    **mutually** cubic nonresidues over `ℚ`:
    `(p : ZMod q)^((q - 1) / 3) ≠ 1 ∧ (q : ZMod p)^((p - 1) / 3) ≠ 1`. -/
theorem eisenstein_mutual_cubic_nonresidue_iff_reversible_match
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp3 : p % 3 = 1) (hq3 : q % 3 = 1) (hpq : p ≠ q)
    {π_p π_q : EisensteinInt}
    (hp_norm : normE π_p = p) (hp_prim : IsPrimaryE π_p)
    (hq_norm : normE π_q = q) (hq_prim : IsPrimaryE π_q) :
    let hw_q := (wRoot_spec hq3 hq_norm).2.1
    let hw_q_bar := (wRoot_spec hq3 (by rw [normE_conjE, hq_norm] : normE (conjE π_q) = q)).2.1
    let hw_p := (wRoot_spec hp3 hp_norm).2.1
    let hw_p_bar := (wRoot_spec hp3 (by rw [normE_conjE, hp_norm] : normE (conjE π_p) = p)).2.1
    let u_pq := chi3E q π_q (evalE hw_q π_p)
    let u_pq_bar := chi3E q (conjE π_q) (evalE hw_q_bar π_p)
    let u_qp := chi3E p π_p (evalE hw_p π_q)
    let u_qp_bar := chi3E p (conjE π_p) (evalE hw_p_bar π_q)
    (((u_pq = 1 ∧ u_pq_bar ≠ 1) ∨ (u_pq ≠ 1 ∧ u_pq_bar = 1)) ↔
      (p : ZMod q) ^ ((q - 1) / 3) ≠ 1 ∧ (q : ZMod p) ^ ((p - 1) / 3) ≠ 1) ∧
    (((u_qp = 1 ∧ u_qp_bar ≠ 1) ∨ (u_qp ≠ 1 ∧ u_qp_bar = 1)) ↔
      (p : ZMod q) ^ ((q - 1) / 3) ≠ 1 ∧ (q : ZMod p) ^ ((p - 1) / 3) ≠ 1) := by
  have hq_norm_c : normE (conjE π_q) = q := by rw [normE_conjE, hq_norm]
  have hp_norm_c : normE (conjE π_p) = p := by rw [normE_conjE, hp_norm]
  have hq_prim_c : IsPrimaryE (conjE π_q) := (isPrimaryE_conjE_iff π_q).mpr hq_prim
  have hp_prim_c : IsPrimaryE (conjE π_p) := (isPrimaryE_conjE_iff π_p).mpr hp_prim
  intro hw_q hw_q_bar hw_p hw_p_bar u_pq u_pq_bar u_qp u_qp_bar
  obtain ⟨hv_p_nz, hv_pbar_nz, hp_nz_q⟩ := evalE_prime_ne_zero hpq hp_norm hw_q
  obtain ⟨_, _, hq_nz_p⟩ := evalE_prime_ne_zero hpq.symm hq_norm hw_p
  let v := chi3E q π_q (evalE hw_q (conjE π_p))
  have hu_unit : IsThirdUnitE u_pq := chi3E_isThirdUnit hv_p_nz
  have hv_unit : IsThirdUnitE v := chi3E_isThirdUnit hv_pbar_nz
  have hev_swap_q : evalE hw_q_bar π_p = evalE hw_q (conjE π_p) := by
    rw [evalE_apply, evalE_apply, (wRoot_conjE hq3 hq_norm).1, valueE_conjE]
  have hubar_eq : u_pq_bar = conjE v := by
    dsimp [u_pq_bar, v]
    rw [hev_swap_q, chi3E_conjE_gen hq3 hq_norm]
  have hubar_one_iff : u_pq_bar = 1 ↔ v = 1 := by
    rw [hubar_eq]
    exact ⟨fun h => by rw [← conjE_involutive v, h, map_one], fun h => by rw [h, map_one]⟩
  have hchi_pq : chi3E q π_q (p : ZMod q) = u_pq * v := by
    dsimp [u_pq, v]
    rw [← chi3E_mul hq3 hq_norm, ← map_mul, mul_conjE_eq_normE, hp_norm,
        map_intCast, Int.cast_natCast]
  have hrec1 : chi3E p π_p (evalE hw_p π_q) = u_pq :=
    (eisenstein_cubic_reciprocity hp3 hq3 hpq hp_norm hp_prim hq_norm hq_prim).symm
  have hrec2 : chi3E p π_p (evalE hw_p (conjE π_q)) = u_pq_bar :=
    (eisenstein_cubic_reciprocity hp3 hq3 hpq hp_norm hp_prim hq_norm_c hq_prim_c).symm
  have hchi_qp : chi3E p π_p (q : ZMod p) = u_pq * conjE v := by
    rw [← hubar_eq, ← hrec1, ← hrec2, ← chi3E_mul hp3 hp_norm, ← map_mul,
        mul_conjE_eq_normE, hq_norm, map_intCast, Int.cast_natCast]
  have hp_nonres_iff : (p : ZMod q) ^ ((q - 1) / 3) ≠ 1 ↔ u_pq * v ≠ 1 :=
    not_congr ((chi3E_eq_one_iff hq3 hq_norm hp_nz_q).symm.trans (by rw [hchi_pq]))
  have hq_nonres_iff : (q : ZMod p) ^ ((p - 1) / 3) ≠ 1 ↔ u_pq * conjE v ≠ 1 :=
    not_congr ((chi3E_eq_one_iff hp3 hp_norm hq_nz_p).symm.trans (by rw [hchi_qp]))
  have hdir1 : ((u_pq = 1 ∧ u_pq_bar ≠ 1) ∨ (u_pq ≠ 1 ∧ u_pq_bar = 1)) ↔
      (p : ZMod q) ^ ((q - 1) / 3) ≠ 1 ∧ (q : ZMod p) ^ ((p - 1) / 3) ≠ 1 := by
    simp only [Ne, hubar_one_iff]
    rw [← Ne, ← Ne, ← Ne, ← Ne] at *
    exact (nine_third_unit_pairs_classification hu_unit hv_unit).trans
      (and_congr hp_nonres_iff.symm hq_nonres_iff.symm)
  have hu_qp_eq : u_qp = u_pq := hrec1
  have hu_qp_bar_eq : u_qp_bar = v := by
    dsimp [u_qp_bar]
    have hev_swap_p : evalE hw_p_bar π_q = evalE hw_p (conjE π_q) := by
      rw [evalE_apply, evalE_apply, (wRoot_conjE hp3 hp_norm).1, valueE_conjE]
    rw [hev_swap_p, chi3E_conjE_gen hp3 hp_norm, hrec2, hubar_eq, conjE_involutive]
  have hdir2 : ((u_qp = 1 ∧ u_qp_bar ≠ 1) ∨ (u_qp ≠ 1 ∧ u_qp_bar = 1)) ↔
      (p : ZMod q) ^ ((q - 1) / 3) ≠ 1 ∧ (q : ZMod p) ^ ((p - 1) / 3) ≠ 1 := by
    rw [hu_qp_eq, hu_qp_bar_eq]
    exact (nine_third_unit_pairs_classification hu_unit hv_unit).trans
      (and_congr hp_nonres_iff.symm hq_nonres_iff.symm)
  exact ⟨hdir1, hdir2⟩

private theorem cubicRootSign_of_chi3E {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    {π : EisensteinInt} (hnorm : normE π = p) {q : ℕ}
    (hq_nz : (q : ZMod p) ≠ 0) :
    (chi3E p π (q : ZMod p) = omegaE → cubicRootSign p π q = 1) ∧
    (chi3E p π (q : ZMod p) = -(1 + omegaE) → cubicRootSign p π q = -1) := by
  have hw_ne1 := (wRoot_spec hp3 hnorm).2.2.2.1
  constructor
  · intro hω
    have hev : (q : ZMod p) ^ ((p - 1) / 3) = wRoot p π := by
      rw [← evalE_chi3E hp3 hnorm (q : ZMod p), hω, evalE_apply]
      simp [valueE, omegaE]
    unfold cubicRootSign; simp [hev]
  · intro hω2
    have hnot : (q : ZMod p) ^ ((p - 1) / 3) ≠ wRoot p π := by
      intro hev
      have h1 : chi3E p π (q : ZMod p) = omegaE := by
        unfold chi3E; simp [hq_nz, hev, hw_ne1]
      rw [h1] at hω2
      exact (by decide : omegaE ≠ -(1 + omegaE)) hω2
    unfold cubicRootSign; simp [hnot]

private theorem four_third_unit_cases {u v : EisensteinInt}
    (hu : IsThirdUnitE u) (hv : IsThirdUnitE v)
    (huv : u * v ≠ 1) (hucv : u * conjE v ≠ 1) :
    (u = 1 ∧ v = omegaE) ∨ (u = 1 ∧ v = -(1 + omegaE)) ∨
    (u = omegaE ∧ v = 1) ∨ (u = -(1 + omegaE) ∧ v = 1) := by
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    revert huv hucv <;> decide

/-- **Eisenstein Pair Sign Symmetry, Reversibility, & Factorization (`eisenstein_pair_sign_factorization`):**
    On every mutual cubic-nonresidue edge `(p : ZMod q)^((q - 1) / 3) ≠ 1 ∧ (q : ZMod p)^((p - 1) / 3) ≠ 1`
    between distinct primes `p ≠ q` (`p % 3 = 1`, `q % 3 = 1`) with primary `π_p, π_q ∈ ℤ[ω]`:
    1. `m3 q π_p π_q ∈ {1, -1}` and `m3 q π_p π_q = m3 p π_q π_p` (symmetry);
    2. `m3` reverses sign under complex conjugation at either endpoint (`conjE π_p` or `conjE π_q`);
    3. `m3 q π_p π_q = -(cubicRootSign p π_p q * cubicRootSign q π_q p)`. -/
theorem eisenstein_pair_sign_factorization {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp3 : p % 3 = 1) (hq3 : q % 3 = 1) (hpq : p ≠ q)
    {π_p π_q : EisensteinInt}
    (hp_norm : normE π_p = p) (hp_prim : IsPrimaryE π_p)
    (hq_norm : normE π_q = q) (hq_prim : IsPrimaryE π_q)
    (hmut_pq : (p : ZMod q) ^ ((q - 1) / 3) ≠ 1)
    (hmut_qp : (q : ZMod p) ^ ((p - 1) / 3) ≠ 1) :
    (m3 q π_p π_q = 1 ∨ m3 q π_p π_q = -1) ∧
    m3 q π_p π_q = m3 p π_q π_p ∧
    m3 q (conjE π_p) π_q = -m3 q π_p π_q ∧
    m3 q π_p (conjE π_q) = -m3 q π_p π_q ∧
    m3 q π_p π_q = -(cubicRootSign p π_p q * cubicRootSign q π_q p) := by
  have hw_q := (wRoot_spec hq3 hq_norm).2.1
  have hw_p := (wRoot_spec hp3 hp_norm).2.1
  have hq_norm_c : normE (conjE π_q) = q := by rw [normE_conjE, hq_norm]
  have hq_prim_c : IsPrimaryE (conjE π_q) := (isPrimaryE_conjE_iff π_q).mpr hq_prim
  obtain ⟨hv_p_nz, hv_pbar_nz, hp_nz_q⟩ := evalE_prime_ne_zero hpq hp_norm hw_q
  obtain ⟨hv_q_nz, _, hq_nz_p⟩ := evalE_prime_ne_zero hpq.symm hq_norm hw_p
  let u := chi3E q π_q (evalE hw_q π_p)
  let v := chi3E q π_q (evalE hw_q (conjE π_p))
  have hu_unit : IsThirdUnitE u := chi3E_isThirdUnit hv_p_nz
  have hv_unit : IsThirdUnitE v := chi3E_isThirdUnit hv_pbar_nz
  have hrec := eisenstein_cubic_reciprocity hp3 hq3 hpq hp_norm hp_prim hq_norm hq_prim
  have hrec_c := eisenstein_cubic_reciprocity hp3 hq3 hpq hp_norm hp_prim hq_norm_c hq_prim_c
  have hm3_pq_one : m3 q π_p π_q = if u = 1 then 1 else -1 := by
    unfold m3 cubicUnitSign
    have hnz : valueE π_p (wRoot q π_q) ≠ 0 := hv_p_nz
    simp only [hnz, ↓reduceIte]
    by_cases h1 : u = 1
    · have hp1 : valueE π_p (wRoot q π_q) ^ ((q - 1) / 3) = 1 :=
        (chi3E_eq_one_iff hq3 hq_norm hv_p_nz).mp h1
      simp only [h1, hp1, ↓reduceIte]
    · have hp1 : valueE π_p (wRoot q π_q) ^ ((q - 1) / 3) ≠ 1 :=
        fun hp => h1 ((chi3E_eq_one_iff hq3 hq_norm hv_p_nz).mpr hp)
      simp only [h1, hp1, ↓reduceIte]
  have hm3_qp_one : m3 p π_q π_p = if u = 1 then 1 else -1 := by
    unfold m3 cubicUnitSign
    have hnz : valueE π_q (wRoot p π_p) ≠ 0 := hv_q_nz
    simp only [hnz, ↓reduceIte]
    by_cases h1 : u = 1
    · have h1' : chi3E p π_p (evalE hw_p π_q) = 1 := hrec.symm.trans h1
      have hp1 : valueE π_q (wRoot p π_p) ^ ((p - 1) / 3) = 1 :=
        (chi3E_eq_one_iff hp3 hp_norm hv_q_nz).mp h1'
      simp only [h1, hp1, ↓reduceIte]
    · have hp1 : valueE π_q (wRoot p π_p) ^ ((p - 1) / 3) ≠ 1 :=
        fun hp => h1 (hrec.trans ((chi3E_eq_one_iff hp3 hp_norm hv_q_nz).mpr hp))
      simp only [h1, hp1, ↓reduceIte]
  have hm3_conj_p : m3 q (conjE π_p) π_q = if v = 1 then 1 else -1 := by
    unfold m3 cubicUnitSign
    have hnz : valueE (conjE π_p) (wRoot q π_q) ≠ 0 := hv_pbar_nz
    simp only [hnz, ↓reduceIte]
    by_cases h1 : v = 1
    · have hp1 : valueE (conjE π_p) (wRoot q π_q) ^ ((q - 1) / 3) = 1 :=
        (chi3E_eq_one_iff hq3 hq_norm hv_pbar_nz).mp h1
      simp only [h1, hp1, ↓reduceIte]
    · have hp1 : valueE (conjE π_p) (wRoot q π_q) ^ ((q - 1) / 3) ≠ 1 :=
        fun hp => h1 ((chi3E_eq_one_iff hq3 hq_norm hv_pbar_nz).mpr hp)
      simp only [h1, hp1, ↓reduceIte]
  have hm3_conj_q : m3 q π_p (conjE π_q) = m3 q (conjE π_p) π_q := by
    unfold m3
    rw [(wRoot_conjE hq3 hq_norm).1, ← valueE_conjE]
  have hchi_pq : chi3E q π_q (p : ZMod q) = u * v := by
    dsimp [u, v]
    rw [← chi3E_mul hq3 hq_norm, ← map_mul, mul_conjE_eq_normE, hp_norm,
        map_intCast, Int.cast_natCast]
  have hchi_qp : chi3E p π_p (q : ZMod p) = u * conjE v := by
    have hw_q_bar := (wRoot_spec hq3 hq_norm_c).2.1
    have hbar : chi3E p π_p (evalE hw_p (conjE π_q)) = conjE v := by
      rw [← hrec_c]
      have hev : evalE hw_q_bar π_p = evalE hw_q (conjE π_p) := by
        rw [evalE_apply, evalE_apply, (wRoot_conjE hq3 hq_norm).1, valueE_conjE]
      rw [hev, chi3E_conjE_gen hq3 hq_norm]
    calc chi3E p π_p (q : ZMod p)
        = chi3E p π_p (evalE hw_p π_q) * chi3E p π_p (evalE hw_p (conjE π_q)) := by
            rw [← chi3E_mul hp3 hp_norm, ← map_mul, mul_conjE_eq_normE, hq_norm,
                map_intCast, Int.cast_natCast]
      _ = u * conjE v := by rw [← hrec, hbar]
  have huv_ne1 : u * v ≠ 1 := by
    rw [← hchi_pq]; intro h1
    exact hmut_pq ((chi3E_eq_one_iff hq3 hq_norm hp_nz_q).mp h1)
  have hucv_ne1 : u * conjE v ≠ 1 := by
    rw [← hchi_qp]; intro h1
    exact hmut_qp ((chi3E_eq_one_iff hp3 hp_norm hq_nz_p).mp h1)
  have hmu_p := cubicRootSign_of_chi3E hp3 hp_norm hq_nz_p
  have hmu_q := cubicRootSign_of_chi3E hq3 hq_norm hp_nz_q
  have hfour_cases := four_third_unit_cases hu_unit hv_unit huv_ne1 hucv_ne1
  have hpm : m3 q π_p π_q = 1 ∨ m3 q π_p π_q = -1 := by
    rw [hm3_pq_one]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hsym : m3 q π_p π_q = m3 p π_q π_p := hm3_pq_one.trans hm3_qp_one.symm
  rcases hfour_cases with ⟨hu1, hv_w⟩ | ⟨hu1, hv_w2⟩ | ⟨hu_w, hv1⟩ | ⟨hu_w2, hv1⟩
  · have hqp_w2 : chi3E p π_p (q : ZMod p) = -(1 + omegaE) := by
      rw [hchi_qp, hu1, hv_w]; decide
    have hpq_w : chi3E q π_q (p : ZMod q) = omegaE := by
      rw [hchi_pq, hu1, hv_w]; decide
    have hv_ne1 : v ≠ 1 := by rw [hv_w]; decide
    refine ⟨hpm, hsym, ?_, ?_, ?_⟩
    · rw [hm3_conj_p, hm3_pq_one]; simp only [hu1, hv_ne1, ↓reduceIte]
    · rw [hm3_conj_q, hm3_conj_p, hm3_pq_one]; simp only [hu1, hv_ne1, ↓reduceIte]
    · rw [hm3_pq_one, hmu_p.2 hqp_w2, hmu_q.1 hpq_w]; simp only [hu1, ↓reduceIte]; decide
  · have hqp_w : chi3E p π_p (q : ZMod p) = omegaE := by
      rw [hchi_qp, hu1, hv_w2]; decide
    have hpq_w2 : chi3E q π_q (p : ZMod q) = -(1 + omegaE) := by
      rw [hchi_pq, hu1, hv_w2]; decide
    have hv_ne1 : v ≠ 1 := by rw [hv_w2]; decide
    refine ⟨hpm, hsym, ?_, ?_, ?_⟩
    · rw [hm3_conj_p, hm3_pq_one]; simp only [hu1, hv_ne1, ↓reduceIte]
    · rw [hm3_conj_q, hm3_conj_p, hm3_pq_one]; simp only [hu1, hv_ne1, ↓reduceIte]
    · rw [hm3_pq_one, hmu_p.1 hqp_w, hmu_q.2 hpq_w2]; simp only [hu1, ↓reduceIte]; decide
  · have hqp_w : chi3E p π_p (q : ZMod p) = omegaE := by
      rw [hchi_qp, hu_w, hv1]; decide
    have hpq_w : chi3E q π_q (p : ZMod q) = omegaE := by
      rw [hchi_pq, hu_w, hv1]; decide
    have hu_ne1 : u ≠ 1 := by rw [hu_w]; decide
    refine ⟨hpm, hsym, ?_, ?_, ?_⟩
    · rw [hm3_conj_p, hm3_pq_one]; simp only [hu_ne1, hv1, ↓reduceIte]; decide
    · rw [hm3_conj_q, hm3_conj_p, hm3_pq_one]; simp only [hu_ne1, hv1, ↓reduceIte]; decide
    · rw [hm3_pq_one, hmu_p.1 hqp_w, hmu_q.1 hpq_w]; simp only [hu_ne1, ↓reduceIte]; decide
  · have hqp_w2 : chi3E p π_p (q : ZMod p) = -(1 + omegaE) := by
      rw [hchi_qp, hu_w2, hv1]; decide
    have hpq_w2 : chi3E q π_q (p : ZMod q) = -(1 + omegaE) := by
      rw [hchi_pq, hu_w2, hv1]; decide
    have hu_ne1 : u ≠ 1 := by rw [hu_w2]; decide
    refine ⟨hpm, hsym, ?_, ?_, ?_⟩
    · rw [hm3_conj_p, hm3_pq_one]; simp only [hu_ne1, hv1, ↓reduceIte]; decide
    · rw [hm3_conj_q, hm3_conj_p, hm3_pq_one]; simp only [hu_ne1, hv1, ↓reduceIte]; decide
    · rw [hm3_pq_one, hmu_p.2 hqp_w2, hmu_q.2 hpq_w2]; simp only [hu_ne1, ↓reduceIte]; decide

private theorem vertex_cubic_regroup {r p_prev p_next : ℕ}
    [Fact r.Prime] [Fact p_prev.Prime] [Fact p_next.Prime]
    (hr3 : r % 3 = 1) (hne1 : p_prev ≠ r) (hne2 : p_next ≠ r)
    {π_r : EisensteinInt} (hr_norm : normE π_r = r)
    (h1 : (p_prev : ZMod r) ^ ((r - 1) / 3) ≠ 1)
    (h2 : (p_next : ZMod r) ^ ((r - 1) / 3) ≠ 1) :
    -(cubicRootSign r π_r p_prev * cubicRootSign r π_r p_next) =
      rho3Rat ((p_prev * p_next : ℕ) : ℤ) r := by
  have hr : r.Prime := Fact.out
  have hp1 : p_prev.Prime := Fact.out
  have hp2 : p_next.Prime := Fact.out
  obtain ⟨_, hw, hw3, hw_ne1, _⟩ := wRoot_spec hr3 hr_norm
  have h1_nz : (p_prev : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hr hp1]
    exact hne1.symm
  have h2_nz : (p_next : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hr hp2]
    exact hne2.symm
  have hmul_nz : (p_prev : ZMod r) * (p_next : ZMod r) ≠ 0 := mul_ne_zero h1_nz h2_nz
  have hcast : (((p_prev * p_next : ℕ) : ℤ) : ZMod r) = (p_prev : ZMod r) * (p_next : ZMod r) := by
    push_cast; rfl
  have hw2_eq : -1 - wRoot r π_r = (wRoot r π_r) ^ 2 := by linear_combination -hw
  have hw2_ne1 : (wRoot r π_r) ^ 2 ≠ 1 := by
    intro hsq1
    apply hw_ne1
    calc wRoot r π_r = wRoot r π_r * 1 := (mul_one _).symm
      _ = wRoot r π_r * (wRoot r π_r) ^ 2 := by rw [← hsq1]
      _ = (wRoot r π_r) ^ 3 := by ring
      _ = 1 := hw3
  have hc1 : (p_prev : ZMod r) ^ ((r - 1) / 3) = wRoot r π_r ∨
      ((p_prev : ZMod r) ^ ((r - 1) / 3) ≠ wRoot r π_r ∧
        (p_prev : ZMod r) ^ ((r - 1) / 3) = (wRoot r π_r) ^ 2) := by
    rcases cubic_pow_three_cases hr3 hw h1_nz with c1 | cw | cw2
    · exact (h1 c1).elim
    · exact Or.inl cw
    · refine Or.inr ⟨?_, cw2.trans hw2_eq⟩
      rw [cw2, hw2_eq]
      intro heq
      apply hw_ne1
      calc wRoot r π_r = wRoot r π_r * (wRoot r π_r) ^ 3 := by rw [hw3, mul_one]
        _ = (wRoot r π_r) ^ 2 * (wRoot r π_r) ^ 2 := by ring
        _ = (wRoot r π_r) ^ 2 * wRoot r π_r := by rw [heq]
        _ = 1 := by rw [show (wRoot r π_r) ^ 2 * wRoot r π_r = (wRoot r π_r) ^ 3 by ring, hw3]
  have hc2 : (p_next : ZMod r) ^ ((r - 1) / 3) = wRoot r π_r ∨
      ((p_next : ZMod r) ^ ((r - 1) / 3) ≠ wRoot r π_r ∧
        (p_next : ZMod r) ^ ((r - 1) / 3) = (wRoot r π_r) ^ 2) := by
    rcases cubic_pow_three_cases hr3 hw h2_nz with c1 | cw | cw2
    · exact (h2 c1).elim
    · exact Or.inl cw
    · refine Or.inr ⟨?_, cw2.trans hw2_eq⟩
      rw [cw2, hw2_eq]
      intro heq
      apply hw_ne1
      calc wRoot r π_r = wRoot r π_r * (wRoot r π_r) ^ 3 := by rw [hw3, mul_one]
        _ = (wRoot r π_r) ^ 2 * (wRoot r π_r) ^ 2 := by ring
        _ = (wRoot r π_r) ^ 2 * wRoot r π_r := by rw [heq]
        _ = 1 := by rw [show (wRoot r π_r) ^ 2 * wRoot r π_r = (wRoot r π_r) ^ 3 by ring, hw3]
  unfold rho3Rat
  rw [hcast]
  unfold cubicUnitSign cubicRootSign
  simp only [hmul_nz, ↓reduceIte, mul_pow]
  rcases hc1 with h1w | ⟨h1nw, h1w2⟩ <;> rcases hc2 with h2w | ⟨h2nw, h2w2⟩
  · simp only [h1w, h2w, ↓reduceIte]
    rw [show wRoot r π_r * wRoot r π_r = (wRoot r π_r) ^ 2 by ring]
    simp only [hw2_ne1, ↓reduceIte]
    norm_num
  · simp only [h1w, h2nw, ↓reduceIte]
    rw [h2w2, show wRoot r π_r * (wRoot r π_r) ^ 2 = (wRoot r π_r) ^ 3 by ring, hw3]
    simp only [↓reduceIte]
    norm_num
  · simp only [h1nw, h2w, ↓reduceIte]
    rw [h1w2, show (wRoot r π_r) ^ 2 * wRoot r π_r = (wRoot r π_r) ^ 3 by ring, hw3]
    simp only [↓reduceIte]
    norm_num
  · simp only [h1nw, h2nw, ↓reduceIte]
    rw [h1w2, h2w2, show (wRoot r π_r) ^ 2 * (wRoot r π_r) ^ 2 =
      (wRoot r π_r) ^ 3 * wRoot r π_r by ring, hw3, one_mul]
    simp only [hw_ne1, ↓reduceIte]
    norm_num

/-- **Closed-Form Arbitrary `k`-Cycle Rational Cubic Holonomy in `ℤ[ω]`
    (`eisenstein_arbitrary_cycle_rational_cubic_holonomy`):**
    For **every** closed mutual cubic-nonresidue cycle `P : ZMod (n + 1) → ℕ` of split primes
    (`P i % 3 = 1`, `P i ≠ P (i + 1)`, `(P i)^((P_{i+1}-1)/3) ≢ 1 (mod P_{i+1})`,
    `(P_{i+1})^((P_i-1)/3) ≢ 1 (mod P_i)`) and **any** primary Eisenstein choices
    `gen : ZMod (n + 1) → ℤ[ω]` (`normE (gen i) = P i`, `IsPrimaryE (gen i)`),
    `(∏ i, m3 (P (i + 1)) (gen i) (gen (i + 1))) =
     ∏ i, rho3Rat ((P (i - 1) * P (i + 1) : ℕ) : ℤ) (P i)`. -/
theorem eisenstein_arbitrary_cycle_rational_cubic_holonomy {n : ℕ}
    (P : ZMod (n + 1) → ℕ) [∀ i, Fact (P i).Prime]
    (gen : ZMod (n + 1) → EisensteinInt)
    (hmod3 : ∀ i, P i % 3 = 1)
    (hne : ∀ i, P i ≠ P (i + 1))
    (hnorm : ∀ i, normE (gen i) = P i)
    (hprim : ∀ i, IsPrimaryE (gen i))
    (hmut : ∀ i,
      (P i : ZMod (P (i + 1))) ^ ((P (i + 1) - 1) / 3) ≠ 1 ∧
      (P (i + 1) : ZMod (P i)) ^ ((P i - 1) / 3) ≠ 1) :
    (∏ i : ZMod (n + 1), m3 (P (i + 1)) (gen i) (gen (i + 1))) =
      ∏ i : ZMod (n + 1), rho3Rat ((P (i - 1) * P (i + 1) : ℕ) : ℤ) (P i) := by
  let mIdx : ZMod (n + 1) → ZMod (n + 1) → ℤ := fun i j => m3 (P j) (gen i) (gen j)
  let εIdx : ZMod (n + 1) → ZMod (n + 1) → ℤ := fun i j => cubicRootSign (P i) (gen i) (P j)
  have hregroup := abstract_signed_cycle_regroup (V := ZMod (n + 1)) id mIdx εIdx fun i =>
    (eisenstein_pair_sign_factorization (hmod3 i) (hmod3 (i + 1)) (hne i)
      (hnorm i) (hprim i) (hnorm (i + 1)) (hprim (i + 1))
      (hmut i).1 (hmut i).2).2.2.2.2
  dsimp only [id, mIdx, εIdx] at hregroup
  rw [hregroup]
  refine prod_congr rfl fun i _ => ?_
  have hprev_ne : P (i - 1) ≠ P i := by
    have h := hne (i - 1); rwa [sub_add_cancel] at h
  have hprev_nonres : (P (i - 1) : ZMod (P i)) ^ ((P i - 1) / 3) ≠ 1 := by
    have h := (hmut (i - 1)).1; rwa [sub_add_cancel] at h
  exact vertex_cubic_regroup (hmod3 i) hprev_ne (hne i).symm (hnorm i) hprev_nonres (hmut i).2

/-- **Eisenstein Rational Cubic Triangle Holonomy (`eisenstein_triangle_rational_cubic_holonomy`):**
    Specializing `eisenstein_arbitrary_cycle_rational_cubic_holonomy` to `3`-cycles (`ZMod 3`),
    for any pairwise mutual cubic-nonresidue triple `(p, q, r)` (`% 3 = 1`) and primary
    Eisenstein primes `(π_p, π_q, π_r)`:
    `m3 q π_p π_q * m3 r π_q π_r * m3 r π_p π_r =
     rho3Rat (p * q) r * rho3Rat (q * r) p * rho3Rat (p * r) q`. -/
theorem eisenstein_triangle_rational_cubic_holonomy {p q r : ℕ}
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hp3 : p % 3 = 1) (hq3 : q % 3 = 1) (hr3 : r % 3 = 1)
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r)
    {π_p π_q π_r : EisensteinInt}
    (hp_norm : normE π_p = p) (hp_prim : IsPrimaryE π_p)
    (hq_norm : normE π_q = q) (hq_prim : IsPrimaryE π_q)
    (hr_norm : normE π_r = r) (hr_prim : IsPrimaryE π_r)
    (hmut_pq : (p : ZMod q) ^ ((q - 1) / 3) ≠ 1 ∧ (q : ZMod p) ^ ((p - 1) / 3) ≠ 1)
    (hmut_qr : (q : ZMod r) ^ ((r - 1) / 3) ≠ 1 ∧ (r : ZMod q) ^ ((q - 1) / 3) ≠ 1)
    (hmut_rp : (r : ZMod p) ^ ((p - 1) / 3) ≠ 1 ∧ (p : ZMod r) ^ ((r - 1) / 3) ≠ 1) :
    m3 q π_p π_q * m3 r π_q π_r * m3 r π_p π_r =
      rho3Rat ((p * q : ℕ) : ℤ) r *
        rho3Rat ((q * r : ℕ) : ℤ) p *
        rho3Rat ((p * r : ℕ) : ℤ) q := by
  let P : ZMod 3 → ℕ := ![p, q, r]
  let gen : ZMod 3 → EisensteinInt := ![π_p, π_q, π_r]
  have instP : ∀ i : ZMod 3, Fact (P i).Prime := by
    intro i; fin_cases i <;> (dsimp [P]; infer_instance)
  have hcyc := eisenstein_arbitrary_cycle_rational_cubic_holonomy (n := 2) P gen
    (fun i => by fin_cases i <;> [exact hp3; exact hq3; exact hr3])
    (fun i => by fin_cases i <;> [exact hpq; exact hqr; exact hpr.symm])
    (fun i => by fin_cases i <;> [exact hp_norm; exact hq_norm; exact hr_norm])
    (fun i => by fin_cases i <;> [exact hp_prim; exact hq_prim; exact hr_prim])
    (fun i => by fin_cases i <;> [exact hmut_pq; exact hmut_qr; exact hmut_rp])
  have hsym_rp : m3 p π_r π_p = m3 r π_p π_r :=
    (eisenstein_pair_sign_factorization hr3 hp3 hpr.symm
      hr_norm hr_prim hp_norm hp_prim hmut_rp.1 hmut_rp.2).2.1
  have hlhs : (∏ i : ZMod 3, m3 (P (i + 1)) (gen i) (gen (i + 1))) =
      m3 q π_p π_q * m3 r π_q π_r * m3 p π_r π_p :=
    Fin.prod_univ_three _
  have hrhs : (∏ i : ZMod 3, rho3Rat ((P (i - 1) * P (i + 1) : ℕ) : ℤ) (P i)) =
      rho3Rat ((r * q : ℕ) : ℤ) p *
        rho3Rat ((p * r : ℕ) : ℤ) q *
        rho3Rat ((q * p : ℕ) : ℤ) r :=
    Fin.prod_univ_three _
  rw [hlhs, hsym_rp, hrhs, Nat.mul_comm r q, Nat.mul_comm q p] at hcyc
  linarith [show rho3Rat ((q * r : ℕ) : ℤ) p * rho3Rat ((p * r : ℕ) : ℤ) q *
      rho3Rat ((p * q : ℕ) : ℤ) r =
    rho3Rat ((p * q : ℕ) : ℤ) r * rho3Rat ((q * r : ℕ) : ℤ) p *
      rho3Rat ((p * r : ℕ) : ℤ) q by ring]

/-! ## Section 5: Concrete Minimal Witnesses in `ℤ[ω]` (`{13, 19, 43}` & Chordless `7 → 37 → 13 → 61 → 7`) -/

def πE7 : EisensteinInt := ⟨2, 3⟩
def πE13 : EisensteinInt := ⟨-1, 3⟩
def πE19 : EisensteinInt := ⟨5, 3⟩
def πE37 : EisensteinInt := ⟨-4, 3⟩
def πE43 : EisensteinInt := ⟨-1, 6⟩
def πE61 : EisensteinInt := ⟨5, 9⟩

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance : Fact (Nat.Prime 37) := ⟨by decide⟩
local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local instance : Fact (Nat.Prime 61) := ⟨by decide⟩

private theorem wRoot_eq_of_mul {p : ℕ} [Fact p.Prime] {π : EisensteinInt} {w : ZMod p}
    (hb : (π.b : ZMod p) ≠ 0) (heq : -(π.a : ZMod p) = w * (π.b : ZMod p)) :
    wRoot p π = w := by
  rw [wRoot, div_eq_iff hb, heq]

/-- **Minimal Negative Eisenstein Triangle `{13, 19, 43}` & Minimal Chordless Negative 4-Cycle
    `7 → 37 → 13 → 61 → 7` (`eisenstein_minimal_witnesses_13_19_43_and_7_37_13_61`):**
    1. Primary Eisenstein prime certification for `πE7, πE13, πE19, πE37, πE43, πE61`;
    2. `{13, 19, 43}` (minimal negative cubic-matching triangle by both largest prime and sum):
       all 3 edges are mutual cubic nonresidues, `[ρ_3(19·43; 13), ρ_3(13·43; 19), ρ_3(13·19; 43)]
       = [-1, +1, +1]`, and `m3 19 πE13 πE19 * m3 43 πE19 πE43 * m3 43 πE13 πE43 = -1`;
    3. `7 → 37 → 13 → 61 → 7` (minimal chordless negative 4-cycle by largest prime `61`):
       all 4 cycle edges `(7, 37)`, `(37, 13)`, `(13, 61)`, `(61, 7)` are mutual cubic nonresidues,
       **both** diagonals fail mutual cubic nonresiduacity (`13^2 ≡ 1 (mod 7)` and
       `37^20 ≡ 1 (mod 61)`, so the induced subgraph on `{7, 37, 13, 61}` contains **zero**
       triangles), `[ρ_3(61·37; 7), ρ_3(7·13; 37), ρ_3(37·61; 13), ρ_3(13·7; 61)] = [-1, -1, +1, -1]`,
       and `m3 37 πE7 πE37 * m3 13 πE37 πE13 * m3 61 πE13 πE61 * m3 7 πE61 πE7 = -1`. -/
theorem eisenstein_minimal_witnesses_13_19_43_and_7_37_13_61 :
    (normE πE7 = 7 ∧ IsPrimaryE πE7 ∧
      normE πE13 = 13 ∧ IsPrimaryE πE13 ∧
      normE πE19 = 19 ∧ IsPrimaryE πE19 ∧
      normE πE37 = 37 ∧ IsPrimaryE πE37 ∧
      normE πE43 = 43 ∧ IsPrimaryE πE43 ∧
      normE πE61 = 61 ∧ IsPrimaryE πE61) ∧
    (((13 : ZMod 19) ^ 6 ≠ 1 ∧ (19 : ZMod 13) ^ 4 ≠ 1) ∧
      ((19 : ZMod 43) ^ 14 ≠ 1 ∧ (43 : ZMod 19) ^ 6 ≠ 1) ∧
      ((43 : ZMod 13) ^ 4 ≠ 1 ∧ (13 : ZMod 43) ^ 14 ≠ 1) ∧
      rho3Rat (19 * 43) 13 = -1 ∧ rho3Rat (13 * 43) 19 = 1 ∧ rho3Rat (13 * 19) 43 = 1 ∧
      rho3Rat (19 * 43) 13 * rho3Rat (13 * 43) 19 * rho3Rat (13 * 19) 43 = -1 ∧
      m3 19 πE13 πE19 * m3 43 πE19 πE43 * m3 43 πE13 πE43 = -1) ∧
    (((7 : ZMod 37) ^ 12 ≠ 1 ∧ (37 : ZMod 7) ^ 2 ≠ 1) ∧
      ((37 : ZMod 13) ^ 4 ≠ 1 ∧ (13 : ZMod 37) ^ 12 ≠ 1) ∧
      ((13 : ZMod 61) ^ 20 ≠ 1 ∧ (61 : ZMod 13) ^ 4 ≠ 1) ∧
      ((61 : ZMod 7) ^ 2 ≠ 1 ∧ (7 : ZMod 61) ^ 20 ≠ 1) ∧
      ((13 : ZMod 7) ^ 2 = 1 ∧ (37 : ZMod 61) ^ 20 = 1) ∧
      rho3Rat (61 * 37) 7 = -1 ∧ rho3Rat (7 * 13) 37 = -1 ∧
      rho3Rat (37 * 61) 13 = 1 ∧ rho3Rat (13 * 7) 61 = -1 ∧
      rho3Rat (61 * 37) 7 * rho3Rat (7 * 13) 37 *
        rho3Rat (37 * 61) 13 * rho3Rat (13 * 7) 61 = -1 ∧
      m3 37 πE7 πE37 * m3 13 πE37 πE13 * m3 61 πE13 πE61 * m3 7 πE61 πE7 = -1) := by
  have hw7 : wRoot 7 πE7 = (4 : ZMod 7) := wRoot_eq_of_mul (by decide) (by decide)
  have hw13 : wRoot 13 πE13 = (9 : ZMod 13) := wRoot_eq_of_mul (by decide) (by decide)
  have hw19 : wRoot 19 πE19 = (11 : ZMod 19) := wRoot_eq_of_mul (by decide) (by decide)
  have hw37 : wRoot 37 πE37 = (26 : ZMod 37) := wRoot_eq_of_mul (by decide) (by decide)
  have hw43 : wRoot 43 πE43 = (36 : ZMod 43) := wRoot_eq_of_mul (by decide) (by decide)
  have hw61 : wRoot 61 πE61 = (13 : ZMod 61) := wRoot_eq_of_mul (by decide) (by decide)
  unfold m3
  rw [hw7, hw13, hw19, hw37, hw43, hw61]
  decide

end ShtarkiEisensteinCubicHolonomy
end
