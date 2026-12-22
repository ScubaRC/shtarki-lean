import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ShtarkiNoPositiveCycle.lean — Clean-Room `star` (`A.w626813`) → `NoPositiveCycle`

Self-contained, zero-`sorry`, zero-obfuscation Lean 4.34.1 formalization de-obfuscating and proving
how the coordinate-elimination `star` axiom (`A.w626813` in `P/M32461.lean:46-54`) implies
`NoPositiveCycle` (`gain ≤ 0`) via two-bucket Shannon grouping entropy (`P/M88711.lean`) and
catalyst / tensor amplification cancellation (`P/M30786.lean`, `P/M56691.lean`), using **zero
Zorn's Lemma and zero ultrafilters**:

- **Section 1 (Theorem NPC1 — Two-Bucket Shannon Elimination Entropy Bound, `P/M88711.lean`):**
  Proves via Gibbs / KL divergence (`Real.log_le_sub_one_of_pos`) that for any probability row
  `(u, w₁, ..., w_D)` (`0 ≤ u`, `0 ≤ w_i`, `u + ∑_{i : Fin D} w_i = 1`),
  `-u * Real.log u - ∑ i : Fin D, w i * Real.log (w i) ≤ Real.binEntropy u + (1 - u) * Real.log D`
  and `≤ Real.binEntropy u + Real.log (1 + D)`, together with the full `[I_ρ | v]` weight-coupling
  information-cost bound (`w073131` & `w640246`).
- **Section 2 (Theorem NPC2 — Catalyst & `L^k` Tensor Amplification Cancellation, `P/M30786.lean`
  & `P/M56691.lean`):**
  Proves `(∀ n : ℕ, (n : ℝ) * gain - catalystCost ≤ 0) → gain ≤ 0`, monoid catalyst cancellation
  `x + c = y + c → n • x + c = n • y + c`, and `L^k` Bernoulli tensor-power cancellation (`w802280`).
- **Section 3 (Clean-Room `ShtarkiStarAxiom` & Fundamental Step-Entropy Bound, `P/M32461.lean` &
  `P/M89427.lean`):**
  Formalizes `ShtarkiStarAxiom` (`A.w626813`) and proves the fundamental elimination bound
  `totalDefect + score ≤ ∑ j, (a j * rk (U j) + Real.binEntropy (rk (U j)))` (`w044907`).
- **Section 4 (Theorem NPC3 — `shtarki_star_implies_no_positive_cycle`):**
  Combines `ShtarkiStarAxiom` + **NPC1** + **NPC2** to prove `NoPositiveCycle`
  (`cycleVal - ∑ j, Real.binEntropy (rk (U j)) ≤ 0`) on both direct and catalyst-stabilized closed
  elimination cycles returning from `⊕_j U_j` to `⊤`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open scoped BigOperators

namespace ShtarkiNoPositiveCycle

/-! ## Section 1: Theorem NPC1 — Two-Bucket Shannon Elimination Entropy (`P/M88711.lean`) -/

/-- Pointwise Gibbs / KL divergence bound (`w606788` in `P/M88711.lean:11-21`):
    for `0 ≤ w ≤ m` and `0 < N`, `-w * log w ≤ w * (log N - log m) + (m / N - w)`. -/
theorem gibbs_negMulLog_term_le {w m N : ℝ} (hw : 0 ≤ w) (hwm : w ≤ m) (hN : 0 < N) :
    Real.negMulLog w ≤ w * (Real.log N - Real.log m) + (m / N - w) := by
  rcases hw.eq_or_lt with rfl | hw0
  · simpa using div_nonneg hwm hN.le
  · have hm : 0 < m := hw0.trans_le hwm
    have hkl := Real.log_le_sub_one_of_pos (show 0 < m / (N * w) by positivity)
    rw [Real.log_div hm.ne' (by positivity), Real.log_mul hN.ne' hw0.ne'] at hkl
    have hsimp : w * (m / (N * w) - 1) = m / N - w := by
      field_simp
    have hmul := mul_le_mul_of_nonneg_left hkl hw0.le
    rw [Real.negMulLog]
    nlinarith

/-- Finite-set Gibbs grouping inequality (`w309391` in `P/M88711.lean:23-38`):
    `∑_{i ∈ s} (-w_i log w_i) ≤ -(∑ w_i) log (∑ w_i) + (∑ w_i) log |s|`. -/
theorem gibbs_sum_negMulLog_le {J : Type} (s : Finset J) (w : J → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∑ i ∈ s, Real.negMulLog (w i) ≤
      Real.negMulLog (∑ i ∈ s, w i) + (∑ i ∈ s, w i) * Real.log (s.card : ℝ) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hN : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  calc ∑ i ∈ s, Real.negMulLog (w i)
      ≤ ∑ i ∈ s,
          (w i * (Real.log (s.card : ℝ) - Real.log (∑ k ∈ s, w k)) +
            ((∑ k ∈ s, w k) / (s.card : ℝ) - w i)) :=
        Finset.sum_le_sum fun i hi =>
          gibbs_negMulLog_term_le (hw i hi) (Finset.single_le_sum hw hi) hN
    _ = Real.negMulLog (∑ i ∈ s, w i) + (∑ i ∈ s, w i) * Real.log (s.card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
          nsmul_eq_mul, Real.negMulLog]
        field_simp
        ring

/-- Monotonicity helper `log D ≤ log (c + D)` on `ℕ` (handling `D = 0` via `Real.log 0 = 0`). -/
lemma log_natCast_le_log_add (c D : ℕ) :
    Real.log (D : ℝ) ≤ Real.log ((c + D : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · rw [Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg c
  · exact Real.log_le_log (by exact_mod_cast hD) (Nat.cast_le.2 (Nat.le_add_left D c))

/-- **Theorem NPC1 (`shannon_two_bucket_elimination_entropy_bound` — Clean-Room `P/M88711:99-122`):**
    For any probability row `(u, w₁, ..., w_D)` (`0 ≤ u`, `0 ≤ w_i`, `u + ∑_{i : Fin D} w_i = 1`),
    grouping the survivor mass `u` against the `D` elimination weights `w_i` (total mass `1 - u`)
    yields both:
    1. `-u * log u - ∑_{i : Fin D} w_i * log w_i ≤ Real.binEntropy u + (1 - u) * log D`, and
    2. `-u * log u - ∑_{i : Fin D} w_i * log w_i ≤ Real.binEntropy u + log (1 + D)`.
    This is the exact analytic origin of `Real.binEntropy (rk U)` in `ShtarkiArakelovDegree`. -/
theorem shannon_two_bucket_elimination_entropy_bound
    {D : ℕ} {u : ℝ} {w : Fin D → ℝ}
    (hu : 0 ≤ u) (hw : ∀ i : Fin D, 0 ≤ w i)
    (hrow : u + ∑ i : Fin D, w i = 1) :
    (-u * Real.log u - ∑ i : Fin D, w i * Real.log (w i) ≤
      Real.binEntropy u + (1 - u) * Real.log (D : ℝ)) ∧
    (-u * Real.log u - ∑ i : Fin D, w i * Real.log (w i) ≤
      Real.binEntropy u + Real.log (1 + (D : ℝ))) := by
  have hsum_w : ∑ i : Fin D, w i = 1 - u := by linarith
  have hneg_eq :
      -u * Real.log u - ∑ i : Fin D, w i * Real.log (w i) =
        Real.negMulLog u + ∑ i : Fin D, Real.negMulLog (w i) := by
    rw [Real.negMulLog, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.negMulLog, neg_mul]
  have hgibbs :=
    gibbs_sum_negMulLog_le (Finset.univ : Finset (Fin D)) w (fun i _ => hw i)
  rw [Finset.card_univ, Fintype.card_fin, hsum_w] at hgibbs
  have hbin : Real.binEntropy u = Real.negMulLog u + Real.negMulLog (1 - u) :=
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub u
  have hbound1 :
      -u * Real.log u - ∑ i : Fin D, w i * Real.log (w i) ≤
        Real.binEntropy u + (1 - u) * Real.log (D : ℝ) := by
    rw [hneg_eq, hbin]
    linarith
  have hlog_nonneg : 0 ≤ Real.log (D : ℝ) := Real.log_natCast_nonneg D
  have hmul_le : (1 - u) * Real.log (D : ℝ) ≤ Real.log (D : ℝ) := by nlinarith
  have hlog_le : Real.log (D : ℝ) ≤ Real.log (1 + (D : ℝ)) := by
    simpa [Nat.cast_add, Nat.cast_one] using log_natCast_le_log_add 1 D
  exact ⟨hbound1, by linarith⟩

/-- Horizontal block concatenation `[A | B] : Matrix ρ (κ₁ ⊕ κ₂) α` (`Matrix.fromCols`). -/
def concatCols {ρ κ₁ κ₂ α : Type} (A : Matrix ρ κ₁ α) (B : Matrix ρ κ₂ α) :
    Matrix ρ (κ₁ ⊕ κ₂) α :=
  Matrix.of fun j => Sum.elim (A j) (B j)

@[simp]
lemma concatCols_apply_inl {ρ κ₁ κ₂ α : Type} (A : Matrix ρ κ₁ α) (B : Matrix ρ κ₂ α)
    (j : ρ) (k₁ : κ₁) : concatCols A B j (Sum.inl k₁) = A j k₁ := rfl

@[simp]
lemma concatCols_apply_inr {ρ κ₁ κ₂ α : Type} (A : Matrix ρ κ₁ α) (B : Matrix ρ κ₂ α)
    (j : ρ) (k₂ : κ₂) : concatCols A B j (Sum.inr k₂) = B j k₂ := rfl

/-- Doubly-constrained support-respecting weight coupling (`w492976` in `P/M64137.lean:138-143`). -/
structure WeightCoupling {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (sh : κ → ℝ) (w : Matrix ρ κ ℝ) : Prop where
  nonneg : ∀ j i, 0 ≤ w j i
  supp : ∀ j i, v j i = 0 → w j i = 0
  row : ∀ j, ∑ i, w j i = 1
  col : ∀ i, ∑ j, w j i = sh i

/-- Elimination information cost (`w082968` in `P/M64137.lean:145-147`):
    `∑_{j, i} (w_{j, i} * log |v_{j, i}| - w_{j, i} * log w_{j, i})`. -/
def infoCost {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (w : Matrix ρ κ ℝ) : ℝ :=
  ∑ j : ρ, ∑ i : κ, (w j i * Real.log |(v j i : ℝ)| + Real.negMulLog (w j i))

/-- Number of nonzero integer entries in row `j` of `v` (`w537560` in `P/M88711.lean:39-44`). -/
def rowSupportCard {ρ κ : Type} [Fintype κ] (v : Matrix ρ κ ℤ) (j : ρ) : ℕ :=
  (Finset.univ.filter fun i : κ => v j i ≠ 0).card

lemma one_le_abs_intCast {z : ℤ} (hz : z ≠ 0) : (1 : ℝ) ≤ |(z : ℝ)| := by
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · have hle : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    rw [abs_of_neg (by linarith)]
    linarith
  · have hge : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
    rw [abs_of_pos (by linarith)]
    exact hge

/-- Non-negativity of `infoCost v w` under `WeightCoupling v sh w` (`w575105`, `P/M88711:46-58`). -/
theorem infoCost_nonneg {ρ κ : Type} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ ℤ} {sh : κ → ℝ} {w : Matrix ρ κ ℝ}
    (h : WeightCoupling v sh w) : 0 ≤ infoCost v w := by
  unfold infoCost
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => ?_
  have hw0 : 0 ≤ w j i := h.nonneg j i
  have hw1 : w j i ≤ 1 :=
    calc w j i ≤ ∑ k : κ, w j k :=
          Finset.single_le_sum (fun k _ => h.nonneg j k) (Finset.mem_univ i)
      _ = 1 := h.row j
  refine add_nonneg ?_ (Real.negMulLog_nonneg hw0 hw1)
  by_cases hv : v j i = 0
  · simp [h.supp j i hv]
  · exact mul_nonneg hw0 (Real.log_nonneg (one_le_abs_intCast hv))

section BlockEliminationCoupling

variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ} {u : ρ → ℝ} {sh : κ → ℝ} {w : Matrix ρ (ρ ⊕ κ) ℝ}

lemma weightCoupling_inl_ne
    (h : WeightCoupling (concatCols (1 : Matrix ρ ρ ℤ) v) (Sum.elim u sh) w)
    {j j' : ρ} (hj : j ≠ j') : w j (Sum.inl j') = 0 :=
  h.supp j (Sum.inl j') (by simp [Matrix.one_apply_ne hj])

lemma weightCoupling_inl_diag
    (h : WeightCoupling (concatCols (1 : Matrix ρ ρ ℤ) v) (Sum.elim u sh) w)
    (j : ρ) : w j (Sum.inl j) = u j := by
  have hc := h.col (Sum.inl j)
  rw [Finset.sum_eq_single j (fun j' _ hj' => weightCoupling_inl_ne h hj')
    (fun hmem => (hmem (Finset.mem_univ j)).elim)] at hc
  simpa using hc

lemma weightCoupling_sum_inr
    (h : WeightCoupling (concatCols (1 : Matrix ρ ρ ℤ) v) (Sum.elim u sh) w)
    (j : ρ) : ∑ i : κ, w j (Sum.inr i) = 1 - u j := by
  have hr := h.row j
  rw [Fintype.sum_sum_type,
    Finset.sum_eq_single j (fun j' _ hj' => weightCoupling_inl_ne h (Ne.symm hj'))
      (fun hmem => (hmem (Finset.mem_univ j)).elim),
    weightCoupling_inl_diag h j] at hr
  linarith

/-- Decomposition of `infoCost [I_ρ | v] w` (`w882299` in `P/M88711.lean:81-97`). -/
theorem infoCost_concatCols_one_eq
    (h : WeightCoupling (concatCols (1 : Matrix ρ ρ ℤ) v) (Sum.elim u sh) w) :
    infoCost (concatCols (1 : Matrix ρ ρ ℤ) v) w =
      ∑ j : ρ, ∑ i : κ, w j (Sum.inr i) * Real.log |(v j i : ℝ)| +
        ∑ j : ρ, (Real.negMulLog (u j) + ∑ i : κ, Real.negMulLog (w j (Sum.inr i))) := by
  rw [← Finset.sum_add_distrib]
  unfold infoCost
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_sum_type]
  have hl :
      ∑ j' : ρ,
        (w j (Sum.inl j') *
            Real.log |((concatCols (1 : Matrix ρ ρ ℤ) v j (Sum.inl j') : ℤ) : ℝ)| +
          Real.negMulLog (w j (Sum.inl j'))) =
        Real.negMulLog (u j) := by
    rw [Finset.sum_eq_single j]
    · simp [weightCoupling_inl_diag h j]
    · intro j' _ hj'
      simp [weightCoupling_inl_ne h (Ne.symm hj')]
    · intro hmem
      exact (hmem (Finset.mem_univ j)).elim
  rw [hl]
  simp only [concatCols_apply_inr, Finset.sum_add_distrib]
  ring

/-- Row-`j` support-restricted Shannon bound (`w073131` in `P/M88711.lean:99-122`). -/
theorem shannon_matrix_row_elimination_entropy_bound
    (h : WeightCoupling (concatCols (1 : Matrix ρ ρ ℤ) v) (Sum.elim u sh) w)
    (c : ℕ) (j : ρ) :
    Real.negMulLog (u j) + ∑ i : κ, Real.negMulLog (w j (Sum.inr i)) ≤
      Real.binEntropy (u j) + Real.log ((c + rowSupportCard v j : ℕ) : ℝ) := by
  let s : Finset κ := Finset.univ.filter fun i : κ => v j i ≠ 0
  have hu0 : 0 ≤ u j := weightCoupling_inl_diag h j ▸ h.nonneg j (Sum.inl j)
  have hoff : ∀ i : κ, i ∉ s → w j (Sum.inr i) = 0 := by
    intro i hi
    apply h.supp j (Sum.inr i)
    by_contra hne
    exact hi (Finset.mem_filter.2 ⟨Finset.mem_univ i, hne⟩)
  have hsum_ent :
      ∑ i : κ, Real.negMulLog (w j (Sum.inr i)) =
        ∑ i ∈ s, Real.negMulLog (w j (Sum.inr i)) :=
    (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by simp [hoff i hi]).symm
  have hsum_mass : ∑ i ∈ s, w j (Sum.inr i) = 1 - u j := by
    rw [← weightCoupling_sum_inr h j]
    exact Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hoff i hi
  have hgibbs :=
    gibbs_sum_negMulLog_le s (fun i => w j (Sum.inr i)) (fun i _ => h.nonneg j (Sum.inr i))
  rw [hsum_mass] at hgibbs
  have hcard : s.card = rowSupportCard v j := rfl
  have hlog_nn : 0 ≤ Real.log (s.card : ℝ) := Real.log_natCast_nonneg s.card
  have hlog_le : Real.log (s.card : ℝ) ≤ Real.log ((c + rowSupportCard v j : ℕ) : ℝ) := by
    rw [hcard]
    exact log_natCast_le_log_add c (rowSupportCard v j)
  have hmul_le : (1 - u j) * Real.log (s.card : ℝ) ≤ Real.log (s.card : ℝ) := by nlinarith
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, hsum_ent]
  linarith

/-- Total `[I_ρ | v]` coupling information-cost bound (`w640246` in `P/M88711.lean:140-153`). -/
theorem weightCoupling_concatCols_infoCost_bound
    (h : WeightCoupling (concatCols (1 : Matrix ρ ρ ℤ) v) (Sum.elim u sh) w)
    {a : ρ → ℝ} {lam : κ → ℝ}
    (hl : ∀ j i, v j i ≠ 0 → Real.log |(v j i : ℝ)| ≤ lam i - a j)
    (c : ρ → ℕ) :
    infoCost (concatCols (1 : Matrix ρ ρ ℤ) v) w ≤
      ∑ i : κ, lam i * sh i - ∑ j : ρ, a j +
        ∑ j : ρ, (a j * u j + Real.binEntropy (u j)) +
        ∑ j : ρ, Real.log ((c j + rowSupportCard v j : ℕ) : ℝ) := by
  rw [infoCost_concatCols_one_eq h]
  have hcol : ∀ i : κ, ∑ j : ρ, w j (Sum.inr i) = sh i := fun i => by
    simpa using h.col (Sum.inr i)
  have hlin :
      ∑ j : ρ, ∑ i : κ, w j (Sum.inr i) * Real.log |(v j i : ℝ)| ≤
        ∑ i : κ, lam i * sh i - ∑ j : ρ, a j * (1 - u j) := by
    calc ∑ j : ρ, ∑ i : κ, w j (Sum.inr i) * Real.log |(v j i : ℝ)|
        ≤ ∑ j : ρ, ∑ i : κ, w j (Sum.inr i) * (lam i - a j) := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
          by_cases hv : v j i = 0
          · simp [h.supp j (Sum.inr i) (by simpa using hv)]
          · exact mul_le_mul_of_nonneg_left (hl j i hv) (h.nonneg j (Sum.inr i))
      _ = ∑ i : κ, lam i * sh i - ∑ j : ρ, a j * (1 - u j) := by
          simp only [← hcol, ← weightCoupling_sum_inr h, Finset.mul_sum]
          rw [Finset.sum_comm (f := fun i j => lam i * w j (Sum.inr i)), ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
  have hent :
      ∑ j : ρ, (Real.negMulLog (u j) + ∑ i : κ, Real.negMulLog (w j (Sum.inr i))) ≤
        ∑ j : ρ, (Real.binEntropy (u j) + Real.log ((c j + rowSupportCard v j : ℕ) : ℝ)) :=
    Finset.sum_le_sum fun j _ => shannon_matrix_row_elimination_entropy_bound h (c j) j
  have hsplit_a : ∑ j : ρ, a j * (1 - u j) = ∑ j : ρ, a j - ∑ j : ρ, a j * u j := by
    simp [mul_sub, Finset.sum_sub_distrib]
  simp only [Finset.sum_add_distrib] at hent ⊢
  linarith

end BlockEliminationCoupling

/-! ## Section 2: Theorem NPC2 — Catalyst & `L^k` Amplification Cancellation (`P/M30786`, `P/M56691`) -/

/-- **Theorem NPC2 (`catalyst_amplification_cancellation` — Clean-Room `P/M30786.lean:60-72`):**
    If an `n`-fold amplified cycle satisfies `(n : ℝ) * gain - catalystCost ≤ 0` for all `n : ℕ`,
    the fixed `catalystCost` divides out by the Archimedean property (`exists_nat_gt`), forcing
    **`gain ≤ 0`** with zero Zorn's Lemma and zero ultrafilters. -/
theorem catalyst_amplification_cancellation
    {gain catalystCost : ℝ}
    (h : ∀ n : ℕ, (n : ℝ) * gain - catalystCost ≤ 0) :
    gain ≤ 0 := by
  by_contra hnot
  have hpos : 0 < gain := lt_of_not_ge hnot
  obtain ⟨n, hn⟩ := exists_nat_gt (catalystCost / gain)
  have hmul : catalystCost < (n : ℝ) * gain := (div_lt_iff₀ hpos).1 hn
  linarith [h n]

/-- Two-sided difference form (`w739848` in `P/M30786.lean:63-72`):
    `(∀ n : ℕ, (n : ℝ) * v + w ≤ (n : ℝ) * h) → v ≤ h`. -/
theorem catalyst_amplification_le
    {v h w : ℝ} (hamp : ∀ n : ℕ, (n : ℝ) * v + w ≤ (n : ℝ) * h) :
    v ≤ h := by
  have hdiff : v - h ≤ 0 :=
    catalyst_amplification_cancellation (catalystCost := -w) fun n => by
      linarith [hamp n]
  linarith

/-- Commutative-monoid catalyst replication (`w021708` in `P/M30786.lean:53-59`):
    a single catalyst `c` witnessing `x + c = y + c` replicates `x = y` arbitrarily many times
    without replicating `c`: `n • x + c = n • y + c` for every `n : ℕ`. -/
theorem catalyst_nsmul_cancel_eq {M : Type} [AddCommMonoid M] {x y c : M}
    (e : x + c = y + c) (n : ℕ) : n • x + c = n • y + c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, add_right_comm, ih, add_assoc, add_comm c x, e, ← add_assoc]

/-- Bernoulli `L^k` tensor-cycle polynomial lower bound (`w442280` in `P/M56691.lean:63-82`):
    for `L = 2 * k` (`0 < k`), `L^k * (k / 2) ≤ ∑_{j < k} (L - 1)^j * L^(k - j)`. -/
theorem tensor_amplification_poly_lower_bound {k : ℕ} (hk : 0 < k) {L : ℝ}
    (hL : L = 2 * (k : ℝ)) :
    L ^ k * ((k : ℝ) / 2) ≤ ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hL_pos : 0 < L := by rw [hL]; linarith
  have hLk_pos : 0 < L ^ k := pow_pos hL_pos k
  calc L ^ k * ((k : ℝ) / 2)
      = ∑ _j ∈ Finset.range k, L ^ k / 2 := by simp; ring
    _ ≤ ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) :=
        Finset.sum_le_sum fun j hjm => ?_
  have hjk : j ≤ k := (Finset.mem_range.1 hjm).le
  have hjR : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk
  have hbern := one_add_mul_le_pow (a := -1 / L) (by
    rw [le_div_iff₀ hL_pos, hL]; linarith) j
  have hfac : (L - 1) ^ j * L ^ (k - j) = L ^ k * (1 + -1 / L) ^ j := by
    have hpow_split : L ^ k = L ^ j * L ^ (k - j) := by
      rw [← pow_add, Nat.add_sub_cancel' hjk]
    have hfrac : 1 + -1 / L = (L - 1) / L := by
      field_simp
      ring
    rw [hpow_split, hfrac, div_pow]
    field_simp
  have hhalf : -(1 : ℝ) / 2 ≤ (j : ℝ) * (-1 / L) := by
    rw [mul_div_assoc', le_div_iff₀ hL_pos, hL]
    linarith
  rw [hfac]
  nlinarith

/-- Exponential `L^k` tensor-cycle non-positivity (`w802280` in `P/M56691.lean:103-113`):
    if tensoring a cycle by `L^k` accumulates `gain * ∑_{j < k} (L - 1)^j * L^(k - j)` against a
    sublinearly growing ceiling `L^k * B`, then `gain ≤ 0`. -/
theorem tensor_cycle_amplification_nonpos {gain B : ℝ}
    (hamp : 0 ≤ gain → ∀ (L k : ℕ), 1 ≤ L →
      gain * (∑ j ∈ Finset.range k, ((L : ℝ) - 1) ^ j * (L : ℝ) ^ (k - j)) ≤
        ((L : ℝ) ^ k) * B) :
    gain ≤ 0 := by
  by_contra hnot
  have hpos : 0 < gain := lt_of_not_ge hnot
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * B / gain)
  rw [div_lt_iff₀ hpos] at hk
  have hr := hamp hpos.le (2 * (k + 1)) (k + 1) (by omega)
  have hs := tensor_amplification_poly_lower_bound (k := k + 1) (by omega)
    (L := ((2 * (k + 1) : ℕ) : ℝ)) (by push_cast; ring)
  push_cast at hr hs
  have hp : (0 : ℝ) < (2 * ((k : ℝ) + 1)) ^ (k + 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hs hpos.le, mul_lt_mul_of_pos_left hk hp, mul_pos hp hpos]

/-! ## Section 3: Clean-Room `ShtarkiStarAxiom` (`A.w626813`) & Fundamental Elimination Bound -/

/-- Clean-room coordinate-elimination carrier abstracting the fields of `v746865` (`P/M32461:26-54`)
    read by the `star` axiom `A.w626813` and `w167986.w044907` (`P/M89427.lean:98-175`). -/
structure ShtarkiEliminationSystem where
  Sub : Type → Type
  [instTop : ∀ ι, Top (Sub ι)]
  rk : ∀ {ι : Type} [Fintype ι], Sub ι → ℝ
  rk_unit_nonneg : ∀ (U : Sub Unit), 0 ≤ rk U
  rk_unit_le_one : ∀ (U : Sub Unit), rk U ≤ 1
  directSumUnits : ∀ {ρ : Type} [Fintype ρ], (ρ → Sub Unit) → Sub ρ
  hyperplaneStep : ∀ {ρ : Type} [Fintype ρ], Sub ρ → (ρ → ℤ) → Sub ρ
  stepDefect : ∀ {ρ : Type} [Fintype ρ], Sub ρ → Sub ρ → (ρ → ℤ) → ℝ
  stepDefect_nonneg : ∀ {ρ : Type} [Fintype ρ] (S' S : Sub ρ) (v : ρ → ℤ),
    0 ≤ stepDefect S' S v

attribute [instance] ShtarkiEliminationSystem.instTop

/-- Clean-room Coordinate-Elimination `star` Axiom (`A.w626813` in `P/M32461.lean:46-54`):
    whenever an `n`-step integer hyperplane flag `T 0 = ⊕_{j : ρ} U_j`,
    `T (i + 1) = hyperplaneStep (T i) (v · i)` reaches `T n = ⊤`, there exists a doubly-constrained
    weight coupling `w` on `[I_ρ | v]` with column sums `(rk (U_j), rk (T_{i+1}) - rk (T_i))`
    whose information cost `infoCost [I_ρ | v] w` dominates the total prime-weighted step defect. -/
def ShtarkiStarAxiom (E : ShtarkiEliminationSystem) : Prop :=
  ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (n : ℕ) (U : ρ → E.Sub Unit)
    (v : Matrix ρ (Fin n) ℤ) (T : ℕ → E.Sub ρ),
    T 0 = E.directSumUnits U →
    (∀ i : Fin n, T (i + 1) = E.hyperplaneStep (T i) (fun j => v j i)) →
    T n = (⊤ : E.Sub ρ) →
    ∃ w : Matrix ρ (ρ ⊕ Fin n) ℝ,
      WeightCoupling (concatCols (1 : Matrix ρ ρ ℤ) v)
        (Sum.elim (fun j => E.rk (U j))
          (fun i : Fin n => E.rk (T ((i : ℕ) + 1)) - E.rk (T (i : ℕ)))) w ∧
      ∑ i : Fin n, E.stepDefect (T ((i : ℕ) + 1)) (T (i : ℕ)) (fun j => v j i) ≤
        infoCost (concatCols (1 : Matrix ρ ρ ℤ) v) w

/-- Unfolded `n`-step coordinate-elimination witness from `S_0` to `⊤` (`w167986` in
    `P/M89427.lean:98-107`). -/
structure ShtarkiEliminationWitness (E : ShtarkiEliminationSystem)
    (ρ : Type) [Fintype ρ] (S₀ : E.Sub ρ) (a : ρ → ℝ) (c : ρ → ℕ) where
  n : ℕ
  v : Matrix ρ (Fin n) ℤ
  T : ℕ → E.Sub ρ
  lam : Fin n → ℝ
  first : T 0 = S₀
  next : ∀ i : Fin n, T ((i : ℕ) + 1) = E.hyperplaneStep (T (i : ℕ)) (fun j => v j i)
  last : T n = (⊤ : E.Sub ρ)
  log_bound : ∀ (j : ρ) (i : Fin n), v j i ≠ 0 → Real.log |(v j i : ℝ)| ≤ lam i - a j

/-- Total prime-weighted step defect `X` along an elimination witness (`P/M89427.lean:104-105`). -/
def ShtarkiEliminationWitness.totalDefect {E : ShtarkiEliminationSystem}
    {ρ : Type} [Fintype ρ] {S₀ : E.Sub ρ} {a : ρ → ℝ} {c : ρ → ℕ}
    (W : ShtarkiEliminationWitness E ρ S₀ a c) : ℝ :=
  ∑ i : Fin W.n, E.stepDefect (W.T ((i : ℕ) + 1)) (W.T (i : ℕ)) (fun j => W.v j i)

/-- Net height/sparsity elimination score `y` (`P/M89427.lean:106-107`). -/
def ShtarkiEliminationWitness.score {E : ShtarkiEliminationSystem}
    {ρ : Type} [Fintype ρ] {S₀ : E.Sub ρ} {a : ρ → ℝ} {c : ρ → ℕ}
    (W : ShtarkiEliminationWitness E ρ S₀ a c) : ℝ :=
  ∑ j : ρ, a j -
    ∑ i : Fin W.n, W.lam i * (E.rk (W.T ((i : ℕ) + 1)) - E.rk (W.T (i : ℕ))) -
    ∑ j : ρ, Real.log ((c j + rowSupportCard W.v j : ℕ) : ℝ)

/-- **Fundamental `star` Elimination Bound (`w167986.w044907` in `P/M89427.lean:162-175`):**
    Combining `ShtarkiStarAxiom E` with **Theorem NPC1 (`weightCoupling_concatCols_infoCost_bound`)**
    causes all intermediate step slopes `lam i`, base potentials `∑ a j`, and row-sparsity penalties
    `∑ log (c j + rowSupportCard v j)` to cancel identically, leaving:
    `W.totalDefect + W.score ≤ ∑ j : ρ, (a j * E.rk (U j) + Real.binEntropy (E.rk (U j)))`. -/
theorem shtarki_star_fundamental_elimination_bound
    {E : ShtarkiEliminationSystem} (hStar : ShtarkiStarAxiom E)
    {ρ : Type} [Fintype ρ] [DecidableEq ρ]
    (U : ρ → E.Sub Unit) (a : ρ → ℝ) (c : ρ → ℕ)
    (W : ShtarkiEliminationWitness E ρ (E.directSumUnits U) a c) :
    W.totalDefect + W.score ≤
      ∑ j : ρ, (a j * E.rk (U j) + Real.binEntropy (E.rk (U j))) := by
  obtain ⟨w, hw, hdef⟩ := hStar W.n U W.v W.T W.first W.next W.last
  have hnpc1 := weightCoupling_concatCols_infoCost_bound hw W.log_bound c
  unfold ShtarkiEliminationWitness.totalDefect ShtarkiEliminationWitness.score
  simp only [Finset.sum_add_distrib] at hnpc1 ⊢
  linarith

/-! ## Section 4: Theorem NPC3 — `star` + NPC1 + NPC2 Implies `NoPositiveCycle` -/

/-- Direct Closed-Cycle `NoPositiveCycle`: on any single elimination cycle returning `⊕_{j : ρ} U_j`
    to `⊤` at zero potential (`a = 0`), `W.totalDefect + W.score - ∑_j H_e(rk (U_j)) ≤ 0`. -/
theorem shtarki_star_direct_closed_cycle_nonpos
    {E : ShtarkiEliminationSystem} (hStar : ShtarkiStarAxiom E)
    {ρ : Type} [Fintype ρ] [DecidableEq ρ]
    (U : ρ → E.Sub Unit) (c : ρ → ℕ)
    (W : ShtarkiEliminationWitness E ρ (E.directSumUnits U) (fun _ => 0) c) :
    W.totalDefect + W.score - ∑ j : ρ, Real.binEntropy (E.rk (U j)) ≤ 0 := by
  have hbound := shtarki_star_fundamental_elimination_bound hStar U (fun _ => 0) c W
  simp only [zero_mul, zero_add] at hbound
  linarith

/-- Catalyst-stabilized closed elimination cycle family (`P/M30786.lean:60-72` & `P/M56691.lean`):
    an Arakelov cycle of claimed pre-entropy value `cycleVal` on unit steps `U : ρ → E.Sub Unit`,
    stabilized by fixed catalyst unit steps `U_cat : θ → E.Sub Unit` with fixed catalyst gluing
    overhead `catalystOverhead : ℝ`, so that for every replication count `n : ℕ` there is a concrete
    coordinate-elimination witness `witness n` on `(Fin n × ρ) ⊕ θ` achieving at least
    `(n : ℝ) * cycleVal - catalystOverhead`. -/
structure ShtarkiCatalystCycleFamily (E : ShtarkiEliminationSystem)
    (ρ θ : Type) [Fintype ρ] [Fintype θ] where
  U : ρ → E.Sub Unit
  U_cat : θ → E.Sub Unit
  cycleVal : ℝ
  catalystOverhead : ℝ
  sparsityInit : ∀ (n : ℕ), (Fin n × ρ) ⊕ θ → ℕ
  witness : ∀ (n : ℕ),
    ShtarkiEliminationWitness E ((Fin n × ρ) ⊕ θ)
      (E.directSumUnits (Sum.elim (fun p : Fin n × ρ => U p.2) U_cat))
      (fun _ => 0) (sparsityInit n)
  amplified_score_ge : ∀ (n : ℕ),
    (n : ℝ) * cycleVal - catalystOverhead ≤
      (witness n).totalDefect + (witness n).score

/-- Net Arakelov cycle gain `cycleVal - ∑_{j : ρ} H_e(rk (U_j))` (`w464261` in `P/M56691.lean:33`). -/
def ShtarkiCatalystCycleFamily.gain {E : ShtarkiEliminationSystem}
    {ρ θ : Type} [Fintype ρ] [Fintype θ]
    (C : ShtarkiCatalystCycleFamily E ρ θ) : ℝ :=
  C.cycleVal - ∑ j : ρ, Real.binEntropy (E.rk (C.U j))

/-- **Theorem NPC3 (`shtarki_star_implies_no_positive_cycle`):**
    Under `ShtarkiStarAxiom E` (`A.w626813`), every catalyst-stabilized closed elimination cycle `C`
    satisfies **`C.gain ≤ 0`** (`C.cycleVal ≤ ∑ j : ρ, Real.binEntropy (E.rk (C.U j))`), proved by
    chaining `ShtarkiStarAxiom` + **Theorem NPC1** (at every replication order `n : ℕ`) into
    **Theorem NPC2** (`catalyst_amplification_cancellation` as `n → ∞`), with **zero Zorn's Lemma
    and zero ultrafilters**. -/
theorem shtarki_star_implies_no_positive_cycle
    {E : ShtarkiEliminationSystem} (hStar : ShtarkiStarAxiom E)
    {ρ θ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype θ] [DecidableEq θ]
    (C : ShtarkiCatalystCycleFamily E ρ θ) :
    C.gain ≤ 0 ∧ C.cycleVal ≤ ∑ j : ρ, Real.binEntropy (E.rk (C.U j)) := by
  let catEntropy : ℝ := ∑ k : θ, Real.binEntropy (E.rk (C.U_cat k))
  have hamp : ∀ n : ℕ, (n : ℝ) * C.gain - (C.catalystOverhead + catEntropy) ≤ 0 := by
    intro n
    have hlow := C.amplified_score_ge n
    have hhigh := shtarki_star_fundamental_elimination_bound hStar
      (Sum.elim (fun p : Fin n × ρ => C.U p.2) C.U_cat)
      (fun _ => 0) (C.sparsityInit n) (C.witness n)
    simp only [zero_mul, zero_add] at hhigh
    have hsum_split :
        ∑ x : (Fin n × ρ) ⊕ θ,
            Real.binEntropy (E.rk (Sum.elim (fun p : Fin n × ρ => C.U p.2) C.U_cat x)) =
          (n : ℝ) * (∑ j : ρ, Real.binEntropy (E.rk (C.U j))) + catEntropy := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      rfl
    rw [hsum_split] at hhigh
    unfold ShtarkiCatalystCycleFamily.gain
    linarith
  have hgain_nonpos : C.gain ≤ 0 := catalyst_amplification_cancellation hamp
  unfold ShtarkiCatalystCycleFamily.gain at hgain_nonpos
  exact ⟨hgain_nonpos, by linarith⟩

/-- Constructive 1-point consistency witness confirming `ShtarkiStarAxiom` is non-vacuous. -/
def unitPointEliminationSystem : ShtarkiEliminationSystem where
  Sub _ := Unit
  rk _ := 1
  rk_unit_nonneg _ := by norm_num
  rk_unit_le_one _ := by norm_num
  directSumUnits _ := ()
  hyperplaneStep _ _ := ()
  stepDefect _ _ _ := 0
  stepDefect_nonneg _ _ _ := le_rfl

theorem unitPointEliminationSystem_star : ShtarkiStarAxiom unitPointEliminationSystem := by
  intro ρ _ _ n U v T _ _ _
  let w : Matrix ρ (ρ ⊕ Fin n) ℝ :=
    concatCols (1 : Matrix ρ ρ ℝ) (0 : Matrix ρ (Fin n) ℝ)
  have hcoupling :
      WeightCoupling (concatCols (1 : Matrix ρ ρ ℤ) v)
        (Sum.elim (fun j => unitPointEliminationSystem.rk (U j))
          (fun i : Fin n =>
            unitPointEliminationSystem.rk (T ((i : ℕ) + 1)) -
              unitPointEliminationSystem.rk (T (i : ℕ)))) w := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j k
      rcases k with j' | i
      · simp only [w, concatCols_apply_inl]
        by_cases hjj : j = j'
        · subst hjj; simp
        · simp [Matrix.one_apply_ne hjj]
      · simp [w]
    · intro j k hk
      rcases k with j' | i
      · simp only [concatCols_apply_inl] at hk
        by_cases hjj : j = j'
        · subst hjj; simp at hk
        · simp [w, Matrix.one_apply_ne hjj]
      · simp [w]
    · intro j
      rw [Fintype.sum_sum_type]
      simp only [w, concatCols_apply_inl, concatCols_apply_inr, Matrix.zero_apply,
        Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hjj
        exact Matrix.one_apply_ne (Ne.symm hjj)
      · intro hmem
        exact (hmem (Finset.mem_univ j)).elim
    · intro k
      rcases k with j' | i
      · simp only [w, concatCols_apply_inl, Sum.elim_inl, unitPointEliminationSystem]
        rw [Finset.sum_eq_single j']
        · simp
        · intro j _ hjj
          exact Matrix.one_apply_ne hjj
        · intro hmem
          exact (hmem (Finset.mem_univ j')).elim
      · simp [w, unitPointEliminationSystem]
  refine ⟨w, hcoupling, ?_⟩
  have hzero :
      ∑ i : Fin n,
        unitPointEliminationSystem.stepDefect (T ((i : ℕ) + 1)) (T (i : ℕ))
          (fun j => v j i) = 0 := by
    simp [unitPointEliminationSystem]
  rw [hzero]
  exact infoCost_nonneg hcoupling

end ShtarkiNoPositiveCycle

#print axioms ShtarkiNoPositiveCycle.shannon_two_bucket_elimination_entropy_bound
#print axioms ShtarkiNoPositiveCycle.weightCoupling_concatCols_infoCost_bound
#print axioms ShtarkiNoPositiveCycle.catalyst_amplification_cancellation
#print axioms ShtarkiNoPositiveCycle.catalyst_amplification_le
#print axioms ShtarkiNoPositiveCycle.tensor_cycle_amplification_nonpos
#print axioms ShtarkiNoPositiveCycle.shtarki_star_fundamental_elimination_bound
#print axioms ShtarkiNoPositiveCycle.shtarki_star_direct_closed_cycle_nonpos
#print axioms ShtarkiNoPositiveCycle.shtarki_star_implies_no_positive_cycle
#print axioms ShtarkiNoPositiveCycle.unitPointEliminationSystem_star
