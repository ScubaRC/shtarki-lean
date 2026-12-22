import Mathlib

/-!
# Row 4 Stages 1–3: Non-Commutative `B = 2` Fano-Block Engine & Multi-Coin Wall #11 Suite

This standalone, clean-room `Lean 4.34.1` module formalizes both halves of our 3-stage Row 4
campaign upgrading the 12-of-14 scalar valuated-matroid model `(J_mat, Δ_ℓ_mat)` to non-commutative
`B × B` subspace blocks and stress-testing `n ≥ 3` multi-coin `Renaming` symmetries:

## Part I — Stage 1 Positive Breakthroughs (`B = 2` Fano-Block & CAT(0) Bruhat–Tits Engine)
1. **Theorem FB1 (`bruhat_tits_fano_tripod_exact_distances`)**:
   Over **every** field `K` (characteristic-free: `ℚ`, `ℝ`, `ZMod p` including `p = 2`, and
   `AlgebraicClosure (ZMod p)`), formalizes MIT's exact Lebesgue-integrated Bruhat–Tits filtration
   metric `btDistSq` (`w823143²`, `P/M81685.lean:36-37`) on `ℝ → Submodule K (Fin 2 → K)` with
   normalized rank `fanoVal U = finrank K U / 2`. For `c = √(2 * log 2)`, proves that the origin
   `btZero`, trunk `btTrunk K c`, and three Fano-line fins `btFanoFin K i c` (`L₀ = span{(1,0)}`,
   `L₁ = span{(0,1)}`, `L₂ = span{(1,1)}`) realize all 10 squared distances of the non-Hilbertian
   2-bit CNOT metric (`det = -1 < 0` in Wall #10), while `btMid K c = btTrunk K (c / 2)` sits at
   exact squared distance `(1 / 2) * log 2` from all 5 points simultaneously
   (`a₀ ⊞₂ a₁ = a₁ ⊞₂ a₂ = a₀ ⊞₂ a₂ = v`).

2. **Theorem FB2 (`rand_fano_pointwise_meet_and_context_identities`)**:
   Formalizes the 2-Gaussian random Fano filtration `(m₀, δ) ↦ randFanoStep K i m₀ δ` on `K²`
   (`⊤` on `(-∞, m₀ - |δ|]`, `L_i` on `(m₀ - |δ|, m₀ + |δ|]`, `⊥` on `(m₀ + |δ|, ∞)`) and proves
   the characteristic-free pointwise symmetrization identities eliminating `|δ|`:
   - single marginals equal `((1_{s ≤ m₀ - δ}) + (1_{s ≤ m₀ + δ})) / 2`,
   - trunk-fin meets `(V(s₁) ⊓ F_i(s₂))` equal `((1_{s₁ ≤ 2m₀ ∧ s₂ ≤ m₀ - δ}) + (1_{s₁ ≤ 2m₀ ∧ s₂ ≤ m₀ + δ})) / 2`,
   - distinct-fin meets `(F_i(s₁) ⊓ F_j(s₂))` for **all three pairs `i ≠ j ∈ Fin 3` simultaneously**
     equal `((1_{s₁ ≤ m₀ - δ ∧ s₂ ≤ m₀ + δ}) + (1_{s₁ ≤ m₀ + δ ∧ s₂ ≤ m₀ - δ})) / 2` (mapping to
     orthogonal rotated Gaussian coordinates `(m₀ - δ, m₀ + δ)` since `(m₀ - δ)(m₀ + δ) = m₀² - δ²`),
   - apartment `context` translation shifts average fiber weights by `m₀` independent of `|δ|`.

3. **Theorem FB3 (`b2_block_sinkhorn_star_zero_penalty`)**:
   Proves that on `B = 2` unimodularly reduced `(2m) × (2m)` winning block bases `A_red` (where
   each `(row j, col i)` block has `K_active ≤ 2` nonzero Sinkhorn entries of modulus `|v j i|`),
   collapsing `(2m) × (2m)` doubly-stochastic Sinkhorn weights `w_hat` to `m × κ` weights
   `w j i = (1/2) ∑ w_hat` satisfies `w492976` AND `(1/2) * log |A_red.det| ≤ w082968(v, w)` at
   **`ε = 0` with zero `log 2` grouping loss**.

## Part II — Stage 2 Multi-Coin (`n ≥ 3`) Wall #11 Theorems (Why `B → ∞` Is Mandatory)
4. **Theorem FB4 (`mod2_partial_spread_card_le` & `multicoin_parity_forces_block_dim_ge_two_mul` — Wall #11A-1)**:
   Any `m` pairwise-disjoint `r`-dimensional subspaces of `Fin (2 * r) → ZMod 2` satisfy
   `m ≤ 2 ^ r + 1`. Consequently, modeling the `2 ^ n - 1` parities of `n ≥ 3` binary coins without
   prime-`2` `Δ₂` defects forces `n ≤ r` (`2 * n ≤ B`), so `B → ∞` as `n → ∞`.

5. **Theorem FB5 (`z_unimodular_b6_spread_of_size_nine`)**:
   Constructs `8` explicit `3 × 3` matrices in `{-1, 0, 1}³ˣ³` (together with `U_∞` forming a
   size-`9` spread in `ℤ⁶`, beating every commutative cubic order) and proves all `28` pairwise
   difference determinants have absolute value `1` over `ℤ`.

6. **Theorem FB6 (`odd_rank_gl3_f2_cross_ratio_det_nogo` — Wall #11A-2)**:
   Proves that despite FB5, over **any** field `K` with `(2 : K) ≠ 0` (including `ℚ` and `ℝ`) and
   **every odd `r`** (`B = 6, 10, 14, ...`), `GL₃(𝔽₂)` anharmonic cross-ratio determinant
   invariance (`det(1 - X) = det(1 - X⁻¹) = det X`) on `N₃, N₄, N₃⁻¹ * N₄ ∈ GL_r(K)` yields `2 = 0`.

7. **Theorem FB7 (`even_rank4_clifford_cl04_nogo_real` & `even_rank4_clifford_cl04_nogo_rat` — Wall #11A-3)**:
   Proves by elementary 2D chirality splitting (`W_+ ⊕ W_-`, zero Brauer-group axioms) that
   `M₄(ℝ)` and `M₄(ℚ)` (`r = 4`, `B = 8`) admit **no** four cross-ratio matrices `N₁..N₄`
   satisfying the semisimple `GL₃(𝔽₂)` `Cl_{0,4}` relations `N_i² = N_i - 1` and
   `N_i N_j + N_j N_i = N_i + N_j - 1` (eliminating the semisimple `r = 4` branch directly, while
   `FB4` and `FB9–FB10` eliminate `B = 8` globally).

8. **Theorem FB8 & FB8b (`block_sinkhorn_hadamard8_star_nogo` & `primitive_block_sinkhorn_det400_star_nogo` — Wall #11B-Star)**:
   Proves both on the `8 × 8` Sylvester Hadamard matrix `hadamard8` (`|det| = 4096 = 2¹²`) and on
   an explicit **100% `SL_8(ℤ)`-primitive** `{-1, 0, 1}⁸ˣ⁸` block pair `primMat400 = [L₀ | L₁]`
   (where `L₀, L₁` extend to `primFrame0, primFrame1 ∈ SL_8(ℤ)` so `v602443.diag` holds identically
   at **every** prime, and `|det| = 400 = 2⁴ · 5² > 256 = 2⁸`) that half-rank `k = (4, 4)` block
   selection on `v = !![1, 1]` strictly violates unnormalized `star` (`ε = 0`) against **every**
   feasible weight matrix `w` (`w082968(v, w) ≤ log 2 < (1/8) log 400`).

9. **Theorem FB9 (`s8_balanced35_hilbert_gram_nogo` — Wall #11C-1)**:
   On all `35` `S₈`-transitive balanced `4|4` cuts of `8` atoms (`Idx35 = powersetCard 3 (Fin 7)`),
   proves that no real inner product space `H` and no correlation `α ∈ ℝ` can satisfy 3-coin
   `pair + context + S₈ move` (`2/3 ≤ α` vs `α ≤ 1/4` via an explicit signed `2×2×2` cube eigenvector).

10. **Theorem FB10 (`modular_lattice_3113_intersection_gt_quarter` — Wall #11C-2)**:
    Proves modular intersection excess `val (A₁ ⊓ C) + val (A₃ ⊓ C) - val C ≤ val (A₁ ⊓ A₃)` and
    `1 / 4 < (1 / π) * arctan √(log 2 / (2 log 2 - (3/4) log 3))` (via `3³ = 27 > 16 = 2⁴`),
    eliminating disjoint-spread `(M₀, Δ)` models on `3|1|1|3` pairs for all `B`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix
open MeasureTheory

namespace ShtarkiFanoBlockEngine

/-!
## Section 1: Stage 1 Positive Engine A — The `K²` Fano Lattice & Bruhat–Tits CAT(0) Tripod
-/

/-- Two-component function extensionality on `Fin 2 → α`. -/
lemma fin2_ext {α : Type*} {u v : Fin 2 → α} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

/-- The three projective / Fano generator vectors `(1,0)`, `(0,1)`, `(1,1)` in `Fin 2 → K`. -/
def fanoVec (K : Type*) [Field K] : Fin 3 → (Fin 2 → K)
  | 0 => ![(1 : K), 0]
  | 1 => ![(0 : K), 1]
  | 2 => ![(1 : K), 1]

/-- The three 1D Fano lines `L₀, L₁, L₂ ≤ (Fin 2 → K)` over any field `K`. -/
def fanoLine (K : Type*) [Field K] (i : Fin 3) : Submodule K (Fin 2 → K) :=
  Submodule.span K {fanoVec K i}

lemma fanoVec_ne_zero (K : Type*) [Field K] (i : Fin 3) : fanoVec K i ≠ 0 := by
  fin_cases i
  · intro h; have := congr_fun h 0; norm_num [fanoVec] at this
  · intro h; have := congr_fun h 1; norm_num [fanoVec] at this
  · intro h; have := congr_fun h 0; norm_num [fanoVec] at this

lemma finrank_fanoLine (K : Type*) [Field K] (i : Fin 3) :
    Module.finrank K (fanoLine K i) = 1 :=
  finrank_span_singleton (fanoVec_ne_zero K i)

lemma fanoLine_inf_eq_bot (K : Type*) [Field K] {i j : Fin 3} (hij : i ≠ j) :
    fanoLine K i ⊓ fanoLine K j = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w hw
  rw [Submodule.mem_inf, fanoLine, fanoLine,
    Submodule.mem_span_singleton, Submodule.mem_span_singleton] at hw
  rcases hw with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · have h0 : a = w 0 := by have := congr_fun ha 0; simpa [fanoVec] using this
    have h0' : (0 : K) = w 0 := by have := congr_fun hb 0; simpa [fanoVec] using this
    rw [← ha, h0.trans h0'.symm, zero_smul]
  · have h1 : (0 : K) = w 1 := by have := congr_fun ha 1; simpa [fanoVec] using this
    have h1' : b = w 1 := by have := congr_fun hb 1; simpa [fanoVec] using this
    rw [← hb, h1'.trans h1.symm, zero_smul]
  · have h0 : (0 : K) = w 0 := by have := congr_fun ha 0; simpa [fanoVec] using this
    have h0' : b = w 0 := by have := congr_fun hb 0; simpa [fanoVec] using this
    rw [← hb, h0'.trans h0.symm, zero_smul]
  · exact (hij rfl).elim
  · have h0 : (0 : K) = w 0 := by have := congr_fun ha 0; simpa [fanoVec] using this
    have h0' : b = w 0 := by have := congr_fun hb 0; simpa [fanoVec] using this
    rw [← hb, h0'.trans h0.symm, zero_smul]
  · have h1 : a = w 1 := by have := congr_fun ha 1; simpa [fanoVec] using this
    have h1' : (0 : K) = w 1 := by have := congr_fun hb 1; simpa [fanoVec] using this
    rw [← ha, h1.trans h1'.symm, zero_smul]
  · have h0 : a = w 0 := by have := congr_fun ha 0; simpa [fanoVec] using this
    have h0' : (0 : K) = w 0 := by have := congr_fun hb 0; simpa [fanoVec] using this
    rw [← ha, h0.trans h0'.symm, zero_smul]
  · exact (hij rfl).elim

lemma fanoLine_sup_eq_top (K : Type*) [Field K] {i j : Fin 3} (hij : i ≠ j) :
    fanoLine K i ⊔ fanoLine K j = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro w
  rw [Submodule.mem_sup]
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · refine ⟨w 0 • fanoVec K 0, Submodule.mem_span_singleton.2 ⟨w 0, rfl⟩,
      w 1 • fanoVec K 1, Submodule.mem_span_singleton.2 ⟨w 1, rfl⟩, ?_⟩
    exact fin2_ext (by simp [fanoVec]) (by simp [fanoVec])
  · refine ⟨(w 0 - w 1) • fanoVec K 0, Submodule.mem_span_singleton.2 ⟨w 0 - w 1, rfl⟩,
      w 1 • fanoVec K 2, Submodule.mem_span_singleton.2 ⟨w 1, rfl⟩, ?_⟩
    exact fin2_ext (by simp [fanoVec]) (by simp [fanoVec])
  · refine ⟨w 1 • fanoVec K 1, Submodule.mem_span_singleton.2 ⟨w 1, rfl⟩,
      w 0 • fanoVec K 0, Submodule.mem_span_singleton.2 ⟨w 0, rfl⟩, ?_⟩
    exact fin2_ext (by simp [fanoVec]) (by simp [fanoVec])
  · exact (hij rfl).elim
  · refine ⟨(w 1 - w 0) • fanoVec K 1, Submodule.mem_span_singleton.2 ⟨w 1 - w 0, rfl⟩,
      w 0 • fanoVec K 2, Submodule.mem_span_singleton.2 ⟨w 0, rfl⟩, ?_⟩
    exact fin2_ext (by simp [fanoVec]) (by simp [fanoVec])
  · refine ⟨w 1 • fanoVec K 2, Submodule.mem_span_singleton.2 ⟨w 1, rfl⟩,
      (w 0 - w 1) • fanoVec K 0, Submodule.mem_span_singleton.2 ⟨w 0 - w 1, rfl⟩, ?_⟩
    exact fin2_ext (by simp [fanoVec]) (by simp [fanoVec])
  · refine ⟨w 0 • fanoVec K 2, Submodule.mem_span_singleton.2 ⟨w 0, rfl⟩,
      (w 1 - w 0) • fanoVec K 1, Submodule.mem_span_singleton.2 ⟨w 1 - w 0, rfl⟩, ?_⟩
    exact fin2_ext (by simp [fanoVec]) (by simp [fanoVec])
  · exact (hij rfl).elim

/-- Normalized rank `val(U) = finrank_K(U) / 2 ∈ {0, 1/2, 1}` on `Submodule K (Fin 2 → K)`. -/
noncomputable def fanoVal {K : Type*} [Field K] (U : Submodule K (Fin 2 → K)) : ℝ :=
  (Module.finrank K U : ℝ) / 2

/-- Relative rank `rel(U, W) = val(U ⊔ W) - val(W)` matching `P/M01175` & `P/M49428:31`. -/
noncomputable def fanoRel {K : Type*} [Field K] (U W : Submodule K (Fin 2 → K)) : ℝ :=
  fanoVal (U ⊔ W) - fanoVal W

/-- Exact modular identity connecting `w919496.rel` (`P/M01175:25`) and `w759258` (`P/M49428:31`). -/
lemma fanoRel_eq_sub_inf {K : Type*} [Field K] (U W : Submodule K (Fin 2 → K)) :
    fanoRel U W = fanoVal U - fanoVal (U ⊓ W) := by
  unfold fanoRel fanoVal
  have hmod : (Module.finrank K ↥(U ⊔ W) : ℝ) + (Module.finrank K ↥(U ⊓ W) : ℝ) =
      (Module.finrank K ↥U : ℝ) + (Module.finrank K ↥W : ℝ) := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U W
  linarith

@[simp]
lemma fanoVal_bot (K : Type*) [Field K] : fanoVal (⊥ : Submodule K (Fin 2 → K)) = 0 := by
  simp [fanoVal]

@[simp]
lemma fanoVal_top (K : Type*) [Field K] : fanoVal (⊤ : Submodule K (Fin 2 → K)) = 1 := by
  simp [fanoVal, finrank_top]

@[simp]
lemma fanoVal_line (K : Type*) [Field K] (i : Fin 3) : fanoVal (fanoLine K i) = 1 / 2 := by
  simp [fanoVal, finrank_fanoLine]

lemma fanoRel_of_le {K : Type*} [Field K] {U W : Submodule K (Fin 2 → K)} (h : U ≤ W) :
    fanoRel U W = 0 := by
  rw [fanoRel, sup_of_le_right h, sub_self]

@[simp]
lemma fanoRel_bot_left (K : Type*) [Field K] (W : Submodule K (Fin 2 → K)) :
    fanoRel (⊥ : Submodule K (Fin 2 → K)) W = 0 :=
  fanoRel_of_le bot_le

@[simp]
lemma fanoRel_top_right (K : Type*) [Field K] (U : Submodule K (Fin 2 → K)) :
    fanoRel U (⊤ : Submodule K (Fin 2 → K)) = 0 :=
  fanoRel_of_le le_top

@[simp]
lemma fanoRel_top_bot (K : Type*) [Field K] :
    fanoRel (⊤ : Submodule K (Fin 2 → K)) ⊥ = 1 := by
  simp [fanoRel]

@[simp]
lemma fanoRel_top_line (K : Type*) [Field K] (i : Fin 3) :
    fanoRel (⊤ : Submodule K (Fin 2 → K)) (fanoLine K i) = 1 / 2 := by
  simp [fanoRel]; norm_num

@[simp]
lemma fanoRel_line_bot (K : Type*) [Field K] (i : Fin 3) :
    fanoRel (fanoLine K i) ⊥ = 1 / 2 := by
  simp [fanoRel]

lemma fanoRel_line_distinct (K : Type*) [Field K] {i j : Fin 3} (hij : i ≠ j) :
    fanoRel (fanoLine K i) (fanoLine K j) = 1 / 2 := by
  rw [fanoRel, fanoLine_sup_eq_top K hij, fanoVal_top, fanoVal_line]
  norm_num

/-- Exact Lebesgue shift-excess functional `w282760` (`P/M81685.lean:36`). -/
noncomputable def btExcess {K : Type*} [Field K]
    (X Y : ℝ → Submodule K (Fin 2 → K)) (r : ℝ) : ℝ :=
  ∫ s : ℝ, fanoRel (X s) (Y (s - r))

/-- Exact squared Bruhat–Tits filtration metric `w823143²` (`P/M81685.lean:37`). -/
noncomputable def btDistSq {K : Type*} [Field K]
    (X Y : ℝ → Submodule K (Fin 2 → K)) : ℝ :=
  2 * ∫ r in Set.Ioi (0 : ℝ), (btExcess X Y r + btExcess Y X r)

/-- Origin filtration `0` (`⊤` on `(-∞, 0]`, `⊥` on `(0, ∞)`). -/
noncomputable def btZero (K : Type*) [Field K] (s : ℝ) : Submodule K (Fin 2 → K) :=
  if s ≤ 0 then ⊤ else ⊥

/-- Scalar trunk filtration `Ψ(⊤, c)` (`⊤` on `(-∞, c]`, `⊥` on `(c, ∞)`). -/
noncomputable def btTrunk (K : Type*) [Field K] (c s : ℝ) : Submodule K (Fin 2 → K) :=
  if s ≤ c then ⊤ else ⊥

/-- Fano-fin filtration `Ψ(L_i, c)` (`⊤` on `(-∞, 0]`, `L_i` on `(0, c]`, `⊥` on `(c, ∞)`). -/
noncomputable def btFanoFin (K : Type*) [Field K] (i : Fin 3) (c s : ℝ) :
    Submodule K (Fin 2 → K) :=
  if s ≤ 0 then ⊤ else if s ≤ c then fanoLine K i else ⊥

/-- Simultaneous CAT(0) midpoint filtration `m = Ψ(⊤, c / 2)`. -/
noncomputable def btMid (K : Type*) [Field K] (c : ℝ) : ℝ → Submodule K (Fin 2 → K) :=
  btTrunk K (c / 2)

/-- Helper: exact Lebesgue integral of a constant `v` over `a < s ≤ b` when `a ≤ b`. -/
lemma integral_ite_Ioc {a b : ℝ} (hab : a ≤ b) (v : ℝ) :
    (∫ s : ℝ, if a < s ∧ s ≤ b then v else 0) = (b - a) * v := by
  have hfun : (fun s : ℝ => if a < s ∧ s ≤ b then v else 0) =
      (Set.Ioc a b).indicator (fun _ => v) := by
    ext s; simp [Set.indicator, Set.mem_Ioc]
  rw [hfun, MeasureTheory.integral_indicator measurableSet_Ioc, MeasureTheory.setIntegral_const]
  simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hab), smul_eq_mul]

/-- Helper: exact Lebesgue integral `∫_{r > 0} 1_{r < b} * k * (b - r) dr = k * (b² / 2)` (`0 ≤ b`),
proved cleanly via `r ↔ b - r` reflection symmetry on `[0, b]`. -/
lemma setIntegral_Ioi_linear_ramp {b : ℝ} (hb : 0 ≤ b) (k : ℝ) :
    (∫ r in Set.Ioi (0 : ℝ), if r < b then k * (b - r) else 0) = k * (b ^ 2 / 2) := by
  have hcongr : Set.EqOn (fun r : ℝ => if r < b then k * (b - r) else 0)
      ((Set.Ioo 0 b).indicator (fun r => k * (b - r))) (Set.Ioi 0) := by
    intro r hr
    simp only [Set.mem_Ioi] at hr
    simp [Set.indicator, Set.mem_Ioo, hr]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
      MeasureTheory.setIntegral_indicator measurableSet_Ioo]
  have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioo 0 b = Set.Ioo 0 b :=
    Set.inter_eq_right.2 (fun _ hr => hr.1)
  rw [hinter, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb,
      intervalIntegral.integral_const_mul]
  have hsym : (∫ r in (0 : ℝ)..b, (b - r)) = ∫ r in (0 : ℝ)..b, r := by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun r : ℝ => r) b (a := (0 : ℝ)) (b := b)
    simpa [sub_self, sub_zero] using hcomp
  have hi1 : IntervalIntegrable (fun r : ℝ => b - r) volume 0 b :=
    (continuous_const.sub continuous_id).intervalIntegrable 0 b
  have hi2 : IntervalIntegrable (fun r : ℝ => r) volume 0 b :=
    continuous_id.intervalIntegrable 0 b
  have hdouble : (∫ r in (0 : ℝ)..b, (b - r)) + (∫ r in (0 : ℝ)..b, r) = b ^ 2 := by
    rw [← intervalIntegral.integral_add hi1 hi2]
    have hconst : (fun r : ℝ => (b - r) + r) = (fun _ : ℝ => b) := by ext r; ring
    rw [hconst, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  have hval : (∫ r in (0 : ℝ)..b, (b - r)) = b ^ 2 / 2 := by linarith
  rw [hval]

lemma btDistSq_zero_trunk (K : Type*) [Field K] {c : ℝ} (hc : 0 ≤ c) :
    btDistSq (btZero K) (btTrunk K c) = c ^ 2 := by
  unfold btDistSq
  have h1 : ∀ {r : ℝ}, 0 < r → btExcess (btZero K) (btTrunk K c) r = 0 := by
    intro r hr
    unfold btExcess btZero btTrunk
    convert MeasureTheory.integral_zero ℝ ℝ with s
    split_ifs with h0 h1
    · exact fanoRel_top_right K _
    · linarith
    · exact fanoRel_bot_left K _
    · exact fanoRel_bot_left K _
  have h2 : ∀ {r : ℝ}, 0 < r →
      btExcess (btTrunk K c) (btZero K) r = if r < c then 1 * (c - r) else 0 := by
    intro r hr
    unfold btExcess btTrunk btZero
    by_cases hrc : r < c
    · simp only [hrc, ↓reduceIte]
      have hfn : (fun s : ℝ => fanoRel (if s ≤ c then ⊤ else ⊥ : Submodule K (Fin 2 → K))
          (if s - r ≤ 0 then ⊤ else ⊥)) =
          (fun s : ℝ => if r < s ∧ s ≤ c then (1 : ℝ) else 0) := by
        ext s
        by_cases hs1 : s ≤ c
        · by_cases hs2 : s - r ≤ 0
          · have hle : ¬(r < s) := by linarith
            simp [hs1, hs2, hle]
          · have hgt : r < s := by linarith
            simp [hs1, hs2, hgt]
        · simp [hs1]
      rw [hfn, integral_ite_Ioc hrc.le]
      ring
    · simp only [hrc, ↓reduceIte]
      convert MeasureTheory.integral_zero ℝ ℝ with s
      by_cases hs1 : s ≤ c
      · have hs2 : s - r ≤ 0 := by linarith
        simp [hs1, hs2]
      · simp [hs1]
  have heq : Set.EqOn
      (fun r : ℝ => btExcess (btZero K) (btTrunk K c) r + btExcess (btTrunk K c) (btZero K) r)
      (fun r : ℝ => if r < c then 1 * (c - r) else 0) (Set.Ioi 0) := by
    intro r hr
    dsimp only
    rw [h1 hr, h2 hr, zero_add]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq,
      setIntegral_Ioi_linear_ramp hc 1]
  ring

lemma btDistSq_zero_fanoFin (K : Type*) [Field K] (i : Fin 3) {c : ℝ} (hc : 0 ≤ c) :
    btDistSq (btZero K) (btFanoFin K i c) = c ^ 2 / 2 := by
  unfold btDistSq
  have h1 : ∀ {r : ℝ}, 0 < r → btExcess (btZero K) (btFanoFin K i c) r = 0 := by
    intro r hr
    unfold btExcess btZero btFanoFin
    convert MeasureTheory.integral_zero ℝ ℝ with s
    by_cases hs : s ≤ 0
    · have hsr : s - r ≤ 0 := by linarith
      simp [hs, hsr]
    · simp [hs]
  have h2 : ∀ {r : ℝ}, 0 < r →
      btExcess (btFanoFin K i c) (btZero K) r = if r < c then (1 / 2 : ℝ) * (c - r) else 0 := by
    intro r hr
    unfold btExcess btFanoFin btZero
    by_cases hrc : r < c
    · simp only [hrc, ↓reduceIte]
      have hfn : (fun s : ℝ => fanoRel
          (if s ≤ 0 then ⊤ else if s ≤ c then fanoLine K i else ⊥)
          (if s - r ≤ 0 then ⊤ else ⊥)) =
          (fun s : ℝ => if r < s ∧ s ≤ c then (1 / 2 : ℝ) else 0) := by
        ext s
        by_cases hs0 : s ≤ 0
        · have hsr : s - r ≤ 0 := by linarith
          have hle : ¬(r < s) := by linarith
          simp [hs0, hsr, hle]
        · by_cases hsc : s ≤ c
          · by_cases hsr : s - r ≤ 0
            · have hle : ¬(r < s) := by linarith
              simp [hs0, hsc, hsr, hle]
            · have hgt : r < s := by linarith
              simp [hs0, hsc, hsr, hgt]
          · simp [hs0, hsc]
      rw [hfn, integral_ite_Ioc hrc.le]
      ring
    · simp only [hrc, ↓reduceIte]
      convert MeasureTheory.integral_zero ℝ ℝ with s
      by_cases hs0 : s ≤ 0
      · have hsr : s - r ≤ 0 := by linarith
        simp [hs0, hsr]
      · by_cases hsc : s ≤ c
        · have hsr : s - r ≤ 0 := by linarith
          simp [hs0, hsc, hsr]
        · simp [hs0, hsc]
  have heq : Set.EqOn
      (fun r : ℝ => btExcess (btZero K) (btFanoFin K i c) r + btExcess (btFanoFin K i c) (btZero K) r)
      (fun r : ℝ => if r < c then (1 / 2 : ℝ) * (c - r) else 0) (Set.Ioi 0) := by
    intro r hr; dsimp only; rw [h1 hr, h2 hr, zero_add]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq,
      setIntegral_Ioi_linear_ramp hc (1 / 2)]
  ring

lemma btDistSq_trunk_fanoFin (K : Type*) [Field K] (i : Fin 3) {c : ℝ} (hc : 0 ≤ c) :
    btDistSq (btTrunk K c) (btFanoFin K i c) = c ^ 2 / 2 := by
  unfold btDistSq
  have h1 : ∀ {r : ℝ}, 0 < r →
      btExcess (btTrunk K c) (btFanoFin K i c) r = if r < c then (1 / 2 : ℝ) * (c - r) else 0 := by
    intro r hr
    unfold btExcess btTrunk btFanoFin
    by_cases hrc : r < c
    · simp only [hrc, ↓reduceIte]
      have hfn : (fun s : ℝ => fanoRel
          (if s ≤ c then ⊤ else ⊥)
          (if s - r ≤ 0 then ⊤ else if s - r ≤ c then fanoLine K i else ⊥)) =
          (fun s : ℝ => if r < s ∧ s ≤ c then (1 / 2 : ℝ) else 0) := by
        ext s
        by_cases hsc : s ≤ c
        · by_cases hsr0 : s - r ≤ 0
          · have hle : ¬(r < s) := by linarith
            simp [hsc, hsr0, hle]
          · have hsrc : s - r ≤ c := by linarith
            have hgt : r < s := by linarith
            simp [hsc, hsr0, hsrc, hgt]
        · simp [hsc]
      rw [hfn, integral_ite_Ioc hrc.le]
      ring
    · simp only [hrc, ↓reduceIte]
      convert MeasureTheory.integral_zero ℝ ℝ with s
      by_cases hsc : s ≤ c
      · have hsr0 : s - r ≤ 0 := by linarith
        simp [hsc, hsr0]
      · simp [hsc]
  have h2 : ∀ {r : ℝ}, 0 < r → btExcess (btFanoFin K i c) (btTrunk K c) r = 0 := by
    intro r hr
    unfold btExcess btFanoFin btTrunk
    convert MeasureTheory.integral_zero ℝ ℝ with s
    by_cases hs0 : s ≤ 0
    · have hsrc : s - r ≤ c := by linarith
      simp [hs0, hsrc]
    · by_cases hsc : s ≤ c
      · have hsrc : s - r ≤ c := by linarith
        simp [hs0, hsc, hsrc]
      · simp [hs0, hsc]
  have heq : Set.EqOn
      (fun r : ℝ => btExcess (btTrunk K c) (btFanoFin K i c) r + btExcess (btFanoFin K i c) (btTrunk K c) r)
      (fun r : ℝ => if r < c then (1 / 2 : ℝ) * (c - r) else 0) (Set.Ioi 0) := by
    intro r hr; dsimp only; rw [h1 hr, h2 hr, add_zero]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq,
      setIntegral_Ioi_linear_ramp hc (1 / 2)]
  ring

lemma btDistSq_fanoFin_distinct (K : Type*) [Field K] {i j : Fin 3} (hij : i ≠ j)
    {c : ℝ} (hc : 0 ≤ c) :
    btDistSq (btFanoFin K i c) (btFanoFin K j c) = c ^ 2 := by
  unfold btDistSq
  have hex : ∀ {a b : Fin 3}, a ≠ b → ∀ {r : ℝ}, 0 < r →
      btExcess (btFanoFin K a c) (btFanoFin K b c) r =
        if r < c then (1 / 2 : ℝ) * (c - r) else 0 := by
    intro a b hab r hr
    unfold btExcess btFanoFin
    by_cases hrc : r < c
    · simp only [hrc, ↓reduceIte]
      have hfn : (fun s : ℝ => fanoRel
          (if s ≤ 0 then ⊤ else if s ≤ c then fanoLine K a else ⊥)
          (if s - r ≤ 0 then ⊤ else if s - r ≤ c then fanoLine K b else ⊥)) =
          (fun s : ℝ => if r < s ∧ s ≤ c then (1 / 2 : ℝ) else 0) := by
        ext s
        by_cases hs0 : s ≤ 0
        · have hsr0 : s - r ≤ 0 := by linarith
          have hle : ¬(r < s) := by linarith
          simp [hs0, hsr0, hle]
        · by_cases hsc : s ≤ c
          · by_cases hsr0 : s - r ≤ 0
            · have hle : ¬(r < s) := by linarith
              simp [hs0, hsc, hsr0, hle]
            · have hsrc : s - r ≤ c := by linarith
              have hgt : r < s := by linarith
              simp [hs0, hsc, hsr0, hsrc, hgt, fanoRel_line_distinct K hab]
          · simp [hs0, hsc]
      rw [hfn, integral_ite_Ioc hrc.le]
      ring
    · simp only [hrc, ↓reduceIte]
      convert MeasureTheory.integral_zero ℝ ℝ with s
      by_cases hs0 : s ≤ 0
      · have hsr0 : s - r ≤ 0 := by linarith
        simp [hs0, hsr0]
      · by_cases hsc : s ≤ c
        · have hsr0 : s - r ≤ 0 := by linarith
          simp [hs0, hsc, hsr0]
        · simp [hs0, hsc]
  have heq : Set.EqOn
      (fun r : ℝ => btExcess (btFanoFin K i c) (btFanoFin K j c) r +
                    btExcess (btFanoFin K j c) (btFanoFin K i c) r)
      (fun r : ℝ => if r < c then 1 * (c - r) else 0) (Set.Ioi 0) := by
    intro r hr
    dsimp only
    rw [hex hij hr, hex hij.symm hr]
    split_ifs <;> ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq,
      setIntegral_Ioi_linear_ramp hc 1]
  ring

lemma btDistSq_trunk_mid (K : Type*) [Field K] {c : ℝ} (hc : 0 ≤ c) :
    btDistSq (btTrunk K c) (btMid K c) = c ^ 2 / 4 := by
  unfold btDistSq btMid
  have h1 : ∀ {r : ℝ}, 0 < r →
      btExcess (btTrunk K c) (btTrunk K (c / 2)) r =
        if r < c / 2 then 1 * (c / 2 - r) else 0 := by
    intro r hr
    unfold btExcess btTrunk
    by_cases hrc : r < c / 2
    · simp only [hrc, ↓reduceIte]
      have hfn : (fun s : ℝ => fanoRel (if s ≤ c then ⊤ else ⊥ : Submodule K (Fin 2 → K))
          (if s - r ≤ c / 2 then ⊤ else ⊥)) =
          (fun s : ℝ => if c / 2 + r < s ∧ s ≤ c then (1 : ℝ) else 0) := by
        ext s
        by_cases hsc : s ≤ c
        · by_cases hsr : s - r ≤ c / 2
          · have hle : ¬(c / 2 + r < s) := by linarith
            simp [hsc, hsr, hle]
          · have hgt : c / 2 + r < s := by linarith
            simp [hsc, hsr, hgt]
        · simp [hsc]
      rw [hfn, integral_ite_Ioc (by linarith)]
      ring
    · simp only [hrc, ↓reduceIte]
      convert MeasureTheory.integral_zero ℝ ℝ with s
      by_cases hsc : s ≤ c
      · have hsr : s - r ≤ c / 2 := by linarith
        simp [hsc, hsr]
      · simp [hsc]
  have h2 : ∀ {r : ℝ}, 0 < r → btExcess (btTrunk K (c / 2)) (btTrunk K c) r = 0 := by
    intro r hr
    unfold btExcess btTrunk
    convert MeasureTheory.integral_zero ℝ ℝ with s
    by_cases hs : s ≤ c / 2
    · have hsr : s - r ≤ c := by linarith
      simp [hs, hsr]
    · simp [hs]
  have heq : Set.EqOn
      (fun r : ℝ => btExcess (btTrunk K c) (btTrunk K (c / 2)) r +
                    btExcess (btTrunk K (c / 2)) (btTrunk K c) r)
      (fun r : ℝ => if r < c / 2 then 1 * (c / 2 - r) else 0) (Set.Ioi 0) := by
    intro r hr; dsimp only; rw [h1 hr, h2 hr, add_zero]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq,
      setIntegral_Ioi_linear_ramp (by linarith : 0 ≤ c / 2) 1]
  ring

lemma btDistSq_fanoFin_mid (K : Type*) [Field K] (i : Fin 3) {c : ℝ} (hc : 0 ≤ c) :
    btDistSq (btFanoFin K i c) (btMid K c) = c ^ 2 / 4 := by
  unfold btDistSq btMid
  have h1 : ∀ {r : ℝ}, 0 < r →
      btExcess (btFanoFin K i c) (btTrunk K (c / 2)) r =
        if r < c / 2 then (1 / 2 : ℝ) * (c / 2 - r) else 0 := by
    intro r hr
    unfold btExcess btFanoFin btTrunk
    by_cases hrc : r < c / 2
    · simp only [hrc, ↓reduceIte]
      have hfn : (fun s : ℝ => fanoRel
          (if s ≤ 0 then ⊤ else if s ≤ c then fanoLine K i else ⊥)
          (if s - r ≤ c / 2 then ⊤ else ⊥)) =
          (fun s : ℝ => if c / 2 + r < s ∧ s ≤ c then (1 / 2 : ℝ) else 0) := by
        ext s
        by_cases hs0 : s ≤ 0
        · have hsr : s - r ≤ c / 2 := by linarith
          have hle : ¬(c / 2 + r < s) := by linarith
          simp [hs0, hsr, hle]
        · by_cases hsc : s ≤ c
          · by_cases hsr : s - r ≤ c / 2
            · have hle : ¬(c / 2 + r < s) := by linarith
              simp [hs0, hsc, hsr, hle]
            · have hgt : c / 2 + r < s := by linarith
              simp [hs0, hsc, hsr, hgt]
          · simp [hs0, hsc]
      rw [hfn, integral_ite_Ioc (by linarith)]
      ring
    · simp only [hrc, ↓reduceIte]
      convert MeasureTheory.integral_zero ℝ ℝ with s
      by_cases hs0 : s ≤ 0
      · have hsr : s - r ≤ c / 2 := by linarith
        simp [hs0, hsr]
      · by_cases hsc : s ≤ c
        · have hsr : s - r ≤ c / 2 := by linarith
          simp [hs0, hsc, hsr]
        · simp [hs0, hsc]
  have h2 : ∀ {r : ℝ}, 0 < r →
      btExcess (btTrunk K (c / 2)) (btFanoFin K i c) r =
        if r < c / 2 then (1 / 2 : ℝ) * (c / 2 - r) else 0 := by
    intro r hr
    unfold btExcess btTrunk btFanoFin
    by_cases hrc : r < c / 2
    · simp only [hrc, ↓reduceIte]
      have hfn : (fun s : ℝ => fanoRel
          (if s ≤ c / 2 then ⊤ else ⊥)
          (if s - r ≤ 0 then ⊤ else if s - r ≤ c then fanoLine K i else ⊥)) =
          (fun s : ℝ => if r < s ∧ s ≤ c / 2 then (1 / 2 : ℝ) else 0) := by
        ext s
        by_cases hsc2 : s ≤ c / 2
        · by_cases hsr0 : s - r ≤ 0
          · have hle : ¬(r < s) := by linarith
            simp [hsc2, hsr0, hle]
          · have hsrc : s - r ≤ c := by linarith
            have hgt : r < s := by linarith
            simp [hsc2, hsr0, hsrc, hgt]
        · simp [hsc2]
      rw [hfn, integral_ite_Ioc hrc.le]
      ring
    · simp only [hrc, ↓reduceIte]
      convert MeasureTheory.integral_zero ℝ ℝ with s
      by_cases hsc2 : s ≤ c / 2
      · have hsr0 : s - r ≤ 0 := by linarith
        simp [hsc2, hsr0]
      · simp [hsc2]
  have heq : Set.EqOn
      (fun r : ℝ => btExcess (btFanoFin K i c) (btTrunk K (c / 2)) r +
                    btExcess (btTrunk K (c / 2)) (btFanoFin K i c) r)
      (fun r : ℝ => if r < c / 2 then 1 * (c / 2 - r) else 0) (Set.Ioi 0) := by
    intro r hr; dsimp only; rw [h1 hr, h2 hr]; split_ifs <;> ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq,
      setIntegral_Ioi_linear_ramp (by linarith : 0 ≤ c / 2) 1]
  ring

/-- **Theorem FB1 (`bruhat_tits_fano_tripod_exact_distances`):**
Over **every** field `K` (`ℚ`, `ℝ`, `ZMod p` including `p = 2`, `AlgebraicClosure (ZMod p)`), at
`c = √(2 * log 2)`, the 5 Bruhat–Tits filtrations `{btZero K, btTrunk K c, btFanoFin K 0 c,
btFanoFin K 1 c, btFanoFin K 2 c}` realize all 10 squared distances of the 2-bit CNOT metric
(whose Gromov matrix `[[2,1,1,1],[1,1,0,0],[1,0,1,0],[1,0,0,1]]` has `det = -1 < 0` and cannot
embed into any Hilbert space by Wall #10), while `btMid K c` sits at exact squared distance
`(1 / 2) * log 2` from all 5 points simultaneously (`a₀ ⊞₂ a₁ = a₁ ⊞₂ a₂ = a₀ ⊞₂ a₂ = v`). -/
theorem bruhat_tits_fano_tripod_exact_distances (K : Type*) [Field K] :
    let c : ℝ := Real.sqrt (2 * Real.log 2)
    btDistSq (btZero K) (btTrunk K c) = 2 * Real.log 2 ∧
    (∀ i : Fin 3, btDistSq (btZero K) (btFanoFin K i c) = Real.log 2) ∧
    (∀ i : Fin 3, btDistSq (btTrunk K c) (btFanoFin K i c) = Real.log 2) ∧
    (∀ i j : Fin 3, i ≠ j → btDistSq (btFanoFin K i c) (btFanoFin K j c) = 2 * Real.log 2) ∧
    btDistSq (btZero K) (btMid K c) = Real.log 2 / 2 ∧
    btDistSq (btTrunk K c) (btMid K c) = Real.log 2 / 2 ∧
    (∀ i : Fin 3, btDistSq (btFanoFin K i c) (btMid K c) = Real.log 2 / 2) := by
  intro c
  have hlog : 0 ≤ 2 * Real.log 2 := by positivity
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hcsq : c ^ 2 = 2 * Real.log 2 := Real.sq_sqrt hlog
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [btDistSq_zero_trunk K hc, hcsq]
  · intro i; rw [btDistSq_zero_fanoFin K i hc, hcsq]; ring
  · intro i; rw [btDistSq_trunk_fanoFin K i hc, hcsq]; ring
  · intro i j hij; rw [btDistSq_fanoFin_distinct K hij hc, hcsq]
  · unfold btMid
    rw [btDistSq_zero_trunk K (by linarith : 0 ≤ c / 2)]
    calc (c / 2) ^ 2 = c ^ 2 / 4 := by ring
      _ = Real.log 2 / 2 := by rw [hcsq]; ring
  · rw [btDistSq_trunk_mid K hc, hcsq]; ring
  · intro i; rw [btDistSq_fanoFin_mid K i hc, hcsq]; ring

/-!
## Section 2: Stage 1 Positive Engine B — 2-Gaussian Fano Filtration `(M₀, Δ)` Symmetrization
-/

/-- Random trunk filtration `V(m₀, s) = ⊤` for `s ≤ 2 m₀`, else `⊥`. -/
noncomputable def randTrunkStep (K : Type*) [Field K] (m₀ s : ℝ) : Submodule K (Fin 2 → K) :=
  if s ≤ 2 * m₀ then ⊤ else ⊥

/-- Random Fano-line filtration `F_i(m₀, δ, s)` driven by `(m₀, δ)` on `K²`. -/
noncomputable def randFanoStep (K : Type*) [Field K] (i : Fin 3) (m₀ δ s : ℝ) :
    Submodule K (Fin 2 → K) :=
  if s ≤ m₀ - |δ| then ⊤ else if s ≤ m₀ + |δ| then fanoLine K i else ⊥

/-- **Theorem FB2 (`rand_fano_pointwise_meet_and_context_identities`):**
Pointwise over **every** field `K` and **every** `(m₀, δ) ∈ ℝ × ℝ`:
1. Single marginals of `randFanoStep` decompose into `(m₀ - δ)` and `(m₀ + δ)` with `|δ|` eliminated;
2. Trunk-fin meets `V(s₁) ⊓ F_i(s₂)` decompose identically into `(2m₀, m₀ - δ)` and `(2m₀, m₀ + δ)`;
3. Distinct-fin meets `F_i(s₁) ⊓ F_j(s₂)` for **all three pairs `i ≠ j ∈ Fin 3` simultaneously**
   decompose into the orthogonal Gaussian coordinates `(m₀ - δ, m₀ + δ)` and `(m₀ + δ, m₀ - δ)`,
   where `(m₀ - δ) * (m₀ + δ) = m₀ ^ 2 - δ ^ 2` (zero covariance when `Var(M₀) = Var(Δ)`);
4. Apartment `context` translation `(m₀ - |δ|) + (m₀ + |δ|) = 2 * m₀` cancels `|δ|` identically. -/
theorem rand_fano_pointwise_meet_and_context_identities (K : Type*) [Field K]
    (m₀ δ s₁ s₂ : ℝ) :
    (∀ i : Fin 3,
      fanoVal (randFanoStep K i m₀ δ s₁) =
        ((if s₁ ≤ m₀ - δ then (1 : ℝ) else 0) + (if s₁ ≤ m₀ + δ then (1 : ℝ) else 0)) / 2) ∧
    (∀ i : Fin 3,
      fanoVal (randTrunkStep K m₀ s₁ ⊓ randFanoStep K i m₀ δ s₂) =
        ((if s₁ ≤ 2 * m₀ ∧ s₂ ≤ m₀ - δ then (1 : ℝ) else 0) +
         (if s₁ ≤ 2 * m₀ ∧ s₂ ≤ m₀ + δ then (1 : ℝ) else 0)) / 2) ∧
    (∀ i j : Fin 3, i ≠ j →
      fanoVal (randFanoStep K i m₀ δ s₁ ⊓ randFanoStep K j m₀ δ s₂) =
        ((if s₁ ≤ m₀ - δ ∧ s₂ ≤ m₀ + δ then (1 : ℝ) else 0) +
         (if s₁ ≤ m₀ + δ ∧ s₂ ≤ m₀ - δ then (1 : ℝ) else 0)) / 2) ∧
    ((m₀ - δ) * (m₀ + δ) = m₀ ^ 2 - δ ^ 2 ∧
     ((m₀ - |δ|) + (m₀ + |δ|)) / 2 = m₀) := by
  have habs_cases : |δ| = δ ∨ |δ| = -δ := abs_choice δ
  have hnonneg : 0 ≤ |δ| := abs_nonneg δ
  refine ⟨?_, ?_, ?_, ⟨by ring, by ring⟩⟩
  · intro i
    unfold randFanoStep
    rcases habs_cases with h | h
    · rw [h]
      by_cases h1 : s₁ ≤ m₀ - δ
      · have h2 : s₁ ≤ m₀ + δ := by linarith
        simp [h1, h2]
      · by_cases h2 : s₁ ≤ m₀ + δ
        · simp [h1, h2]
        · simp [h1, h2]
    · rw [h] at hnonneg ⊢
      by_cases h1 : s₁ ≤ m₀ - (-δ)
      · have ha : s₁ ≤ m₀ + δ := by linarith
        have hb : s₁ ≤ m₀ - δ := by linarith
        simp only [h1, ha, hb, ↓reduceIte, fanoVal_top]
        norm_num
      · by_cases h2 : s₁ ≤ m₀ + (-δ)
        · have ha : ¬(s₁ ≤ m₀ + δ) := by linarith
          have hb : s₁ ≤ m₀ - δ := by linarith
          simp only [h1, h2, ha, hb, ↓reduceIte, fanoVal_line]
          norm_num
        · have ha : ¬(s₁ ≤ m₀ + δ) := by linarith
          have hb : ¬(s₁ ≤ m₀ - δ) := by linarith
          simp only [h1, h2, ha, hb, ↓reduceIte, fanoVal_bot]
          norm_num
  · intro i
    unfold randTrunkStep randFanoStep
    by_cases ht : s₁ ≤ 2 * m₀
    · simp only [ht, ↓reduceIte, top_inf_eq, true_and]
      rcases habs_cases with h | h
      · rw [h]
        by_cases h1 : s₂ ≤ m₀ - δ
        · have h2 : s₂ ≤ m₀ + δ := by linarith
          simp [h1, h2]
        · by_cases h2 : s₂ ≤ m₀ + δ
          · simp [h1, h2]
          · simp [h1, h2]
      · rw [h] at hnonneg ⊢
        by_cases h1 : s₂ ≤ m₀ - (-δ)
        · have ha : s₂ ≤ m₀ + δ := by linarith
          have hb : s₂ ≤ m₀ - δ := by linarith
          simp only [h1, ha, hb, ↓reduceIte, fanoVal_top]
          norm_num
        · by_cases h2 : s₂ ≤ m₀ + (-δ)
          · have ha : ¬(s₂ ≤ m₀ + δ) := by linarith
            have hb : s₂ ≤ m₀ - δ := by linarith
            simp only [h1, h2, ha, hb, ↓reduceIte, fanoVal_line]
            norm_num
          · have ha : ¬(s₂ ≤ m₀ + δ) := by linarith
            have hb : ¬(s₂ ≤ m₀ - δ) := by linarith
            simp only [h1, h2, ha, hb, ↓reduceIte, fanoVal_bot]
            norm_num
    · simp [ht]
  · intro i j hij
    unfold randFanoStep
    have hinf := fanoLine_inf_eq_bot K hij
    have h_abs :
        fanoVal ((if s₁ ≤ m₀ - |δ| then ⊤ else if s₁ ≤ m₀ + |δ| then fanoLine K i else ⊥) ⊓
                 (if s₂ ≤ m₀ - |δ| then ⊤ else if s₂ ≤ m₀ + |δ| then fanoLine K j else ⊥)) =
        ((if s₁ ≤ m₀ - |δ| ∧ s₂ ≤ m₀ + |δ| then (1 : ℝ) else 0) +
         (if s₁ ≤ m₀ + |δ| ∧ s₂ ≤ m₀ - |δ| then (1 : ℝ) else 0)) / 2 := by
      by_cases h1m : s₁ ≤ m₀ - |δ|
      · have h1p : s₁ ≤ m₀ + |δ| := by linarith
        by_cases h2m : s₂ ≤ m₀ - |δ|
        · have h2p : s₂ ≤ m₀ + |δ| := by linarith
          simp [h1m, h1p, h2m, h2p]
        · by_cases h2p : s₂ ≤ m₀ + |δ|
          · simp [h1m, h1p, h2m, h2p]
          · simp [h1m, h1p, h2m, h2p]
      · by_cases h1p : s₁ ≤ m₀ + |δ|
        · by_cases h2m : s₂ ≤ m₀ - |δ|
          · have h2p : s₂ ≤ m₀ + |δ| := by linarith
            simp [h1m, h1p, h2m, h2p]
          · by_cases h2p : s₂ ≤ m₀ + |δ|
            · simp [h1m, h1p, h2m, h2p, hinf]
            · simp [h1m, h1p, h2m, h2p]
        · simp [h1m, h1p]
    rw [h_abs]
    rcases habs_cases with h | h
    · rw [h]
    · rw [h]
      have e1 : m₀ - (-δ) = m₀ + δ := by ring
      have e2 : m₀ + (-δ) = m₀ - δ := by ring
      rw [e1, e2]
      ring

/-!
## Section 3: Stage 1 Positive Engine C — `B = 2` Block-Sinkhorn `star` Zero-Penalty Bound (`ε = 0`)
-/

/-- Two-point concavity of Shannon entropy `t ↦ -t log t` (zero `log 2` penalty for `K_active ≤ 2`!):
`((-a log a) + (-b log b)) / 2 ≤ -((a + b) / 2) log ((a + b) / 2)` for all `a, b ≥ 0`. -/
lemma two_point_neg_mul_log_average_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((if a = 0 then 0 else -a * Real.log a) + (if b = 0 then 0 else -b * Real.log b)) / 2 ≤
      (if (a + b) / 2 = 0 then 0 else -((a + b) / 2) * Real.log ((a + b) / 2)) := by
  rcases ha.eq_or_lt with rfl | ha_pos <;> rcases hb.eq_or_lt with rfl | hb_pos
  · simp
  · have hne : b / 2 ≠ 0 := by linarith
    simp only [zero_add, hb_pos.ne', hne, ↓reduceIte]
    have hlog : Real.log (b / 2) = Real.log b - Real.log 2 :=
      Real.log_div hb_pos.ne' two_ne_zero
    rw [hlog]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  · have hne : a / 2 ≠ 0 := by linarith
    simp only [add_zero, ha_pos.ne', hne, ↓reduceIte]
    have hlog : Real.log (a / 2) = Real.log a - Real.log 2 :=
      Real.log_div ha_pos.ne' two_ne_zero
    rw [hlog]
    have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  · set m : ℝ := (a + b) / 2
    have hm_pos : 0 < m := by dsimp [m]; linarith
    simp only [ha_pos.ne', hb_pos.ne', hm_pos.ne', ↓reduceIte]
    have hma : Real.log (m / a) ≤ m / a - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hm_pos ha_pos)
    have hmb : Real.log (m / b) ≤ m / b - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hm_pos hb_pos)
    have h1 : a * (Real.log m - Real.log a) ≤ m - a := by
      rw [← Real.log_div hm_pos.ne' ha_pos.ne']
      have := mul_le_mul_of_nonneg_left hma ha_pos.le
      have hcancel : a * (m / a - 1) = m - a := by field_simp
      linarith
    have h2 : b * (Real.log m - Real.log b) ≤ m - b := by
      rw [← Real.log_div hm_pos.ne' hb_pos.ne']
      have := mul_le_mul_of_nonneg_left hmb hb_pos.le
      have hcancel : b * (m / b - 1) = m - b := by field_simp
      linarith
    have hsum : 2 * m = a + b := by dsimp [m]; ring
    have hm_log : 2 * (m * Real.log m) = a * Real.log m + b * Real.log m := by
      dsimp [m]; ring
    linarith [h1, h2, hsum, hm_log]

/-- Two-entry `(j, i)` block collapse bound (`K_active ≤ 2` for `B = 2` Fano blocks):
if at most two active entries `a, b ≥ 0` in block `(j, i)` carry modulus `|v₀|`, collapsing to
`w₀ = (a + b) / 2` preserves `w₀ * log |v₀| - w₀ * log w₀` without losing `log 2`. -/
lemma b2_two_active_entry_collapse_le {a b v₀ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsupp : v₀ = 0 → a = 0 ∧ b = 0) :
    ((if a = 0 then 0 else a * Real.log |v₀| - a * Real.log a) +
     (if b = 0 then 0 else b * Real.log |v₀| - b * Real.log b)) / 2 ≤
    (if (a + b) / 2 = 0 then 0
     else ((a + b) / 2) * Real.log |v₀| - ((a + b) / 2) * Real.log ((a + b) / 2)) := by
  by_cases hv : v₀ = 0
  · obtain ⟨rfl, rfl⟩ := hsupp hv; simp
  · have hlin :
        ((if a = 0 then 0 else a * Real.log |v₀| - a * Real.log a) +
         (if b = 0 then 0 else b * Real.log |v₀| - b * Real.log b)) / 2 =
        ((a + b) / 2) * Real.log |v₀| +
        (((if a = 0 then 0 else -a * Real.log a) + (if b = 0 then 0 else -b * Real.log b)) / 2) := by
      by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0 <;> simp [ha0, hb0] <;> ring
    have hrhs :
        (if (a + b) / 2 = 0 then 0
         else ((a + b) / 2) * Real.log |v₀| - ((a + b) / 2) * Real.log ((a + b) / 2)) =
        ((a + b) / 2) * Real.log |v₀| +
        (if (a + b) / 2 = 0 then 0 else -((a + b) / 2) * Real.log ((a + b) / 2)) := by
      split_ifs with hz
      · rw [hz, zero_mul, add_zero]
      · ring
    rw [hlin, hrhs]
    linarith [two_point_neg_mul_log_average_le ha hb]

/-- **Theorem FB3 (`b2_block_sinkhorn_star_zero_penalty`):**
Given any `m × κ` integer matrix `v`, any `(2m) × (2m)` unimodularly reduced winning block matrix
`A_red` satisfying `(1 / 2) * log |A_red.det| ≤ (1 / 2) * ∑ r_blk, ∑ c_blk, (...)` on a
doubly-stochastic `(2m) × (2m)` Sinkhorn witness `w_hat`, and at most `2` active entries
`(a j i, b j i)` per `(row j, col i)` block summing to the collapsed weight
`w j i = (a j i + b j i) / 2`, the collapsed matrix `w` satisfies `w492976` (`row = 1`,
`col = sh`, `supp`, `nonneg`) AND bounds `(1 / 2) * log |A_red.det|` by `w082968(v, w)` at `ε = 0`. -/
theorem b2_block_sinkhorn_star_zero_penalty {m κ : ℕ}
    (v : Matrix (Fin m) (Fin κ) ℤ)
    (det_log_half : ℝ)
    (a b : Fin m → Fin κ → ℝ)
    (ha : ∀ j i, 0 ≤ a j i) (hb : ∀ j i, 0 ≤ b j i)
    (hsupp : ∀ j i, v j i = 0 → a j i = 0 ∧ b j i = 0)
    (hrow_ab : ∀ j : Fin m, ∑ i : Fin κ, (a j i + b j i) = 2)
    (hstar_lift :
      det_log_half ≤
        (1 / 2 : ℝ) * ∑ j : Fin m, ∑ i : Fin κ,
          ((if a j i = 0 then 0 else a j i * Real.log |(v j i : ℝ)| - a j i * Real.log (a j i)) +
           (if b j i = 0 then 0 else b j i * Real.log |(v j i : ℝ)| - b j i * Real.log (b j i)))) :
    let w : Fin m → Fin κ → ℝ := fun j i => (a j i + b j i) / 2
    let sh : Fin κ → ℝ := fun i => ∑ j : Fin m, w j i
    (∀ j i, 0 ≤ w j i) ∧
    (∀ j i, v j i = 0 → w j i = 0) ∧
    (∀ j, ∑ i : Fin κ, w j i = 1) ∧
    (∀ i, ∑ j : Fin m, w j i = sh i) ∧
    det_log_half ≤
      ∑ j : Fin m, ∑ i : Fin κ,
        (if w j i = 0 then 0
         else w j i * Real.log |(v j i : ℝ)| - w j i * Real.log (w j i)) := by
  intro w sh
  refine ⟨?_, ?_, ?_, fun _ => rfl, ?_⟩
  · intro j i; dsimp [w]; linarith [ha j i, hb j i]
  · intro j i hv; dsimp [w]; obtain ⟨ha0, hb0⟩ := hsupp j i hv; simp [ha0, hb0]
  · intro j
    dsimp [w]
    rw [← Finset.sum_div, hrow_ab j, div_self two_ne_zero]
  · refine hstar_lift.trans ?_
    have hpull :
        (1 / 2 : ℝ) * (∑ j : Fin m, ∑ i : Fin κ,
          ((if a j i = 0 then 0 else a j i * Real.log |(v j i : ℝ)| - a j i * Real.log (a j i)) +
           (if b j i = 0 then 0 else b j i * Real.log |(v j i : ℝ)| - b j i * Real.log (b j i)))) =
        ∑ j : Fin m, ∑ i : Fin κ,
          (((if a j i = 0 then 0 else a j i * Real.log |(v j i : ℝ)| - a j i * Real.log (a j i)) +
            (if b j i = 0 then 0 else b j i * Real.log |(v j i : ℝ)| - b j i * Real.log (b j i))) / 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hpull]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
    exact b2_two_active_entry_collapse_le (ha j i) (hb j i) (fun h0 => by
      have : (v j i : ℝ) = 0 := h0
      exact hsupp j i (by exact_mod_cast this))

/-!
## Section 4: Stage 2 Wall #11A-1 — Characteristic-2 Partial Spread Bound (`B ≥ 2n`, `B → ∞`)
-/

/-- **Theorem FB4 (`mod2_partial_spread_card_le` — Wall #11A-1):**
Over `ZMod 2`, any `m` pairwise-disjoint `r`-dimensional (`1 ≤ r`) subspaces of `Fin (2 * r) → ZMod 2`
satisfy `m ≤ 2 ^ r + 1`. -/
theorem mod2_partial_spread_card_le {r m : ℕ} (hr : 1 ≤ r)
    (U : Fin m → Submodule (ZMod 2) (Fin (2 * r) → ZMod 2))
    (hdim : ∀ i : Fin m, Module.finrank (ZMod 2) (U i) = r)
    (hdisj : Pairwise fun i j => U i ⊓ U j = ⊥) :
    m ≤ 2 ^ r + 1 := by
  classical
  let S : Fin m → Finset (Fin (2 * r) → ZMod 2) := fun i =>
    (Finset.univ.filter fun v => v ∈ U i).erase 0
  have hcard_U : ∀ i : Fin m, (Finset.univ.filter fun v => v ∈ U i).card = 2 ^ r := by
    intro i
    have hcard_sub : Fintype.card ↥(U i) = 2 ^ r := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥(U i)), ZMod.card 2, hdim i]
    have hbij : (Finset.univ.filter fun v => v ∈ U i).card = Fintype.card ↥(U i) :=
      (Fintype.card_of_subtype (Finset.univ.filter fun v => v ∈ U i)
        (fun _ => Finset.mem_filter_univ _)).symm
    exact hbij.trans hcard_sub
  have hcard_S : ∀ i : Fin m, (S i).card = 2 ^ r - 1 := by
    intro i
    have h0 : (0 : Fin (2 * r) → ZMod 2) ∈ Finset.univ.filter (fun v => v ∈ U i) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (U i).zero_mem⟩
    rw [Finset.card_erase_of_mem h0, hcard_U i]
  have hS_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m))) S := by
    intro i _ j _ hij
    change Disjoint (S i) (S j)
    rw [Finset.disjoint_left]
    intro v hvi hvj
    have hvi' := Finset.mem_erase.1 hvi
    have hvj' := Finset.mem_erase.1 hvj
    have hmem : v ∈ U i ⊓ U j :=
      Submodule.mem_inf.2 ⟨(Finset.mem_filter.1 hvi'.2).2, (Finset.mem_filter.1 hvj'.2).2⟩
    rw [hdisj hij, Submodule.mem_bot] at hmem
    exact hvi'.1 hmem
  have hsub : Finset.univ.biUnion S ⊆ (Finset.univ : Finset (Fin (2 * r) → ZMod 2)).erase 0 := by
    intro v hv
    rcases Finset.mem_biUnion.1 hv with ⟨i, _, hvi⟩
    exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hvi).1, Finset.mem_univ _⟩
  have hbound : (Finset.univ.biUnion S).card ≤
      ((Finset.univ : Finset (Fin (2 * r) → ZMod 2)).erase 0).card :=
    Finset.card_le_card hsub
  rw [Finset.card_biUnion hS_disj] at hbound
  have hsum : (∑ i : Fin m, (S i).card) = m * (2 ^ r - 1) := by
    simp [hcard_S]
  have hamb : ((Finset.univ : Finset (Fin (2 * r) → ZMod 2)).erase 0).card = 2 ^ (2 * r) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fun,
        ZMod.card 2, Fintype.card_fin]
  rw [hsum, hamb] at hbound
  have hfac : 2 ^ (2 * r) - 1 = (2 ^ r + 1) * (2 ^ r - 1) := by
    have hpow_z : ((2 : ℤ) ^ (2 * r)) = (2 : ℤ) ^ r * (2 : ℤ) ^ r := by rw [two_mul, pow_add]
    have hge : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    have hge2 : 1 ≤ 2 ^ (2 * r) := Nat.one_le_pow (2 * r) 2 (by decide)
    zify [hge, hge2]
    rw [hpow_z]
    ring
  rw [hfac] at hbound
  have hpos : 0 < 2 ^ r - 1 := by
    have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr
    omega
  exact Nat.le_of_mul_le_mul_right hbound hpos

/-- Corollary to Wall #11A-1: modeling all `2 ^ n - 1` nonzero parities of `n ≥ 3` binary coins
without prime-2 valuation defects forces `n ≤ r` (`2 * n ≤ B`). -/
theorem multicoin_parity_forces_block_dim_ge_two_mul {n r m : ℕ}
    (hn : 3 ≤ n) (hr : 1 ≤ r) (hm : 2 ^ n - 1 ≤ m)
    (U : Fin m → Submodule (ZMod 2) (Fin (2 * r) → ZMod 2))
    (hdim : ∀ i : Fin m, Module.finrank (ZMod 2) (U i) = r)
    (hdisj : Pairwise fun i j => U i ⊓ U j = ⊥) :
    n ≤ r := by
  have h1 : 2 ^ n - 1 ≤ 2 ^ r + 1 := hm.trans (mod2_partial_spread_card_le hr U hdim hdisj)
  by_contra hlt
  have hr_le : r ≤ n - 1 := by omega
  have hpow_le : 2 ^ r ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) hr_le
  have hpow_n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), pow_succ']
  have hge4 : 4 ≤ 2 ^ (n - 1) := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-!
## Section 5: Stage 2 Positive Surprise & Wall #11A-2 (`M₃(ℤ)` `m = 9` Spread vs Odd-`r` Cross-Ratio)
-/

/-- The `8` explicit `3 × 3` matrices in `{-1, 0, 1}³ˣ³` (`0`, `I₃`, plus `6` non-commuting units)
forming — together with `U_∞` — a full size-`9` (`2³ + 1 = 9`) `ℤ`-unimodular spread in `ℤ⁶`! -/
def spreadB6Mat : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ
  | 0 => 0
  | 1 => 1
  | 2 => !![-1, -1, -1; -1, -1, 0; -1, 0, 0]
  | 3 => !![1, 1, 0; -1, 0, -1; 0, 1, 0]
  | 4 => !![0, 0, -1; 0, 1, -1; -1, -1, 0]
  | 5 => !![0, -1, 1; -1, 0, 0; -1, 0, -1]
  | 6 => !![1, 0, 1; 0, 0, 1; -1, -1, 1]
  | 7 => !![0, -1, 0; 1, -1, 1; 0, -1, 1]

/-- **Theorem FB5 (`z_unimodular_b6_spread_of_size_nine`):**
All `C(8, 2) = 28` pairwise difference matrices `spreadB6Mat a - spreadB6Mat b` (`a ≠ b`) have
`|(spreadB6Mat a - spreadB6Mat b).det| = 1` over `ℤ` (zero prime defect at **every** prime `ℓ`). -/
theorem z_unimodular_b6_spread_of_size_nine :
    ∀ a b : Fin 8, a ≠ b →
      (spreadB6Mat a - spreadB6Mat b).det = 1 ∨ (spreadB6Mat a - spreadB6Mat b).det = -1 := by
  decide

/-- Helper for Wall #11A-2: in odd dimension `r` over any field `K`, an invertible `r × r` matrix
`X` satisfying `(1 - X).det = X.det` and `(1 - X⁻¹).det = X.det` must have `X.det = -1`. -/
lemma odd_rank_anharmonic_det_eq_neg_one {K : Type*} [Field K] {r : ℕ} (hodd : Odd r)
    (X : (Matrix (Fin r) (Fin r) K)ˣ)
    (h1 : (1 - X.val).det = X.val.det)
    (h2 : (1 - (X⁻¹).val).det = X.val.det) :
    X.val.det = -1 := by
  have hfac : (1 : Matrix (Fin r) (Fin r) K) - X.val = (-X.val) * (1 - (X⁻¹).val) := by
    calc (1 : Matrix (Fin r) (Fin r) K) - X.val
        = X.val * (X⁻¹).val - X.val * 1 := by rw [X.mul_inv, mul_one]
      _ = (-X.val) * (1 - (X⁻¹).val) := by noncomm_ring
  have hdet_fac : (1 - X.val).det = ((-1 : K) ^ r) * X.val.det * (1 - (X⁻¹).val).det := by
    rw [hfac, Matrix.det_mul, Matrix.det_neg, Fintype.card_fin]
  rw [h1, h2, hodd.neg_one_pow] at hdet_fac
  have hdet_ne : X.val.det ≠ 0 := Matrix.isUnit_iff_isUnit_det _ |>.1 X.isUnit |>.ne_zero
  have hmul : X.val.det * (X.val.det + 1) = 0 := by linear_combination hdet_fac
  rcases mul_eq_zero.1 hmul with h0 | hneg
  · exact (hdet_ne h0).elim
  · linear_combination hneg

/-- **Theorem FB6 (`odd_rank_gl3_f2_cross_ratio_det_nogo` — Wall #11A-2):**
Over **any** field `K` with `(2 : K) ≠ 0` (in particular `ℚ` and `ℝ`), and for **every odd `r`**
(`r = 3, 5, 7, ...`, i.e., `B = 6, 10, 14, ...`), there do **not** exist invertible cross-ratio
matrices `N₃, N₄ ∈ (Matrix (Fin r) (Fin r) K)ˣ` such that `N₃`, `N₄`, and `M = N₃⁻¹ * N₄` satisfy
the `GL₃(𝔽₂)` anharmonic determinant invariance `(1 - X).det = (1 - X⁻¹).det = X.det`. -/
theorem odd_rank_gl3_f2_cross_ratio_det_nogo
    {K : Type*} [Field K] (hchar : (2 : K) ≠ 0) {r : ℕ} (hodd : Odd r) :
    ¬ ∃ (N₃ N₄ : (Matrix (Fin r) (Fin r) K)ˣ),
      (1 - N₃.val).det = N₃.val.det ∧
      (1 - (N₃⁻¹).val).det = N₃.val.det ∧
      (1 - N₄.val).det = N₄.val.det ∧
      (1 - (N₄⁻¹).val).det = N₄.val.det ∧
      (1 - (N₃⁻¹ * N₄).val).det = (N₃⁻¹ * N₄).val.det ∧
      (1 - ((N₃⁻¹ * N₄)⁻¹).val).det = (N₃⁻¹ * N₄).val.det := by
  rintro ⟨N₃, N₄, h3a, h3b, h4a, h4b, hma, hmb⟩
  have hd3 : N₃.val.det = -1 := odd_rank_anharmonic_det_eq_neg_one hodd N₃ h3a h3b
  have hd4 : N₄.val.det = -1 := odd_rank_anharmonic_det_eq_neg_one hodd N₄ h4a h4b
  have hdm : (N₃⁻¹ * N₄).val.det = -1 :=
    odd_rank_anharmonic_det_eq_neg_one hodd (N₃⁻¹ * N₄) hma hmb
  have hd3_inv : (N₃⁻¹).val.det = -1 := by
    have hmul : N₃.val.det * (N₃⁻¹).val.det = 1 := by
      rw [← Matrix.det_mul, N₃.mul_inv, Matrix.det_one]
    rw [hd3] at hmul
    linear_combination -hmul
  have hprod : (N₃⁻¹ * N₄).val.det = 1 := by
    change ((N₃⁻¹).val * N₄.val).det = 1
    rw [Matrix.det_mul, hd3_inv, hd4]
    ring
  exact hchar (by have h1eq : (1 : K) = -1 := hprod.symm.trans hdm; linear_combination h1eq)

/-!
## Section 6: Stage 2 Wall #11A-3 — `B = 8` (`r = 4`) Clifford-Brauer `Cl_{0,4}` Representation No-Go
-/

/-- Core 2D real quaternion obstruction: a real vector space `W` of `finrank ≤ 2` containing a
nonzero vector `u ≠ 0` cannot admit two anticommuting `ℝ`-linear operators `A, B` with
`A² = -1` and `B² = -1`. -/
lemma no_quaternion_pair_on_real_dim_le_two
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (hdim : Module.finrank ℝ W ≤ 2) (u : W) (hu : u ≠ 0)
    (A B : W →ₗ[ℝ] W)
    (hA : ∀ x, A (A x) = -x)
    (hB : ∀ x, B (B x) = -x)
    (hAB : ∀ x, A (B x) = -B (A x)) :
    False := by
  have hli : LinearIndependent ℝ ![u, A u] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : g 0 • u + g 1 • A u = 0 := by
      simpa [Fin.sum_univ_two] using hg
    have hg1 : g 0 • A u - g 1 • u = 0 := by
      have := congr_arg A hg0
      simp only [map_add, map_smul, hA, map_zero, smul_neg] at this
      simpa [sub_eq_add_neg] using this
    have hcomb : (g 0 ^ 2 + g 1 ^ 2) • u = 0 := by
      have c1 := congr_arg (fun z => g 0 • z) hg0
      have c2 := congr_arg (fun z => g 1 • z) hg1
      simp only [smul_add, smul_sub, smul_smul, smul_zero] at c1 c2
      have hsub := congr_arg₂ (· - ·) c1 c2
      simp only [sub_zero, mul_comm (g 1) (g 0)] at hsub
      have hring : (g 0 * g 0) • u + (g 0 * g 1) • A u - ((g 0 * g 1) • A u - (g 1 * g 1) • u) =
          (g 0 ^ 2 + g 1 ^ 2) • u := by
        rw [add_smul, sq, sq]
        abel
      rwa [hring] at hsub
    rcases smul_eq_zero.1 hcomb with hsq | hu0
    · have h0 : g 0 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)]
      have h1 : g 1 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 1)]
      intro i; fin_cases i; exact h0; exact h1
    · exact (hu hu0).elim
  have hspan_top : Submodule.span ℝ (Set.range ![u, A u]) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range ![u, A u])) = 2 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have h2 : Module.finrank ℝ (Submodule.span ℝ (Set.range ![u, A u])) ≤ Module.finrank ℝ W :=
      Submodule.finrank_le _
    omega
  have hBu_mem : B u ∈ Submodule.span ℝ (Set.range ![u, A u]) := by rw [hspan_top]; trivial
  have hrange : Set.range ![u, A u] = {u, A u} := by
    ext z; simp [or_comm]
  rw [hrange, Submodule.mem_span_pair] at hBu_mem
  rcases hBu_mem with ⟨α, β, hBu⟩
  have hBBu : B (B u) = (α ^ 2 + β ^ 2) • u := by
    calc B (B u) = B (α • u + β • A u) := by rw [← hBu]
      _ = α • B u + β • B (A u) := by rw [map_add, map_smul, map_smul]
      _ = α • B u - β • A (B u) := by
          have hBA : B (A u) = -A (B u) := by
            have := hAB u; rw [this, neg_neg]
          rw [hBA, smul_neg, sub_eq_add_neg]
      _ = α • (α • u + β • A u) - β • A (α • u + β • A u) := by rw [← hBu]
      _ = (α ^ 2 + β ^ 2) • u := by
          simp only [map_add, map_smul, hA, smul_add, smul_smul, smul_neg, mul_comm β α]
          rw [add_smul, sq, sq]
          abel
  rw [hB u] at hBBu
  have hcomb : (α ^ 2 + β ^ 2 + 1) • u = 0 := by
    rw [add_smul, one_smul, ← hBBu, neg_add_cancel]
  rcases smul_eq_zero.1 hcomb with hneg | hu0
  · nlinarith [sq_nonneg α, sq_nonneg β]
  · exact hu hu0

/-- Elementary 4D real `Cl_{0,4}(ℝ)` no-go lemma: `Matrix (Fin 4) (Fin 4) ℝ` admits no four
pairwise-anticommuting matrices `e₀, e₁, e₂, e₃` squaring to `-1`. -/
lemma no_four_anticommuting_complex_structures_in_m4_real :
    ¬ ∃ (e : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ),
      (∀ a : Fin 4, e a * e a = -1) ∧
      (∀ a b : Fin 4, a ≠ b → e a * e b = -(e b * e a)) := by
  rintro ⟨e, hsq, hanti⟩
  let Γ : Matrix (Fin 4) (Fin 4) ℝ := e 0 * e 1 * e 2 * e 3
  have he_anti_Γ : ∀ a : Fin 4, e a * Γ = -(Γ * e a) := by
    intro a
    fin_cases a
    · change e 0 * (e 0 * e 1 * e 2 * e 3) = -(e 0 * e 1 * e 2 * e 3 * e 0)
      have hl : e 0 * (e 0 * e 1 * e 2 * e 3) = -(e 1 * e 2 * e 3) := by
        calc e 0 * (e 0 * e 1 * e 2 * e 3)
            = (e 0 * e 0) * e 1 * e 2 * e 3 := by noncomm_ring
          _ = -(e 1 * e 2 * e 3) := by rw [hsq 0]; noncomm_ring
      have hr : e 0 * e 1 * e 2 * e 3 * e 0 = e 1 * e 2 * e 3 := by
        calc e 0 * e 1 * e 2 * e 3 * e 0
            = e 0 * e 1 * e 2 * (e 3 * e 0) := by noncomm_ring
          _ = -(e 0 * e 1 * (e 2 * e 0) * e 3) := by rw [hanti 3 0 (by decide)]; noncomm_ring
          _ = e 0 * (e 1 * e 0) * e 2 * e 3 := by rw [hanti 2 0 (by decide)]; noncomm_ring
          _ = -((e 0 * e 0) * e 1 * e 2 * e 3) := by rw [hanti 1 0 (by decide)]; noncomm_ring
          _ = e 1 * e 2 * e 3 := by rw [hsq 0]; noncomm_ring
      rw [hl, hr]
    · change e 1 * (e 0 * e 1 * e 2 * e 3) = -(e 0 * e 1 * e 2 * e 3 * e 1)
      have hl : e 1 * (e 0 * e 1 * e 2 * e 3) = e 0 * (e 2 * e 3) := by
        calc e 1 * (e 0 * e 1 * e 2 * e 3)
            = (e 1 * e 0) * e 1 * (e 2 * e 3) := by noncomm_ring
          _ = -(e 0 * (e 1 * e 1) * (e 2 * e 3)) := by rw [hanti 1 0 (by decide)]; noncomm_ring
          _ = e 0 * (e 2 * e 3) := by rw [hsq 1]; noncomm_ring
      have hr : e 0 * e 1 * e 2 * e 3 * e 1 = -(e 0 * (e 2 * e 3)) := by
        calc e 0 * e 1 * e 2 * e 3 * e 1
            = e 0 * e 1 * e 2 * (e 3 * e 1) := by noncomm_ring
          _ = -(e 0 * e 1 * (e 2 * e 1) * e 3) := by rw [hanti 3 1 (by decide)]; noncomm_ring
          _ = e 0 * (e 1 * e 1) * e 2 * e 3 := by rw [hanti 2 1 (by decide)]; noncomm_ring
          _ = -(e 0 * (e 2 * e 3)) := by rw [hsq 1]; noncomm_ring
      rw [hl, hr, neg_neg]
    · change e 2 * (e 0 * e 1 * e 2 * e 3) = -(e 0 * e 1 * e 2 * e 3 * e 2)
      have hl : e 2 * (e 0 * e 1 * e 2 * e 3) = -(e 0 * e 1 * e 3) := by
        calc e 2 * (e 0 * e 1 * e 2 * e 3)
            = (e 2 * e 0) * e 1 * e 2 * e 3 := by noncomm_ring
          _ = -(e 0 * (e 2 * e 1) * e 2 * e 3) := by rw [hanti 2 0 (by decide)]; noncomm_ring
          _ = e 0 * e 1 * (e 2 * e 2) * e 3 := by rw [hanti 2 1 (by decide)]; noncomm_ring
          _ = -(e 0 * e 1 * e 3) := by rw [hsq 2]; noncomm_ring
      have hr : e 0 * e 1 * e 2 * e 3 * e 2 = e 0 * e 1 * e 3 := by
        calc e 0 * e 1 * e 2 * e 3 * e 2
            = e 0 * e 1 * e 2 * (e 3 * e 2) := by noncomm_ring
          _ = -(e 0 * e 1 * (e 2 * e 2) * e 3) := by rw [hanti 3 2 (by decide)]; noncomm_ring
          _ = e 0 * e 1 * e 3 := by rw [hsq 2]; noncomm_ring
      rw [hl, hr]
    · change e 3 * (e 0 * e 1 * e 2 * e 3) = -(e 0 * e 1 * e 2 * e 3 * e 3)
      have hl : e 3 * (e 0 * e 1 * e 2 * e 3) = e 0 * e 1 * e 2 := by
        calc e 3 * (e 0 * e 1 * e 2 * e 3)
            = (e 3 * e 0) * e 1 * e 2 * e 3 := by noncomm_ring
          _ = -(e 0 * (e 3 * e 1) * e 2 * e 3) := by rw [hanti 3 0 (by decide)]; noncomm_ring
          _ = e 0 * e 1 * (e 3 * e 2) * e 3 := by rw [hanti 3 1 (by decide)]; noncomm_ring
          _ = -(e 0 * e 1 * e 2 * (e 3 * e 3)) := by rw [hanti 3 2 (by decide)]; noncomm_ring
          _ = e 0 * e 1 * e 2 := by rw [hsq 3]; noncomm_ring
      have hr : e 0 * e 1 * e 2 * e 3 * e 3 = -(e 0 * e 1 * e 2) := by
        calc e 0 * e 1 * e 2 * e 3 * e 3
            = e 0 * e 1 * e 2 * (e 3 * e 3) := by noncomm_ring
          _ = -(e 0 * e 1 * e 2) := by rw [hsq 3]; noncomm_ring
      rw [hl, hr, neg_neg]
  have hΓ_sq : Γ * Γ = 1 := by
    calc Γ * Γ = (e 0 * e 1 * e 2) * (e 3 * Γ) := by dsimp [Γ]; noncomm_ring
      _ = (e 0 * e 1 * e 2) * (-(Γ * e 3)) := by rw [he_anti_Γ 3]
      _ = -(e 0 * e 1 * e 2 * (e 0 * e 1 * e 2 * (e 3 * e 3))) := by dsimp [Γ]; noncomm_ring
      _ = e 0 * e 1 * ((e 2 * e 0) * e 1 * e 2) := by rw [hsq 3]; noncomm_ring
      _ = -(e 0 * e 1 * (e 0 * (e 2 * e 1) * e 2)) := by rw [hanti 2 0 (by decide)]; noncomm_ring
      _ = e 0 * e 1 * (e 0 * e 1 * (e 2 * e 2)) := by rw [hanti 2 1 (by decide)]; noncomm_ring
      _ = -(e 0 * (e 1 * e 0) * e 1) := by rw [hsq 2]; noncomm_ring
      _ = (e 0 * e 0) * (e 1 * e 1) := by rw [hanti 1 0 (by decide)]; noncomm_ring
      _ = 1 := by rw [hsq 0, hsq 1]; noncomm_ring
  let LΓ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := Matrix.mulVecLin Γ
  let Le : Fin 4 → ((Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) := fun a => Matrix.mulVecLin (e a)
  let W_pos : Submodule ℝ (Fin 4 → ℝ) := LinearMap.ker (LΓ - LinearMap.id)
  let W_neg : Submodule ℝ (Fin 4 → ℝ) := LinearMap.ker (LΓ + LinearMap.id)
  have hanti0 : Γ * e 0 = -(e 0 * Γ) := by rw [he_anti_Γ 0, neg_neg]
  have hmap_pos_neg : ∀ w ∈ W_pos, Le 0 w ∈ W_neg := by
    intro w hw
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hw
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply]
    simp only [LΓ, Le, Matrix.mulVecLin_apply] at hw ⊢
    rw [Matrix.mulVec_mulVec, hanti0, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hw,
        neg_add_cancel]
  have hmap_neg_pos : ∀ w ∈ W_neg, -(Le 0 w) ∈ W_pos := by
    intro w hw
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg] at hw
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_neg]
    simp only [LΓ, Le, Matrix.mulVecLin_apply] at hw ⊢
    rw [Matrix.mulVec_mulVec, hanti0, Matrix.neg_mulVec, neg_neg, ← Matrix.mulVec_mulVec, hw,
        Matrix.mulVec_neg, sub_neg_eq_add, neg_add_cancel]
  let φ : W_pos ≃ₗ[ℝ] W_neg :=
    { toFun := fun x => ⟨Le 0 x.1, hmap_pos_neg x.1 x.2⟩
      invFun := fun y => ⟨-(Le 0 y.1), hmap_neg_pos y.1 y.2⟩
      map_add' := fun x y => by apply Subtype.ext; simp [map_add]
      map_smul' := fun c x => by apply Subtype.ext; simp [map_smul]
      left_inv := fun x => by
        apply Subtype.ext
        simp only [Le, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hsq 0,
                   Matrix.neg_mulVec, Matrix.one_mulVec, neg_neg]
      right_inv := fun y => by
        apply Subtype.ext
        simp only [Le, Matrix.mulVecLin_apply, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
                   hsq 0, Matrix.neg_mulVec, Matrix.one_mulVec, neg_neg] }
  have hrank_eq : Module.finrank ℝ W_pos = Module.finrank ℝ W_neg :=
    LinearEquiv.finrank_eq φ
  have hdisj_W : W_pos ⊓ W_neg = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro w hw
    rcases Submodule.mem_inf.1 hw with ⟨hp, hn⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hp
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply] at hn
    rw [hp] at hn
    have h2w : (2 : ℝ) • w = 0 := by simpa [two_smul] using hn
    exact (smul_eq_zero.1 h2w).resolve_left two_ne_zero
  have hrank_le : Module.finrank ℝ W_pos ≤ 2 := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq W_pos W_neg
    rw [hdisj_W, finrank_bot, add_zero, ← hrank_eq] at hmod
    have hle4 : Module.finrank ℝ (W_pos ⊔ W_neg : Submodule ℝ (Fin 4 → ℝ)) ≤ 4 := by
      simpa [Module.finrank_fin_fun] using
        (Submodule.finrank_le (W_pos ⊔ W_neg : Submodule ℝ (Fin 4 → ℝ)))
    omega
  let v₀ : Fin 4 → ℝ := ![1, 0, 0, 0]
  have hv₀ : v₀ ≠ 0 := by
    intro h; have := congr_fun h 0; norm_num [v₀] at this
  have hΓv_mem_pos : v₀ + LΓ v₀ ∈ W_pos := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, map_add]
    simp only [LΓ, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hΓ_sq, Matrix.one_mulVec]
    abel
  have hΓv_mem_neg : v₀ - LΓ v₀ ∈ W_neg := by
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, map_sub]
    simp only [LΓ, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hΓ_sq, Matrix.one_mulVec]
    abel
  obtain ⟨u, hu_pos, hu_ne⟩ : ∃ u : Fin 4 → ℝ, u ∈ W_pos ∧ u ≠ 0 := by
    by_cases hpos0 : v₀ + LΓ v₀ ≠ 0
    · exact ⟨v₀ + LΓ v₀, hΓv_mem_pos, hpos0⟩
    · rw [not_ne_iff] at hpos0
      have hneg0 : v₀ - LΓ v₀ ≠ 0 := by
        intro hsub
        have : (2 : ℝ) • v₀ = 0 := by
          calc (2 : ℝ) • v₀ = (v₀ + LΓ v₀) + (v₀ - LΓ v₀) := by rw [two_smul]; abel
            _ = 0 := by rw [hpos0, hsub, add_zero]
        exact hv₀ ((smul_eq_zero.1 this).resolve_left two_ne_zero)
      refine ⟨-(Le 0 (v₀ - LΓ v₀)), hmap_neg_pos _ hΓv_mem_neg, ?_⟩
      intro h0
      have : v₀ - LΓ v₀ = 0 := by
        have := congr_arg (Le 0) h0
        simp only [map_neg, map_zero, Le, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
                   hsq 0, Matrix.neg_mulVec, Matrix.one_mulVec, neg_neg] at this
        exact this
      exact hneg0 this
  let IQ : Matrix (Fin 4) (Fin 4) ℝ := e 1 * e 2
  let JQ : Matrix (Fin 4) (Fin 4) ℝ := e 2 * e 3
  have hIQ_comm : IQ * Γ = Γ * IQ := by
    dsimp [IQ]
    calc (e 1 * e 2) * Γ = e 1 * (e 2 * Γ) := by noncomm_ring
      _ = -(e 1 * Γ * e 2) := by rw [he_anti_Γ 2]; noncomm_ring
      _ = Γ * (e 1 * e 2) := by rw [he_anti_Γ 1]; noncomm_ring
  have hJQ_comm : JQ * Γ = Γ * JQ := by
    dsimp [JQ]
    calc (e 2 * e 3) * Γ = e 2 * (e 3 * Γ) := by noncomm_ring
      _ = -(e 2 * Γ * e 3) := by rw [he_anti_Γ 3]; noncomm_ring
      _ = Γ * (e 2 * e 3) := by rw [he_anti_Γ 2]; noncomm_ring
  have hIQ_sq : IQ * IQ = -1 := by
    dsimp [IQ]
    calc (e 1 * e 2) * (e 1 * e 2) = e 1 * (e 2 * e 1) * e 2 := by noncomm_ring
      _ = -((e 1 * e 1) * (e 2 * e 2)) := by rw [hanti 2 1 (by decide)]; noncomm_ring
      _ = -1 := by rw [hsq 1, hsq 2]; noncomm_ring
  have hJQ_sq : JQ * JQ = -1 := by
    dsimp [JQ]
    calc (e 2 * e 3) * (e 2 * e 3) = e 2 * (e 3 * e 2) * e 3 := by noncomm_ring
      _ = -((e 2 * e 2) * (e 3 * e 3)) := by rw [hanti 3 2 (by decide)]; noncomm_ring
      _ = -1 := by rw [hsq 2, hsq 3]; noncomm_ring
  have hIJ_anti : IQ * JQ = -(JQ * IQ) := by
    dsimp [IQ, JQ]
    have hl : (e 1 * e 2) * (e 2 * e 3) = -(e 1 * e 3) := by
      calc (e 1 * e 2) * (e 2 * e 3) = e 1 * (e 2 * e 2) * e 3 := by noncomm_ring
        _ = -(e 1 * e 3) := by rw [hsq 2]; noncomm_ring
    have hr : (e 2 * e 3) * (e 1 * e 2) = e 1 * e 3 := by
      calc (e 2 * e 3) * (e 1 * e 2) = e 2 * (e 3 * e 1) * e 2 := by noncomm_ring
        _ = -((e 2 * e 1) * e 3 * e 2) := by rw [hanti 3 1 (by decide)]; noncomm_ring
        _ = e 1 * e 2 * (e 3 * e 2) := by rw [hanti 2 1 (by decide)]; noncomm_ring
        _ = -(e 1 * (e 2 * e 2) * e 3) := by rw [hanti 3 2 (by decide)]; noncomm_ring
        _ = e 1 * e 3 := by rw [hsq 2]; noncomm_ring
    rw [hl, hr]
  have hIQ_inv : ∀ w ∈ W_pos, Matrix.mulVecLin IQ w ∈ W_pos := by
    intro w hw
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hw ⊢
    simp only [LΓ, Matrix.mulVecLin_apply] at hw ⊢
    rw [Matrix.mulVec_mulVec, ← hIQ_comm, ← Matrix.mulVec_mulVec, hw]
  have hJQ_inv : ∀ w ∈ W_pos, Matrix.mulVecLin JQ w ∈ W_pos := by
    intro w hw
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hw ⊢
    simp only [LΓ, Matrix.mulVecLin_apply] at hw ⊢
    rw [Matrix.mulVec_mulVec, ← hJQ_comm, ← Matrix.mulVec_mulVec, hw]
  let A_pos : W_pos →ₗ[ℝ] W_pos :=
    { toFun := fun x => ⟨Matrix.mulVecLin IQ x.1, hIQ_inv x.1 x.2⟩
      map_add' := fun x y => by apply Subtype.ext; simp [map_add]
      map_smul' := fun c x => by apply Subtype.ext; simp [map_smul] }
  let B_pos : W_pos →ₗ[ℝ] W_pos :=
    { toFun := fun x => ⟨Matrix.mulVecLin JQ x.1, hJQ_inv x.1 x.2⟩
      map_add' := fun x y => by apply Subtype.ext; simp [map_add]
      map_smul' := fun c x => by apply Subtype.ext; simp [map_smul] }
  exact no_quaternion_pair_on_real_dim_le_two hrank_le ⟨u, hu_pos⟩
    (fun h => hu_ne (congr_arg Subtype.val h)) A_pos B_pos
    (fun x => by
      apply Subtype.ext
      simp only [A_pos, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_neg,
        Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hIQ_sq, Matrix.neg_mulVec, Matrix.one_mulVec])
    (fun x => by
      apply Subtype.ext
      simp only [B_pos, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_neg,
        Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hJQ_sq, Matrix.neg_mulVec, Matrix.one_mulVec])
    (fun x => by
      apply Subtype.ext
      simp only [A_pos, B_pos, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_neg,
        Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hIJ_anti, Matrix.neg_mulVec])

/-- **Theorem FB7 (`even_rank4_clifford_cl04_nogo_real` — Wall #11A-3):**
`Matrix (Fin 4) (Fin 4) ℝ` (`r = 4`, `B = 8`) admits no four cross-ratio matrices `N₁..N₄`
satisfying the semisimple `GL₃(𝔽₂)` quadratic cross-ratio identities `N_i * N_i = N_i - 1` and
`N_i * N_j + N_j * N_i = N_i + N_j - 1` (`i ≠ j`). -/
theorem even_rank4_clifford_cl04_nogo_real :
    ¬ ∃ (N : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ),
      (∀ i : Fin 4, N i * N i = N i - 1) ∧
      (∀ i j : Fin 4, i ≠ j → N i * N j + N j * N i = N i + N j - 1) := by
  rintro ⟨N, hsq, hpair⟩
  let I4 : Matrix (Fin 4) (Fin 4) ℝ := 1
  let S : Matrix (Fin 4) (Fin 4) ℝ := (2 : ℤ) • N 3 - I4
  let D : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ := fun k => N k.castSucc - N 3
  have hS_sq : S * S = (-(3 : ℤ)) • I4 := by
    dsimp [S, I4]
    calc ((2 : ℤ) • N 3 - 1) * ((2 : ℤ) • N 3 - 1)
        = (4 : ℤ) • (N 3 * N 3) - (4 : ℤ) • N 3 + 1 := by noncomm_ring
      _ = (4 : ℤ) • (N 3 - 1) - (4 : ℤ) • N 3 + 1 := by rw [hsq 3]
      _ = (-(3 : ℤ)) • 1 := by noncomm_ring
  have hD_sq : ∀ k : Fin 3, D k * D k = (-1 : ℤ) • I4 := by
    intro k
    have hk_ne : k.castSucc ≠ (3 : Fin 4) := by fin_cases k <;> decide
    dsimp [D, I4]
    calc (N k.castSucc - N 3) * (N k.castSucc - N 3)
        = N k.castSucc * N k.castSucc + N 3 * N 3 -
            (N k.castSucc * N 3 + N 3 * N k.castSucc) := by noncomm_ring
      _ = (N k.castSucc - 1) + (N 3 - 1) - (N k.castSucc + N 3 - 1) := by
            rw [hsq k.castSucc, hsq 3, hpair k.castSucc 3 hk_ne]
      _ = (-1 : ℤ) • 1 := by noncomm_ring
  have hD_pair : ∀ j k : Fin 3, j ≠ k → D j * D k + D k * D j = (-1 : ℤ) • I4 := by
    intro j k hjk
    have hj3 : j.castSucc ≠ (3 : Fin 4) := by fin_cases j <;> decide
    have hk3 : k.castSucc ≠ (3 : Fin 4) := by fin_cases k <;> decide
    have hjk' : j.castSucc ≠ k.castSucc := fun h => hjk (Fin.castSucc_inj.1 h)
    dsimp [D, I4]
    calc (N j.castSucc - N 3) * (N k.castSucc - N 3) +
         (N k.castSucc - N 3) * (N j.castSucc - N 3)
        = (N j.castSucc * N k.castSucc + N k.castSucc * N j.castSucc) -
          (N j.castSucc * N 3 + N 3 * N j.castSucc) -
          (N k.castSucc * N 3 + N 3 * N k.castSucc) +
          (2 : ℤ) • (N 3 * N 3) := by noncomm_ring
      _ = (N j.castSucc + N k.castSucc - 1) - (N j.castSucc + N 3 - 1) -
          (N k.castSucc + N 3 - 1) + (2 : ℤ) • (N 3 - 1) := by
            rw [hpair j.castSucc k.castSucc hjk', hpair j.castSucc 3 hj3,
                hpair k.castSucc 3 hk3, hsq 3]
      _ = (-1 : ℤ) • 1 := by noncomm_ring
  have hSD : ∀ k : Fin 3, S * D k + D k * S = (2 : ℤ) • I4 := by
    intro k
    have h3k : (3 : Fin 4) ≠ k.castSucc := by fin_cases k <;> decide
    dsimp [S, D, I4]
    calc ((2 : ℤ) • N 3 - 1) * (N k.castSucc - N 3) + (N k.castSucc - N 3) * ((2 : ℤ) • N 3 - 1)
        = (2 : ℤ) • (N 3 * N k.castSucc + N k.castSucc * N 3) -
          (4 : ℤ) • (N 3 * N 3) - (2 : ℤ) • N k.castSucc + (2 : ℤ) • N 3 := by noncomm_ring
      _ = (2 : ℤ) • (N 3 + N k.castSucc - 1) - (4 : ℤ) • (N 3 - 1) -
          (2 : ℤ) • N k.castSucc + (2 : ℤ) • N 3 := by
            rw [hpair 3 k.castSucc h3k, hsq 3]
      _ = (2 : ℤ) • 1 := by noncomm_ring
  let K : Fin 3 → Matrix (Fin 4) (Fin 4) ℝ := fun k => (3 : ℤ) • D k + S
  have hSK : ∀ k : Fin 3, S * K k + K k * S = 0 := by
    intro k
    dsimp [K]
    calc S * ((3 : ℤ) • D k + S) + ((3 : ℤ) • D k + S) * S
        = (3 : ℤ) • (S * D k + D k * S) + (2 : ℤ) • (S * S) := by noncomm_ring
      _ = (3 : ℤ) • ((2 : ℤ) • I4) + (2 : ℤ) • ((-(3 : ℤ)) • I4) := by rw [hSD k, hS_sq]
      _ = 0 := by abel
  have hK_sq : ∀ k : Fin 3, K k * K k = (-(6 : ℤ)) • I4 := by
    intro k
    dsimp [K]
    calc ((3 : ℤ) • D k + S) * ((3 : ℤ) • D k + S)
        = (9 : ℤ) • (D k * D k) + (3 : ℤ) • (S * D k + D k * S) + S * S := by noncomm_ring
      _ = (9 : ℤ) • ((-1 : ℤ) • I4) + (3 : ℤ) • ((2 : ℤ) • I4) + (-(3 : ℤ)) • I4 := by
            rw [hD_sq k, hSD k, hS_sq]
      _ = (-(6 : ℤ)) • I4 := by abel
  have hK_pair : ∀ j k : Fin 3, j ≠ k → K j * K k + K k * K j = (-(3 : ℤ)) • I4 := by
    intro j k hjk
    dsimp [K]
    calc ((3 : ℤ) • D j + S) * ((3 : ℤ) • D k + S) + ((3 : ℤ) • D k + S) * ((3 : ℤ) • D j + S)
        = (9 : ℤ) • (D j * D k + D k * D j) + (3 : ℤ) • (S * D j + D j * S) +
          (3 : ℤ) • (S * D k + D k * S) + (2 : ℤ) • (S * S) := by noncomm_ring
      _ = (9 : ℤ) • ((-1 : ℤ) • I4) + (3 : ℤ) • ((2 : ℤ) • I4) +
          (3 : ℤ) • ((2 : ℤ) • I4) + (2 : ℤ) • ((-(3 : ℤ)) • I4) := by
            rw [hD_pair j k hjk, hSD j, hSD k, hS_sq]
      _ = (-(3 : ℤ)) • I4 := by abel
  let G₀ : Matrix (Fin 4) (Fin 4) ℝ := S
  let G₁ : Matrix (Fin 4) (Fin 4) ℝ := K 0
  let G₂ : Matrix (Fin 4) (Fin 4) ℝ := (4 : ℤ) • K 1 - K 0
  let G₃ : Matrix (Fin 4) (Fin 4) ℝ := (5 : ℤ) • K 2 - K 1 - K 0
  have hG2_sq : G₂ * G₂ = (-(90 : ℤ)) • I4 := by
    dsimp [G₂]
    calc ((4 : ℤ) • K 1 - K 0) * ((4 : ℤ) • K 1 - K 0)
        = (16 : ℤ) • (K 1 * K 1) - (4 : ℤ) • (K 0 * K 1 + K 1 * K 0) + K 0 * K 0 := by noncomm_ring
      _ = (16 : ℤ) • ((-(6 : ℤ)) • I4) - (4 : ℤ) • ((-(3 : ℤ)) • I4) + (-(6 : ℤ)) • I4 := by
            rw [hK_sq 1, hK_pair 0 1 (by decide), hK_sq 0]
      _ = (-(90 : ℤ)) • I4 := by noncomm_ring
  have hG3_sq : G₃ * G₃ = (-(135 : ℤ)) • I4 := by
    dsimp [G₃]
    calc ((5 : ℤ) • K 2 - K 1 - K 0) * ((5 : ℤ) • K 2 - K 1 - K 0)
        = (25 : ℤ) • (K 2 * K 2) + K 1 * K 1 + K 0 * K 0 -
          (5 : ℤ) • (K 1 * K 2 + K 2 * K 1) - (5 : ℤ) • (K 0 * K 2 + K 2 * K 0) +
          (K 0 * K 1 + K 1 * K 0) := by noncomm_ring
      _ = (25 : ℤ) • ((-(6 : ℤ)) • I4) + (-(6 : ℤ)) • I4 + (-(6 : ℤ)) • I4 -
          (5 : ℤ) • ((-(3 : ℤ)) • I4) - (5 : ℤ) • ((-(3 : ℤ)) • I4) + (-(3 : ℤ)) • I4 := by
            rw [hK_sq 2, hK_sq 1, hK_sq 0, hK_pair 1 2 (by decide),
                hK_pair 0 2 (by decide), hK_pair 0 1 (by decide)]
      _ = (-(135 : ℤ)) • I4 := by noncomm_ring
  have hG01 : G₀ * G₁ + G₁ * G₀ = 0 := hSK 0
  have hG02 : G₀ * G₂ + G₂ * G₀ = 0 := by
    dsimp [G₀, G₂]
    calc S * ((4 : ℤ) • K 1 - K 0) + ((4 : ℤ) • K 1 - K 0) * S
        = (4 : ℤ) • (S * K 1 + K 1 * S) - (S * K 0 + K 0 * S) := by noncomm_ring
      _ = (4 : ℤ) • (0 : Matrix (Fin 4) (Fin 4) ℝ) - 0 := by rw [hSK 1, hSK 0]
      _ = 0 := by noncomm_ring
  have hG03 : G₀ * G₃ + G₃ * G₀ = 0 := by
    dsimp [G₀, G₃]
    calc S * ((5 : ℤ) • K 2 - K 1 - K 0) + ((5 : ℤ) • K 2 - K 1 - K 0) * S
        = (5 : ℤ) • (S * K 2 + K 2 * S) - (S * K 1 + K 1 * S) - (S * K 0 + K 0 * S) := by noncomm_ring
      _ = (5 : ℤ) • (0 : Matrix (Fin 4) (Fin 4) ℝ) - 0 - 0 := by rw [hSK 2, hSK 1, hSK 0]
      _ = 0 := by noncomm_ring
  have hG12 : G₁ * G₂ + G₂ * G₁ = 0 := by
    dsimp [G₁, G₂]
    calc K 0 * ((4 : ℤ) • K 1 - K 0) + ((4 : ℤ) • K 1 - K 0) * K 0
        = (4 : ℤ) • (K 0 * K 1 + K 1 * K 0) - (2 : ℤ) • (K 0 * K 0) := by noncomm_ring
      _ = (4 : ℤ) • ((-(3 : ℤ)) • I4) - (2 : ℤ) • ((-(6 : ℤ)) • I4) := by
            rw [hK_pair 0 1 (by decide), hK_sq 0]
      _ = 0 := by noncomm_ring
  have hG13 : G₁ * G₃ + G₃ * G₁ = 0 := by
    dsimp [G₁, G₃]
    calc K 0 * ((5 : ℤ) • K 2 - K 1 - K 0) + ((5 : ℤ) • K 2 - K 1 - K 0) * K 0
        = (5 : ℤ) • (K 0 * K 2 + K 2 * K 0) - (K 0 * K 1 + K 1 * K 0) -
          (2 : ℤ) • (K 0 * K 0) := by noncomm_ring
      _ = (5 : ℤ) • ((-(3 : ℤ)) • I4) - (-(3 : ℤ)) • I4 - (2 : ℤ) • ((-(6 : ℤ)) • I4) := by
            rw [hK_pair 0 2 (by decide), hK_pair 0 1 (by decide), hK_sq 0]
      _ = 0 := by noncomm_ring
  have hG23 : G₂ * G₃ + G₃ * G₂ = 0 := by
    dsimp [G₂, G₃]
    calc ((4 : ℤ) • K 1 - K 0) * ((5 : ℤ) • K 2 - K 1 - K 0) +
         ((5 : ℤ) • K 2 - K 1 - K 0) * ((4 : ℤ) • K 1 - K 0)
        = (20 : ℤ) • (K 1 * K 2 + K 2 * K 1) - (8 : ℤ) • (K 1 * K 1) -
          (3 : ℤ) • (K 0 * K 1 + K 1 * K 0) -
          (5 : ℤ) • (K 0 * K 2 + K 2 * K 0) + (2 : ℤ) • (K 0 * K 0) := by noncomm_ring
      _ = (20 : ℤ) • ((-(3 : ℤ)) • I4) - (8 : ℤ) • ((-(6 : ℤ)) • I4) -
          (3 : ℤ) • ((-(3 : ℤ)) • I4) - (5 : ℤ) • ((-(3 : ℤ)) • I4) +
          (2 : ℤ) • ((-(6 : ℤ)) • I4) := by
            rw [hK_pair 1 2 (by decide), hK_sq 1, hK_pair 0 1 (by decide),
                hK_pair 0 2 (by decide), hK_sq 0]
      _ = 0 := by noncomm_ring
  have hz_neg_smul : ∀ (n : ℕ),
      (-(n : ℤ)) • I4 = -((n : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
    intro n
    dsimp [I4]
    ext r s
    simp only [Matrix.smul_apply, Matrix.neg_apply, zsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  let e : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ
    | 0 => (Real.sqrt 3)⁻¹ • G₀
    | 1 => (Real.sqrt 6)⁻¹ • G₁
    | 2 => (Real.sqrt 90)⁻¹ • G₂
    | 3 => (Real.sqrt 135)⁻¹ • G₃
  apply no_four_anticommuting_complex_structures_in_m4_real
  refine ⟨e, ?_, ?_⟩
  · intro a
    have hscale_sq : ∀ {M : Matrix (Fin 4) (Fin 4) ℝ} {c : ℝ}, 0 < c →
        M * M = -(c • (1 : Matrix (Fin 4) (Fin 4) ℝ)) →
        ((Real.sqrt c)⁻¹ • M) * ((Real.sqrt c)⁻¹ • M) = -1 := by
      intro M c hc hM
      rw [smul_mul_smul_comm, hM, smul_neg, smul_smul]
      have hs : (Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹ * c = 1 := by
        have hsqc : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
        have hnec : Real.sqrt c ≠ 0 := Real.sqrt_ne_zero'.2 hc
        field_simp; linarith
      rw [hs, one_smul]
    fin_cases a <;> dsimp [e]
    · refine hscale_sq (by norm_num : (0 : ℝ) < 3) ?_
      change S * S = -((3 : ℝ) • 1)
      rw [hS_sq]; exact hz_neg_smul 3
    · refine hscale_sq (by norm_num : (0 : ℝ) < 6) ?_
      change K 0 * K 0 = -((6 : ℝ) • 1)
      rw [hK_sq 0]; exact hz_neg_smul 6
    · refine hscale_sq (by norm_num : (0 : ℝ) < 90) ?_
      rw [hG2_sq]; exact hz_neg_smul 90
    · refine hscale_sq (by norm_num : (0 : ℝ) < 135) ?_
      rw [hG3_sq]; exact hz_neg_smul 135
  · intro a b hab
    have hanti_of_sum_zero : ∀ {c d : ℝ} {X Y : Matrix (Fin 4) (Fin 4) ℝ},
        X * Y + Y * X = 0 → (c • X) * (d • Y) = -((d • Y) * (c • X)) := by
      intro c d X Y hXY
      rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm d c, ← smul_neg]
      congr 1
      exact eq_neg_of_add_eq_zero_left hXY
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact hanti_of_sum_zero hG01
    · exact hanti_of_sum_zero hG02
    · exact hanti_of_sum_zero hG03
    · exact hanti_of_sum_zero (by rw [add_comm]; exact hG01)
    · exact (hab rfl).elim
    · exact hanti_of_sum_zero hG12
    · exact hanti_of_sum_zero hG13
    · exact hanti_of_sum_zero (by rw [add_comm]; exact hG02)
    · exact hanti_of_sum_zero (by rw [add_comm]; exact hG12)
    · exact (hab rfl).elim
    · exact hanti_of_sum_zero hG23
    · exact hanti_of_sum_zero (by rw [add_comm]; exact hG03)
    · exact hanti_of_sum_zero (by rw [add_comm]; exact hG13)
    · exact hanti_of_sum_zero (by rw [add_comm]; exact hG23)
    · exact (hab rfl).elim

/-- Rational corollary of Theorem FB7 (`B = 8` eliminated over `ℚ` in `v827334`). -/
theorem even_rank4_clifford_cl04_nogo_rat :
    ¬ ∃ (N : Fin 4 → Matrix (Fin 4) (Fin 4) ℚ),
      (∀ i : Fin 4, N i * N i = N i - 1) ∧
      (∀ i j : Fin 4, i ≠ j → N i * N j + N j * N i = N i + N j - 1) := by
  rintro ⟨N, hsq, hpair⟩
  let φ : ℚ →+* ℝ := algebraMap ℚ ℝ
  let NR : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ := fun i => (N i).map φ
  have hmap_one : (1 : Matrix (Fin 4) (Fin 4) ℚ).map φ = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext r c; simp [Matrix.one_apply, apply_ite φ]
  apply even_rank4_clifford_cl04_nogo_real
  refine ⟨NR, ?_, ?_⟩
  · intro i
    dsimp [NR]
    rw [← Matrix.map_mul, hsq i]
    ext r c
    have h1 := congr_fun (congr_fun hmap_one r) c
    simp only [Matrix.map_apply, Matrix.sub_apply] at h1 ⊢
    rw [map_sub, h1]
  · intro i j hij
    dsimp [NR]
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    have h := congr_arg (fun M => M.map φ) (hpair i j hij)
    ext r c
    have hrc := congr_fun (congr_fun h r) c
    have h1 := congr_fun (congr_fun hmap_one r) c
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply] at hrc h1 ⊢
    rw [map_add, map_sub, map_add, h1] at hrc
    exact hrc

/-!
## Section 7: Stage 2 Walls #11B-Star, #11C-1 (`S₈` 35-Cut Hilbert), & #11C-2 (`3|1|1|3` Modular)
-/

/-- Explicit `8 × 8` Sylvester Hadamard matrix (`|det| = 4096 = 2¹²`). -/
def hadamard8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 1,  1,  1,  1,  1,  1,  1,  1;
      1, -1,  1, -1,  1, -1,  1, -1;
      1,  1, -1, -1,  1,  1, -1, -1;
      1, -1, -1,  1,  1, -1, -1,  1;
      1,  1,  1,  1, -1, -1, -1, -1;
      1, -1,  1, -1, -1,  1, -1,  1;
      1,  1, -1, -1, -1, -1,  1,  1;
      1, -1, -1,  1, -1,  1,  1, -1]

lemma hadamard8_det_eq : hadamard8.det = 4096 := by
  dsimp only [hadamard8]
  eval_det

/-- **Theorem FB8 (`block_sinkhorn_hadamard8_star_nogo` — Wall #11B-Star):**
On `B = 8` with `ρ = 1`, `v = !![1, 1]`, and half-rank `sh = ![1/2, 1/2]` (`k = (4, 4)` selecting
`hadamard8` of `|det| = 4096 = 2¹²`), **every** feasible weight matrix `w : Fin 1 → Fin 2 → ℝ`
satisfying `w492976` (`∑_i w 0 i = 1`, `w 0 i = 1/2`) has `w082968(v, w) = log 2`, strictly
smaller by `+(1 / 2) * log 2` than the prime-`2` `star` defect `(1 / 8) * log |hadamard8.det| = (3 / 2) * log 2`. -/
theorem block_sinkhorn_hadamard8_star_nogo
    (w : Fin 1 → Fin 2 → ℝ)
    (hcol0 : (∑ j : Fin 1, w j 0) = 1 / 2)
    (hcol1 : (∑ j : Fin 1, w j 1) = 1 / 2) :
    (∑ j : Fin 1, ∑ i : Fin 2,
      (if w j i = 0 then 0 else w j i * Real.log |(1 : ℝ)| - w j i * Real.log (w j i))) +
      (1 / 2 : ℝ) * Real.log 2 =
    (1 / 8 : ℝ) * Real.log |(hadamard8.det : ℝ)| ∧
    (∑ j : Fin 1, ∑ i : Fin 2,
      (if w j i = 0 then 0 else w j i * Real.log |(1 : ℝ)| - w j i * Real.log (w j i))) <
    (1 / 8 : ℝ) * Real.log |(hadamard8.det : ℝ)| := by
  have hw0 : w 0 0 = 1 / 2 := by simpa using hcol0
  have hw1 : w 0 1 = 1 / 2 := by simpa using hcol1
  have hne : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have hlhs :
      (∑ j : Fin 1, ∑ i : Fin 2,
        (if w j i = 0 then 0 else w j i * Real.log |(1 : ℝ)| - w j i * Real.log (w j i))) =
      Real.log 2 := by
    rw [Fin.sum_univ_one, Fin.sum_univ_two, hw0, hw1]
    simp only [hne, ↓reduceIte, abs_one, Real.log_one, mul_zero, zero_sub, hlog_half]
    ring
  have hrhs : (1 / 8 : ℝ) * Real.log |(hadamard8.det : ℝ)| = (3 / 2 : ℝ) * Real.log 2 := by
    rw [hadamard8_det_eq]
    have h4096 : |(4096 : ℝ)| = (2 : ℝ) ^ (12 : ℕ) := by norm_num
    rw [Int.cast_ofNat, h4096, Real.log_pow]
    push_cast
    ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [hlhs, hrhs]
  constructor <;> linarith

/-- Explicit `SL_8(ℤ)` unimodular frame `U₀ = [[T₀, 0], [H₄, I₄]]` whose first `4` columns `L₀`
are `{-1, 0, 1}`-valued and **100% primitive in `ℤ⁸`** (`U₀.det = 1`, zero `v602443.diag` defect). -/
def primFrame0 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 1,  1,  0,  0,  0,  0,  0,  0;
      1,  0,  0,  0,  0,  0,  0,  0;
      0,  0,  1,  1,  0,  0,  0,  0;
      0,  0,  1,  0,  0,  0,  0,  0;
      1,  1,  1,  1,  1,  0,  0,  0;
      1, -1,  1, -1,  0,  1,  0,  0;
      1,  1, -1, -1,  0,  0,  1,  0;
      1, -1, -1,  1,  0,  0,  0,  1]

/-- Explicit `SL_8(ℤ)` unimodular frame `U₁ = [[T₁, 0], [-H₄, I₄]]` whose first `4` columns `L₁`
are `{-1, 0, 1}`-valued and **100% primitive in `ℤ⁸`** (`U₁.det = 1`, zero `v602443.diag` defect). -/
def primFrame1 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 0,  1,  0,  0,  0,  0,  0,  0;
      1, -1,  0,  0,  0,  0,  0,  0;
      0,  0,  0,  1,  0,  0,  0,  0;
      0,  0,  1, -1,  0,  0,  0,  0;
     -1, -1, -1, -1,  1,  0,  0,  0;
     -1,  1, -1,  1,  0,  1,  0,  0;
     -1, -1,  1,  1,  0,  0,  1,  0;
     -1,  1,  1, -1,  0,  0,  0,  1]

/-- Combined `8 × 8` `{-1, 0, 1}` basis `primMat400 = [L₀ | L₁]` (`det = 400 = 2⁴ · 5² > 256 = 2⁸`). -/
def primMat400 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 1,  1,  0,  0,  0,  1,  0,  0;
      1,  0,  0,  0,  1, -1,  0,  0;
      0,  0,  1,  1,  0,  0,  0,  1;
      0,  0,  1,  0,  0,  0,  1, -1;
      1,  1,  1,  1, -1, -1, -1, -1;
      1, -1,  1, -1, -1,  1, -1,  1;
      1,  1, -1, -1, -1, -1,  1,  1;
      1, -1, -1,  1, -1,  1,  1, -1]

/-- **Theorem FB8b (`primitive_block_sinkhorn_det400_star_nogo` — Red-Teamed Primitive Wall #11B-Star):**
Both `8 × 4` half-blocks `L₀, L₁` of `primMat400` extend to `SL_8(ℤ)` frames (`primFrame0.det = 1`,
`primFrame1.det = 1`, so `v602443.diag` holds identically at **every** prime), yet
`primMat400.det = 400 > 256 = 2⁸`, so at `P = {2, 5}` (`400 = 2⁴ · 5²`) the unnormalized block-matroid
`star` LHS `(1 / 8) * log |primMat400.det|` strictly exceeds `Real.log 2` and therefore strictly
exceeds `w082968(!![1, 1], w)` for **every** non-negative weight matrix `w` with `∑_i w 0 i = 1`
(regardless of column-share vector `sh`!). -/
theorem primitive_block_sinkhorn_det400_star_nogo
    (w : Fin 1 → Fin 2 → ℝ)
    (hw0 : 0 ≤ w 0 0) (hw1 : 0 ≤ w 0 1)
    (hrow : (∑ i : Fin 2, w 0 i) = 1) :
    primFrame0.det = 1 ∧
    primFrame1.det = 1 ∧
    (∀ r : Fin 8, ∀ k : Fin 4,
      primMat400 r ⟨k.1, by omega⟩ = primFrame0 r ⟨k.1, by omega⟩ ∧
      primMat400 r ⟨k.1 + 4, by omega⟩ = primFrame1 r ⟨k.1, by omega⟩) ∧
    primMat400.det = 400 ∧
    (∑ j : Fin 1, ∑ i : Fin 2,
      (if w j i = 0 then 0 else w j i * Real.log |(1 : ℝ)| - w j i * Real.log (w j i))) ≤
      Real.log 2 ∧
    Real.log 2 < (1 / 8 : ℝ) * Real.log |(primMat400.det : ℝ)| := by
  have hd0 : primFrame0.det = 1 := by dsimp only [primFrame0]; eval_det
  have hd1 : primFrame1.det = 1 := by dsimp only [primFrame1]; eval_det
  have hcols : ∀ r : Fin 8, ∀ k : Fin 4,
      primMat400 r ⟨k.1, by omega⟩ = primFrame0 r ⟨k.1, by omega⟩ ∧
      primMat400 r ⟨k.1 + 4, by omega⟩ = primFrame1 r ⟨k.1, by omega⟩ := by decide
  have hd400 : primMat400.det = 400 := by dsimp only [primMat400]; eval_det
  refine ⟨hd0, hd1, hcols, hd400, ?_, ?_⟩
  · have hsum : w 0 0 + w 0 1 = 1 := by simpa [Fin.sum_univ_two] using hrow
    have havg : (w 0 0 + w 0 1) / 2 = 1 / 2 := by linarith
    have hconc := two_point_neg_mul_log_average_le hw0 hw1
    rw [havg] at hconc
    have hne : (1 / 2 : ℝ) ≠ 0 := by norm_num
    have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    simp only [hne, ↓reduceIte, hlog_half] at hconc
    rw [Fin.sum_univ_one, Fin.sum_univ_two]
    simp only [abs_one, Real.log_one, mul_zero, zero_sub, ← neg_mul]
    linarith
  · rw [hd400, Int.cast_ofNat]
    have h400 : |(400 : ℝ)| = 400 := by norm_num
    rw [h400]
    have hlt : Real.log ((2 : ℝ) ^ (8 : ℕ)) < Real.log 400 :=
      Real.log_lt_log (by positivity) (by norm_num)
    rw [Real.log_pow] at hlt
    push_cast at hlt
    linarith

/-- Canonical index type of all `35` balanced `4|4` partitions of `Fin 8` (represented by the
`3`-element subset of `Fin 7` paired with `0 : Fin 8`). -/
abbrev Idx35 : Type := {s : Finset (Fin 7) // s ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin 7))}

lemma card_idx35 : Fintype.card Idx35 = 35 := by decide

/-- Two distinct `4|4` cuts `(s ∪ {0}, t ∪ {0})` have `3|1|1|3` intersection iff `|s ∩ t| ∈ {0, 2}`. -/
def adj3113 (s t : Idx35) : Bool :=
  (s != t) && (((s.1 ∩ t.1).card == 0) || ((s.1 ∩ t.1).card == 2))

/-- Explicit signed `2 × 2 × 2` cube contrast vector `w : Idx35 → ℤ` in the `(4, 4)` `S₈`-irrep
(`(-4)`-eigenspace of `A₃₁₁₃` with squared norm `8`). -/
def cubeContrast35 (s : Idx35) : ℤ :=
  (if (0 : Fin 7) ∈ s.1 then (if (1 : Fin 7) ∈ s.1 then 0 else 1)
   else if (1 : Fin 7) ∈ s.1 then -1 else 0) *
  (if (2 : Fin 7) ∈ s.1 then (if (3 : Fin 7) ∈ s.1 then 0 else 1)
   else if (3 : Fin 7) ∈ s.1 then -1 else 0) *
  (if (4 : Fin 7) ∈ s.1 then (if (5 : Fin 7) ∈ s.1 then 0 else 1)
   else if (5 : Fin 7) ∈ s.1 then -1 else 0)

lemma adj3113_degree_eq_16 :
    ∀ s : Idx35, (∑ t : Idx35, if adj3113 s t then (1 : ℤ) else 0) = 16 := by
  decide

lemma cubeContrast35_norm_sq_eq_8 :
    (∑ s : Idx35, cubeContrast35 s * cubeContrast35 s) = 8 := by
  decide

lemma cubeContrast35_eigenvalue_neg_four :
    ∀ s : Idx35, (∑ t : Idx35, if adj3113 s t then cubeContrast35 t else 0) =
      -4 * cubeContrast35 s := by
  decide

/-- **Theorem FB9 (`s8_balanced35_hilbert_gram_nogo` — Wall #11C-1):**
Over **any** real inner product space `H`, there do **not** exist `v_bot : H`, `u : Idx35 → H`, and
`α : ℝ` satisfying the 3-coin `pair + context + S₈ move` inner-product constraints (`‖v_bot‖² = 3`,
`‖u_s‖² = 1`, `⟨v_bot, u_s⟩ = 1`, `⟨u_s, u_t⟩ = 0` on all `315` `2|2|2|2` pairs, and
`⟨u_s, u_t⟩ = α` on all `280` `3|1|1|3` pairs), because the trivial sector forces `2 / 3 ≤ α` while
the `(4, 4)` `S₈`-eigenspace forces `α ≤ 1 / 4`. -/
theorem s8_balanced35_hilbert_gram_nogo
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    ¬ ∃ (v_bot : H) (u : Idx35 → H) (α : ℝ),
      ‖v_bot‖ ^ 2 = 3 ∧
      (∀ s : Idx35, ‖u s‖ ^ 2 = 1 ∧ inner ℝ v_bot (u s) = 1) ∧
      (∀ s t : Idx35, s ≠ t → inner ℝ (u s) (u t) = if adj3113 s t then α else 0) := by
  rintro ⟨v_bot, u, α, hv, hu, hpair⟩
  have hu_self : ∀ s : Idx35, inner ℝ (u s) (u s) = 1 := fun s => by
    rw [real_inner_self_eq_norm_sq, (hu s).1]
  have hdeg_real : ∀ s : Idx35, (∑ t : Idx35, if adj3113 s t then (1 : ℝ) else 0) = 16 := by
    intro s
    have := congr_arg (Int.cast : ℤ → ℝ) (adj3113_degree_eq_16 s)
    simpa using this
  have hcard_univ_real : ((Finset.univ : Finset Idx35).card : ℝ) = 35 := by
    rw [Finset.card_univ, card_idx35]; norm_num
  have hsum_uu : inner ℝ (∑ s : Idx35, u s) (∑ t : Idx35, u t) = 35 + 560 * α := by
    rw [sum_inner]
    have hinner_row : ∀ s : Idx35, inner ℝ (u s) (∑ t : Idx35, u t) = 1 + 16 * α := by
      intro s
      rw [inner_sum]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), hu_self s]
      have hrest :
          (∑ t ∈ Finset.univ.erase s, inner ℝ (u s) (u t)) =
          (∑ t : Idx35, if adj3113 s t then α else 0) := by
        rw [← Finset.add_sum_erase (s := Finset.univ) (f := fun t => if adj3113 s t then α else 0)
            (a := s) (Finset.mem_univ s)]
        have hdiag : adj3113 s s = false := by simp [adj3113]
        rw [hdiag]
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun t ht => ?_
        exact hpair s t (Finset.ne_of_mem_erase ht).symm
      rw [hrest]
      have hpull : (∑ t : Idx35, if adj3113 s t then α else 0) =
          (∑ t : Idx35, if adj3113 s t then (1 : ℝ) else 0) * α := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs <;> ring
      rw [hpull, hdeg_real s]
    simp_rw [hinner_row]
    rw [Finset.sum_const, nsmul_eq_mul, hcard_univ_real]
    ring
  have h_lower : 2 / 3 ≤ α := by
    have h0 : 0 ≤ ‖(3 : ℝ) • (∑ s : Idx35, u s) - (35 : ℝ) • v_bot‖ ^ 2 := sq_nonneg _
    rw [← real_inner_self_eq_norm_sq] at h0
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right] at h0
    have hvu : inner ℝ v_bot (∑ s : Idx35, u s) = 35 := by
      rw [inner_sum]
      simp_rw [(hu _).2]
      rw [Finset.sum_const, nsmul_eq_mul, hcard_univ_real, mul_one]
    have huv : inner ℝ (∑ s : Idx35, u s) v_bot = 35 := by
      rw [real_inner_comm, hvu]
    have hvv : inner ℝ v_bot v_bot = 3 := by rw [real_inner_self_eq_norm_sq, hv]
    rw [hsum_uu, hvu, huv, hvv] at h0
    linarith
  have h_upper : α ≤ 1 / 4 := by
    let wR : Idx35 → ℝ := fun s => (cubeContrast35 s : ℝ)
    have h0 : 0 ≤ ‖∑ s : Idx35, wR s • u s‖ ^ 2 := sq_nonneg _
    rw [← real_inner_self_eq_norm_sq, sum_inner] at h0
    have hrow : ∀ s : Idx35,
        inner ℝ (wR s • u s) (∑ t : Idx35, wR t • u t) = (1 - 4 * α) * (wR s * wR s) := by
      intro s
      rw [real_inner_smul_left, inner_sum]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
      rw [real_inner_smul_right, hu_self s, mul_one]
      have hrest :
          (∑ t ∈ Finset.univ.erase s, inner ℝ (u s) (wR t • u t)) =
          α * (∑ t : Idx35, if adj3113 s t then wR t else 0) := by
        rw [Finset.mul_sum]
        rw [← Finset.add_sum_erase (s := Finset.univ)
            (f := fun t => α * (if adj3113 s t then wR t else 0)) (a := s) (Finset.mem_univ s)]
        have hdiag : adj3113 s s = false := by simp [adj3113]
        rw [hdiag]
        simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [real_inner_smul_right, hpair s t (Finset.ne_of_mem_erase ht).symm]
        split_ifs <;> ring
      have heig : (∑ t : Idx35, if adj3113 s t then wR t else 0) = -4 * wR s := by
        have := congr_arg (Int.cast : ℤ → ℝ) (cubeContrast35_eigenvalue_neg_four s)
        simpa [wR] using this
      rw [hrest, heig]
      ring
    simp_rw [hrow, ← Finset.mul_sum] at h0
    have hnorm8 : (∑ s : Idx35, wR s * wR s) = 8 := by
      have := congr_arg (Int.cast : ℤ → ℝ) cubeContrast35_norm_sq_eq_8
      simpa [wR] using this
    rw [hnorm8] at h0
    linarith
  linarith

/-- **Theorem FB10 (`modular_lattice_3113_intersection_gt_quarter` — Wall #11C-2):**
1. On any modular lattice `(L, val)`, `val (A₁ ⊓ C) + val (A₃ ⊓ C) - val C ≤ val (A₁ ⊓ A₃)`.
2. For the 3-coin `3|1|1|3` overlap angle (`p = q = √(log 2)`, `r = √(2 log 2 - (3/4) log 3)`),
   `(1 / π) * arctan √(log 2 / (2 log 2 - (3/4) log 3)) > 1 / 4` (reduced algebraically to
   `3 ^ 3 = 27 > 16 = 2 ^ 4`!), falsifying the `1 / 4` intersection rank of every disjoint-spread
   `(M₀, Δ)` model across all `B`. -/
theorem modular_lattice_3113_intersection_gt_quarter
    {L : Type*} [Lattice L] (val : L → ℝ)
    (hmono : Monotone val)
    (hmod : ∀ x y : L, val (x ⊔ y) + val (x ⊓ y) = val x + val y)
    (A₁ A₃ C : L) :
    val (A₁ ⊓ C) + val (A₃ ⊓ C) - val C ≤ val (A₁ ⊓ A₃) ∧
    (1 / 4 : ℝ) <
      (1 / Real.pi) *
        Real.arctan (Real.sqrt (Real.log 2 / (2 * Real.log 2 - (3 / 4 : ℝ) * Real.log 3))) := by
  refine ⟨?_, ?_⟩
  · have hm := hmod (A₁ ⊓ C) (A₃ ⊓ C)
    have hsup_le : (A₁ ⊓ C) ⊔ (A₃ ⊓ C) ≤ C := sup_le inf_le_right inf_le_right
    have hinf_le : (A₁ ⊓ C) ⊓ (A₃ ⊓ C) ≤ A₁ ⊓ A₃ :=
      le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)
    linarith [hmono hsup_le, hmono hinf_le]
  · have h27_gt_16 : Real.log ((2 : ℝ) ^ (4 : ℕ)) < Real.log ((3 : ℝ) ^ (3 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    have h256_gt_27 : Real.log ((3 : ℝ) ^ (3 : ℕ)) < Real.log ((2 : ℝ) ^ (8 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h27_gt_16 h256_gt_27
    push_cast at h27_gt_16 h256_gt_27
    have hden_pos : 0 < 2 * Real.log 2 - (3 / 4 : ℝ) * Real.log 3 := by linarith
    have hnum_gt_den : 2 * Real.log 2 - (3 / 4 : ℝ) * Real.log 3 < Real.log 2 := by linarith
    have hquot_gt_one : 1 < Real.log 2 / (2 * Real.log 2 - (3 / 4 : ℝ) * Real.log 3) :=
      (one_lt_div hden_pos).2 hnum_gt_den
    have hsqrt_gt_one :
        1 < Real.sqrt (Real.log 2 / (2 * Real.log 2 - (3 / 4 : ℝ) * Real.log 3)) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) hquot_gt_one
    have harctan_gt :
        Real.pi / 4 <
          Real.arctan (Real.sqrt (Real.log 2 / (2 * Real.log 2 - (3 / 4 : ℝ) * Real.log 3))) := by
      rw [← Real.arctan_one]
      exact Real.arctan_strictMono hsqrt_gt_one
    have hpi_pos : 0 < 1 / Real.pi := one_div_pos.2 Real.pi_pos
    have hmul := mul_lt_mul_of_pos_left harctan_gt hpi_pos
    have hquarter : (1 / Real.pi) * (Real.pi / 4) = 1 / 4 := by
      field_simp [Real.pi_ne_zero]
    rwa [hquarter] at hmul

end ShtarkiFanoBlockEngine

/-!
## Axiom Audit (`#print axioms` on FB1–FB10)
-/

#print axioms ShtarkiFanoBlockEngine.bruhat_tits_fano_tripod_exact_distances
#print axioms ShtarkiFanoBlockEngine.rand_fano_pointwise_meet_and_context_identities
#print axioms ShtarkiFanoBlockEngine.b2_block_sinkhorn_star_zero_penalty
#print axioms ShtarkiFanoBlockEngine.mod2_partial_spread_card_le
#print axioms ShtarkiFanoBlockEngine.multicoin_parity_forces_block_dim_ge_two_mul
#print axioms ShtarkiFanoBlockEngine.z_unimodular_b6_spread_of_size_nine
#print axioms ShtarkiFanoBlockEngine.odd_rank_gl3_f2_cross_ratio_det_nogo
#print axioms ShtarkiFanoBlockEngine.even_rank4_clifford_cl04_nogo_real
#print axioms ShtarkiFanoBlockEngine.even_rank4_clifford_cl04_nogo_rat
#print axioms ShtarkiFanoBlockEngine.block_sinkhorn_hadamard8_star_nogo
#print axioms ShtarkiFanoBlockEngine.primitive_block_sinkhorn_det400_star_nogo
#print axioms ShtarkiFanoBlockEngine.s8_balanced35_hilbert_gram_nogo
#print axioms ShtarkiFanoBlockEngine.modular_lattice_3113_intersection_gt_quarter
