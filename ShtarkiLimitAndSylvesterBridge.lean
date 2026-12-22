import Mathlib

/-!
# Box 6 → Box 7 Growing-Block Limit & Continuous-Module Sylvester Bridge

This standalone, clean-room `Lean 4.34.1` module formalizes the four unconditional analytic and
algebraic bridge engines connecting growing-block towers `(J_m, Δ_{ℓ, m})` (`B_m → ∞`) to `w887255`
and continuous-dimension modular subspace lattices over every field `K`:

1. **Section 1 — Ultrafilter-Free Sequential `atTop` Limit Closure of `star` & `w887255` (`SB1`):**
   - Formalizes `IsSinkhornWeight`, `sinkhornEntropy`, `continuous_sinkhornEntropy` (via
     `Real.continuous_negMulLog`), and `isCompact_sinkhornFeasibleSet`.
   - **Theorem SB1a (`atTop_approximate_star_compact_limit` — Zero Ultrafilters!):**
     Uses sequential Bolzano–Weierstrass (`IsCompact.tendsto_subseq`) on `[0, 1]^{ρ × κ}` to prove
     that any `atTop`-convergent tower `(J_seq, d_seq)` with vanishing subgradient and `star`
     defects `(δ_sub_seq → 0, ε_seq → 0)` admits **exact** limit witnesses `(sh_lim, w_lim)`
     satisfying `IsSinkhornWeight v sh_lim w_lim`, exact subgradient, and the exact `ε = 0` `star`
     bound `d_lim ≤ sinkhornEntropy v w_lim` (hence `< sinkhornEntropy v w_lim + ε` for all `ε > 0`).
   - **Theorem SB1b (`atTop_limit_preserves_convex_mono_scale_pair`):**
     Proves that pointwise `atTop` limits of approximate `J_m` functionals with vanishing defects
     `η_m → 0` preserve exact `ConvexOn`, `mono`, positive homogeneity (`scale`), `context`,
     `move`, and `pair`.

2. **Section 2 — Dyadic Block-Doubling Subspace Tower `K^{2^m} ↪ K^{2^{m+1}}` (`SB2`):**
   - Over **every** field `K` (`ℚ`, `ℝ`, `ZMod p`, `AlgebraicClosure (ZMod p)`), formalizes
     `BlockSub K m ι := Submodule K (ι × Fin (2 ^ m) → K)`, normalized rank `blockRank`, the
     dyadic block-doubling embedding `doubleSub : BlockSub K m ι → BlockSub K (m + 1) ι`, and the
     intrinsic modular rank metric `blockDist U W := blockRank (U ⊔ W) - blockRank (U ⊓ W)`.
   - **Theorem SB2a (`doubleSub_preserves_rank_lattice_and_metric`):**
     Proves `StrictMono doubleSub`, preservation of `⊥`, `⊤`, `⊓`, `⊔`, exact normalized-rank
     preservation `blockRank (doubleSub U) = blockRank U`, modularity of `blockRank`,
     `blockRank ⊤ = Fintype.card ι`, all four metric-space laws of `blockDist` (including the
     modular triangle inequality `blockDist U Z ≤ blockDist U W + blockDist W Z`), and that
     `doubleSub` is an exact metric isometry.
   - **Theorem SB2b (`dyadic_tower_rank_dense_in_unit_interval`):**
     Proves that across `(BlockSub K m Unit)_{m : ℕ}`, achievable normalized ranks approximate
     every `α ∈ [0, 1]` (including irrational Stage 1B target ranks such as
     `1 - 3 * log 3 / (8 * log 2)`) within `1 / 2 ^ m`.

3. **Section 3 — Layer-Cake Functional `J = w445076 F` Laws (`SB3`):**
   - Defines `layerCakeJ card_ρ r := ∫ b : ℝ, (r b - if b < 0 then card_ρ else 0)` and proves
     integrability on bounded `[-R, R]` step profiles (`IsBoundedStepProfile`).
   - **Theorem SB3 (`layerCakeJ_shift_scale_and_submodular_convexity`):**
     Proves exact single-threshold evaluation `layerCakeJ 1 (fun b => if b ≤ β then 1 else 0) = β`
     and multi-row `diag` evaluation `= ∑ j, β j`, monotonicity `r₁ ≤ r₂ → layerCakeJ card_ρ r₁ ≤
     layerCakeJ card_ρ r₂`, translation `raise`/`shift`, unconditional positive rescaling
     `0 < ξ → layerCakeJ card_ρ (fun b => r (b / ξ)) = ξ * layerCakeJ card_ρ r`, modular/submodular
     integration, and 2-threshold `max` convexity.

4. **Section 4 — Prime-Rank vs Determinant-Valuation Split Lemma (`SB4`):**
   - **Theorem SB4 (`prime_rank_drop_vs_det_valuation_split` & `pm_one_matrix_mod2_rank_drop_lt_one`):**
     Proves that for every prime `p` (`[Fact p.Prime]`) and integer matrix `M : Matrix (Fin B) (Fin B) ℤ`,
     the normalized mod-`p` rank drop `(B - rank(M mod p)) / B` lies universally in `[0, 1]`; yet
     for every `±1` matrix (`B > 0`), its mod-`2` reduction is the all-`1`s matrix of exact rank
     and row-span `finrank` equal to `1` (normalized subspace rank defect `(B - 1) / B < 1`, hence
     `* log 2 < log 2`), while along `hadamard8` (`B = 8`, `padicValNat 2 det = 12`, normalized
     valuation `3 / 2 > 1`) and the recursive `2 ^ (m + 1)` Sylvester Hadamard tower
     (`padicValNat 2 det = (m + 1) * 2 ^ m`, normalized valuation `(m + 1) / 2 → ∞`), the `2`-adic
     determinant valuation grows unboundedly as `O(B log B)`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix Topology
open MeasureTheory Filter Set

namespace ShtarkiLimitAndSylvesterBridge

/-!
## Section 1: Ultrafilter-Free Sequential `atTop` Limit Closure of `star` & `w887255` (`SB1`)
-/

/-- Sinkhorn weight polytope `IsSinkhornWeight v sh w` (clean-room `w492976`, `P/M64137.lean:138`). -/
structure IsSinkhornWeight {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (sh : κ → ℝ) (w : ρ → κ → ℝ) : Prop where
  nonneg : ∀ j i, 0 ≤ w j i
  supp : ∀ j i, v j i = 0 → w j i = 0
  row : ∀ j, ∑ i, w j i = 1
  col : ∀ i, ∑ j, w j i = sh i

/-- Exact Sinkhorn entropy functional (clean-room `w082968`, `P/M64137.lean:145`). -/
noncomputable def sinkhornEntropy {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (w : ρ → κ → ℝ) : ℝ :=
  ∑ j, ∑ i,
    (if w j i = 0 then 0 else w j i * Real.log |(v j i : ℝ)| - w j i * Real.log (w j i))

/-- Pointwise identity rewriting the guarded entropy summand via `Real.negMulLog`. -/
lemma sinkhornEntropy_term_eq_add_negMulLog (c x : ℝ) :
    (if x = 0 then 0 else x * c - x * Real.log x) = x * c + Real.negMulLog x := by
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, ↓reduceIte, Real.negMulLog]
    ring

/-- Sum-level identity expressing `sinkhornEntropy` in terms of `Real.negMulLog`. -/
lemma sinkhornEntropy_eq_sum_negMulLog {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (w : ρ → κ → ℝ) :
    sinkhornEntropy v w =
      ∑ j, ∑ i, (w j i * Real.log |(v j i : ℝ)| + Real.negMulLog (w j i)) := by
  unfold sinkhornEntropy
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  exact sinkhornEntropy_term_eq_add_negMulLog (Real.log |(v j i : ℝ)|) (w j i)

/-- Continuity of `w ↦ sinkhornEntropy v w` on `(ρ → κ → ℝ)` via `Real.continuous_negMulLog`. -/
theorem continuous_sinkhornEntropy {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) :
    Continuous (fun w : ρ → κ → ℝ => sinkhornEntropy v w) := by
  have heq : (fun w : ρ → κ → ℝ => sinkhornEntropy v w) =
      fun w => ∑ j, ∑ i, (w j i * Real.log |(v j i : ℝ)| + Real.negMulLog (w j i)) := by
    funext w
    exact sinkhornEntropy_eq_sum_negMulLog v w
  rw [heq]
  fun_prop

/-- Ambient unit hypercube `[0, 1]^{ρ × κ}` bounding all row-stochastic Sinkhorn weights. -/
def sinkhornCube (ρ κ : Type*) : Set (ρ → κ → ℝ) :=
  univ.pi fun _ => univ.pi fun _ => Icc (0 : ℝ) 1

lemma isCompact_sinkhornCube (ρ κ : Type*) : IsCompact (sinkhornCube ρ κ) :=
  isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc

/-- Feasible Sinkhorn weight polytope inside `[0, 1]^{ρ × κ}`. -/
def sinkhornFeasibleSet {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) : Set (ρ → κ → ℝ) :=
  {w : ρ → κ → ℝ |
    (∀ j i, 0 ≤ w j i ∧ w j i ≤ 1) ∧
    (∀ j, ∑ i, w j i = 1) ∧
    (∀ j i, v j i = 0 → w j i = 0)}

lemma isClosed_sinkhornFeasibleSet {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) : IsClosed (sinkhornFeasibleSet v) := by
  have heq : sinkhornFeasibleSet v =
      (⋂ j : ρ, ⋂ i : κ, {w : ρ → κ → ℝ | 0 ≤ w j i} ∩ {w : ρ → κ → ℝ | w j i ≤ 1}) ∩
      ((⋂ j : ρ, {w : ρ → κ → ℝ | (∑ i : κ, w j i) = 1}) ∩
       (⋂ j : ρ, ⋂ i : κ, {w : ρ → κ → ℝ | v j i = 0 → w j i = 0})) := by
    ext w
    simp [sinkhornFeasibleSet]
  rw [heq]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · refine isClosed_iInter fun j => isClosed_iInter fun i => IsClosed.inter ?_ ?_
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_le (by fun_prop) continuous_const
  · refine isClosed_iInter fun j => ?_
    exact isClosed_eq (by fun_prop) continuous_const
  · refine isClosed_iInter fun j => isClosed_iInter fun i => ?_
    by_cases hv : v j i = 0
    · have hset : {w : ρ → κ → ℝ | v j i = 0 → w j i = 0} = {w : ρ → κ → ℝ | w j i = 0} := by
        ext w; simp [hv]
      rw [hset]
      exact isClosed_eq (by fun_prop) continuous_const
    · have hset : {w : ρ → κ → ℝ | v j i = 0 → w j i = 0} = univ := by
        ext w; simp [hv]
      rw [hset]
      exact isClosed_univ

/-- Compactness (`IsCompact`) of the Sinkhorn feasible weight polytope. -/
theorem isCompact_sinkhornFeasibleSet {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) : IsCompact (sinkhornFeasibleSet v) :=
  (isCompact_sinkhornCube ρ κ).of_isClosed_subset (isClosed_sinkhornFeasibleSet v)
    (fun _ hw j _ i _ => hw.1 j i)

/-- Explicit `Fin ρ × Fin κ` specialization of `isCompact_sinkhornFeasibleSet`. -/
theorem isCompact_sinkhornFeasibleSet_fin {ρ κ : ℕ}
    (v : Matrix (Fin ρ) (Fin κ) ℤ) :
    IsCompact
      {w : Fin ρ → Fin κ → ℝ |
        (∀ j i, 0 ≤ w j i ∧ w j i ≤ 1) ∧
        (∀ j, ∑ i, w j i = 1) ∧
        (∀ j i, v j i = 0 → w j i = 0)} :=
  isCompact_sinkhornFeasibleSet v

lemma IsSinkhornWeight.mem_sinkhornFeasibleSet {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ ℤ} {sh : κ → ℝ} {w : ρ → κ → ℝ} (h : IsSinkhornWeight v sh w) :
    w ∈ sinkhornFeasibleSet v := by
  refine ⟨fun j i => ⟨h.nonneg j i, ?_⟩, h.row, h.supp⟩
  rw [← h.row j]
  exact Finset.single_le_sum (fun k _ => h.nonneg j k) (Finset.mem_univ i)

/-- **Theorem SB1a (`atTop_approximate_star_compact_limit` — Ultrafilter-Free Sequential Closure):**
Along `m : ℕ` (`Filter.atTop`), if `J_seq m → J_lim` pointwise, `d_seq → d_lim`, `ε_seq → 0`,
`δ_sub_seq m β → 0`, and each stage `m` admits approximate Sinkhorn `star` and subgradient witnesses
`(sh_m, w_m)`, then sequential Bolzano–Weierstrass (`IsCompact.tendsto_subseq`) extracts **exact**
limit witnesses `(sh_lim, w_lim)` satisfying `IsSinkhornWeight v sh_lim w_lim`, exact subgradient,
and the exact `ε = 0` `star` bound `d_lim ≤ sinkhornEntropy v w_lim` (and `< + ε` for every `ε > 0`).
Zero ultrafilters (`Ultrafilter`) and zero Zorn's Lemma are used. -/
theorem atTop_approximate_star_compact_limit
    {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (β₀ : κ → ℝ)
    (J_seq : ℕ → (κ → ℝ) → ℝ) (J_lim : (κ → ℝ) → ℝ)
    (d_seq : ℕ → ℝ) (d_lim : ℝ)
    (ε_seq : ℕ → ℝ) (δ_sub_seq : ℕ → (κ → ℝ) → ℝ)
    (hJ : ∀ β : κ → ℝ, Tendsto (fun m => J_seq m β) atTop (𝓝 (J_lim β)))
    (hd : Tendsto d_seq atTop (𝓝 d_lim))
    (hε : Tendsto ε_seq atTop (𝓝 0))
    (hδ : ∀ β : κ → ℝ, Tendsto (fun m => δ_sub_seq m β) atTop (𝓝 0))
    (h_stage : ∀ m : ℕ, ∃ (sh : κ → ℝ) (w : ρ → κ → ℝ),
      IsSinkhornWeight v sh w ∧
      (∀ β : κ → ℝ, J_seq m β₀ + (∑ i : κ, sh i * (β i - β₀ i)) - δ_sub_seq m β ≤ J_seq m β) ∧
      d_seq m ≤ sinkhornEntropy v w + ε_seq m) :
    ∃ (sh_lim : κ → ℝ) (w_lim : ρ → κ → ℝ),
      IsSinkhornWeight v sh_lim w_lim ∧
      (∀ β : κ → ℝ, J_lim β₀ + (∑ i : κ, sh_lim i * (β i - β₀ i)) ≤ J_lim β) ∧
      d_lim ≤ sinkhornEntropy v w_lim ∧
      (∀ ε : ℝ, 0 < ε → d_lim < sinkhornEntropy v w_lim + ε) := by
  choose sh_seq w_seq h_sink h_sub h_star using h_stage
  obtain ⟨w_lim, hw_lim_mem, φ, hφ_mono, hw_conv⟩ :=
    (isCompact_sinkhornFeasibleSet v).tendsto_subseq
      (fun m => (h_sink m).mem_sinkhornFeasibleSet)
  let sh_lim : κ → ℝ := fun i => ∑ j : ρ, w_lim j i
  have h_sink_lim : IsSinkhornWeight v sh_lim w_lim :=
    { nonneg := fun j i => (hw_lim_mem.1 j i).1
      supp := hw_lim_mem.2.2
      row := hw_lim_mem.2.1
      col := fun _ => rfl }
  have hw_entry : ∀ (j : ρ) (i : κ),
      Tendsto (fun n : ℕ => w_seq (φ n) j i) atTop (𝓝 (w_lim j i)) :=
    fun j i => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hw_conv j) i
  have hsh_conv : ∀ i : κ,
      Tendsto (fun n : ℕ => sh_seq (φ n) i) atTop (𝓝 (sh_lim i)) := by
    intro i
    have hsum : Tendsto (fun n : ℕ => ∑ j : ρ, w_seq (φ n) j i) atTop (𝓝 (sh_lim i)) :=
      tendsto_finsetSum Finset.univ fun j _ => hw_entry j i
    exact hsum.congr fun n => (h_sink (φ n)).col i
  have hφ_top : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
  have h_sub_lim : ∀ β : κ → ℝ,
      J_lim β₀ + (∑ i : κ, sh_lim i * (β i - β₀ i)) ≤ J_lim β := by
    intro β
    have h_lhs :
        Tendsto
          (fun n : ℕ =>
            J_seq (φ n) β₀ + (∑ i : κ, sh_seq (φ n) i * (β i - β₀ i)) - δ_sub_seq (φ n) β)
          atTop
          (𝓝 (J_lim β₀ + (∑ i : κ, sh_lim i * (β i - β₀ i)) - 0)) :=
      (((hJ β₀).comp hφ_top).add
        (tendsto_finsetSum Finset.univ fun i _ => (hsh_conv i).mul_const (β i - β₀ i))).sub
        ((hδ β).comp hφ_top)
    rw [sub_zero] at h_lhs
    have h_rhs : Tendsto (fun n : ℕ => J_seq (φ n) β) atTop (𝓝 (J_lim β)) :=
      (hJ β).comp hφ_top
    exact le_of_tendsto_of_tendsto h_lhs h_rhs (Eventually.of_forall fun n => h_sub (φ n) β)
  have h_star_lim : d_lim ≤ sinkhornEntropy v w_lim := by
    have hd_sub : Tendsto (fun n : ℕ => d_seq (φ n)) atTop (𝓝 d_lim) := hd.comp hφ_top
    have hent_sub :
        Tendsto (fun n : ℕ => sinkhornEntropy v (w_seq (φ n)) + ε_seq (φ n))
          atTop (𝓝 (sinkhornEntropy v w_lim + 0)) :=
      (((continuous_sinkhornEntropy v).tendsto w_lim).comp hw_conv).add (hε.comp hφ_top)
    rw [add_zero] at hent_sub
    exact le_of_tendsto_of_tendsto hd_sub hent_sub (Eventually.of_forall fun n => h_star (φ n))
  exact ⟨sh_lim, w_lim, h_sink_lim, h_sub_lim, h_star_lim, fun ε hε_pos => by linarith⟩

/-- Standard Gaussian call-option pair kernel `w480239` (`P/M64137.lean:183-184`). -/
noncomputable def gaussianPairOption (d ϑ : ℝ) : ℝ :=
  ∫ z, max (d * z - ϑ) 0 ∂ProbabilityTheory.gaussianReal 0 1

/-- Helper: vanishing `atTop` symmetric error `|a_m - b_m| ≤ η_m` (`η_m → 0`) forces `a = b`. -/
lemma eq_of_tendsto_abs_sub_le_zero
    {a_seq b_seq η_seq : ℕ → ℝ} {a b : ℝ}
    (ha : Tendsto a_seq atTop (𝓝 a))
    (hb : Tendsto b_seq atTop (𝓝 b))
    (hη : Tendsto η_seq atTop (𝓝 0))
    (hbound : ∀ m : ℕ, |a_seq m - b_seq m| ≤ η_seq m) :
    a = b := by
  have h_upper : a ≤ b := by
    have hb_plus : Tendsto (fun m => b_seq m + η_seq m) atTop (𝓝 (b + 0)) := hb.add hη
    rw [add_zero] at hb_plus
    refine le_of_tendsto_of_tendsto ha hb_plus (Eventually.of_forall fun m => ?_)
    have h1 := (abs_le.1 (hbound m)).2
    linarith
  have h_lower : b ≤ a := by
    have hb_minus : Tendsto (fun m => b_seq m - η_seq m) atTop (𝓝 (b - 0)) := hb.sub hη
    rw [sub_zero] at hb_minus
    refine le_of_tendsto_of_tendsto hb_minus ha (Eventually.of_forall fun m => ?_)
    have h1 := (abs_le.1 (hbound m)).1
    linarith
  linarith

/-- **Theorem SB1b (`atTop_limit_preserves_convex_mono_scale_pair`):**
Pointwise `atTop` limits of approximate `J_m` functionals with vanishing stage defects `η_m → 0`
preserve exact `ConvexOn`, `mono`, positive homogeneity (`scale`), `context`, `move`, and `pair`. -/
theorem atTop_limit_preserves_convex_mono_scale_pair
    {Sys Ctx Act PairCfg κ : Type*}
    (J_seq : ℕ → Sys → ℝ) (J_lim : Sys → ℝ)
    (withBeta : Sys → (κ → ℝ) → Sys)
    (MonoRel : Sys → Sys → Prop)
    (scaleSys : ℝ → Sys → Sys)
    (contextOp : Ctx → Sys → Sys)
    (moveOp : Act → Sys → Sys)
    (pairSys : PairCfg → ℝ → Sys)
    (pairDist : PairCfg → ℝ)
    (η_conv : ℕ → Sys → (κ → ℝ) → (κ → ℝ) → ℝ → ℝ → ℝ)
    (η_mono : ℕ → Sys → Sys → ℝ)
    (η_scale : ℕ → ℝ → Sys → ℝ)
    (η_ctx : ℕ → Ctx → Sys → ℝ)
    (η_move : ℕ → Act → Sys → ℝ)
    (η_pair : ℕ → PairCfg → ℝ → ℝ)
    (hJ : ∀ s : Sys, Tendsto (fun m => J_seq m s) atTop (𝓝 (J_lim s)))
    (hη_conv : ∀ s β₁ β₂ a b, Tendsto (fun m => η_conv m s β₁ β₂ a b) atTop (𝓝 0))
    (hη_mono : ∀ s s', Tendsto (fun m => η_mono m s s') atTop (𝓝 0))
    (hη_scale : ∀ ξ s, Tendsto (fun m => η_scale m ξ s) atTop (𝓝 0))
    (hη_ctx : ∀ c s, Tendsto (fun m => η_ctx m c s) atTop (𝓝 0))
    (hη_move : ∀ g s, Tendsto (fun m => η_move m g s) atTop (𝓝 0))
    (hη_pair : ∀ p ϑ, Tendsto (fun m => η_pair m p ϑ) atTop (𝓝 0))
    (h_conv_approx : ∀ (m : ℕ) (s : Sys) (β₁ β₂ : κ → ℝ) (a b : ℝ),
      0 ≤ a → 0 ≤ b → a + b = 1 →
      J_seq m (withBeta s (a • β₁ + b • β₂)) ≤
        a * J_seq m (withBeta s β₁) + b * J_seq m (withBeta s β₂) + η_conv m s β₁ β₂ a b)
    (h_mono_approx : ∀ (m : ℕ) (s s' : Sys),
      MonoRel s s' → J_seq m s' ≤ J_seq m s + η_mono m s s')
    (h_scale_approx : ∀ (m : ℕ) (ξ : ℝ) (s : Sys),
      0 < ξ → |J_seq m (scaleSys ξ s) - ξ * J_seq m s| ≤ η_scale m ξ s)
    (h_ctx_approx : ∀ (m : ℕ) (c : Ctx) (s : Sys),
      |J_seq m (contextOp c s) - J_seq m s| ≤ η_ctx m c s)
    (h_move_approx : ∀ (m : ℕ) (g : Act) (s : Sys),
      |J_seq m (moveOp g s) - J_seq m s| ≤ η_move m g s)
    (h_pair_approx : ∀ (m : ℕ) (p : PairCfg) (ϑ : ℝ),
      |J_seq m (pairSys p ϑ) - (ϑ + gaussianPairOption (pairDist p) ϑ)| ≤ η_pair m p ϑ) :
    (∀ s : Sys, ConvexOn ℝ Set.univ (fun β : κ → ℝ => J_lim (withBeta s β))) ∧
    (∀ s s' : Sys, MonoRel s s' → J_lim s' ≤ J_lim s) ∧
    (∀ (ξ : ℝ) (s : Sys), 0 < ξ → J_lim (scaleSys ξ s) = ξ * J_lim s) ∧
    (∀ (c : Ctx) (s : Sys), J_lim (contextOp c s) = J_lim s) ∧
    (∀ (g : Act) (s : Sys), J_lim (moveOp g s) = J_lim s) ∧
    (∀ (p : PairCfg) (ϑ : ℝ),
      J_lim (pairSys p ϑ) = ϑ + gaussianPairOption (pairDist p) ϑ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s
    refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have h_lhs := hJ (withBeta s (a • β₁ + b • β₂))
    have h_rhs :
        Tendsto
          (fun m =>
            a * J_seq m (withBeta s β₁) + b * J_seq m (withBeta s β₂) + η_conv m s β₁ β₂ a b)
          atTop
          (𝓝 (a * J_lim (withBeta s β₁) + b * J_lim (withBeta s β₂) + 0)) :=
      (((hJ (withBeta s β₁)).const_mul a).add ((hJ (withBeta s β₂)).const_mul b)).add
        (hη_conv s β₁ β₂ a b)
    rw [add_zero] at h_rhs
    exact le_of_tendsto_of_tendsto h_lhs h_rhs
      (Eventually.of_forall fun m => h_conv_approx m s β₁ β₂ a b ha hb hab)
  · intro s s' hrel
    have h_rhs : Tendsto (fun m => J_seq m s + η_mono m s s') atTop (𝓝 (J_lim s + 0)) :=
      (hJ s).add (hη_mono s s')
    rw [add_zero] at h_rhs
    exact le_of_tendsto_of_tendsto (hJ s') h_rhs
      (Eventually.of_forall fun m => h_mono_approx m s s' hrel)
  · intro ξ s hξ
    exact eq_of_tendsto_abs_sub_le_zero
      (hJ (scaleSys ξ s)) ((hJ s).const_mul ξ) (hη_scale ξ s)
      (fun m => h_scale_approx m ξ s hξ)
  · intro c s
    exact eq_of_tendsto_abs_sub_le_zero
      (hJ (contextOp c s)) (hJ s) (hη_ctx c s) (fun m => h_ctx_approx m c s)
  · intro g s
    exact eq_of_tendsto_abs_sub_le_zero
      (hJ (moveOp g s)) (hJ s) (hη_move g s) (fun m => h_move_approx m g s)
  · intro p ϑ
    exact eq_of_tendsto_abs_sub_le_zero
      (hJ (pairSys p ϑ)) tendsto_const_nhds (hη_pair p ϑ) (fun m => h_pair_approx m p ϑ)

/-!
## Section 2: Dyadic Block-Doubling Subspace Tower `K^{2^m} ↪ K^{2^{m+1}}` (`SB2`)
-/

/-- Stage-`m` dyadic block subspace lattice `Submodule K (ι × Fin (2 ^ m) → K)` over any field `K`. -/
abbrev BlockSub (K : Type*) [Field K] (m : ℕ) (ι : Type*) : Type _ :=
  Submodule K (ι × Fin (2 ^ m) → K)

/-- Normalized continuous block rank `finrank_K(U) / 2^m`. -/
noncomputable def blockRank {K : Type*} [Field K] {m : ℕ} {ι : Type*}
    (U : BlockSub K m ι) : ℝ :=
  (Module.finrank K U : ℝ) / (2 ^ m : ℝ)

/-- Lower-half index `j ↦ j` embedding `Fin (2 ^ m) ↪ Fin (2 ^ (m + 1))`. -/
def finLeftIdx (m : ℕ) (j : Fin (2 ^ m)) : Fin (2 ^ (m + 1)) :=
  ⟨j.1, by have hj := j.2; rw [Nat.pow_succ]; omega⟩

/-- Upper-half index `j ↦ j + 2 ^ m` embedding `Fin (2 ^ m) ↪ Fin (2 ^ (m + 1))`. -/
def finRightIdx (m : ℕ) (j : Fin (2 ^ m)) : Fin (2 ^ (m + 1)) :=
  ⟨j.1 + 2 ^ m, by have hj := j.2; rw [Nat.pow_succ]; omega⟩

/-- Canonical index splitting `Fin (2 ^ m) ⊕ Fin (2 ^ m) ≃ Fin (2 ^ (m + 1))`. -/
def finDoubleEquiv (m : ℕ) : Fin (2 ^ m) ⊕ Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) where
  toFun
    | Sum.inl j => finLeftIdx m j
    | Sum.inr j => finRightIdx m j
  invFun k :=
    if h : k.1 < 2 ^ m then
      Sum.inl ⟨k.1, h⟩
    else
      Sum.inr ⟨k.1 - 2 ^ m, by have hk := k.2; have hp : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m; omega⟩
  left_inv x := by
    cases x with
    | inl j =>
      dsimp [finLeftIdx]
      simp only [j.2, ↓reduceDIte]
    | inr j =>
      dsimp [finRightIdx]
      have hnot : ¬ (j.1 + 2 ^ m < 2 ^ m) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1
      ext
      dsimp
      omega
  right_inv k := by
    dsimp
    split_ifs with h
    · ext; rfl
    · ext; dsimp [finRightIdx]; omega

/-- Lower-half linear projection `(ι × Fin (2 ^ (m + 1)) → K) →ₗ[K] (ι × Fin (2 ^ m) → K)`. -/
def halfLeftLin (K : Type*) [Semiring K] (m : ℕ) (ι : Type*) :
    (ι × Fin (2 ^ (m + 1)) → K) →ₗ[K] (ι × Fin (2 ^ m) → K) where
  toFun f p := f (p.1, finLeftIdx m p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Upper-half linear projection `(ι × Fin (2 ^ (m + 1)) → K) →ₗ[K] (ι × Fin (2 ^ m) → K)`. -/
def halfRightLin (K : Type*) [Semiring K] (m : ℕ) (ι : Type*) :
    (ι × Fin (2 ^ (m + 1)) → K) →ₗ[K] (ι × Fin (2 ^ m) → K) where
  toFun f p := f (p.1, finRightIdx m p.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Inverse block-gluing map combining two `2^m`-block vectors into a `2^{m+1}`-block vector. -/
def combineHalvesFun {K : Type*} (m : ℕ) {ι : Type*}
    (fg : (ι × Fin (2 ^ m) → K) × (ι × Fin (2 ^ m) → K)) :
    ι × Fin (2 ^ (m + 1)) → K :=
  fun q =>
    if h : q.2.1 < 2 ^ m then
      fg.1 (q.1, ⟨q.2.1, h⟩)
    else
      fg.2 (q.1, ⟨q.2.1 - 2 ^ m, by have hq := q.2.2; have hp : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m; omega⟩)

lemma halfLeft_combineHalves {K : Type*} [Semiring K] {m : ℕ} {ι : Type*}
    (fg : (ι × Fin (2 ^ m) → K) × (ι × Fin (2 ^ m) → K)) :
    halfLeftLin K m ι (combineHalvesFun m fg) = fg.1 := by
  ext ⟨i, j⟩
  change combineHalvesFun m fg (i, finLeftIdx m j) = fg.1 (i, j)
  dsimp only [combineHalvesFun, finLeftIdx]
  simp only [j.2, ↓reduceDIte]

lemma halfRight_combineHalves {K : Type*} [Semiring K] {m : ℕ} {ι : Type*}
    (fg : (ι × Fin (2 ^ m) → K) × (ι × Fin (2 ^ m) → K)) :
    halfRightLin K m ι (combineHalvesFun m fg) = fg.2 := by
  ext ⟨i, j⟩
  change combineHalvesFun m fg (i, finRightIdx m j) = fg.2 (i, j)
  dsimp only [combineHalvesFun, finRightIdx]
  have hnot : ¬ (j.1 + 2 ^ m < 2 ^ m) := by omega
  simp only [hnot, ↓reduceDIte]
  exact congr_arg (fun z => fg.2 (i, z)) (by ext; dsimp; omega)

lemma combineHalves_halfLeft_halfRight {K : Type*} [Semiring K] {m : ℕ} {ι : Type*}
    (f : ι × Fin (2 ^ (m + 1)) → K) :
    combineHalvesFun m (halfLeftLin K m ι f, halfRightLin K m ι f) = f := by
  ext ⟨i, k⟩
  dsimp only [combineHalvesFun]
  split_ifs with hk
  · rfl
  · change f (i, finRightIdx m ⟨k.1 - 2 ^ m, _⟩) = f (i, k)
    congr 1
    ext <;> dsimp [finRightIdx]
    omega

lemma combineHalves_add {K : Type*} [Add K] (m : ℕ) {ι : Type*}
    (fg₁ fg₂ : (ι × Fin (2 ^ m) → K) × (ι × Fin (2 ^ m) → K)) :
    combineHalvesFun m (fg₁ + fg₂) = combineHalvesFun m fg₁ + combineHalvesFun m fg₂ := by
  ext q
  dsimp [combineHalvesFun]
  split_ifs <;> rfl

lemma combineHalves_zero {K : Type*} [Zero K] (m : ℕ) (ι : Type*) :
    combineHalvesFun m ((0, 0) : (ι × Fin (2 ^ m) → K) × (ι × Fin (2 ^ m) → K)) = 0 := by
  ext q
  dsimp [combineHalvesFun]
  split_ifs <;> rfl

/-- Dyadic block-doubling subspace embedding `doubleSub : BlockSub K m ι → BlockSub K (m + 1) ι`
(`f ∈ doubleSub U` iff both `2^m` halves of `f` lie in `U`, making `doubleSub U ≃ₗ[K] U × U`). -/
def doubleSub {K : Type*} [Field K] {m : ℕ} {ι : Type*}
    (U : BlockSub K m ι) : BlockSub K (m + 1) ι :=
  U.comap (halfLeftLin K m ι) ⊓ U.comap (halfRightLin K m ι)

lemma mem_doubleSub_iff {K : Type*} [Field K] {m : ℕ} {ι : Type*}
    (U : BlockSub K m ι) (f : ι × Fin (2 ^ (m + 1)) → K) :
    f ∈ doubleSub U ↔
      (fun p : ι × Fin (2 ^ m) => f (p.1, finLeftIdx m p.2)) ∈ U ∧
      (fun p : ι × Fin (2 ^ m) => f (p.1, finRightIdx m p.2)) ∈ U :=
  Iff.rfl

/-- Explicit `K`-linear equivalence `↥(doubleSub U) ≃ₗ[K] ↥U × ↥U`. -/
def doubleSubEquiv {K : Type*} [Field K] {m : ℕ} {ι : Type*}
    (U : BlockSub K m ι) :
    ↥(doubleSub U) ≃ₗ[K] ↥U × ↥U where
  toFun f :=
    (⟨halfLeftLin K m ι f.1, ((mem_doubleSub_iff U f.1).1 f.2).1⟩,
     ⟨halfRightLin K m ι f.1, ((mem_doubleSub_iff U f.1).1 f.2).2⟩)
  invFun uv :=
    ⟨combineHalvesFun m (uv.1.1, uv.2.1), by
      change halfLeftLin K m ι (combineHalvesFun m (uv.1.1, uv.2.1)) ∈ U ∧
             halfRightLin K m ι (combineHalvesFun m (uv.1.1, uv.2.1)) ∈ U
      rw [halfLeft_combineHalves, halfRight_combineHalves]
      exact ⟨uv.1.2, uv.2.2⟩⟩
  map_add' _ _ := by apply Prod.ext <;> apply Subtype.ext <;> rfl
  map_smul' _ _ := by apply Prod.ext <;> apply Subtype.ext <;> rfl
  left_inv f := by
    apply Subtype.ext
    exact combineHalves_halfLeft_halfRight f.1
  right_inv uv := by
    apply Prod.ext <;> apply Subtype.ext
    · exact halfLeft_combineHalves (uv.1.1, uv.2.1)
    · exact halfRight_combineHalves (uv.1.1, uv.2.1)

lemma doubleSub_le_iff {K : Type*} [Field K] {m : ℕ} {ι : Type*}
    (U W : BlockSub K m ι) :
    doubleSub U ≤ doubleSub W ↔ U ≤ W := by
  constructor
  · intro h u hu
    let f : ι × Fin (2 ^ (m + 1)) → K := combineHalvesFun m (u, 0)
    have hfU : f ∈ doubleSub U := by
      change halfLeftLin K m ι f ∈ U ∧ halfRightLin K m ι f ∈ U
      rw [halfLeft_combineHalves, halfRight_combineHalves]
      exact ⟨hu, U.zero_mem⟩
    have hfW : f ∈ doubleSub W := h hfU
    have hL : halfLeftLin K m ι f ∈ W := hfW.1
    rwa [halfLeft_combineHalves] at hL
  · intro hUW f hf
    exact ⟨hUW hf.1, hUW hf.2⟩

lemma doubleSub_strictMono (K : Type*) [Field K] (m : ℕ) (ι : Type*) :
    StrictMono (doubleSub : BlockSub K m ι → BlockSub K (m + 1) ι) := by
  intro U W hUW
  refine lt_of_le_of_ne ((doubleSub_le_iff U W).2 hUW.le) ?_
  intro heq
  exact hUW.ne (le_antisymm hUW.le ((doubleSub_le_iff W U).1 heq.ge))

@[simp]
lemma doubleSub_bot (K : Type*) [Field K] (m : ℕ) (ι : Type*) :
    doubleSub (⊥ : BlockSub K m ι) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  have hL : halfLeftLin K m ι f = 0 := (Submodule.mem_bot K).1 hf.1
  have hR : halfRightLin K m ι f = 0 := (Submodule.mem_bot K).1 hf.2
  rw [← combineHalves_halfLeft_halfRight f, hL, hR, combineHalves_zero]

@[simp]
lemma doubleSub_top (K : Type*) [Field K] (m : ℕ) (ι : Type*) :
    doubleSub (⊤ : BlockSub K m ι) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro f
  exact ⟨Submodule.mem_top, Submodule.mem_top⟩

lemma doubleSub_inf {K : Type*} [Field K] {m : ℕ} {ι : Type*}
    (U W : BlockSub K m ι) :
    doubleSub (U ⊓ W) = doubleSub U ⊓ doubleSub W := by
  ext f
  simp only [mem_doubleSub_iff, Submodule.mem_inf]
  tauto

lemma doubleSub_sup {K : Type*} [Field K] {m : ℕ} {ι : Type*}
    (U W : BlockSub K m ι) :
    doubleSub (U ⊔ W) = doubleSub U ⊔ doubleSub W := by
  apply le_antisymm
  · intro f hf
    rcases Submodule.mem_sup.1 hf.1 with ⟨uL, huL, wL, hwL, hsumL⟩
    rcases Submodule.mem_sup.1 hf.2 with ⟨uR, huR, wR, hwR, hsumR⟩
    refine Submodule.mem_sup.2 ⟨combineHalvesFun m (uL, uR), ?_, combineHalvesFun m (wL, wR), ?_, ?_⟩
    · change halfLeftLin K m ι _ ∈ U ∧ halfRightLin K m ι _ ∈ U
      rw [halfLeft_combineHalves, halfRight_combineHalves]
      exact ⟨huL, huR⟩
    · change halfLeftLin K m ι _ ∈ W ∧ halfRightLin K m ι _ ∈ W
      rw [halfLeft_combineHalves, halfRight_combineHalves]
      exact ⟨hwL, hwR⟩
    · rw [← combineHalves_add]
      change combineHalvesFun m (uL + wL, uR + wR) = f
      rw [hsumL, hsumR]
      exact combineHalves_halfLeft_halfRight f
  · exact sup_le ((doubleSub_le_iff U (U ⊔ W)).2 le_sup_left)
      ((doubleSub_le_iff W (U ⊔ W)).2 le_sup_right)

lemma blockRank_doubleSub {K : Type*} [Field K] {m : ℕ} {ι : Type*} [Fintype ι]
    (U : BlockSub K m ι) :
    blockRank (doubleSub U) = blockRank U := by
  unfold blockRank
  have hfin : Module.finrank K ↥(doubleSub U) = 2 * Module.finrank K ↥U := by
    rw [(doubleSubEquiv U).finrank_eq, Module.finrank_prod, two_mul]
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  rw [hfin]
  push_cast
  rw [pow_succ', div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]
  calc 2 * (Module.finrank K ↥U : ℝ) * (((2 : ℝ) ^ m)⁻¹ * 2⁻¹)
      = (2 * 2⁻¹) * ((Module.finrank K ↥U : ℝ) * ((2 : ℝ) ^ m)⁻¹) := by ring
    _ = 1 * ((Module.finrank K ↥U : ℝ) * ((2 : ℝ) ^ m)⁻¹) := by rw [mul_inv_cancel₀ h2]
    _ = (Module.finrank K ↥U : ℝ) * ((2 : ℝ) ^ m)⁻¹ := one_mul _

lemma blockRank_mono {K : Type*} [Field K] {m : ℕ} {ι : Type*} [Fintype ι]
    {U W : BlockSub K m ι} (hUW : U ≤ W) :
    blockRank U ≤ blockRank W := by
  unfold blockRank
  have hfin : (Module.finrank K ↥U : ℝ) ≤ (Module.finrank K ↥W : ℝ) :=
    Nat.cast_le.2 (Submodule.finrank_mono hUW)
  exact div_le_div_of_nonneg_right hfin (by positivity)

lemma blockRank_modular {K : Type*} [Field K] {m : ℕ} {ι : Type*} [Fintype ι]
    (U W : BlockSub K m ι) :
    blockRank (U ⊔ W) + blockRank (U ⊓ W) = blockRank U + blockRank W := by
  unfold blockRank
  have hmod : (Module.finrank K ↥(U ⊔ W) : ℝ) + (Module.finrank K ↥(U ⊓ W) : ℝ) =
      (Module.finrank K ↥U : ℝ) + (Module.finrank K ↥W : ℝ) := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [← add_div, ← add_div, hmod]

@[simp]
lemma blockRank_bot (K : Type*) [Field K] (m : ℕ) (ι : Type*) :
    blockRank (⊥ : BlockSub K m ι) = 0 := by
  simp [blockRank]

@[simp]
lemma blockRank_top (K : Type*) [Field K] (m : ℕ) (ι : Type*) [Fintype ι] :
    blockRank (⊤ : BlockSub K m ι) = (Fintype.card ι : ℝ) := by
  unfold blockRank
  rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin]
  have h2m : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (two_ne_zero : (2 : ℝ) ≠ 0)
  push_cast
  rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ h2m, mul_one]

/-- Intrinsic modular rank metric `d(U, W) = rk(U ⊔ W) - rk(U ⊓ W)` on `BlockSub K m ι`. -/
noncomputable def blockDist {K : Type*} [Field K] {m : ℕ} {ι : Type*}
    (U W : BlockSub K m ι) : ℝ :=
  blockRank (U ⊔ W) - blockRank (U ⊓ W)

lemma blockDist_nonneg {K : Type*} [Field K] {m : ℕ} {ι : Type*} [Fintype ι]
    (U W : BlockSub K m ι) :
    0 ≤ blockDist U W := by
  unfold blockDist
  linarith [blockRank_mono (inf_le_sup : U ⊓ W ≤ U ⊔ W)]

lemma blockDist_eq_zero_iff {K : Type*} [Field K] {m : ℕ} {ι : Type*} [Fintype ι]
    (U W : BlockSub K m ι) :
    blockDist U W = 0 ↔ U = W := by
  constructor
  · intro h0
    unfold blockDist blockRank at h0
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hsub : ((Module.finrank K ↥(U ⊔ W) : ℝ) - (Module.finrank K ↥(U ⊓ W) : ℝ)) / (2 : ℝ) ^ m = 0 := by
      rwa [← sub_div] at h0
    have hnum : (Module.finrank K ↥(U ⊔ W) : ℝ) = (Module.finrank K ↥(U ⊓ W) : ℝ) := by
      rcases div_eq_zero_iff.1 hsub with h | h
      · linarith
      · exact False.elim (h2m.ne' h)
    have hfin_eq : Module.finrank K ↥(U ⊔ W) = Module.finrank K ↥(U ⊓ W) :=
      Nat.cast_injective hnum
    have h_inf_eq_sup : U ⊓ W = U ⊔ W := by
      by_contra hne
      have hlt : U ⊓ W < U ⊔ W := lt_of_le_of_ne inf_le_sup hne
      exact (Submodule.finrank_strictMono hlt).ne hfin_eq.symm
    have hUW : U ≤ W := le_sup_left.trans (h_inf_eq_sup.symm.le.trans inf_le_right)
    have hWU : W ≤ U := le_sup_right.trans (h_inf_eq_sup.symm.le.trans inf_le_left)
    exact le_antisymm hUW hWU
  · rintro rfl
    simp [blockDist]

lemma blockDist_comm {K : Type*} [Field K] {m : ℕ} {ι : Type*}
    (U W : BlockSub K m ι) :
    blockDist U W = blockDist W U := by
  simp only [blockDist, sup_comm, inf_comm]

lemma blockDist_triangle {K : Type*} [Field K] {m : ℕ} {ι : Type*} [Fintype ι]
    (U W Z : BlockSub K m ι) :
    blockDist U Z ≤ blockDist U W + blockDist W Z := by
  unfold blockDist
  have hm_UZ := blockRank_modular U Z
  have hm_UW := blockRank_modular U W
  have hm_WZ := blockRank_modular W Z
  have hm_join := blockRank_modular (U ⊔ W) (W ⊔ Z)
  have h_sup_le : blockRank (U ⊔ Z) ≤ blockRank ((U ⊔ W) ⊔ (W ⊔ Z)) :=
    blockRank_mono (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right))
  have h_inf_le : blockRank W ≤ blockRank ((U ⊔ W) ⊓ (W ⊔ Z)) :=
    blockRank_mono (le_inf le_sup_right le_sup_left)
  linarith

lemma blockDist_doubleSub {K : Type*} [Field K] {m : ℕ} {ι : Type*} [Fintype ι]
    (U W : BlockSub K m ι) :
    blockDist (doubleSub U) (doubleSub W) = blockDist U W := by
  unfold blockDist
  rw [← doubleSub_sup, ← doubleSub_inf, blockRank_doubleSub, blockRank_doubleSub]

/-- **Theorem SB2a (`doubleSub_preserves_rank_lattice_and_metric`):**
Over **every** field `K` (`ℚ`, `ℝ`, `ZMod p`, `AlgebraicClosure (ZMod p)`) and finite coordinate
type `ι`:
1. `doubleSub` is strictly monotone and preserves `⊥`, `⊤`, `⊓`, and `⊔`;
2. `doubleSub` preserves normalized rank `blockRank` **exactly**;
3. `blockRank` satisfies exact modularity and `blockRank ⊤ = Fintype.card ι`;
4. `blockDist` is a metric on `BlockSub K m ι` (non-negativity, identity of indiscernibles,
   symmetry, and triangle inequality) and `doubleSub` is an **exact metric isometry**. -/
theorem doubleSub_preserves_rank_lattice_and_metric
    (K : Type*) [Field K] (m : ℕ) (ι : Type*) [Fintype ι] :
    StrictMono (doubleSub : BlockSub K m ι → BlockSub K (m + 1) ι) ∧
    doubleSub (⊥ : BlockSub K m ι) = ⊥ ∧
    doubleSub (⊤ : BlockSub K m ι) = ⊤ ∧
    (∀ U W : BlockSub K m ι,
      doubleSub (U ⊓ W) = doubleSub U ⊓ doubleSub W ∧
      doubleSub (U ⊔ W) = doubleSub U ⊔ doubleSub W) ∧
    (∀ U : BlockSub K m ι, blockRank (doubleSub U) = blockRank U) ∧
    (∀ U W : BlockSub K m ι,
      blockRank (U ⊔ W) + blockRank (U ⊓ W) = blockRank U + blockRank W) ∧
    blockRank (⊤ : BlockSub K m ι) = (Fintype.card ι : ℝ) ∧
    (∀ U W : BlockSub K m ι,
      0 ≤ blockDist U W ∧
      (blockDist U W = 0 ↔ U = W) ∧
      blockDist U W = blockDist W U ∧
      blockDist (doubleSub U) (doubleSub W) = blockDist U W) ∧
    (∀ U W Z : BlockSub K m ι, blockDist U Z ≤ blockDist U W + blockDist W Z) := by
  refine ⟨doubleSub_strictMono K m ι, doubleSub_bot K m ι, doubleSub_top K m ι,
    fun U W => ⟨doubleSub_inf U W, doubleSub_sup U W⟩,
    blockRank_doubleSub, blockRank_modular, blockRank_top K m ι,
    fun U W => ⟨blockDist_nonneg U W, blockDist_eq_zero_iff U W,
      blockDist_comm U W, blockDist_doubleSub U W⟩,
    blockDist_triangle⟩

/-- Explicit `k`-coordinate prefix subspace in `BlockSub K m Unit` (vanishing for `j ≥ k`). -/
def prefixBlockSub (K : Type*) [Field K] (m k : ℕ) : BlockSub K m Unit where
  carrier := {f : Unit × Fin (2 ^ m) → K | ∀ j : Fin (2 ^ m), k ≤ j.1 → f ((), j) = 0}
  add_mem' {_ _} hf hg j hj := by simp [hf j hj, hg j hj]
  zero_mem' _ _ := rfl
  smul_mem' c _ hf j hj := by simp [hf j hj]

/-- Linear equivalence `↥(prefixBlockSub K m k) ≃ₗ[K] (Fin k → K)` for `k ≤ 2 ^ m`. -/
def prefixBlockSubEquiv (K : Type*) [Field K] (m k : ℕ) (hk : k ≤ 2 ^ m) :
    ↥(prefixBlockSub K m k) ≃ₗ[K] (Fin k → K) where
  toFun f i := f.1 ((), ⟨i.1, lt_of_lt_of_le i.2 hk⟩)
  invFun g :=
    ⟨fun p => if h : p.2.1 < k then g ⟨p.2.1, h⟩ else 0, by
      intro j hj
      dsimp
      have hnot : ¬ (j.1 < k) := not_lt.2 hj
      simp only [hnot, ↓reduceDIte]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    apply Subtype.ext
    ext ⟨u, j⟩
    cases u
    dsimp
    by_cases hj : j.1 < k
    · simp only [hj, ↓reduceIte]
    · simp only [hj, ↓reduceIte]
      exact (f.2 j (not_lt.1 hj)).symm
  right_inv g := by
    ext i
    dsimp
    simp only [i.2, ↓reduceIte]

lemma blockRank_prefixBlockSub (K : Type*) [Field K] (m k : ℕ) (hk : k ≤ 2 ^ m) :
    blockRank (prefixBlockSub K m k) = (k : ℝ) / (2 ^ m : ℝ) := by
  unfold blockRank
  have hfin : Module.finrank K ↥(prefixBlockSub K m k) = k := by
    rw [(prefixBlockSubEquiv K m k hk).finrank_eq, Module.finrank_fin_fun]
  rw [hfin]

/-- **Theorem SB2b (`dyadic_tower_rank_dense_in_unit_interval`):**
Over **every** field `K`, the dyadic block subspace tower `(BlockSub K m Unit)_{m : ℕ}` approximates
every target continuous rank `α ∈ [0, 1]` within `1 / 2 ^ m`, breaking the finite-rank quantization
barrier. -/
theorem dyadic_tower_rank_dense_in_unit_interval (K : Type*) [Field K] :
    ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ m : ℕ,
      ∃ U : BlockSub K m Unit, |blockRank U - α| ≤ 1 / (2 ^ m : ℝ) := by
  intro α hα m
  rcases hα with ⟨hα0, hα1⟩
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  let x : ℝ := α * (2 : ℝ) ^ m
  have hx_nonneg : 0 ≤ x := mul_nonneg hα0 h2m_pos.le
  have hx_le : x ≤ ((2 ^ m : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    nlinarith
  let k : ℕ := ⌊x⌋₊
  have hk_le : k ≤ 2 ^ m := Nat.floor_le_of_le hx_le
  refine ⟨prefixBlockSub K m k, ?_⟩
  rw [blockRank_prefixBlockSub K m k hk_le]
  have hfloor_le : (k : ℝ) ≤ x := Nat.floor_le hx_nonneg
  have hlt_floor_succ : x ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one x).le
  rw [abs_le]
  have h2m_ne : (2 : ℝ) ^ m ≠ 0 := h2m_pos.ne'
  have hleft_eq : α - 1 / (2 : ℝ) ^ m = (x - 1) / (2 : ℝ) ^ m := by
    dsimp [x]; field_simp
  have hleft_le : (x - 1) / (2 : ℝ) ^ m ≤ (k : ℝ) / (2 : ℝ) ^ m :=
    div_le_div_of_nonneg_right (by linarith) h2m_pos.le
  have hle_alpha : (k : ℝ) / (2 : ℝ) ^ m ≤ α := (div_le_iff₀ h2m_pos).2 hfloor_le
  have h1_nonneg : 0 ≤ 1 / (2 : ℝ) ^ m := by positivity
  constructor <;> linarith

/-- Explicit Stage 1B irrational rank witness `α = 1 - 3 * log 3 / (8 * log 2) ∈ [0, 1]`
approximated to `1 / 2 ^ m` in `BlockSub K m Unit` over every field `K`. -/
theorem stage1B_irrational_rank_approximated_in_dyadic_tower
    (K : Type*) [Field K] (m : ℕ) :
    let α : ℝ := 1 - (3 : ℝ) * Real.log 3 / (8 * Real.log 2)
    α ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ U : BlockSub K m Unit, |blockRank U - α| ≤ 1 / (2 ^ m : ℝ) := by
  intro α
  have h27_lt_256 : Real.log ((3 : ℝ) ^ (3 : ℕ)) < Real.log ((2 : ℝ) ^ (8 : ℕ)) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h27_lt_256
  push_cast at h27_lt_256
  have hmem : α ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp [α]
    constructor
    · have hdiv_le : (3 : ℝ) * Real.log 3 / (8 * Real.log 2) ≤ 1 :=
        (div_le_one (by positivity)).2 h27_lt_256.le
      linarith
    · have hdiv_nonneg : 0 ≤ (3 : ℝ) * Real.log 3 / (8 * Real.log 2) := by positivity
      linarith
  exact ⟨hmem, dyadic_tower_rank_dense_in_unit_interval K α hmem m⟩

/-!
## Section 3: Layer-Cake Functional `J = w445076 F` Laws (`SB3`)
-/

/-- Layer-cake integrand `r(b) - 1_{b < 0} * card_ρ` (clean-room `w704412`, `P/M89238.lean:19`). -/
noncomputable def layerCakeIntegrand (card_ρ : ℝ) (r : ℝ → ℝ) (b : ℝ) : ℝ :=
  r b - if b < 0 then card_ρ else 0

/-- Layer-cake integral `J = w445076 F` (clean-room `P/M17294.lean:27-32`). -/
noncomputable def layerCakeJ (card_ρ : ℝ) (r : ℝ → ℝ) : ℝ :=
  ∫ b : ℝ, (r b - if b < 0 then card_ρ else 0)

/-- Bounded `[-R, R]` antitone step filtration profile (`r = card_ρ` on `(-∞, -R]`, `0` on `[R, ∞)`). -/
structure IsBoundedStepProfile (card_ρ R : ℝ) (r : ℝ → ℝ) : Prop where
  nonneg_mass : 0 ≤ card_ρ
  nonneg_radius : 0 ≤ R
  anti : Antitone r
  eq_mass_of_le : ∀ b : ℝ, b ≤ -R → r b = card_ρ
  eq_zero_of_ge : ∀ b : ℝ, R ≤ b → r b = 0

/-- Every bounded `[-R, R]` step profile has an integrable layer-cake integrand on `ℝ`. -/
lemma IsBoundedStepProfile.integrable_layerCakeIntegrand
    {card_ρ R : ℝ} {r : ℝ → ℝ} (hr : IsBoundedStepProfile card_ρ R r) :
    Integrable (fun b : ℝ => r b - if b < 0 then card_ρ else 0) := by
  have hdom : Integrable ((Set.Icc (-R) R).indicator (fun _ : ℝ => card_ρ)) :=
    memLp_one_iff_integrable.1
      (memLp_indicator_const 1 measurableSet_Icc card_ρ (Or.inr (by simp)))
  have hind_eq : (fun b : ℝ => if b < 0 then card_ρ else 0) =
      (Set.Iio (0 : ℝ)).indicator (fun _ => card_ρ) := by
    ext b; simp [Set.indicator, Set.mem_Iio]
  have hmeas : AEStronglyMeasurable (fun b : ℝ => r b - if b < 0 then card_ρ else 0) volume := by
    rw [show (fun b : ℝ => r b - if b < 0 then card_ρ else 0) =
        (fun b : ℝ => r b - (Set.Iio (0 : ℝ)).indicator (fun _ => card_ρ) b) by
          funext b; rw [← hind_eq]]
    exact (hr.anti.measurable.sub (measurable_const.indicator measurableSet_Iio)).aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun b => ?_)
  by_cases hb_low : b < -R
  · have hb0 : b < 0 := by linarith [hr.nonneg_radius]
    have hnot : ¬ (-R ≤ b ∧ b ≤ R) := fun h => (not_le_of_gt hb_low) h.1
    rw [hr.eq_mass_of_le b hb_low.le]
    simp only [hb0, ↓reduceIte, sub_self, Real.norm_eq_abs, abs_zero]
    simp [Set.indicator, Set.mem_Icc, hnot]
  · by_cases hb_high : R < b
    · have hb0 : ¬ (b < 0) := by linarith [hr.nonneg_radius]
      have hnot : ¬ (-R ≤ b ∧ b ≤ R) := fun h => (not_le_of_gt hb_high) h.2
      rw [hr.eq_zero_of_ge b hb_high.le]
      simp only [hb0, ↓reduceIte, sub_zero, Real.norm_eq_abs, abs_zero]
      simp [Set.indicator, Set.mem_Icc, hnot]
    · have hmem : b ∈ Set.Icc (-R) R := ⟨le_of_not_gt hb_low, le_of_not_gt hb_high⟩
      have hrb_le : r b ≤ card_ρ := by
        rw [← hr.eq_mass_of_le (-R) le_rfl]
        exact hr.anti hmem.1
      have hrb_nonneg : 0 ≤ r b := by
        rw [← hr.eq_zero_of_ge R le_rfl]
        exact hr.anti hmem.2
      rw [Real.norm_eq_abs]
      simp only [Set.indicator, hmem, ↓reduceIte]
      split_ifs
      · rw [abs_le]; constructor <;> linarith
      · rw [sub_zero, abs_of_nonneg hrb_nonneg]; exact hrb_le

/-- Pointwise decomposition of a single threshold step at `β` into a pure interval indicator. -/
lemma single_threshold_integrand_eq_indicator (β : ℝ) :
    (fun b : ℝ => (if b ≤ β then (1 : ℝ) else 0) - if b < 0 then 1 else 0) =
      if 0 ≤ β then (Set.Icc 0 β).indicator (fun _ => (1 : ℝ))
      else (Set.Ioo β 0).indicator (fun _ => (-1 : ℝ)) := by
  by_cases hβ : 0 ≤ β
  · simp only [hβ, ↓reduceIte]
    funext b
    by_cases hb0 : b < 0
    · have hbβ : b ≤ β := by linarith
      have hn0 : ¬ (0 ≤ b) := not_le.2 hb0
      simp [Set.indicator, Set.mem_Icc, hb0, hbβ, hn0]
    · have h0b : 0 ≤ b := le_of_not_gt hb0
      by_cases hbβ : b ≤ β
      · simp [Set.indicator, Set.mem_Icc, hb0, h0b, hbβ]
      · simp [Set.indicator, Set.mem_Icc, hb0, hbβ]
  · simp only [hβ, ↓reduceIte]
    have hβ_lt : β < 0 := lt_of_not_ge hβ
    funext b
    by_cases hbβ : b ≤ β
    · have hb0 : b < 0 := lt_of_le_of_lt hbβ hβ_lt
      have hnβ : ¬ (β < b) := not_lt.2 hbβ
      simp [Set.indicator, Set.mem_Ioo, hb0, hbβ, hnβ]
    · have hβb : β < b := lt_of_not_ge hbβ
      by_cases hb0 : b < 0
      · simp [Set.indicator, Set.mem_Ioo, hb0, hbβ, hβb]
      · simp [Set.indicator, Set.mem_Ioo, hb0, hbβ]

lemma integrable_single_threshold_integrand (β : ℝ) :
    Integrable (fun b : ℝ => (if b ≤ β then (1 : ℝ) else 0) - if b < 0 then 1 else 0) := by
  rw [single_threshold_integrand_eq_indicator β]
  by_cases hβ : 0 ≤ β
  · simp only [hβ, ↓reduceIte]
    exact memLp_one_iff_integrable.1
      (memLp_indicator_const 1 measurableSet_Icc (1 : ℝ) (Or.inr (by simp)))
  · simp only [hβ, ↓reduceIte]
    exact memLp_one_iff_integrable.1
      (memLp_indicator_const 1 measurableSet_Ioo (-1 : ℝ) (Or.inr (by simp)))

/-- Exact evaluation of `layerCakeJ 1` on a single threshold step at `β`. -/
theorem layerCakeJ_single_threshold (β : ℝ) :
    layerCakeJ 1 (fun b => if b ≤ β then 1 else 0) = β := by
  unfold layerCakeJ
  rw [single_threshold_integrand_eq_indicator β]
  by_cases hβ : 0 ≤ β
  · simp only [hβ, ↓reduceIte]
    rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const]
    simp only [Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hβ, smul_eq_mul,
      mul_one]
  · simp only [hβ, ↓reduceIte]
    have hneg : 0 ≤ -β := by linarith
    rw [MeasureTheory.integral_indicator measurableSet_Ioo, MeasureTheory.setIntegral_const]
    simp only [Measure.real, Real.volume_Ioo, zero_sub, ENNReal.toReal_ofReal hneg, smul_eq_mul]
    ring

/-- Multi-row diagonal sum law (`v602443.diag`): summing single threshold steps gives `∑ j, β j`. -/
theorem layerCakeJ_diag_sum {ρ : Type*} [Fintype ρ] (β : ρ → ℝ) :
    layerCakeJ (Fintype.card ρ : ℝ) (fun b => ∑ j : ρ, if b ≤ β j then (1 : ℝ) else 0) =
      ∑ j : ρ, β j := by
  unfold layerCakeJ
  have hpoint :
      (fun b : ℝ =>
        (∑ j : ρ, if b ≤ β j then (1 : ℝ) else 0) - if b < 0 then (Fintype.card ρ : ℝ) else 0) =
      (fun b : ℝ =>
        ∑ j : ρ, ((if b ≤ β j then (1 : ℝ) else 0) - if b < 0 then (1 : ℝ) else 0)) := by
    funext b
    rw [Finset.sum_sub_distrib]
    congr 1
    split_ifs <;> simp
  rw [hpoint, integral_finsetSum Finset.univ (fun j _ => integrable_single_threshold_integrand (β j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact layerCakeJ_single_threshold (β j)

/-- Monotonicity of `layerCakeJ` under pointwise dominance `r₁ ≤ r₂`. -/
theorem layerCakeJ_mono (card_ρ : ℝ) {r₁ r₂ : ℝ → ℝ}
    (hint₁ : Integrable (fun b : ℝ => r₁ b - if b < 0 then card_ρ else 0))
    (hint₂ : Integrable (fun b : ℝ => r₂ b - if b < 0 then card_ρ else 0))
    (hle : ∀ b : ℝ, r₁ b ≤ r₂ b) :
    layerCakeJ card_ρ r₁ ≤ layerCakeJ card_ρ r₂ :=
  integral_mono hint₁ hint₂ fun b => sub_le_sub_right (hle b) _

/-- Shift / uniform `raise` law (`v602443.raise`): shifting `b ↦ b - c` adds `card_ρ * c`. -/
theorem layerCakeJ_shift (card_ρ : ℝ) {r : ℝ → ℝ}
    (hint : Integrable (fun b : ℝ => r b - if b < 0 then card_ρ else 0)) (c : ℝ) :
    layerCakeJ card_ρ (fun b => r (b - c)) = layerCakeJ card_ρ r + card_ρ * c := by
  unfold layerCakeJ
  let g : ℝ → ℝ := fun b => r b - if b < 0 then card_ρ else 0
  let Δ : ℝ → ℝ := fun b => (if b - c < 0 then (1 : ℝ) else 0) - if b < 0 then 1 else 0
  have hΔ_ind : Δ =
      if 0 ≤ c then (Set.Ico 0 c).indicator (fun _ => (1 : ℝ))
      else (Set.Ico c 0).indicator (fun _ => (-1 : ℝ)) := by
    by_cases hc : 0 ≤ c
    · simp only [hc, ↓reduceIte]
      funext b
      dsimp only [Δ]
      by_cases hb0 : b < 0
      · have hbc : b - c < 0 := by linarith
        have hn : b ∉ Set.Ico 0 c := fun h => (not_le_of_gt hb0) h.1
        simp only [Set.indicator, hb0, hbc, hn, ↓reduceIte]
        ring
      · by_cases hbc : b - c < 0
        · have hm : b ∈ Set.Ico 0 c := ⟨le_of_not_gt hb0, by linarith⟩
          simp only [Set.indicator, hb0, hbc, hm, ↓reduceIte]
          ring
        · have hn : b ∉ Set.Ico 0 c := fun h => hbc (by linarith [h.2])
          simp only [Set.indicator, hb0, hbc, hn, ↓reduceIte]
          ring
    · simp only [hc, ↓reduceIte]
      funext b
      dsimp only [Δ]
      by_cases hbc : b - c < 0
      · have hb0 : b < 0 := by linarith
        have hn : b ∉ Set.Ico c 0 := fun h => (by linarith [h.1] : False)
        simp only [Set.indicator, hb0, hbc, hn, ↓reduceIte]
        ring
      · by_cases hb0 : b < 0
        · have hm : b ∈ Set.Ico c 0 := ⟨by linarith, hb0⟩
          simp only [Set.indicator, hb0, hbc, hm, ↓reduceIte]
          ring
        · have hn : b ∉ Set.Ico c 0 := fun h => hb0 h.2
          simp only [Set.indicator, hb0, hbc, hn, ↓reduceIte]
          ring
  have hint_g_shift : Integrable (fun b : ℝ => g (b - c)) := hint.comp_sub_right c
  have hint_Δ : Integrable Δ := by
    rw [hΔ_ind]
    by_cases hc : 0 ≤ c
    · simp only [hc, ↓reduceIte]
      exact memLp_one_iff_integrable.1
        (memLp_indicator_const 1 measurableSet_Ico (1 : ℝ) (Or.inr (by simp)))
    · simp only [hc, ↓reduceIte]
      exact memLp_one_iff_integrable.1
        (memLp_indicator_const 1 measurableSet_Ico (-1 : ℝ) (Or.inr (by simp)))
  have hdecomp :
      (fun b : ℝ => r (b - c) - if b < 0 then card_ρ else 0) =
      (fun b : ℝ => g (b - c) + card_ρ * Δ b) := by
    funext b
    dsimp [g, Δ]
    split_ifs <;> ring
  have hint_Δ_val : (∫ b : ℝ, Δ b) = c := by
    rw [hΔ_ind]
    by_cases hc : 0 ≤ c
    · simp only [hc, ↓reduceIte]
      rw [MeasureTheory.integral_indicator measurableSet_Ico, MeasureTheory.setIntegral_const]
      simp only [Measure.real, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hc, smul_eq_mul,
        mul_one]
    · simp only [hc, ↓reduceIte]
      have hneg : 0 ≤ -c := by linarith
      rw [MeasureTheory.integral_indicator measurableSet_Ico, MeasureTheory.setIntegral_const]
      simp only [Measure.real, Real.volume_Ico, zero_sub, ENNReal.toReal_ofReal hneg, smul_eq_mul]
      ring
  rw [hdecomp, integral_add hint_g_shift (hint_Δ.const_mul card_ρ),
    integral_sub_right_eq_self g c, integral_const_mul, hint_Δ_val]

/-- Unconditional positive rescaling (`w887255.scale`): holds for **every** `r : ℝ → ℝ` and `0 < ξ`. -/
theorem layerCakeJ_pos_scale (card_ρ : ℝ) (r : ℝ → ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    layerCakeJ card_ρ (fun b => r (b / ξ)) = ξ * layerCakeJ card_ρ r := by
  unfold layerCakeJ
  let g : ℝ → ℝ := fun u => r u - if u < 0 then card_ρ else 0
  have hpoint : (fun b : ℝ => r (b / ξ) - if b < 0 then card_ρ else 0) =
      (fun b : ℝ => g (b / ξ)) := by
    funext b
    dsimp [g]
    have hlt : (b / ξ < 0) ↔ (b < 0) := by
      rw [div_lt_iff₀ hξ, zero_mul]
    simp only [hlt]
  rw [hpoint]
  simpa [abs_of_pos hξ] using Measure.integral_comp_div g ξ

/-- Submodularity of `layerCakeJ` from pointwise submodularity `r_join + r_meet ≤ r₁ + r₂`. -/
theorem layerCakeJ_submodular (card_ρ : ℝ) {r₁ r₂ r_join r_meet : ℝ → ℝ}
    (hint₁ : Integrable (fun b : ℝ => r₁ b - if b < 0 then card_ρ else 0))
    (hint₂ : Integrable (fun b : ℝ => r₂ b - if b < 0 then card_ρ else 0))
    (hint_join : Integrable (fun b : ℝ => r_join b - if b < 0 then card_ρ else 0))
    (hint_meet : Integrable (fun b : ℝ => r_meet b - if b < 0 then card_ρ else 0))
    (hsub : ∀ b : ℝ, r_join b + r_meet b ≤ r₁ b + r₂ b) :
    layerCakeJ card_ρ r_join + layerCakeJ card_ρ r_meet ≤
      layerCakeJ card_ρ r₁ + layerCakeJ card_ρ r₂ := by
  unfold layerCakeJ
  rw [← integral_add hint_join hint_meet, ← integral_add hint₁ hint₂]
  refine integral_mono (hint_join.add hint_meet) (hint₁.add hint₂) fun b => ?_
  have hb := hsub b
  linarith

/-- Two-threshold join identity and joint convexity of `β ↦ layerCakeJ 1 (max step(β₀) step(β₁))`. -/
theorem layerCakeJ_two_threshold_max_and_convex :
    (∀ β₀ β₁ : ℝ,
      layerCakeJ 1
        (fun b => max (if b ≤ β₀ then (1 : ℝ) else 0) (if b ≤ β₁ then (1 : ℝ) else 0)) =
      max β₀ β₁) ∧
    ConvexOn ℝ Set.univ
      (fun β : Fin 2 → ℝ =>
        layerCakeJ 1
          (fun b => max (if b ≤ β 0 then (1 : ℝ) else 0) (if b ≤ β 1 then (1 : ℝ) else 0))) := by
  have hmax_step : ∀ β₀ β₁ : ℝ,
      (fun b : ℝ => max (if b ≤ β₀ then (1 : ℝ) else 0) (if b ≤ β₁ then (1 : ℝ) else 0)) =
      (fun b : ℝ => if b ≤ max β₀ β₁ then (1 : ℝ) else 0) := by
    intro β₀ β₁
    funext b
    by_cases h0 : b ≤ β₀ <;> by_cases h1 : b ≤ β₁
    · have hm : b ≤ max β₀ β₁ := le_max_of_le_left h0
      simp [h0, h1, hm]
    · have hm : b ≤ max β₀ β₁ := le_max_of_le_left h0
      simp [h0, h1, hm]
    · have hm : b ≤ max β₀ β₁ := le_max_of_le_right h1
      simp [h0, h1, hm]
    · have hm : ¬ (b ≤ max β₀ β₁) := by
        rw [le_max_iff]
        push Not
        exact ⟨lt_of_not_ge h0, lt_of_not_ge h1⟩
      simp [h0, h1, hm]
  have heval : ∀ β₀ β₁ : ℝ,
      layerCakeJ 1
        (fun b => max (if b ≤ β₀ then (1 : ℝ) else 0) (if b ≤ β₁ then (1 : ℝ) else 0)) =
      max β₀ β₁ := by
    intro β₀ β₁
    rw [hmax_step β₀ β₁, layerCakeJ_single_threshold]
  refine ⟨heval, ?_⟩
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb _ => ?_⟩
  simp only [heval, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h0 : a * β₁ 0 + b * β₂ 0 ≤ a * max (β₁ 0) (β₁ 1) + b * max (β₂ 0) (β₂ 1) :=
    add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  have h1 : a * β₁ 1 + b * β₂ 1 ≤ a * max (β₁ 0) (β₁ 1) + b * max (β₂ 0) (β₂ 1) :=
    add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
  exact max_le h0 h1

/-- **Theorem SB3 (`layerCakeJ_shift_scale_and_submodular_convexity`):**
Unconditional layer-cake laws for `layerCakeJ card_ρ r = ∫ b, (r b - if b < 0 then card_ρ else 0)`:
1. Exact single-threshold evaluation `= β` and multi-row `diag` evaluation `= ∑ j, β j`;
2. Monotonicity on bounded `[-R, R]` step profiles (`r₁ ≤ r₂ → layerCakeJ card_ρ r₁ ≤ layerCakeJ card_ρ r₂`);
3. Uniform shift (`raise`): `layerCakeJ card_ρ (fun b => r (b - c)) = layerCakeJ card_ρ r + card_ρ * c`;
4. Unconditional positive rescaling (`scale`): `0 < ξ → layerCakeJ card_ρ (fun b => r (b / ξ)) = ξ * layerCakeJ card_ρ r`;
5. Pointwise-to-integral submodularity and 2-threshold `max` convexity. -/
theorem layerCakeJ_shift_scale_and_submodular_convexity :
    (∀ β : ℝ, layerCakeJ 1 (fun b => if b ≤ β then 1 else 0) = β) ∧
    (∀ {n : ℕ} (β : Fin n → ℝ),
      layerCakeJ (n : ℝ) (fun b => ∑ j : Fin n, if b ≤ β j then (1 : ℝ) else 0) =
        ∑ j : Fin n, β j) ∧
    (∀ {card_ρ R : ℝ} {r₁ r₂ : ℝ → ℝ},
      IsBoundedStepProfile card_ρ R r₁ → IsBoundedStepProfile card_ρ R r₂ →
      (∀ b : ℝ, r₁ b ≤ r₂ b) → layerCakeJ card_ρ r₁ ≤ layerCakeJ card_ρ r₂) ∧
    (∀ {card_ρ R : ℝ} {r : ℝ → ℝ},
      IsBoundedStepProfile card_ρ R r → ∀ c : ℝ,
      layerCakeJ card_ρ (fun b => r (b - c)) = layerCakeJ card_ρ r + card_ρ * c) ∧
    (∀ (card_ρ : ℝ) (r : ℝ → ℝ) {ξ : ℝ},
      0 < ξ → layerCakeJ card_ρ (fun b => r (b / ξ)) = ξ * layerCakeJ card_ρ r) ∧
    ConvexOn ℝ Set.univ
      (fun β : Fin 2 → ℝ =>
        layerCakeJ 1
          (fun b => max (if b ≤ β 0 then (1 : ℝ) else 0) (if b ≤ β 1 then (1 : ℝ) else 0))) := by
  refine ⟨layerCakeJ_single_threshold, ?_, ?_, ?_, ?_, layerCakeJ_two_threshold_max_and_convex.2⟩
  · intro n β
    simpa [Fintype.card_fin] using layerCakeJ_diag_sum β
  · intro card_ρ R r₁ r₂ hr₁ hr₂ hle
    exact layerCakeJ_mono card_ρ hr₁.integrable_layerCakeIntegrand
      hr₂.integrable_layerCakeIntegrand hle
  · intro card_ρ R r hr c
    exact layerCakeJ_shift card_ρ hr.integrable_layerCakeIntegrand c
  · intro card_ρ r ξ hξ
    exact layerCakeJ_pos_scale card_ρ r hξ

/-!
## Section 4: Prime-Rank vs Determinant-Valuation Split Lemma (`SB4`)
-/

/-- Normalized mod-`p` matrix rank drop `(B - rank_{𝔽_p}(M mod p)) / B`. -/
noncomputable def modPrimeRankDrop (p : ℕ) {B : ℕ} (M : Matrix (Fin B) (Fin B) ℤ) : ℝ :=
  ((B : ℝ) - (Matrix.rank (M.map (Int.castRingHom (ZMod p))) : ℝ)) / (B : ℝ)

/-- Universal `[0, 1]` bound on the normalized mod-`p` rank drop over any prime `p`. -/
theorem modPrimeRankDrop_mem_Icc (p : ℕ) [Fact p.Prime] {B : ℕ}
    (M : Matrix (Fin B) (Fin B) ℤ) :
    modPrimeRankDrop p M ∈ Set.Icc (0 : ℝ) 1 ∧
      (((B - Matrix.rank (M.map (Int.castRingHom (ZMod p))) : ℕ) : ℝ) / (B : ℝ)) =
        modPrimeRankDrop p M := by
  have hrk_le : Matrix.rank (M.map (Int.castRingHom (ZMod p))) ≤ B :=
    Matrix.rank_le_width _
  have hcast_sub :
      ((B - Matrix.rank (M.map (Int.castRingHom (ZMod p))) : ℕ) : ℝ) =
        (B : ℝ) - (Matrix.rank (M.map (Int.castRingHom (ZMod p))) : ℝ) :=
    Nat.cast_sub hrk_le
  refine ⟨?_, by rw [modPrimeRankDrop, hcast_sub]⟩
  unfold modPrimeRankDrop
  rcases Nat.eq_zero_or_pos B with rfl | hB_pos
  · simp
  · have hB_real : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 hB_pos
    have hrk_real_le : (Matrix.rank (M.map (Int.castRingHom (ZMod p))) : ℝ) ≤ (B : ℝ) :=
      Nat.cast_le.2 hrk_le
    have hrk_real_nonneg : (0 : ℝ) ≤ (Matrix.rank (M.map (Int.castRingHom (ZMod p))) : ℝ) :=
      Nat.cast_nonneg _
    constructor
    · exact div_nonneg (by linarith) hB_real.le
    · exact (div_le_one hB_real).2 (by linarith)

/-- The `B × B` all-`1`s matrix over `ZMod 2`. -/
def allOnesZMod2 (B : ℕ) : Matrix (Fin B) (Fin B) (ZMod 2) :=
  fun _ _ => 1

/-- Every `±1` integer matrix reduces mod `2` to the all-`1`s matrix `allOnesZMod2 B`. -/
lemma map_zmod2_eq_allOnes_of_pm_one {B : ℕ} (M : Matrix (Fin B) (Fin B) ℤ)
    (hpm : ∀ i j : Fin B, M i j = 1 ∨ M i j = -1) :
    M.map (Int.castRingHom (ZMod 2)) = allOnesZMod2 B := by
  have hneg1 : (-1 : ZMod 2) = 1 := by decide
  ext i j
  rcases hpm i j with h1 | hm1
  · simp [allOnesZMod2, Matrix.map_apply, h1]
  · simp [allOnesZMod2, Matrix.map_apply, hm1, hneg1]

/-- Over `ZMod 2`, for `0 < B`, the all-`1`s matrix `allOnesZMod2 B` has exact matrix rank and
row-span `finrank` equal to `1`. -/
lemma rank_allOnesZMod2_eq_one {B : ℕ} (hB : 0 < B) :
    Matrix.rank (allOnesZMod2 B) = 1 ∧
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (allOnesZMod2 B).row)) = 1 := by
  let oneVec : Fin B → ZMod 2 := fun _ => 1
  have hone_ne : oneVec ≠ 0 := by
    intro h0
    have hval : (1 : ZMod 2) = 0 := congr_fun h0 ⟨0, hB⟩
    exact one_ne_zero hval
  have hrange : LinearMap.range (allOnesZMod2 B).mulVecLin =
      Submodule.span (ZMod 2) {oneVec} := by
    ext w
    rw [LinearMap.mem_range, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨∑ j : Fin B, u j, ?_⟩
      ext i
      simp [allOnesZMod2, oneVec, Matrix.mulVec, dotProduct]
    · rintro ⟨c, rfl⟩
      refine ⟨fun j => if j = ⟨0, hB⟩ then c else 0, ?_⟩
      ext i
      simp [allOnesZMod2, oneVec, Matrix.mulVec, dotProduct]
  have hrk : Matrix.rank (allOnesZMod2 B) = 1 := by
    rw [Matrix.rank, hrange, finrank_span_singleton hone_ne]
  refine ⟨hrk, ?_⟩
  rw [← Matrix.rank_eq_finrank_span_row, hrk]

/-- Any `B × B` (`0 < B`) `±1` integer matrix has mod-`2` rank `1` and normalized prime-`2`
subspace rank defect `(B - 1) / B < 1` (hence `* Real.log 2 < Real.log 2`). -/
theorem pm_one_matrix_mod2_rank_drop_lt_one {B : ℕ} (hB : 0 < B)
    (M : Matrix (Fin B) (Fin B) ℤ)
    (hpm : ∀ i j : Fin B, M i j = 1 ∨ M i j = -1) :
    Matrix.rank (M.map (Int.castRingHom (ZMod 2))) = 1 ∧
    Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range (M.map (Int.castRingHom (ZMod 2))).row)) = 1 ∧
    modPrimeRankDrop 2 M = ((B : ℝ) - 1) / (B : ℝ) ∧
    modPrimeRankDrop 2 M < 1 ∧
    modPrimeRankDrop 2 M * Real.log 2 < Real.log 2 := by
  have hmap := map_zmod2_eq_allOnes_of_pm_one M hpm
  have hrk1 := rank_allOnesZMod2_eq_one hB
  have hB_real : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 hB
  have hdrop : modPrimeRankDrop 2 M = ((B : ℝ) - 1) / (B : ℝ) := by
    unfold modPrimeRankDrop
    rw [hmap, hrk1.1, Nat.cast_one]
  have hlt1 : ((B : ℝ) - 1) / (B : ℝ) < 1 :=
    (div_lt_one hB_real).2 (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨by rw [hmap]; exact hrk1.1, by rw [hmap]; exact hrk1.2, hdrop, ?_, ?_⟩
  · rw [hdrop]; exact hlt1
  · simpa only [hdrop, one_mul] using mul_lt_mul_of_pos_right hlt1 hlog2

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

lemma hadamard8_entries_pm_one :
    ∀ i j : Fin 8, hadamard8 i j = 1 ∨ hadamard8 i j = -1 := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hadamard8]

lemma hadamard8_det_eq : hadamard8.det = 4096 := by
  dsimp only [hadamard8]
  eval_det

/-- Recursive `2^m × 2^m` Sylvester Hadamard tower `H_{m+1} = [[H_m, H_m], [H_m, -H_m]]`. -/
def sylvesterHadamard : (m : ℕ) → Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ
  | 0 => fun _ _ => 1
  | m + 1 =>
      let H := sylvesterHadamard m
      (Matrix.fromBlocks H H H (-H)).reindex (finDoubleEquiv m) (finDoubleEquiv m)

lemma sylvesterHadamard_entries_pm_one (m : ℕ) :
    ∀ i j : Fin (2 ^ m), sylvesterHadamard m i j = 1 ∨ sylvesterHadamard m i j = -1 := by
  induction m with
  | zero =>
    intro _ _
    exact Or.inl rfl
  | succ m ih =>
    intro i j
    simp only [sylvesterHadamard, Matrix.reindex_apply, Matrix.submatrix_apply]
    cases (finDoubleEquiv m).symm i with
    | inl a =>
      cases (finDoubleEquiv m).symm j with
      | inl b => dsimp [Matrix.fromBlocks]; exact ih a b
      | inr b => dsimp [Matrix.fromBlocks]; exact ih a b
    | inr a =>
      cases (finDoubleEquiv m).symm j with
      | inl b => dsimp [Matrix.fromBlocks]; exact ih a b
      | inr b =>
        dsimp [Matrix.fromBlocks]
        rcases ih a b with h | h
        · right; rw [h]
        · left; rw [h]; norm_num

lemma sylvesterHadamard_mul_transpose (m : ℕ) :
    sylvesterHadamard m * (sylvesterHadamard m)ᵀ =
      ((2 : ℤ) ^ m) • (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℤ) := by
  induction m with
  | zero =>
    decide
  | succ m ih =>
    let H := sylvesterHadamard m
    let B : Matrix (Fin (2 ^ m) ⊕ Fin (2 ^ m)) (Fin (2 ^ m) ⊕ Fin (2 ^ m)) ℤ :=
      Matrix.fromBlocks H H H (-H)
    let e := finDoubleEquiv m
    have hrow : ∀ a b : Fin (2 ^ m),
        (∑ c : Fin (2 ^ m), H a c * H b c) = if a = b then (2 : ℤ) ^ m else 0 := by
      intro a b
      have h := congr_fun (congr_fun ih a) b
      simpa [H, Matrix.mul_apply, Matrix.one_apply] using h
    have hB : B * Bᵀ = ((2 : ℤ) ^ (m + 1)) • 1 := by
      ext x y
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      cases x with
      | inl a =>
        cases y with
        | inl b =>
          simp only [B, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.transpose_apply, hrow a b, Matrix.smul_apply, Matrix.one_apply,
            Sum.inl.injEq, smul_eq_mul, pow_succ]
          split_ifs <;> ring
        | inr b =>
          have hne : (Sum.inl a : Fin (2 ^ m) ⊕ Fin (2 ^ m)) ≠ Sum.inr b := Sum.inl_ne_inr
          simp only [B, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply,
            Matrix.transpose_apply, mul_neg, Finset.sum_neg_distrib,
            Matrix.smul_apply, Matrix.one_apply, hne, ↓reduceIte, smul_zero]
          ring
      | inr a =>
        cases y with
        | inl b =>
          have hne : (Sum.inr a : Fin (2 ^ m) ⊕ Fin (2 ^ m)) ≠ Sum.inl b := Sum.inr_ne_inl
          simp only [B, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply,
            Matrix.transpose_apply, neg_mul, Finset.sum_neg_distrib,
            Matrix.smul_apply, Matrix.one_apply, hne, ↓reduceIte, smul_zero]
          ring
        | inr b =>
          simp only [B, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
            Matrix.neg_apply, Matrix.transpose_apply, neg_mul_neg, hrow a b,
            Matrix.smul_apply, Matrix.one_apply, Sum.inr.injEq, smul_eq_mul, pow_succ]
          split_ifs <;> ring
    ext i j
    change ((B.reindex e e) * (B.reindex e e)ᵀ) i j =
      (((2 : ℤ) ^ (m + 1)) • (1 : Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℤ)) i j
    rw [Matrix.mul_apply]
    have hsum :
        (∑ k : Fin (2 ^ (m + 1)), B (e.symm i) (e.symm k) * B (e.symm j) (e.symm k)) =
          (B * Bᵀ) (e.symm i) (e.symm j) := by
      rw [Matrix.mul_apply]
      exact e.symm.sum_comp fun z => B (e.symm i) z * Bᵀ z (e.symm j)
    simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq] using
      hsum.trans (congr_fun (congr_fun hB (e.symm i)) (e.symm j))

lemma sylvesterHadamard_det_natAbs_and_padicVal (m : ℕ) :
    (sylvesterHadamard (m + 1)).det.natAbs = 2 ^ ((m + 1) * 2 ^ m) ∧
    padicValNat 2 (sylvesterHadamard (m + 1)).det.natAbs = (m + 1) * 2 ^ m := by
  have hdet_mul := congr_arg Matrix.det (sylvesterHadamard_mul_transpose (m + 1))
  rw [Matrix.det_mul, Matrix.det_transpose, ← sq,
    Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← pow_mul] at hdet_mul
  have hnat_sq : ((sylvesterHadamard (m + 1)).det.natAbs) ^ 2 =
      (2 ^ ((m + 1) * 2 ^ m)) ^ 2 := by
    have habs := congr_arg Int.natAbs hdet_mul
    rw [Int.natAbs_pow, Int.natAbs_pow] at habs
    change ((sylvesterHadamard (m + 1)).det.natAbs) ^ 2 =
      2 ^ ((m + 1) * 2 ^ (m + 1)) at habs
    have hexp : (m + 1) * 2 ^ (m + 1) = ((m + 1) * 2 ^ m) * 2 := by
      rw [Nat.pow_succ]; ring
    rw [hexp, pow_mul] at habs
    exact habs
  have hnat : (sylvesterHadamard (m + 1)).det.natAbs = 2 ^ ((m + 1) * 2 ^ m) := by
    set A : ℕ := (sylvesterHadamard (m + 1)).det.natAbs
    set B : ℕ := 2 ^ ((m + 1) * 2 ^ m)
    have hreal : (A : ℝ) ^ 2 = (B : ℝ) ^ 2 := by exact_mod_cast hnat_sq
    have hA : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg _
    have hB : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (Nat.pow_pos (by norm_num))
    have hfac : ((A : ℝ) - (B : ℝ)) * ((A : ℝ) + (B : ℝ)) = 0 := by linear_combination hreal
    rcases mul_eq_zero.1 hfac with h1 | h2
    · exact Nat.cast_injective (R := ℝ) (sub_eq_zero.1 h1)
    · exfalso; linarith
  refine ⟨hnat, ?_⟩
  rw [hnat]
  exact padicValNat_base_pow (by norm_num : 1 < 2) ((m + 1) * 2 ^ m)

/-- **Theorem SB4 (`prime_rank_drop_vs_det_valuation_split`):**
1. Over **every** prime `p` (`[Fact p.Prime]`) and integer matrix `M : Matrix (Fin B) (Fin B) ℤ`,
   the normalized mod-`p` subspace rank drop `modPrimeRankDrop p M` lies in `[0, 1]`.
2. Specifically on `hadamard8` (`B = 8`), `hadamard8 mod 2` has exact matrix rank and row-span
   `finrank` equal to `1`, so `modPrimeRankDrop 2 hadamard8 = 7 / 8 < 1` and
   `modPrimeRankDrop 2 hadamard8 * log 2 < log 2`, whereas `padicValNat 2 hadamard8.det.natAbs = 12`
   gives normalized `2`-adic determinant valuation `12 / 8 = 3 / 2 > 1` (`(3 / 2) * log 2 > log 2`).
3. Across the entire `2 ^ (m + 1)` Sylvester Hadamard tower (`m : ℕ`), `modPrimeRankDrop 2`
   remains strictly `< 1` (`= (2 ^ (m + 1) - 1) / 2 ^ (m + 1)`), while the normalized `2`-adic
   determinant valuation equals `(m + 1) / 2`, growing unboundedly as `m → ∞` (`O(B log B)` total
   `2`-adic valuation vs `≤ B` subspace rank reduction). -/
theorem prime_rank_drop_vs_det_valuation_split :
    (∀ (p : ℕ) [Fact p.Prime] {B : ℕ} (M : Matrix (Fin B) (Fin B) ℤ),
      modPrimeRankDrop p M ∈ Set.Icc (0 : ℝ) 1) ∧
    (Matrix.rank (hadamard8.map (Int.castRingHom (ZMod 2))) = 1 ∧
     Module.finrank (ZMod 2)
       (Submodule.span (ZMod 2) (Set.range (hadamard8.map (Int.castRingHom (ZMod 2))).row)) = 1 ∧
     modPrimeRankDrop 2 hadamard8 = 7 / 8 ∧
     modPrimeRankDrop 2 hadamard8 * Real.log 2 < Real.log 2 ∧
     padicValNat 2 hadamard8.det.natAbs = 12 ∧
     1 < (padicValNat 2 hadamard8.det.natAbs : ℝ) / 8 ∧
     Real.log 2 < ((padicValNat 2 hadamard8.det.natAbs : ℝ) / 8) * Real.log 2) ∧
    (∀ m : ℕ,
      modPrimeRankDrop 2 (sylvesterHadamard (m + 1)) =
        ((2 : ℝ) ^ (m + 1) - 1) / (2 : ℝ) ^ (m + 1) ∧
      modPrimeRankDrop 2 (sylvesterHadamard (m + 1)) < 1 ∧
      (padicValNat 2 (sylvesterHadamard (m + 1)).det.natAbs : ℝ) / (2 : ℝ) ^ (m + 1) =
        ((m : ℝ) + 1) / 2) := by
  refine ⟨fun p _ _ M => (modPrimeRankDrop_mem_Icc p M).1, ?_, ?_⟩
  · have h8 := pm_one_matrix_mod2_rank_drop_lt_one (by norm_num : 0 < 8)
      hadamard8 hadamard8_entries_pm_one
    have hdrop78 : modPrimeRankDrop 2 hadamard8 = 7 / 8 := by
      rw [h8.2.2.1]; norm_num
    have hpadic12 : padicValNat 2 hadamard8.det.natAbs = 12 := by
      rw [hadamard8_det_eq]
      change padicValNat 2 (2 ^ 12) = 12
      exact padicValNat_base_pow (by norm_num : 1 < 2) 12
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hgt1 : (1 : ℝ) < (padicValNat 2 hadamard8.det.natAbs : ℝ) / 8 := by
      rw [hpadic12]; norm_num
    refine ⟨h8.1, h8.2.1, hdrop78, h8.2.2.2.2, hpadic12, hgt1, ?_⟩
    simpa only [one_mul] using mul_lt_mul_of_pos_right hgt1 hlog2
  · intro m
    have hpos : 0 < 2 ^ (m + 1) := Nat.pow_pos (by norm_num)
    have hpm := pm_one_matrix_mod2_rank_drop_lt_one hpos
      (sylvesterHadamard (m + 1)) (sylvesterHadamard_entries_pm_one (m + 1))
    have hval := (sylvesterHadamard_det_natAbs_and_padicVal m).2
    have hdrop_eq :
        modPrimeRankDrop 2 (sylvesterHadamard (m + 1)) =
          ((2 : ℝ) ^ (m + 1) - 1) / (2 : ℝ) ^ (m + 1) := by
      simpa [Nat.cast_pow] using hpm.2.2.1
    refine ⟨hdrop_eq, hpm.2.2.2.1, ?_⟩
    rw [hval]
    have h2m_ne : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m (two_ne_zero : (2 : ℝ) ≠ 0)
    push_cast
    rw [pow_succ', div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]
    calc ((m : ℝ) + 1) * (2 : ℝ) ^ m * (((2 : ℝ) ^ m)⁻¹ * 2⁻¹)
        = ((2 : ℝ) ^ m * ((2 : ℝ) ^ m)⁻¹) * (((m : ℝ) + 1) * 2⁻¹) := by ring
      _ = 1 * (((m : ℝ) + 1) * 2⁻¹) := by rw [mul_inv_cancel₀ h2m_ne]
      _ = ((m : ℝ) + 1) * 2⁻¹ := one_mul _

end ShtarkiLimitAndSylvesterBridge

/-!
## Axiom Audit (`#print axioms` on Main Theorems SB1–SB4)
-/

#print axioms ShtarkiLimitAndSylvesterBridge.continuous_sinkhornEntropy
#print axioms ShtarkiLimitAndSylvesterBridge.isCompact_sinkhornFeasibleSet
#print axioms ShtarkiLimitAndSylvesterBridge.isCompact_sinkhornFeasibleSet_fin
#print axioms ShtarkiLimitAndSylvesterBridge.atTop_approximate_star_compact_limit
#print axioms ShtarkiLimitAndSylvesterBridge.atTop_limit_preserves_convex_mono_scale_pair
#print axioms ShtarkiLimitAndSylvesterBridge.doubleSub_preserves_rank_lattice_and_metric
#print axioms ShtarkiLimitAndSylvesterBridge.dyadic_tower_rank_dense_in_unit_interval
#print axioms ShtarkiLimitAndSylvesterBridge.stage1B_irrational_rank_approximated_in_dyadic_tower
#print axioms ShtarkiLimitAndSylvesterBridge.layerCakeJ_single_threshold
#print axioms ShtarkiLimitAndSylvesterBridge.layerCakeJ_diag_sum
#print axioms ShtarkiLimitAndSylvesterBridge.layerCakeJ_mono
#print axioms ShtarkiLimitAndSylvesterBridge.layerCakeJ_shift
#print axioms ShtarkiLimitAndSylvesterBridge.layerCakeJ_pos_scale
#print axioms ShtarkiLimitAndSylvesterBridge.layerCakeJ_submodular
#print axioms ShtarkiLimitAndSylvesterBridge.layerCakeJ_two_threshold_max_and_convex
#print axioms ShtarkiLimitAndSylvesterBridge.layerCakeJ_shift_scale_and_submodular_convexity
#print axioms ShtarkiLimitAndSylvesterBridge.modPrimeRankDrop_mem_Icc
#print axioms ShtarkiLimitAndSylvesterBridge.pm_one_matrix_mod2_rank_drop_lt_one
#print axioms ShtarkiLimitAndSylvesterBridge.prime_rank_drop_vs_det_valuation_split
