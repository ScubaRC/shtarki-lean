import Mathlib

/-!
# ShtarkiSylvesterFunctor.lean — Box 6 → Box 7 Sylvester `pp`-Module & Localization Functor

Standalone, clean-room, zero-`sorry`, zero-warning `Lean 4.34.1` formalization de-obfuscating
MIT's `Box 6 → Box 7` Sylvester continuous-module and decoupled prime-localization spine
(`P/M56010.lean`, `P/M64373.lean`, `P/M60130.lean`, `P/M23512.lean`, `P/M82246.lean`,
`P/M59794.lean`, `P/M27266.lean`, `P/M67195.lean`, `P/M01327.lean`):

1. **Section 1 (`SF1`) — Universal Sylvester `pp`-Generic Filtered Module (`P/M56010`):**
   - Formalizes `sylvesterMatAction` (`v089970`), `SylvesterLevelMatrix` (`w216235`),
     `SylvesterPPSolution U a k y` (`w356741`), the universal countable-presentation product-quotient
     space `SylvesterUniversalSpace R T` (`v893965`), `sylvesterLevelSupport` (`v746011`), and the
     monotone filtration `sylvesterFiltration R t` (`w614450`).
   - Proves `sylvesterFiltration_mono` (`w454267`), `sylvesterFiltration_top` (`w166692`),
     `sylvester_pp_solution_of_retraction` (`w083229`), and the **universal constructive `pp`-generic
     existence theorem `sylvester_universal_pp_solution`** (`w278811`) over **every** `CommRing R`
     (`ℤ`, `ℚ`, `ZMod p`, `AlgebraicClosure (ZMod p)`) with **zero ultrafilters and zero Zorn**.

2. **Section 2 (`SF2`) — True Infinite-Rank Continuous-Dimension Module (`dyadicContinuousModule K`):**
   - Upgrades `ShtarkiWaist.finDimContinuousModule K` from discrete integer ranks to a true
     infinite-rank continuous-dimension modular subspace system over **every** `Field K` via
     cylindrical subspaces `DyadicSub K ι` of Cantor functions `ι × (ℕ → Bool) → K` stabilized across
     the isometric block-doubling tower `K^{2^m} ↪ K^{2^{m+1}}` (`U ↦ U × U`).
   - Proves well-definedness of `dyadicRank` across all doubling levels, `0 ≤ rk ≤ 1` on `Unit`,
     `rk ⊥ = 0`, `rk ⊤ = 1`, monotonicity, the **exact modular rank law**
     `rk (U ⊔ V) + rk (U ⊓ V) = rk U + rk V`, direct-sum additivity, matrix pushforward/pullback
     Galois adjunction, continuous rank-nullity, and **exact dyadic continuum density**: inside the
     single fixed module `dyadicContinuousModule K`, every dyadic rational `k / 2^m` (`k ≤ 2^m`) is
     achieved simultaneously, approximating every `α ∈ [0, 1]` within `2^{-m}` over both `ℚ` and
     `AlgebraicClosure (ZMod p)`.
   - **Scope Note (Dense Dyadic `[0, 1] ∩ ℤ[1/2]` vs Metric Completion `[0, 1]`):**
     `dyadicContinuousModule K` is the uncompleted infinite-rank direct-limit continuous module
     whose `Unit`-fiber rank spectrum is `[0, 1] ∩ ℤ[1/2]` (dense in `[0, 1]`), directly inhabiting
     `ShtarkiWaist.ShtarkiContinuousModule K`. MIT's `w322504 K` (`P/M96269.lean`,
     `P/M54380.w507421`) further takes the metric/order completion under
     `d(U, V) = rk(U ⊔ V) - rk(U ⊓ V)` to `[0, 1]` so irrational Gaussian tail ranks `Φ(-b/σ)`
     (`w228818`) exist directly inside `M.Sub Unit`.

3. **Section 3 (`SF3`) — Layer-Cake Threshold Representation & Scale Covariance (`P/M59794`):**
   - Proves bounded antitone profile integrability, exact positive time-dilation scale covariance
     `∫ b, (r (b / ξ) - if b < 0 then ρ_card else 0) = ξ * ∫ b, (r b - if b < 0 then ρ_card else 0)`
     for all `ξ > 0`, the exact fundamental single-threshold relation
     `∫ b, ((if b ≤ β then 1 else 0) - (if b < 0 then 1 else 0)) = β` for all `β : ℝ`,
     multi-row diagonal evaluation `J(diag(x, β)) = ∑_j β_j` (`v930599`), and the `P/M59794.w378135`
     asymptotic scale-squeeze layer-cake identity (`sylvester_layerCake_from_scale_sandwich`).

4. **Section 4 (`SF4`) — Decoupled Prime Localization, `star` → `NoPositiveCycle` & Good-Prime Weld
   (`P/M67195.w793857`):**
   - Formalizes `ShtarkiLocalizedSystem` pairing an Archimedean continuous module `M_Q` and rank
     functional `J` with an independent prime family `Δ` and decoupled `AlgebraicClosure (ZMod p)`
     residue modules preserving step-generator ranks and binary joins (`red_step_sup`, `w793857`).
   - Proves:
     (a) `0 ≤ defect_ℓ(s) := J(s) - Δ_ℓ(s)` at every prime `ℓ`,
     (b) `ε → 0⁺` closure (`∑_{ℓ ∈ P} log ℓ * defect_ℓ(s) ≤ sinkhornEntropy s.v w`), compact
         extraction of exact `ε = 0` Sinkhorn subgradient witnesses, and `NoPositiveCycle` around
         any closed threshold cycle,
     (c) exact Chebyshev pigeonhole good-prime selection
         `defect_p(s) ≤ sinkhornEntropy s.v w / (∑_{ℓ ∈ P_good} log ℓ)`, and
     (d) constructive non-vacuity and explicit Wall #12 Mersenne-`31` / prime-slope decoupling split
         showing immunity to naive `(U ∩ ℤ^B) mod P` join collapse.
-/

set_option autoImplicit false

open scoped BigOperators Matrix Topology
open MeasureTheory Filter Set

namespace ShtarkiSylvesterFunctor

/-!
## Section 1 (`SF1`): Universal Sylvester `pp`-Generic Filtered Module (`P/M56010`)
-/

/-- Linear action of an `R`-matrix `t : Matrix κ ι R` on module tuples `ι → W`
    (clean-room `v089970` in `P/M64373.lean:13-17`). -/
def sylvesterMatAction {R : Type} [CommRing R] (W : Type) [AddCommGroup W] [Module R W]
    {ι κ : Type} [Fintype ι] (t : Matrix κ ι R) : (ι → W) →ₗ[R] (κ → W) where
  toFun x k := ∑ i, t k i • x i
  map_add' x y := by ext k; simp [Finset.sum_add_distrib]
  map_smul' c x := by ext k; simp [Finset.smul_sum, smul_comm c]

@[simp]
lemma sylvesterMatAction_apply {R : Type} [CommRing R] (W : Type) [AddCommGroup W] [Module R W]
    {ι κ : Type} [Fintype ι] (t : Matrix κ ι R) (x : ι → W) (k : κ) :
    sylvesterMatAction W t x k = ∑ i, t k i • x i :=
  rfl

lemma sylvesterMatAction_mul {R : Type} [CommRing R] (W : Type) [AddCommGroup W] [Module R W]
    {ι κ μ : Type} [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    sylvesterMatAction W (s * t) = (sylvesterMatAction W s).comp (sylvesterMatAction W t) := by
  ext x m
  simp only [sylvesterMatAction_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum,
    mul_smul, LinearMap.comp_apply]
  exact Finset.sum_comm

/-- Filtration-level compatibility on a transition matrix `θ : Matrix ν' ν R`:
    `θ j' j ≠ 0 → a j ≤ a' j'` (clean-room `w216235` in `P/M56010.lean:13-14`). -/
def SylvesterLevelMatrix {R T : Type} [Zero R] [Preorder T] {ν ν' : Type}
    (a' : ν' → T) (a : ν → T) (θ : Matrix ν' ν R) : Prop :=
  ∀ j' j, θ j' j ≠ 0 → a j ≤ a' j'

/-- Universal positive-primitive (`pp`) generic filtered solution predicate for `k *ᵥ y = 0`
    with filtration levels `y j ∈ U (a j)` (clean-room `w356741` in `P/M56010.lean:16-24`).
    Any linear relation `s *ᵥ z = c *ᵥ y` against any filtered tuple `z j' ∈ U (a' j')` lifts to a
    purely ring-theoretic matrix factorization `s * θ = c + l * k` with `SylvesterLevelMatrix a' a θ`. -/
structure SylvesterPPSolution {R T W : Type} [CommRing R] [Preorder T]
    [AddCommGroup W] [Module R W] (U : T → Submodule R W)
    {ν μ : Type} [Fintype ν] [Fintype μ]
    (a : ν → T) (k : Matrix μ ν R) (y : ν → W) : Prop where
  mem : ∀ j, y j ∈ U (a j)
  ker : sylvesterMatAction W k y = 0
  lift : ∀ {ν' : Type} [Fintype ν'] (a' : ν' → T) (z : ν' → W),
    (∀ j', z j' ∈ U (a' j')) →
    ∃ θ : Matrix ν' ν R, SylvesterLevelMatrix a' a θ ∧
      ∀ {σ : Type} (s : Matrix σ ν' R) (c : Matrix σ ν R),
        sylvesterMatAction W s z = sylvesterMatAction W c y →
        ∃ l : Matrix σ μ R, s * θ = c + l * k

/-- Universal product-quotient `R`-module over all countable filtered presentations
    `(ℕ → T) × Submodule R (ℕ → R)` (clean-room `v893965 R T` in `P/M56010.lean:26`). -/
abbrev SylvesterUniversalSpace (R T : Type) [CommRing R] : Type :=
  ∀ x : (ℕ → T) × Submodule R (ℕ → R), (ℕ → R) ⧸ x.2

/-- Coordinate submodule of `ν → R` supported on indices `n` with `a n ≤ t`
    (clean-room `v746011` in `P/M56010.lean:28-33`). -/
def sylvesterLevelSupport (R : Type) [CommRing R] {T ν : Type} [Preorder T]
    (a : ν → T) (t : T) : Submodule R (ν → R) where
  carrier := {u : ν → R | ∀ n, ¬ a n ≤ t → u n = 0}
  add_mem' hu hv n h := by simp [hu n h, hv n h]
  zero_mem' _ _ := rfl
  smul_mem' c _ hu n h := by simp [hu n h]

/-- Universal monotone `T`-indexed filtration on `SylvesterUniversalSpace R T`
    (clean-room `w614450 R t` in `P/M56010.lean:35`). -/
def sylvesterFiltration (R : Type) [CommRing R] {T : Type} [Preorder T] (t : T) :
    Submodule R (SylvesterUniversalSpace R T) :=
  Submodule.pi Set.univ fun x => (sylvesterLevelSupport R x.1 t).map x.2.mkQ

/-- Coordinatewise membership characterization for `sylvesterFiltration R t` (`w672751`). -/
theorem mem_sylvesterFiltration_iff {R T : Type} [CommRing R] [Preorder T]
    {t : T} {w : SylvesterUniversalSpace R T} :
    w ∈ sylvesterFiltration R t ↔
      ∀ x : (ℕ → T) × Submodule R (ℕ → R),
        ∃ u ∈ sylvesterLevelSupport R x.1 t, x.2.mkQ u = w x := by
  simp [sylvesterFiltration, Submodule.mem_pi]

/-- Monotonicity of `t ↦ sylvesterFiltration R t` (`w454267` in `P/M56010.lean:40-44`). -/
theorem sylvesterFiltration_mono (R T : Type) [CommRing R] [Preorder T] :
    Monotone (sylvesterFiltration R : T → Submodule R (SylvesterUniversalSpace R T)) := by
  intro t t' htt' w hw
  refine mem_sylvesterFiltration_iff.2 fun x => ?_
  obtain ⟨u, hu, heq⟩ := mem_sylvesterFiltration_iff.1 hw x
  exact ⟨u, fun n hn => hu n (fun h_le => hn (h_le.trans htt')), heq⟩

/-- Top saturation `sylvesterFiltration R ⊤ = ⊤` when `[OrderTop T]` (`w166692`, `P/M56010:45-48`). -/
theorem sylvesterFiltration_top (R T : Type) [CommRing R] [Preorder T] [OrderTop T] :
    sylvesterFiltration R (⊤ : T) = ⊤ := by
  refine eq_top_iff.2 fun w _ => mem_sylvesterFiltration_iff.2 fun x => ?_
  obtain ⟨u, hu⟩ := x.2.mkQ_surjective (w x)
  exact ⟨u, fun _ h => absurd le_top h, hu⟩

/-- Retraction criterion for `SylvesterPPSolution`: any filtered retraction
    `φ : W →ₗ[R] (ν → R) ⧸ range(k.vecMulLinear)` sending `y j ↦ [e_j]` certifies universal
    `pp`-formula lifting (`w083229` in `P/M56010.lean:49-78`). -/
theorem sylvester_pp_solution_of_retraction
    {R T W : Type} [CommRing R] [Preorder T] [AddCommGroup W] [Module R W]
    {U : T → Submodule R W}
    {ν μ : Type} [Fintype ν] [Fintype μ] [DecidableEq ν]
    {a : ν → T} {k : Matrix μ ν R} {y : ν → W}
    (hy : ∀ j, y j ∈ U (a j))
    (hk : sylvesterMatAction W k y = 0)
    (φ : W →ₗ[R] (ν → R) ⧸ LinearMap.range k.vecMulLinear)
    (hφ : ∀ j, φ (y j) = Submodule.mkQ _ (Pi.single j 1))
    (hU : ∀ t, ∀ w ∈ U t, ∃ u ∈ sylvesterLevelSupport R a t, Submodule.mkQ _ u = φ w) :
    SylvesterPPSolution U a k y := by
  refine ⟨hy, hk, fun a' z hz => ?_⟩
  choose u hu hu_eq using fun j' => hU (a' j') (z j') (hz j')
  refine ⟨Matrix.of u, fun j' j hne => by_contra fun hn => hne (hu j' j hn),
    fun s c hrel => ?_⟩
  have hrow : ∀ i, (s * Matrix.of u) i - c i ∈ LinearMap.range k.vecMulLinear := by
    intro i
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
    have h1 : (s * Matrix.of u) i = ∑ j', s i j' • u j' := by
      funext j
      simp [Matrix.mul_apply, Finset.sum_apply]
    have h2 : c i = ∑ j, c i j • Pi.single j (1 : R) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    have h3 := congrArg φ (congrFun hrel i)
    simp only [sylvesterMatAction_apply, map_sum, map_smul] at h3
    change Submodule.mkQ _ ((s * Matrix.of u) i) = Submodule.mkQ _ (c i)
    rw [h1, h2, map_sum, map_sum]
    simp only [map_smul, hu_eq, ← hφ]
    exact h3
  choose l hl using fun i => LinearMap.mem_range.1 (hrow i)
  refine ⟨l, ?_⟩
  ext i j
  have h_ij := congrFun (hl i) j
  simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Pi.sub_apply] at h_ij
  rw [Matrix.add_apply, ← sub_eq_iff_eq_add', ← h_ij]
  rfl

/-- **Theorem SF1 (`sylvester_universal_pp_solution` — Clean-Room `P/M56010.w278811`):**
    Over **every** commutative ring `R` (`ℤ`, `ℚ`, `ZMod p`, `AlgebraicClosure (ZMod p)`) and
    preordered top-bounded index type `T`, `(SylvesterUniversalSpace R T, sylvesterFiltration R)`
    contains a universal `pp`-generic solution `y` for **every** finite matrix system `(a, k)` —
    proved purely constructively in module theory with **zero ultrafilters and zero Zorn's Lemma**. -/
theorem sylvester_universal_pp_solution
    (R T : Type) [CommRing R] [Preorder T] [OrderTop T]
    {ν μ : Type} [Fintype ν] [Fintype μ]
    (a : ν → T) (k : Matrix μ ν R) :
    ∃ y : ν → SylvesterUniversalSpace R T,
      SylvesterPPSolution (sylvesterFiltration R) a k y := by
  classical
  let e : ν → ℕ := fun j => (Fintype.equivFin ν j : ℕ)
  have he : Function.Injective e := Fin.val_injective.comp (Fintype.equivFin ν).injective
  let Q : Submodule R (ν → R) := LinearMap.range k.vecMulLinear
  let P : (ℕ → R) →ₗ[R] (ν → R) := LinearMap.funLeft R R e
  let x0 : (ℕ → T) × Submodule R (ℕ → R) := (Function.extend e a (fun _ => ⊤), Q.comap P)
  have hA : ∀ j : ν, x0.1 (e j) = a j := fun j => he.extend_apply a (fun _ => ⊤) j
  let q : ν → (ℕ → R) ⧸ x0.2 := fun j => x0.2.mkQ (Pi.single (e j) 1)
  have hq : ∀ j : ν, P (Pi.single (e j) 1) = Pi.single j 1 := by
    intro j
    funext i
    simp [P, LinearMap.funLeft_apply, Pi.single_apply, he.eq_iff]
  refine ⟨fun j => Pi.single x0 (q j),
    sylvester_pp_solution_of_retraction
      (hy := fun j => ?_)
      (hk := ?_)
      (φ := (x0.2.mapQ Q P le_rfl).comp (LinearMap.proj x0))
      (hφ := fun j => ?_)
      (hU := fun t w hw => ?_)⟩
  · refine mem_sylvesterFiltration_iff.2 fun x => ?_
    rcases eq_or_ne x x0 with rfl | hne
    · refine ⟨Pi.single (e j) 1, fun n hn => Pi.single_eq_of_ne ?_ _, by simp [q]⟩
      rintro rfl
      exact hn (hA j).le
    · exact ⟨0, zero_mem _, by simp [Pi.single_eq_of_ne hne]⟩
  · funext m
    have hs : ∑ j, k m j • q j = 0 := by
      have hmk : ∑ j, k m j • q j = x0.2.mkQ (∑ j, k m j • Pi.single (e j) 1) := by
        simp [q, map_sum, map_smul]
      rw [hmk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨Pi.single m 1, ?_⟩
      rw [map_sum]
      simp only [map_smul, hq]
      funext i
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.single_apply]
    funext x
    rcases eq_or_ne x x0 with rfl | hne
    · simpa [sylvesterMatAction_apply, Finset.sum_apply] using hs
    · simp [sylvesterMatAction_apply, Finset.sum_apply, Pi.single_eq_of_ne hne]
  · simp [q, Submodule.mapQ_apply, hq]
  · obtain ⟨v, hv_supp, hvw⟩ := mem_sylvesterFiltration_iff.1 hw x0
    refine ⟨P v, fun j hn => hv_supp (e j) (by rwa [hA]), ?_⟩
    rw [LinearMap.comp_apply, LinearMap.proj_apply, ← hvw]
    rfl

/-- Explicit instantiations of `sylvester_universal_pp_solution` across all four arithmetic base
    rings used in Shtarki (`ℤ`, `ℚ`, `ZMod p`, and `AlgebraicClosure (ZMod p)`). -/
theorem sylvester_universal_pp_over_Z_Q_Fp_Fpbar
    (T : Type) [Preorder T] [OrderTop T] (p : ℕ) [Fact p.Prime]
    {ν μ : Type} [Fintype ν] [Fintype μ] (a : ν → T)
    (kZ : Matrix μ ν ℤ) (kQ : Matrix μ ν ℚ)
    (kFp : Matrix μ ν (ZMod p)) (kFpbar : Matrix μ ν (AlgebraicClosure (ZMod p))) :
    (∃ yZ, SylvesterPPSolution (sylvesterFiltration ℤ) a kZ yZ) ∧
    (∃ yQ, SylvesterPPSolution (sylvesterFiltration ℚ) a kQ yQ) ∧
    (∃ yFp, SylvesterPPSolution (sylvesterFiltration (ZMod p)) a kFp yFp) ∧
    (∃ yFpbar, SylvesterPPSolution (sylvesterFiltration (AlgebraicClosure (ZMod p))) a kFpbar yFpbar) :=
  ⟨sylvester_universal_pp_solution ℤ T a kZ,
   sylvester_universal_pp_solution ℚ T a kQ,
   sylvester_universal_pp_solution (ZMod p) T a kFp,
   sylvester_universal_pp_solution (AlgebraicClosure (ZMod p)) T a kFpbar⟩

/-!
## Section 2 (`SF2`): True Infinite-Rank Continuous-Dimension Module (`dyadicContinuousModule K`)
-/

/-- Clean-room continuous-dimension modular subspace system over a field `K`
    (`w322504 K` in `P/M96269.lean`, matching `ShtarkiWaist.ShtarkiContinuousModule K` 16/16).
    **Scope Note:** Below, `dyadicContinuousModule K` constructively inhabits this structure with
    exact dense dyadic `Unit`-rank spectrum `[0, 1] ∩ ℤ[1/2]`, whereas MIT's `w322504 K`
    (`P/M96269`, `P/M54380.w507421`) additionally imposes metric/order completeness under
    `d(U, V) = rk(U ⊔ V) - rk(U ⊓ V)` so the `Unit`-rank spectrum closes from `[0, 1] ∩ ℤ[1/2]`
    to all of `[0, 1]` (hosting irrational Gaussian tail filtrations `Φ(-b/σ)` in `M.Sub Unit`). -/
structure ShtarkiContinuousModule (K : Type) [Field K] where
  Sub : Type → Type
  [instLattice : ∀ ι, Lattice (Sub ι)]
  [instBoundedOrder : ∀ ι, BoundedOrder (Sub ι)]
  directSum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], Sub ι → Sub κ → Sub (ι ⊕ κ)
  map : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], Matrix κ ι K → Sub ι → Sub κ
  comap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], Matrix κ ι K → Sub κ → Sub ι
  ker : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], Matrix κ ι K → Sub ι → Sub ι
  map_le_iff_le_comap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (S : Sub ι) (T : Sub κ), map t S ≤ T ↔ S ≤ comap t T
  ker_eq : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (S : Sub ι),
    ker t S = S ⊓ comap t ⊥
  rk : ∀ {ι : Type} [Fintype ι], Sub ι → ℝ
  rk_nonneg : ∀ {ι : Type} [Fintype ι] (S : Sub ι), 0 ≤ rk S
  rk_bot : ∀ {ι : Type} [Fintype ι], rk (⊥ : Sub ι) = 0
  rk_unit_top : rk (⊤ : Sub Unit) = 1
  rk_mono : ∀ {ι : Type} [Fintype ι] {S T : Sub ι}, S ≤ T → rk S ≤ rk T
  rk_modular : ∀ {ι : Type} [Fintype ι] (S T : Sub ι),
    rk (S ⊔ T) + rk (S ⊓ T) = rk S + rk T
  rk_directSum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : Sub ι) (T : Sub κ),
    rk (directSum S T) = rk S + rk T
  rk_rank_nullity : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (S : Sub ι),
    rk (map t S) + rk (ker t S) = rk S

attribute [instance] ShtarkiContinuousModule.instLattice ShtarkiContinuousModule.instBoundedOrder

/-- Cantor bit-stream space `ℕ → Bool` indexing dyadic refinements. -/
abbrev BitStream : Type := ℕ → Bool

/-- Finite `m`-bit prefix index type `Fin m → Bool` of cardinality `2^m`. -/
abbrev BitPrefix (m : ℕ) : Type := Fin m → Bool

lemma card_bitPrefix (m : ℕ) : Fintype.card (BitPrefix m) = 2 ^ m := by
  simp [BitPrefix]

/-- Level-`m` finite coordinate vector space `ι × (Fin m → Bool) → K` (`≅ K^{|ι| · 2^m}`). -/
abbrev LevelVec (K : Type) (m : ℕ) (ι : Type) : Type := ι × BitPrefix m → K

/-- Limit Cantor coordinate vector space `ι × (ℕ → Bool) → K`. -/
abbrev CantorVec (K : Type) (ι : Type) : Type := ι × BitStream → K

/-- Extract the first `m` bits of `ω : ℕ → Bool`. -/
def prefixBits (m : ℕ) (ω : BitStream) : BitPrefix m :=
  fun k => ω k.1

/-- Extract the tail bits `n ↦ ω (n + m)` of `ω : ℕ → Bool`. -/
def tailBits (m : ℕ) (ω : BitStream) : BitStream :=
  fun n => ω (n + m)

/-- Concatenate an `m`-bit prefix `p` with a tail stream `τ`. -/
def glueBits (m : ℕ) (p : BitPrefix m) (τ : BitStream) : BitStream :=
  fun n => if h : n < m then p ⟨n, h⟩ else τ (n - m)

@[simp]
lemma prefixBits_glueBits (m : ℕ) (p : BitPrefix m) (τ : BitStream) :
    prefixBits m (glueBits m p τ) = p := by
  ext k
  simp [prefixBits, glueBits, k.2]

@[simp]
lemma tailBits_glueBits (m : ℕ) (p : BitPrefix m) (τ : BitStream) :
    tailBits m (glueBits m p τ) = τ := by
  ext n
  dsimp [tailBits, glueBits]
  have hnot : ¬ (n + m < m) := by omega
  simp only [hnot, ↓reduceDIte]
  congr 1
  omega

@[simp]
lemma glueBits_prefixBits_tailBits (m : ℕ) (ω : BitStream) :
    glueBits m (prefixBits m ω) (tailBits m ω) = ω := by
  ext n
  dsimp [glueBits, prefixBits, tailBits]
  split_ifs with h
  · rfl
  · congr 1
    omega

/-- Initial `m` bits of an `(m + 1)`-bit prefix. -/
def initBits {m : ℕ} (q : BitPrefix (m + 1)) : BitPrefix m :=
  fun k => q ⟨k.1, Nat.lt_succ_of_lt k.2⟩

/-- Final bit (index `m`) of an `(m + 1)`-bit prefix. -/
def lastBit {m : ℕ} (q : BitPrefix (m + 1)) : Bool :=
  q ⟨m, Nat.lt_succ_self m⟩

/-- Append one bit `b` at index `m` to an `m`-bit prefix `p`. -/
def snocBit {m : ℕ} (p : BitPrefix m) (b : Bool) : BitPrefix (m + 1) :=
  fun k => if h : k.1 < m then p ⟨k.1, h⟩ else b

/-- Prepend a single bit `b` to a stream `τ : ℕ → Bool`. -/
def consStream (b : Bool) (τ : BitStream) : BitStream
  | 0 => b
  | n + 1 => τ n

@[simp]
lemma initBits_snocBit {m : ℕ} (p : BitPrefix m) (b : Bool) :
    initBits (snocBit p b) = p := by
  ext k
  simp [initBits, snocBit, k.2]

@[simp]
lemma lastBit_snocBit {m : ℕ} (p : BitPrefix m) (b : Bool) :
    lastBit (snocBit p b) = b := by
  simp [lastBit, snocBit]

@[simp]
lemma snocBit_initBits_lastBit {m : ℕ} (q : BitPrefix (m + 1)) :
    snocBit (initBits q) (lastBit q) = q := by
  ext k
  dsimp [snocBit, initBits, lastBit]
  split_ifs with h
  · rfl
  · have hkm : k.1 = m := by omega
    congr 1
    ext
    exact hkm.symm

@[simp]
lemma consStream_head_tail (τ : BitStream) :
    consStream (τ 0) (fun n => τ (n + 1)) = τ := by
  ext (_ | n) <;> rfl

lemma glueBits_succ_snocBit (m : ℕ) (p : BitPrefix m) (b : Bool) (τ : BitStream) :
    glueBits (m + 1) (snocBit p b) τ = glueBits m p (consStream b τ) := by
  ext n
  dsimp [glueBits, snocBit]
  by_cases hnm : n < m
  · have hnm1 : n < m + 1 := Nat.lt_succ_of_lt hnm
    simp [hnm, hnm1]
  · by_cases heq : n = m
    · subst heq
      have hlt : n < n + 1 := Nat.lt_succ_self n
      simp [hlt, consStream]
    · have hgt : m + 1 ≤ n := by omega
      have hn1 : ¬ (n < m + 1) := not_lt.2 hgt
      have hsub : n - m = (n - (m + 1)) + 1 := by omega
      simp [hnm, hn1, hsub, consStream]

/-- Tail-slice projection `CantorVec K ι →ₗ[K] LevelVec K m ι` fixing tail `τ`. -/
def sliceLin (K : Type) [Semiring K] (m : ℕ) (ι : Type) (τ : BitStream) :
    CantorVec K ι →ₗ[K] LevelVec K m ι where
  toFun f x := f (x.1, glueBits m x.2 τ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Cylindrical embedding of a level-`m` subspace `U ≤ LevelVec K m ι` into `CantorVec K ι`:
    `f ∈ cylSub m U` iff every `m`-prefix tail slice of `f` lies in `U`. -/
def cylSub {K : Type} [Field K] (m : ℕ) {ι : Type}
    (U : Submodule K (LevelVec K m ι)) : Submodule K (CantorVec K ι) :=
  ⨅ τ : BitStream, U.comap (sliceLin K m ι τ)

lemma mem_cylSub_iff {K : Type} [Field K] {m : ℕ} {ι : Type}
    (U : Submodule K (LevelVec K m ι)) (f : CantorVec K ι) :
    f ∈ cylSub m U ↔ ∀ τ : BitStream, sliceLin K m ι τ f ∈ U :=
  Submodule.mem_iInf _

/-- Tail-independent extension of a level-`m` vector `u` to `CantorVec K ι`. -/
def constTailExtend (m : ℕ) {K ι : Type} (u : LevelVec K m ι) : CantorVec K ι :=
  fun x => u (x.1, prefixBits m x.2)

@[simp]
lemma sliceLin_constTailExtend {K : Type} [Semiring K] (m : ℕ) {ι : Type}
    (τ : BitStream) (u : LevelVec K m ι) :
    sliceLin K m ι τ (constTailExtend m u) = u := by
  ext ⟨i, p⟩
  change u (i, prefixBits m (glueBits m p τ)) = u (i, p)
  rw [prefixBits_glueBits]

/-- Order reflection & preservation: `cylSub m U ≤ cylSub m V ↔ U ≤ V`. -/
lemma cylSub_le_iff {K : Type} [Field K] {m : ℕ} {ι : Type}
    (U V : Submodule K (LevelVec K m ι)) :
    cylSub m U ≤ cylSub m V ↔ U ≤ V := by
  constructor
  · intro hle u hu
    have hf : constTailExtend m u ∈ cylSub m U :=
      (mem_cylSub_iff U _).2 fun τ => by rw [sliceLin_constTailExtend]; exact hu
    have hfV := (mem_cylSub_iff V _).1 (hle hf) (fun _ => false)
    rwa [sliceLin_constTailExtend] at hfV
  · intro hUV f hf
    exact (mem_cylSub_iff V f).2 fun τ => hUV ((mem_cylSub_iff U f).1 hf τ)

lemma cylSub_inj {K : Type} [Field K] {m : ℕ} {ι : Type}
    {U V : Submodule K (LevelVec K m ι)} (h : cylSub m U = cylSub m V) :
    U = V :=
  le_antisymm ((cylSub_le_iff U V).1 h.le) ((cylSub_le_iff V U).1 h.ge)

@[simp]
lemma cylSub_bot {K : Type} [Field K] (m : ℕ) (ι : Type) :
    cylSub m (⊥ : Submodule K (LevelVec K m ι)) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  ext ⟨i, ω⟩
  have hτ : sliceLin K m ι (tailBits m ω) f = 0 :=
    (Submodule.mem_bot K).1 ((mem_cylSub_iff ⊥ f).1 hf (tailBits m ω))
  have hval := congrFun hτ (i, prefixBits m ω)
  simpa [sliceLin, glueBits_prefixBits_tailBits] using hval

@[simp]
lemma cylSub_top {K : Type} [Field K] (m : ℕ) (ι : Type) :
    cylSub m (⊤ : Submodule K (LevelVec K m ι)) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro f
  exact (mem_cylSub_iff ⊤ f).2 fun _ => Submodule.mem_top

lemma cylSub_inf {K : Type} [Field K] {m : ℕ} {ι : Type}
    (U V : Submodule K (LevelVec K m ι)) :
    cylSub m (U ⊓ V) = cylSub m U ⊓ cylSub m V := by
  ext f
  simp only [mem_cylSub_iff, Submodule.mem_inf, forall_and]

lemma cylSub_sup {K : Type} [Field K] {m : ℕ} {ι : Type}
    (U V : Submodule K (LevelVec K m ι)) :
    cylSub m (U ⊔ V) = cylSub m U ⊔ cylSub m V := by
  apply le_antisymm
  · intro f hf
    have hslice := (mem_cylSub_iff (U ⊔ V) f).1 hf
    choose u hu v hv huv using fun τ => Submodule.mem_sup.1 (hslice τ)
    let fU : CantorVec K ι := fun x => u (tailBits m x.2) (x.1, prefixBits m x.2)
    let fV : CantorVec K ι := fun x => v (tailBits m x.2) (x.1, prefixBits m x.2)
    refine Submodule.mem_sup.2 ⟨fU, (mem_cylSub_iff U fU).2 fun τ => ?_,
      fV, (mem_cylSub_iff V fV).2 fun τ => ?_, ?_⟩
    · have heq : sliceLin K m ι τ fU = u τ := by
        ext ⟨i, p⟩
        dsimp [sliceLin, fU]
        rw [tailBits_glueBits, prefixBits_glueBits]
      rw [heq]
      exact hu τ
    · have heq : sliceLin K m ι τ fV = v τ := by
        ext ⟨i, p⟩
        dsimp [sliceLin, fV]
        rw [tailBits_glueBits, prefixBits_glueBits]
      rw [heq]
      exact hv τ
    · ext ⟨i, ω⟩
      have hsum := congrFun (huv (tailBits m ω)) (i, prefixBits m ω)
      change u (tailBits m ω) (i, prefixBits m ω) + v (tailBits m ω) (i, prefixBits m ω) = f (i, ω)
      simpa [sliceLin, glueBits_prefixBits_tailBits] using hsum
  · exact sup_le ((cylSub_le_iff U (U ⊔ V)).2 le_sup_left)
      ((cylSub_le_iff V (U ⊔ V)).2 le_sup_right)

/-- Half-branch restriction `(m + 1) → m` fixing the `m`-th bit to `b : Bool`. -/
def branchLin (K : Type) [Semiring K] (m : ℕ) (ι : Type) (b : Bool) :
    LevelVec K (m + 1) ι →ₗ[K] LevelVec K m ι where
  toFun g x := g (x.1, snocBit x.2 b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Dyadic block-doubling embedding `U ↦ U × U` from level `m` to level `m + 1`. -/
def doubleLevelSub {K : Type} [Field K] {m : ℕ} {ι : Type}
    (U : Submodule K (LevelVec K m ι)) : Submodule K (LevelVec K (m + 1) ι) :=
  U.comap (branchLin K m ι false) ⊓ U.comap (branchLin K m ι true)

/-- Linear isomorphism `↥(doubleLevelSub U) ≃ₗ[K] ↥U × ↥U`. -/
def doubleLevelSubEquiv {K : Type} [Field K] {m : ℕ} {ι : Type}
    (U : Submodule K (LevelVec K m ι)) :
    ↥(doubleLevelSub U) ≃ₗ[K] ↥U × ↥U where
  toFun g :=
    (⟨branchLin K m ι false g.1, (Submodule.mem_inf.1 g.2).1⟩,
     ⟨branchLin K m ι true g.1, (Submodule.mem_inf.1 g.2).2⟩)
  invFun uv :=
    ⟨fun x => if lastBit x.2 then uv.2.1 (x.1, initBits x.2) else uv.1.1 (x.1, initBits x.2), by
      refine Submodule.mem_inf.2 ⟨?_, ?_⟩
      · change (fun x : ι × BitPrefix m =>
          if lastBit (snocBit x.2 false) then uv.2.1 (x.1, initBits (snocBit x.2 false))
          else uv.1.1 (x.1, initBits (snocBit x.2 false))) ∈ U
        simp only [lastBit_snocBit, Bool.false_eq_true, ↓reduceIte, initBits_snocBit]
        exact uv.1.2
      · change (fun x : ι × BitPrefix m =>
          if lastBit (snocBit x.2 true) then uv.2.1 (x.1, initBits (snocBit x.2 true))
          else uv.1.1 (x.1, initBits (snocBit x.2 true))) ∈ U
        simp only [lastBit_snocBit, ↓reduceIte, initBits_snocBit]
        exact uv.2.2⟩
  map_add' _ _ := by apply Prod.ext <;> apply Subtype.ext <;> rfl
  map_smul' _ _ := by apply Prod.ext <;> apply Subtype.ext <;> rfl
  left_inv g := by
    apply Subtype.ext
    ext ⟨i, q⟩
    dsimp [branchLin]
    cases h : lastBit q
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← h, snocBit_initBits_lastBit]
    · simp only [↓reduceIte]
      rw [← h, snocBit_initBits_lastBit]
  right_inv uv := by
    apply Prod.ext <;> apply Subtype.ext <;> ext ⟨i, p⟩ <;>
      simp [branchLin, lastBit_snocBit, initBits_snocBit]

/-- Exact stabilization identity: `cylSub (m + 1) (doubleLevelSub U) = cylSub m U`. -/
lemma cylSub_doubleLevelSub {K : Type} [Field K] {m : ℕ} {ι : Type}
    (U : Submodule K (LevelVec K m ι)) :
    cylSub (m + 1) (doubleLevelSub U) = cylSub m U := by
  ext f
  simp only [mem_cylSub_iff, doubleLevelSub, Submodule.mem_inf, Submodule.mem_comap]
  have hbranch : ∀ (b : Bool) (τ : BitStream),
      branchLin K m ι b (sliceLin K (m + 1) ι τ f) = sliceLin K m ι (consStream b τ) f := by
    intro b τ
    ext ⟨i, p⟩
    change f (i, glueBits (m + 1) (snocBit p b) τ) = f (i, glueBits m p (consStream b τ))
    rw [glueBits_succ_snocBit]
  constructor
  · intro h τ
    have hpair := h (fun n => τ (n + 1))
    rw [hbranch false, hbranch true] at hpair
    cases h0 : τ 0
    · have hf := hpair.1
      rwa [← h0, consStream_head_tail] at hf
    · have ht := hpair.2
      rwa [← h0, consStream_head_tail] at ht
  · intro h τ
    rw [hbranch false, hbranch true]
    exact ⟨h (consStream false τ), h (consStream true τ)⟩

/-- Normalized continuous rank `finrank_K(U) / 2^m` at dyadic level `m`. -/
noncomputable def levelRank {K : Type} [Field K] {m : ℕ} {ι : Type}
    (U : Submodule K (LevelVec K m ι)) : ℝ :=
  (Module.finrank K U : ℝ) / (2 ^ m : ℝ)

/-- Doubling `U ↦ U × U` preserves `levelRank` identically. -/
lemma levelRank_doubleLevelSub {K : Type} [Field K] {m : ℕ} {ι : Type} [Fintype ι]
    (U : Submodule K (LevelVec K m ι)) :
    levelRank (doubleLevelSub U) = levelRank U := by
  unfold levelRank
  have hfin : Module.finrank K ↥(doubleLevelSub U) = 2 * Module.finrank K ↥U := by
    rw [(doubleLevelSubEquiv U).finrank_eq, Module.finrank_prod, two_mul]
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  rw [hfin]
  push_cast
  rw [pow_succ', div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]
  calc 2 * (Module.finrank K ↥U : ℝ) * (((2 : ℝ) ^ m)⁻¹ * 2⁻¹)
      = (2 * 2⁻¹) * ((Module.finrank K ↥U : ℝ) * ((2 : ℝ) ^ m)⁻¹) := by ring
    _ = 1 * ((Module.finrank K ↥U : ℝ) * ((2 : ℝ) ^ m)⁻¹) := by rw [mul_inv_cancel₀ h2]
    _ = (Module.finrank K ↥U : ℝ) * ((2 : ℝ) ^ m)⁻¹ := one_mul _

/-- Iterated `d`-step dyadic doubling `m → m + d` (cast-free by Lean's right-recursive `Nat.add`). -/
def iterDoubleSub {K : Type} [Field K] {m : ℕ} {ι : Type} :
    ∀ (d : ℕ), Submodule K (LevelVec K m ι) → Submodule K (LevelVec K (m + d) ι)
  | 0, U => U
  | d + 1, U => doubleLevelSub (iterDoubleSub d U)

lemma cylSub_iterDoubleSub {K : Type} [Field K] {m : ℕ} {ι : Type}
    (d : ℕ) (U : Submodule K (LevelVec K m ι)) :
    cylSub (m + d) (iterDoubleSub d U) = cylSub m U := by
  induction d with
  | zero => rfl
  | succ d ih => exact (cylSub_doubleLevelSub (iterDoubleSub d U)).trans ih

lemma iterDoubleSub_spec {K : Type} [Field K] {m : ℕ} {ι : Type} [Fintype ι]
    (d : ℕ) (U : Submodule K (LevelVec K m ι)) :
    cylSub (m + d) (iterDoubleSub d U) = cylSub m U ∧
      levelRank (iterDoubleSub d U) = levelRank U := by
  refine ⟨cylSub_iterDoubleSub d U, ?_⟩
  induction d with
  | zero => rfl
  | succ d ih => exact (levelRank_doubleLevelSub (iterDoubleSub d U)).trans ih

/-- Common-level alignment for any two finite-level subspaces (over possibly distinct types `ι, κ`). -/
lemma align_cylSub_levels {K : Type} [Field K] {ι κ : Type} [Fintype ι] [Fintype κ]
    {m n : ℕ} (U : Submodule K (LevelVec K m ι)) (V : Submodule K (LevelVec K n κ)) :
    ∃ (N : ℕ) (U' : Submodule K (LevelVec K N ι)) (V' : Submodule K (LevelVec K N κ)),
      cylSub N U' = cylSub m U ∧ levelRank U' = levelRank U ∧
      cylSub N V' = cylSub n V ∧ levelRank V' = levelRank V := by
  rcases le_total m n with hmn | hnm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hU := iterDoubleSub_spec d U
    exact ⟨m + d, iterDoubleSub d U, V, hU.1, hU.2, rfl, rfl⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    have hV := iterDoubleSub_spec d V
    exact ⟨n + d, U, iterDoubleSub d V, rfl, rfl, hV.1, hV.2⟩

/-- Predicate characterizing elements of the dyadic direct-limit continuous subspace lattice. -/
def IsDyadicCylSub (K : Type) [Field K] (ι : Type)
    (S : Submodule K (CantorVec K ι)) : Prop :=
  ∃ (m : ℕ) (U : Submodule K (LevelVec K m ι)), S = cylSub m U

/-- Direct-limit dyadic continuous-dimension subspace lattice `⋃_{m ≥ 0} Submodule_K(K^{ι × 2^m})`. -/
def DyadicSub (K : Type) [Field K] (ι : Type) : Type :=
  {S : Submodule K (CantorVec K ι) // IsDyadicCylSub K ι S}

lemma isDyadicCylSub_sup {K : Type} [Field K] {ι : Type}
    {S T : Submodule K (CantorVec K ι)}
    (hS : IsDyadicCylSub K ι S) (hT : IsDyadicCylSub K ι T) :
    IsDyadicCylSub K ι (S ⊔ T) := by
  rcases hS with ⟨m, U, rfl⟩
  rcases hT with ⟨n, V, rfl⟩
  rcases le_total m n with hmn | hnm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact ⟨m + d, iterDoubleSub d U ⊔ V, by rw [cylSub_sup, cylSub_iterDoubleSub]⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    exact ⟨n + d, U ⊔ iterDoubleSub d V, by rw [cylSub_sup, cylSub_iterDoubleSub]⟩

lemma isDyadicCylSub_inf {K : Type} [Field K] {ι : Type}
    {S T : Submodule K (CantorVec K ι)}
    (hS : IsDyadicCylSub K ι S) (hT : IsDyadicCylSub K ι T) :
    IsDyadicCylSub K ι (S ⊓ T) := by
  rcases hS with ⟨m, U, rfl⟩
  rcases hT with ⟨n, V, rfl⟩
  rcases le_total m n with hmn | hnm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
    exact ⟨m + d, iterDoubleSub d U ⊓ V, by rw [cylSub_inf, cylSub_iterDoubleSub]⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
    exact ⟨n + d, U ⊓ iterDoubleSub d V, by rw [cylSub_inf, cylSub_iterDoubleSub]⟩

instance instLatticeDyadicSub (K : Type) [Field K] (ι : Type) :
    Lattice (DyadicSub K ι) where
  le S T := S.1 ≤ T.1
  lt S T := S.1 < T.1
  le_refl S := le_refl S.1
  le_trans _ _ _ h1 h2 := le_trans h1 h2
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := Subtype.ext (le_antisymm h1 h2)
  sup S T := ⟨S.1 ⊔ T.1, isDyadicCylSub_sup S.2 T.2⟩
  le_sup_left S T := (le_sup_left : S.1 ≤ S.1 ⊔ T.1)
  le_sup_right S T := (le_sup_right : T.1 ≤ S.1 ⊔ T.1)
  sup_le _ _ _ h1 h2 := sup_le h1 h2
  inf S T := ⟨S.1 ⊓ T.1, isDyadicCylSub_inf S.2 T.2⟩
  inf_le_left S T := (inf_le_left : S.1 ⊓ T.1 ≤ S.1)
  inf_le_right S T := (inf_le_right : S.1 ⊓ T.1 ≤ T.1)
  le_inf _ _ _ h1 h2 := le_inf h1 h2

instance instBoundedOrderDyadicSub (K : Type) [Field K] (ι : Type) :
    BoundedOrder (DyadicSub K ι) where
  top := ⟨⊤, 0, ⊤, (cylSub_top 0 ι).symm⟩
  le_top S := (le_top : S.1 ≤ ⊤)
  bot := ⟨⊥, 0, ⊥, (cylSub_bot 0 ι).symm⟩
  bot_le S := (bot_le : ⊥ ≤ S.1)

/-- Real-valued continuous rank `rk : DyadicSub K ι → ℝ` on the direct-limit lattice. -/
noncomputable def dyadicRank {K : Type} [Field K] {ι : Type}
    (S : DyadicSub K ι) : ℝ :=
  levelRank S.2.choose_spec.choose

/-- **Well-definedness of `dyadicRank` across all dyadic levels:** `dyadicRank S` agrees with
    `levelRank U` for **every** level `m` and `U` representing `S.1 = cylSub m U`. -/
theorem dyadicRank_eq_levelRank {K : Type} [Field K] {ι : Type} [Fintype ι]
    (S : DyadicSub K ι) {m : ℕ} (U : Submodule K (LevelVec K m ι))
    (hSU : S.1 = cylSub m U) :
    dyadicRank S = levelRank U := by
  unfold dyadicRank
  set m₀ := S.2.choose
  set U₀ := S.2.choose_spec.choose
  have h₀ : S.1 = cylSub m₀ U₀ := S.2.choose_spec.choose_spec
  obtain ⟨N, U₀', U', hU₀_cyl, hU₀_rk, hU_cyl, hU_rk⟩ := align_cylSub_levels U₀ U
  have heq : U₀' = U' := cylSub_inj (hU₀_cyl.trans (h₀.symm.trans (hSU.trans hU_cyl.symm)))
  rw [← hU₀_rk, heq, hU_rk]

/-- Pointwise matrix action on `CantorVec K ι`. -/
def cantorMatLin {K : Type} [CommRing K] {ι κ : Type} [Fintype ι]
    (t : Matrix κ ι K) : CantorVec K ι →ₗ[K] CantorVec K κ where
  toFun f x := ∑ i, t x.1 i * f (i, x.2)
  map_add' f g := by ext x; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

/-- Pointwise matrix action on `LevelVec K m ι`. -/
def levelMatLin {K : Type} [CommRing K] (m : ℕ) {ι κ : Type} [Fintype ι]
    (t : Matrix κ ι K) : LevelVec K m ι →ₗ[K] LevelVec K m κ where
  toFun u x := ∑ i, t x.1 i * u (i, x.2)
  map_add' u v := by ext x; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

lemma cylSub_comap_cantorMatLin {K : Type} [Field K] {m : ℕ} {ι κ : Type} [Fintype ι]
    (t : Matrix κ ι K) (V : Submodule K (LevelVec K m κ)) :
    (cylSub m V).comap (cantorMatLin t) = cylSub m (V.comap (levelMatLin m t)) := by
  ext f
  simp only [Submodule.mem_comap, mem_cylSub_iff]
  rfl

lemma cylSub_map_cantorMatLin {K : Type} [Field K] {m : ℕ} {ι κ : Type} [Fintype ι]
    (t : Matrix κ ι K) (U : Submodule K (LevelVec K m ι)) :
    (cylSub m U).map (cantorMatLin t) = cylSub m (U.map (levelMatLin m t)) := by
  apply le_antisymm
  · rintro _ ⟨f, hf, rfl⟩
    refine (mem_cylSub_iff (U.map (levelMatLin m t)) (cantorMatLin t f)).2 fun τ => ?_
    exact Submodule.mem_map.2 ⟨sliceLin K m ι τ f, (mem_cylSub_iff U f).1 hf τ, rfl⟩
  · intro g hg
    have hslice := (mem_cylSub_iff (U.map (levelMatLin m t)) g).1 hg
    choose u hu htu using fun τ => Submodule.mem_map.1 (hslice τ)
    let f : CantorVec K ι := fun x => u (tailBits m x.2) (x.1, prefixBits m x.2)
    refine Submodule.mem_map.2 ⟨f, (mem_cylSub_iff U f).2 fun τ => ?_, ?_⟩
    · have heq : sliceLin K m ι τ f = u τ := by
        ext ⟨i, p⟩
        dsimp [sliceLin, f]
        rw [tailBits_glueBits, prefixBits_glueBits]
      rw [heq]
      exact hu τ
    · ext ⟨k, ω⟩
      have hval := congrFun (htu (tailBits m ω)) (k, prefixBits m ω)
      simpa [cantorMatLin, levelMatLin, f, sliceLin, glueBits_prefixBits_tailBits] using hval

/-- Direct-sum projections on `CantorVec` and `LevelVec`. -/
def cantorInlLin (K : Type) [Semiring K] (ι κ : Type) :
    CantorVec K (ι ⊕ κ) →ₗ[K] CantorVec K ι where
  toFun z x := z (Sum.inl x.1, x.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cantorInrLin (K : Type) [Semiring K] (ι κ : Type) :
    CantorVec K (ι ⊕ κ) →ₗ[K] CantorVec K κ where
  toFun z x := z (Sum.inr x.1, x.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def levelInlLin (K : Type) [Semiring K] (m : ℕ) (ι κ : Type) :
    LevelVec K m (ι ⊕ κ) →ₗ[K] LevelVec K m ι where
  toFun z x := z (Sum.inl x.1, x.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def levelInrLin (K : Type) [Semiring K] (m : ℕ) (ι κ : Type) :
    LevelVec K m (ι ⊕ κ) →ₗ[K] LevelVec K m κ where
  toFun z x := z (Sum.inr x.1, x.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cantorDirectSum {K : Type} [Field K] {ι κ : Type}
    (S : Submodule K (CantorVec K ι)) (T : Submodule K (CantorVec K κ)) :
    Submodule K (CantorVec K (ι ⊕ κ)) :=
  S.comap (cantorInlLin K ι κ) ⊓ T.comap (cantorInrLin K ι κ)

def levelDirectSum {K : Type} [Field K] {m : ℕ} {ι κ : Type}
    (U : Submodule K (LevelVec K m ι)) (V : Submodule K (LevelVec K m κ)) :
    Submodule K (LevelVec K m (ι ⊕ κ)) :=
  U.comap (levelInlLin K m ι κ) ⊓ V.comap (levelInrLin K m ι κ)

lemma cantorDirectSum_cylSub {K : Type} [Field K] {m : ℕ} {ι κ : Type}
    (U : Submodule K (LevelVec K m ι)) (V : Submodule K (LevelVec K m κ)) :
    cantorDirectSum (cylSub m U) (cylSub m V) = cylSub m (levelDirectSum U V) := by
  ext z
  simp only [cantorDirectSum, levelDirectSum, Submodule.mem_inf, Submodule.mem_comap,
    mem_cylSub_iff, forall_and]
  rfl

def levelDirectSumEquiv {K : Type} [Field K] {m : ℕ} {ι κ : Type}
    (U : Submodule K (LevelVec K m ι)) (V : Submodule K (LevelVec K m κ)) :
    ↥(levelDirectSum U V) ≃ₗ[K] ↥U × ↥V where
  toFun z :=
    (⟨levelInlLin K m ι κ z.1, (Submodule.mem_inf.1 z.2).1⟩,
     ⟨levelInrLin K m ι κ z.1, (Submodule.mem_inf.1 z.2).2⟩)
  invFun uv :=
    ⟨fun x => match x.1 with
      | Sum.inl i => uv.1.1 (i, x.2)
      | Sum.inr k => uv.2.1 (k, x.2),
      Submodule.mem_inf.2 ⟨uv.1.2, uv.2.2⟩⟩
  map_add' _ _ := by apply Prod.ext <;> apply Subtype.ext <;> rfl
  map_smul' _ _ := by apply Prod.ext <;> apply Subtype.ext <;> rfl
  left_inv z := by
    apply Subtype.ext
    ext ⟨i | k, p⟩ <;> rfl
  right_inv uv := by
    apply Prod.ext <;> apply Subtype.ext <;> rfl

def kerRestrictEquiv {K : Type} [Semiring K] {V W : Type}
    [AddCommMonoid V] [AddCommMonoid W] [Module K V] [Module K W]
    (f : V →ₗ[K] W) (U : Submodule K V) :
    ↥(LinearMap.ker (f.comp U.subtype)) ≃ₗ[K] ↥(U ⊓ (⊥ : Submodule K W).comap f) where
  toFun x :=
    ⟨x.1.1, Submodule.mem_inf.2 ⟨x.1.2,
      Submodule.mem_comap.2 ((Submodule.mem_bot K).2 (LinearMap.mem_ker.1 x.2))⟩⟩
  invFun y :=
    ⟨⟨y.1, (Submodule.mem_inf.1 y.2).1⟩,
      LinearMap.mem_ker.2
        ((Submodule.mem_bot K).1 (Submodule.mem_comap.1 (Submodule.mem_inf.1 y.2).2))⟩
  map_add' _ _ := by apply Subtype.ext; rfl
  map_smul' _ _ := by apply Subtype.ext; rfl
  left_inv _ := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv _ := by apply Subtype.ext; rfl

/-- **True Infinite-Rank Dyadic Continuous-Dimension Module (`dyadicContinuousModule K`):**
    Upgrades `ShtarkiWaist.finDimContinuousModule K` over **every** `Field K` so that one fixed
    `M : ShtarkiContinuousModule K` satisfies all modular lattice, direct-sum, pushforward/pullback,
    and continuous rank-nullity axioms while simultaneously realizing **every** dyadic rational
    rank `k / 2^m ∈ [0, 1]` on `M.Sub Unit`. -/
noncomputable def dyadicContinuousModule (K : Type) [Field K] : ShtarkiContinuousModule K where
  Sub ι := DyadicSub K ι
  directSum {ι κ _ _} S T :=
    ⟨cantorDirectSum S.1 T.1, by
      rcases S.2 with ⟨m, U, hU⟩
      rcases T.2 with ⟨n, V, hV⟩
      obtain ⟨N, U', V', hU', _, hV', _⟩ := align_cylSub_levels U V
      refine ⟨N, levelDirectSum U' V', ?_⟩
      rw [hU, hV, ← hU', ← hV', cantorDirectSum_cylSub]⟩
  map {_ _ _ _} t S :=
    ⟨S.1.map (cantorMatLin t), by
      rcases S.2 with ⟨m, U, hU⟩
      exact ⟨m, U.map (levelMatLin m t), by rw [hU, cylSub_map_cantorMatLin]⟩⟩
  comap {_ _ _ _} t T :=
    ⟨T.1.comap (cantorMatLin t), by
      rcases T.2 with ⟨m, V, hV⟩
      exact ⟨m, V.comap (levelMatLin m t), by rw [hV, cylSub_comap_cantorMatLin]⟩⟩
  ker {_ _ _ _} t S :=
    ⟨S.1 ⊓ (⊥ : Submodule K (CantorVec K _)).comap (cantorMatLin t),
      isDyadicCylSub_inf S.2
        ⟨0, (⊥ : Submodule K (LevelVec K 0 _)).comap (levelMatLin 0 t), by
          rw [← cylSub_comap_cantorMatLin, cylSub_bot]⟩⟩
  map_le_iff_le_comap _ _ _ := Submodule.map_le_iff_le_comap
  ker_eq _ _ := Subtype.ext rfl
  rk S := dyadicRank S
  rk_nonneg _ := div_nonneg (Nat.cast_nonneg _) (by positivity)
  rk_bot {ι _} := by
    have heq := dyadicRank_eq_levelRank (⊥ : DyadicSub K ι)
      (⊥ : Submodule K (LevelVec K 0 ι)) (cylSub_bot 0 ι).symm
    rw [heq]
    simp [levelRank]
  rk_unit_top := by
    have heq := dyadicRank_eq_levelRank (⊤ : DyadicSub K Unit)
      (⊤ : Submodule K (LevelVec K 0 Unit)) (cylSub_top 0 Unit).symm
    rw [heq]
    unfold levelRank
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
      Fintype.card_unit, card_bitPrefix]
    norm_num
  rk_mono {ι _ S T} hST := by
    rcases S.2 with ⟨m, U, hU⟩
    rcases T.2 with ⟨n, V, hV⟩
    obtain ⟨N, U', V', hU', _, hV', _⟩ := align_cylSub_levels U V
    have hSU' : S.1 = cylSub N U' := hU.trans hU'.symm
    have hTV' : T.1 = cylSub N V' := hV.trans hV'.symm
    rw [dyadicRank_eq_levelRank S U' hSU', dyadicRank_eq_levelRank T V' hTV']
    have hST_sub : S.1 ≤ T.1 := hST
    rw [hSU', hTV'] at hST_sub
    have hUV : U' ≤ V' := (cylSub_le_iff U' V').1 hST_sub
    unfold levelRank
    exact div_le_div_of_nonneg_right (Nat.cast_le.2 (Submodule.finrank_mono hUV)) (by positivity)
  rk_modular {ι _} S T := by
    rcases S.2 with ⟨m, U, hU⟩
    rcases T.2 with ⟨n, V, hV⟩
    obtain ⟨N, U', V', hU', _, hV', _⟩ := align_cylSub_levels U V
    have hSU' : S.1 = cylSub N U' := hU.trans hU'.symm
    have hTV' : T.1 = cylSub N V' := hV.trans hV'.symm
    have hsup : (S ⊔ T).1 = cylSub N (U' ⊔ V') := by
      show S.1 ⊔ T.1 = _
      rw [hSU', hTV', cylSub_sup]
    have hinf : (S ⊓ T).1 = cylSub N (U' ⊓ V') := by
      show S.1 ⊓ T.1 = _
      rw [hSU', hTV', cylSub_inf]
    rw [dyadicRank_eq_levelRank (S ⊔ T) (U' ⊔ V') hsup,
        dyadicRank_eq_levelRank (S ⊓ T) (U' ⊓ V') hinf,
        dyadicRank_eq_levelRank S U' hSU',
        dyadicRank_eq_levelRank T V' hTV']
    unfold levelRank
    have hmod : (Module.finrank K ↥(U' ⊔ V') : ℝ) + (Module.finrank K ↥(U' ⊓ V') : ℝ) =
        (Module.finrank K ↥U' : ℝ) + (Module.finrank K ↥V' : ℝ) := by
      exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq U' V'
    rw [← add_div, ← add_div, hmod]
  rk_directSum {ι κ _ _} S T := by
    rcases S.2 with ⟨m, U, hU⟩
    rcases T.2 with ⟨n, V, hV⟩
    obtain ⟨N, U', V', hU', _, hV', _⟩ := align_cylSub_levels U V
    have hSU' : S.1 = cylSub N U' := hU.trans hU'.symm
    have hTV' : T.1 = cylSub N V' := hV.trans hV'.symm
    have hds : cantorDirectSum S.1 T.1 = cylSub N (levelDirectSum U' V') := by
      rw [hSU', hTV', cantorDirectSum_cylSub]
    rw [dyadicRank_eq_levelRank ⟨cantorDirectSum S.1 T.1, _⟩ (levelDirectSum U' V') hds,
        dyadicRank_eq_levelRank S U' hSU',
        dyadicRank_eq_levelRank T V' hTV']
    unfold levelRank
    have hfin : Module.finrank K ↥(levelDirectSum U' V') =
        Module.finrank K ↥U' + Module.finrank K ↥V' := by
      rw [(levelDirectSumEquiv U' V').finrank_eq, Module.finrank_prod]
    rw [hfin, Nat.cast_add, add_div]
  rk_rank_nullity {ι κ _ _} t S := by
    rcases S.2 with ⟨m, U, hU⟩
    let f : LevelVec K m ι →ₗ[K] LevelVec K m κ := levelMatLin m t
    let fU : ↥U →ₗ[K] LevelVec K m κ := f.comp U.subtype
    have hmap : S.1.map (cantorMatLin t) = cylSub m (U.map f) := by
      rw [hU, cylSub_map_cantorMatLin]
    have hker : S.1 ⊓ (⊥ : Submodule K (CantorVec K κ)).comap (cantorMatLin t) =
        cylSub m (U ⊓ (⊥ : Submodule K (LevelVec K m κ)).comap f) := by
      rw [hU, ← cylSub_bot m κ, cylSub_comap_cantorMatLin, cylSub_inf]
    rw [dyadicRank_eq_levelRank ⟨S.1.map (cantorMatLin t), _⟩ (U.map f) hmap,
        dyadicRank_eq_levelRank ⟨S.1 ⊓ (⊥ : Submodule K (CantorVec K κ)).comap (cantorMatLin t), _⟩
          (U ⊓ (⊥ : Submodule K (LevelVec K m κ)).comap f) hker,
        dyadicRank_eq_levelRank S U hU]
    unfold levelRank
    have hrange : LinearMap.range fU = U.map f := by
      ext y
      rw [LinearMap.mem_range, Submodule.mem_map]
      constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    have hker_dim : Module.finrank K ↥(LinearMap.ker fU) =
        Module.finrank K ↥(U ⊓ (⊥ : Submodule K (LevelVec K m κ)).comap f) :=
      (kerRestrictEquiv f U).finrank_eq
    have hrn : (Module.finrank K ↥(U.map f) : ℝ) +
        (Module.finrank K ↥(U ⊓ (⊥ : Submodule K (LevelVec K m κ)).comap f) : ℝ) =
        (Module.finrank K ↥U : ℝ) := by
      rw [← hrange, ← hker_dim]
      exact_mod_cast LinearMap.finrank_range_add_finrank_ker fU
    rw [← add_div, hrn]

/-- Explicit `k`-prefix subspace at dyadic level `m` (`0 ≤ k ≤ 2^m`). -/
noncomputable def dyadicPrefixLevelSub (K : Type) [Field K] (m k : ℕ) :
    Submodule K (LevelVec K m Unit) where
  carrier := {u : LevelVec K m Unit |
    ∀ p : BitPrefix m, k ≤ (Fintype.equivFin (BitPrefix m) p).1 → u ((), p) = 0}
  add_mem' {_ _} hu hv p hp := by simp [hu p hp, hv p hp]
  zero_mem' _ _ := rfl
  smul_mem' c _ hu p hp := by simp [hu p hp]

/-- Linear isomorphism `↥(dyadicPrefixLevelSub K m k) ≃ₗ[K] (Fin k → K)` for `k ≤ 2^m`. -/
noncomputable def dyadicPrefixLevelSubEquiv (K : Type) [Field K] (m k : ℕ) (hk : k ≤ 2 ^ m) :
    ↥(dyadicPrefixLevelSub K m k) ≃ₗ[K] (Fin k → K) :=
  let e := Fintype.equivFin (BitPrefix m)
  have hk_card : k ≤ Fintype.card (BitPrefix m) := by rwa [card_bitPrefix]
  { toFun := fun u i => u.1 ((), e.symm ⟨i.1, lt_of_lt_of_le i.2 hk_card⟩)
    invFun := fun g =>
      ⟨fun x => if h : (e x.2).1 < k then g ⟨(e x.2).1, h⟩ else 0, by
        intro p hp
        dsimp
        have hnot : ¬ ((e p).1 < k) := not_lt.2 hp
        simp [hnot]⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    left_inv := fun u => by
      apply Subtype.ext
      ext ⟨u_unit, p⟩
      cases u_unit
      dsimp
      split_ifs with hlt
      · simp
      · exact (u.2 p (not_lt.1 hlt)).symm
    right_inv := fun g => by
      ext i
      dsimp
      simp [i.2] }

/-- Element of `DyadicSub K Unit` (`= (dyadicContinuousModule K).Sub Unit`) achieving exact dyadic
    rank `k / 2^m`. -/
noncomputable def dyadicPrefixSub (K : Type) [Field K] (m k : ℕ) :
    DyadicSub K Unit :=
  ⟨cylSub m (dyadicPrefixLevelSub K m k), m, dyadicPrefixLevelSub K m k, rfl⟩

lemma rk_dyadicPrefixSub (K : Type) [Field K] (m k : ℕ) (hk : k ≤ 2 ^ m) :
    (dyadicContinuousModule K).rk (dyadicPrefixSub K m k) = (k : ℝ) / (2 ^ m : ℝ) := by
  change dyadicRank (dyadicPrefixSub K m k) = _
  rw [dyadicRank_eq_levelRank (dyadicPrefixSub K m k) (dyadicPrefixLevelSub K m k) rfl]
  unfold levelRank
  rw [(dyadicPrefixLevelSubEquiv K m k hk).finrank_eq, Module.finrank_fin_fun]

/-- **Theorem SF2 (`dyadicContinuousModule_spectrum_and_density`):**
    Over **every** field `K` (including `ℚ` and `AlgebraicClosure (ZMod p)`), the single continuous
    module `M := dyadicContinuousModule K` satisfies:
    1. `0 ≤ M.rk S ≤ 1` for all `S : M.Sub Unit`, `M.rk ⊥ = 0`, `M.rk ⊤ = 1`,
    2. Exact modular rank identity `M.rk (S ⊔ T) + M.rk (S ⊓ T) = M.rk S + M.rk T`,
    3. Exact dyadic rank realization: for every `m : ℕ` and `k ≤ 2 ^ m`, there exists `S : M.Sub Unit`
       with `M.rk S = (k : ℝ) / 2 ^ m`, and
    4. Continuum `[0, 1]` density: every `α ∈ [0, 1]` is approximated within `1 / 2 ^ m` inside
       `M.Sub Unit`. -/
theorem dyadicContinuousModule_spectrum_and_density (K : Type) [Field K] :
    let M := dyadicContinuousModule K
    (∀ S : M.Sub Unit, 0 ≤ M.rk S ∧ M.rk S ≤ 1) ∧
    M.rk (⊥ : M.Sub Unit) = 0 ∧
    M.rk (⊤ : M.Sub Unit) = 1 ∧
    (∀ S T : M.Sub Unit, M.rk (S ⊔ T) + M.rk (S ⊓ T) = M.rk S + M.rk T) ∧
    (∀ (m k : ℕ), k ≤ 2 ^ m → ∃ S : M.Sub Unit, M.rk S = (k : ℝ) / (2 ^ m : ℝ)) ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ m : ℕ, ∃ S : M.Sub Unit, |M.rk S - α| ≤ 1 / (2 ^ m : ℝ)) := by
  dsimp only
  let M := dyadicContinuousModule K
  refine ⟨fun S => ⟨M.rk_nonneg S, (M.rk_mono (le_top : S ≤ ⊤)).trans_eq M.rk_unit_top⟩,
    M.rk_bot, M.rk_unit_top, M.rk_modular, ?_, ?_⟩
  · intro m k hk
    exact ⟨dyadicPrefixSub K m k, rk_dyadicPrefixSub K m k hk⟩
  · intro α ⟨hα0, hα1⟩ m
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    let x : ℝ := α * (2 : ℝ) ^ m
    have hx_nonneg : 0 ≤ x := mul_nonneg hα0 h2m_pos.le
    have hx_le : x ≤ ((2 ^ m : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      nlinarith
    let k : ℕ := ⌊x⌋₊
    have hk_le : k ≤ 2 ^ m := Nat.floor_le_of_le hx_le
    refine ⟨dyadicPrefixSub K m k, ?_⟩
    rw [rk_dyadicPrefixSub K m k hk_le]
    have hfloor_le : (k : ℝ) ≤ x := Nat.floor_le hx_nonneg
    have hlt_succ : x ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one x).le
    rw [abs_le]
    have hleft_eq : α - 1 / (2 : ℝ) ^ m = (x - 1) / (2 : ℝ) ^ m := by
      dsimp [x]
      field_simp
    have hleft_le : (x - 1) / (2 : ℝ) ^ m ≤ (k : ℝ) / (2 : ℝ) ^ m :=
      div_le_div_of_nonneg_right (by linarith) h2m_pos.le
    have hle_alpha : (k : ℝ) / (2 : ℝ) ^ m ≤ α := (div_le_iff₀ h2m_pos).2 hfloor_le
    have h1_nonneg : 0 ≤ 1 / (2 : ℝ) ^ m := by positivity
    constructor <;> linarith

/-!
## Section 3 (`SF3`): Layer-Cake Threshold Representation & Scale Covariance (`P/M59794`)
-/

/-- Bounded monotone decreasing (`Antitone`) rank profile `r : ℝ → ℝ` saturating at `ρ_card` on
    `(-∞, -B]` and vanishing on `[B, ∞)`. -/
structure IsBoundedRankProfile (ρ_card B : ℝ) (r : ℝ → ℝ) : Prop where
  nonneg_mass : 0 ≤ ρ_card
  nonneg_bound : 0 ≤ B
  anti : Antitone r
  eq_mass_of_le : ∀ b : ℝ, b ≤ -B → r b = ρ_card
  eq_zero_of_ge : ∀ b : ℝ, B ≤ b → r b = 0

/-- Every bounded monotone decreasing rank profile has an integrable layer-cake integrand on `ℝ`. -/
theorem IsBoundedRankProfile.integrable_layerCake
    {ρ_card B : ℝ} {r : ℝ → ℝ} (hr : IsBoundedRankProfile ρ_card B r) :
    Integrable (fun b : ℝ => r b - if b < 0 then ρ_card else 0) := by
  have hdom : Integrable ((Set.Icc (-B) B).indicator (fun _ : ℝ => ρ_card)) :=
    memLp_one_iff_integrable.1
      (memLp_indicator_const 1 measurableSet_Icc ρ_card (Or.inr (by simp)))
  have hind_eq : (fun b : ℝ => if b < 0 then ρ_card else 0) =
      (Set.Iio (0 : ℝ)).indicator (fun _ => ρ_card) := by
    ext b; simp [Set.indicator, Set.mem_Iio]
  have hmeas : AEStronglyMeasurable (fun b : ℝ => r b - if b < 0 then ρ_card else 0) volume := by
    rw [show (fun b : ℝ => r b - if b < 0 then ρ_card else 0) =
        (fun b : ℝ => r b - (Set.Iio (0 : ℝ)).indicator (fun _ => ρ_card) b) by
          funext b; rw [← hind_eq]]
    exact (hr.anti.measurable.sub (measurable_const.indicator measurableSet_Iio)).aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun b => ?_)
  by_cases hb_low : b < -B
  · have hb0 : b < 0 := by linarith [hr.nonneg_bound]
    have hnot : ¬ (-B ≤ b ∧ b ≤ B) := fun h => (not_le_of_gt hb_low) h.1
    rw [hr.eq_mass_of_le b hb_low.le]
    simp only [hb0, ↓reduceIte, sub_self, Real.norm_eq_abs, abs_zero]
    simp [Set.indicator, Set.mem_Icc, hnot]
  · by_cases hb_high : B < b
    · have hb0 : ¬ (b < 0) := by linarith [hr.nonneg_bound]
      have hnot : ¬ (-B ≤ b ∧ b ≤ B) := fun h => (not_le_of_gt hb_high) h.2
      rw [hr.eq_zero_of_ge b hb_high.le]
      simp only [hb0, ↓reduceIte, sub_zero, Real.norm_eq_abs, abs_zero]
      simp [Set.indicator, Set.mem_Icc, hnot]
    · have hmem : b ∈ Set.Icc (-B) B := ⟨le_of_not_gt hb_low, le_of_not_gt hb_high⟩
      have hrb_le : r b ≤ ρ_card := by
        rw [← hr.eq_mass_of_le (-B) le_rfl]
        exact hr.anti hmem.1
      have hrb_nonneg : 0 ≤ r b := by
        rw [← hr.eq_zero_of_ge B le_rfl]
        exact hr.anti hmem.2
      rw [Real.norm_eq_abs]
      simp only [Set.indicator, hmem, ↓reduceIte]
      split_ifs
      · rw [abs_le]; constructor <;> linarith
      · rw [sub_zero, abs_of_nonneg hrb_nonneg]; exact hrb_le

/-- Time dilation `b ↦ r (b / ξ)` (`0 < ξ`) preserves `IsBoundedRankProfile` with bound `ξ * B`. -/
lemma IsBoundedRankProfile.dilate
    {ρ_card B : ℝ} {r : ℝ → ℝ} (hr : IsBoundedRankProfile ρ_card B r)
    {ξ : ℝ} (hξ : 0 < ξ) :
    IsBoundedRankProfile ρ_card (ξ * B) (fun b => r (b / ξ)) where
  nonneg_mass := hr.nonneg_mass
  nonneg_bound := mul_nonneg hξ.le hr.nonneg_bound
  anti _ _ hab := hr.anti (div_le_div_of_nonneg_right hab hξ.le)
  eq_mass_of_le b hb := hr.eq_mass_of_le (b / ξ) ((div_le_iff₀ hξ).2 (by linarith))
  eq_zero_of_ge b hb := hr.eq_zero_of_ge (b / ξ) ((le_div_iff₀ hξ).2 (by linarith))

/-- **Theorem SF3a (`sylvester_layerCake_scale_covariance` — Clean-Room `P/M59794.w682970`):**
    For any rank profile `r : ℝ → ℝ` and dilation factor `ξ > 0`,
    `∫ b, (r (b / ξ) - if b < 0 then ρ_card else 0) = ξ * ∫ b, (r b - if b < 0 then ρ_card else 0)`. -/
theorem sylvester_layerCake_scale_covariance
    (ρ_card : ℝ) (r : ℝ → ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    (∫ b : ℝ, (r (b / ξ) - if b < 0 then ρ_card else 0)) =
      ξ * ∫ b : ℝ, (r b - if b < 0 then ρ_card else 0) := by
  let g : ℝ → ℝ := fun u => r u - if u < 0 then ρ_card else 0
  have hpoint : (fun b : ℝ => r (b / ξ) - if b < 0 then ρ_card else 0) =
      (fun b : ℝ => g (b / ξ)) := by
    funext b
    dsimp [g]
    have hlt : (b / ξ < 0) ↔ (b < 0) := by
      rw [div_lt_iff₀ hξ, zero_mul]
    simp only [hlt]
  rw [hpoint]
  simpa [abs_of_pos hξ] using Measure.integral_comp_div g ξ

/-- Pointwise indicator decomposition of a single threshold step `(b ≤ β) - (b < 0)`. -/
lemma threshold_step_eq_indicator (β : ℝ) :
    (fun b : ℝ => (if b ≤ β then (1 : ℝ) else 0) - (if b < 0 then (1 : ℝ) else 0)) =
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

lemma integrable_threshold_step (β : ℝ) :
    Integrable (fun b : ℝ => (if b ≤ β then (1 : ℝ) else 0) - (if b < 0 then (1 : ℝ) else 0)) := by
  rw [threshold_step_eq_indicator β]
  by_cases hβ : 0 ≤ β
  · simp only [hβ, ↓reduceIte]
    exact memLp_one_iff_integrable.1
      (memLp_indicator_const 1 measurableSet_Icc (1 : ℝ) (Or.inr (by simp)))
  · simp only [hβ, ↓reduceIte]
    exact memLp_one_iff_integrable.1
      (memLp_indicator_const 1 measurableSet_Ioo (-1 : ℝ) (Or.inr (by simp)))

/-- **Theorem SF3b (`sylvester_fundamental_threshold_integral`):**
    Exact fundamental threshold identity:
    `∫ b, ((if b ≤ β then 1 else 0) - (if b < 0 then 1 else 0)) = β` for every `β : ℝ`. -/
theorem sylvester_fundamental_threshold_integral (β : ℝ) :
    (∫ b : ℝ, ((if b ≤ β then (1 : ℝ) else 0) - (if b < 0 then (1 : ℝ) else 0))) = β := by
  rw [threshold_step_eq_indicator β]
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

/-- Multi-row diagonal sum law (`v930599` / `v602443.diag` in `P/M59794`):
    integrating `∑_{j : ρ} 1_{b ≤ β_j} - 1_{b < 0} |ρ|` recovers `∑_{j : ρ} β_j` identically. -/
theorem sylvester_diag_threshold_integral {ρ : Type} [Fintype ρ] (β : ρ → ℝ) :
    (∫ b : ℝ,
      ((∑ j : ρ, if b ≤ β j then (1 : ℝ) else 0) - if b < 0 then (Fintype.card ρ : ℝ) else 0)) =
      ∑ j : ρ, β j := by
  have hpoint :
      (fun b : ℝ =>
        (∑ j : ρ, if b ≤ β j then (1 : ℝ) else 0) - if b < 0 then (Fintype.card ρ : ℝ) else 0) =
      (fun b : ℝ =>
        ∑ j : ρ, ((if b ≤ β j then (1 : ℝ) else 0) - (if b < 0 then (1 : ℝ) else 0))) := by
    funext b
    rw [Finset.sum_sub_distrib]
    congr 1
    split_ifs <;> simp
  rw [hpoint, integral_finsetSum Finset.univ (fun j _ => integrable_threshold_step (β j))]
  exact Finset.sum_congr rfl fun j _ => sylvester_fundamental_threshold_integral (β j)

/-- Clean-room asymptotic dilation lemma (`w083745.w677707` in `P/M04161.lean:85`):
    if `ξ * a - C ≤ ξ * b` for all `ξ > 0`, sending `ξ = (|C| + 1) / (a - b) → +∞` forces `a ≤ b`. -/
lemma le_of_forall_pos_mul_sub_le {a b C : ℝ}
    (h : ∀ ξ : ℝ, 0 < ξ → ξ * a - C ≤ ξ * b) : a ≤ b := by
  by_contra hnot
  have hlt : b < a := lt_of_not_ge hnot
  have hdiff : 0 < a - b := sub_pos.2 hlt
  let ξ₀ : ℝ := (|C| + 1) / (a - b)
  have hξ₀ : 0 < ξ₀ := by positivity
  have hbound := h ξ₀ hξ₀
  have hcancel : ξ₀ * (a - b) = |C| + 1 := div_mul_cancel₀ (|C| + 1) hdiff.ne'
  have hC : C ≤ |C| := le_abs_self C
  linarith

/-- **Theorem SF3c (`sylvester_layerCake_from_scale_sandwich` — Clean-Room `P/M59794.w378135`):**
    Any positively homogeneous rank functional (`∀ ξ > 0, J_scaled ξ = ξ * J_val`) satisfying the
    `P/M59794.w682970` dilated layer-cake sandwich with bounded additive error `C` equals the
    layer-cake integral `∫ b, (r b - if b < 0 then ρ_card else 0)` **exactly**. -/
theorem sylvester_layerCake_from_scale_sandwich
    (ρ_card C J_val : ℝ) (J_scaled : ℝ → ℝ) (r : ℝ → ℝ)
    (h_homog : ∀ ξ : ℝ, 0 < ξ → J_scaled ξ = ξ * J_val)
    (h_lo : ∀ ξ : ℝ, 0 < ξ →
      (∫ b : ℝ, (r (b / ξ) - if b < 0 then ρ_card else 0)) - C ≤ J_scaled ξ)
    (h_hi : ∀ ξ : ℝ, 0 < ξ →
      J_scaled ξ ≤ ∫ b : ℝ, (r (b / ξ) - if b < 0 then ρ_card else 0)) :
    J_val = ∫ b : ℝ, (r b - if b < 0 then ρ_card else 0) := by
  set I := ∫ b : ℝ, (r b - if b < 0 then ρ_card else 0)
  apply le_antisymm
  · have h1 := h_hi 1 one_pos
    rw [h_homog 1 one_pos, sylvester_layerCake_scale_covariance ρ_card r one_pos] at h1
    linarith
  · refine le_of_forall_pos_mul_sub_le (C := C) fun ξ hξ => ?_
    have hξ_lo := h_lo ξ hξ
    rw [h_homog ξ hξ, sylvester_layerCake_scale_covariance ρ_card r hξ] at hξ_lo
    exact hξ_lo

/-!
## Section 4 (`SF4`): Decoupled Prime Localization, `star` → `NoPositiveCycle` & Good-Prime Weld
-/

/-- Clean-room matrix-threshold system `(v, x, β)` (`w911996` in `P/M64137.lean:100-104`). -/
structure ShtarkiMatrixSystem (Gen : Type) (ρ κ : Type) where
  v : Matrix ρ κ ℤ
  x : κ → Gen
  β : κ → ℝ

/-- Replace the threshold vector `β` while keeping `(v, x)` fixed (`w232864`, `P/M64137:122`). -/
def ShtarkiMatrixSystem.withBeta {Gen ρ κ : Type}
    (s : ShtarkiMatrixSystem Gen ρ κ) (β' : κ → ℝ) : ShtarkiMatrixSystem Gen ρ κ :=
  ⟨s.v, s.x, β'⟩

/-- Every row of `v` contains at least one non-zero integer entry (`w803745` support condition,
    ensuring row-stochastic Sinkhorn weights supported on `v ≠ 0` exist). -/
def HasRowSupport {ρ κ : Type} (v : Matrix ρ κ ℤ) : Prop :=
  ∀ j : ρ, ∃ i : κ, v j i ≠ 0

/-- Sinkhorn weight polytope `IsSinkhornWeight v sh w` (`w492976` in `P/M64137.lean:138-143`). -/
structure IsSinkhornWeight {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (sh : κ → ℝ) (w : ρ → κ → ℝ) : Prop where
  nonneg : ∀ j i, 0 ≤ w j i
  supp : ∀ j i, v j i = 0 → w j i = 0
  row : ∀ j, ∑ i, w j i = 1
  col : ∀ i, ∑ j, w j i = sh i

/-- Sinkhorn matrix-entropy functional (`w082968` in `P/M64137.lean:145-147`). -/
noncomputable def sinkhornEntropy {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (w : ρ → κ → ℝ) : ℝ :=
  ∑ j, ∑ i, (w j i * Real.log |(v j i : ℝ)| + Real.negMulLog (w j i))

lemma continuous_sinkhornEntropy {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) :
    Continuous (sinkhornEntropy v) := by
  unfold sinkhornEntropy
  fun_prop

/-- Compact feasible Sinkhorn weight polytope inside `[0, 1]^{ρ × κ}`. -/
def sinkhornPolytope {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) :
    Set (ρ → κ → ℝ) :=
  {w : ρ → κ → ℝ |
    (∀ j i, 0 ≤ w j i ∧ w j i ≤ 1) ∧
    (∀ j, ∑ i, w j i = 1) ∧
    (∀ j i, v j i = 0 → w j i = 0)}

lemma isClosed_sinkhornPolytope {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) : IsClosed (sinkhornPolytope v) := by
  have heq : sinkhornPolytope v =
      (⋂ j : ρ, ⋂ i : κ, {w : ρ → κ → ℝ | 0 ≤ w j i} ∩ {w : ρ → κ → ℝ | w j i ≤ 1}) ∩
      ((⋂ j : ρ, {w : ρ → κ → ℝ | (∑ i : κ, w j i) = 1}) ∩
       (⋂ j : ρ, ⋂ i : κ, {w : ρ → κ → ℝ | v j i = 0 → w j i = 0})) := by
    ext w
    simp [sinkhornPolytope]
  rw [heq]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · refine isClosed_iInter fun j => isClosed_iInter fun i => IsClosed.inter ?_ ?_
    · exact isClosed_le continuous_const (by fun_prop)
    · exact isClosed_le (by fun_prop) continuous_const
  · refine isClosed_iInter fun j => isClosed_eq (by fun_prop) continuous_const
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

lemma isCompact_sinkhornPolytope {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) : IsCompact (sinkhornPolytope v) :=
  (isCompact_univ_pi fun _ : ρ => isCompact_univ_pi fun _ : κ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_sinkhornPolytope v) (fun _ hw j _ i _ => hw.1 j i)

lemma IsSinkhornWeight.mem_sinkhornPolytope {ρ κ : Type} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ ℤ} {sh : κ → ℝ} {w : ρ → κ → ℝ} (h : IsSinkhornWeight v sh w) :
    w ∈ sinkhornPolytope v := by
  refine ⟨fun j i => ⟨h.nonneg j i, ?_⟩, h.row, h.supp⟩
  rw [← h.row j]
  exact Finset.single_le_sum (fun k _ => h.nonneg j k) (Finset.mem_univ i)

/-- Threshold subgradient predicate `IsSubgradient J s sh` (`w049128` in `P/M64137.lean:149-150`). -/
def IsSubgradient {Gen : Type}
    (J : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ], ShtarkiMatrixSystem Gen ρ κ → ℝ)
    {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (s : ShtarkiMatrixSystem Gen ρ κ) (sh : κ → ℝ) : Prop :=
  ∀ β' : κ → ℝ, J s + ∑ i : κ, sh i * (β' i - s.β i) ≤ J (s.withBeta β')

/-- Cyclical monotonicity (`NoPositiveCycle`) predicate on closed threshold trajectories:
    around any `m`-step closed cycle `β_cycle m = β_cycle 0`, total subgradient work is `≤ 0`. -/
def NoPositiveCycle {κ : Type} [Fintype κ]
    (m : ℕ) (β_cycle : ℕ → (κ → ℝ)) (sh_cycle : ℕ → (κ → ℝ)) : Prop :=
  β_cycle m = β_cycle 0 →
    ∑ k ∈ Finset.range m, (∑ i : κ, sh_cycle k i * (β_cycle (k + 1) i - β_cycle k i)) ≤ 0

/-- Telescoping proof that `IsSubgradient` forces `NoPositiveCycle` around every closed threshold
    loop (`∑_{k < m} ⟨sh_k, β_{k+1} - β_k⟩ ≤ J(s[β_m]) - J(s[β_0]) = 0`). -/
theorem shtarki_subgradient_no_positive_cycle {Gen : Type}
    (J : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ], ShtarkiMatrixSystem Gen ρ κ → ℝ)
    {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (s : ShtarkiMatrixSystem Gen ρ κ)
    (m : ℕ) (β_cycle : ℕ → (κ → ℝ)) (sh_cycle : ℕ → (κ → ℝ))
    (hsub : ∀ k ∈ Finset.range m, IsSubgradient (@J) (s.withBeta (β_cycle k)) (sh_cycle k)) :
    NoPositiveCycle m β_cycle sh_cycle := by
  intro hclosed
  have hstep : ∀ k ∈ Finset.range m,
      (∑ i : κ, sh_cycle k i * (β_cycle (k + 1) i - β_cycle k i)) ≤
        J (s.withBeta (β_cycle (k + 1))) - J (s.withBeta (β_cycle k)) := by
    intro k hk
    have h := hsub k hk (β_cycle (k + 1))
    change J (s.withBeta (β_cycle k)) +
        (∑ i : κ, sh_cycle k i * (β_cycle (k + 1) i - β_cycle k i)) ≤
        J (s.withBeta (β_cycle (k + 1))) at h
    linarith
  have hsum_le :
      (∑ k ∈ Finset.range m, (∑ i : κ, sh_cycle k i * (β_cycle (k + 1) i - β_cycle k i))) ≤
        ∑ k ∈ Finset.range m, (J (s.withBeta (β_cycle (k + 1))) - J (s.withBeta (β_cycle k))) :=
    Finset.sum_le_sum hstep
  have htele :
      (∑ k ∈ Finset.range m, (J (s.withBeta (β_cycle (k + 1))) - J (s.withBeta (β_cycle k)))) =
        J (s.withBeta (β_cycle m)) - J (s.withBeta (β_cycle 0)) :=
    Finset.sum_range_sub (fun k => J (s.withBeta (β_cycle k))) m
  rw [htele, hclosed, sub_self] at hsum_le
  exact hsum_le

/-- Clean-room **Decoupled Sylvester Localized System** (`P/M64137.w887255` + `P/M27266.v359527` +
    `P/M67195.w793857`), pairing an Archimedean `ℚ`-continuous module `(M_Q, step_Q, J)` with an
    independent prime family `Δ` and decoupled `AlgebraicClosure (ZMod p)` residue reductions
    `(res p, red p)` preserving rank and binary step joins (`red_step_sup`, `w793857`) with
    **zero `(U ∩ ℤ^B) mod p` cross-prime basis coupling**.
    **Functorial Scope Note:** Here `red` and `red_step_sup` capture the `Unit`-fiber rank and
    step-generator join preservation law (`P/M67195.w793857`), whereas MIT's full `directSum`/`map`
    matrix-functorial residue bridge (`P/M48605.v760493`, `P/M50916.v040221`, `P/M02538.v230108`)
    factors through the `ℓ`-periodic Sylvester `ℤ`-lattice `R_ℓ.T` (`b : w530795 M T` and
    `r : R_P.T.w507421 (ZMod P)`). -/
structure ShtarkiLocalizedSystem (Gen : Type) where
  M_Q : ShtarkiContinuousModule ℚ
  step_Q : Gen → ℝ → M_Q.Sub Unit
  J : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ], ShtarkiMatrixSystem Gen ρ κ → ℝ
  Δ : ℕ → ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ], ShtarkiMatrixSystem Gen ρ κ → ℝ
  res : ∀ (p : ℕ) [Fact p.Prime], ShtarkiContinuousModule (AlgebraicClosure (ZMod p))
  red : ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι], M_Q.Sub ι →o (res p).Sub ι
  rk_red : ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] (S : M_Q.Sub ι),
    (res p).rk (red p S) = M_Q.rk S
  red_step_sup : ∀ (p : ℕ) [Fact p.Prime] (x x' : Gen) (b b' : ℝ),
    red p (step_Q x b ⊔ step_Q x' b') = red p (step_Q x b) ⊔ red p (step_Q x' b')
  delta_le_J : ∀ (ℓ : ℕ), ℓ.Prime →
    ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : ShtarkiMatrixSystem Gen ρ κ),
      Δ ℓ s ≤ J s
  star_eps : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (s : ShtarkiMatrixSystem Gen ρ κ), HasRowSupport s.v →
    ∀ (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) →
    ∀ ε : ℝ, 0 < ε →
      ∃ (sh : κ → ℝ) (w : ρ → κ → ℝ),
        IsSubgradient (@J) s sh ∧
        IsSinkhornWeight s.v sh w ∧
        ∑ ℓ ∈ P, Real.log (ℓ : ℝ) * (J s - Δ ℓ s) ≤ sinkhornEntropy s.v w + ε

/-- Prime functional defect `defect_ℓ(s) := J(s) - Δ_ℓ(s)`. -/
def ShtarkiLocalizedSystem.defect {Gen : Type} (L : ShtarkiLocalizedSystem Gen) (ℓ : ℕ)
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : ShtarkiMatrixSystem Gen ρ κ) : ℝ :=
  L.J s - L.Δ ℓ s

/-- **Theorem SF4a (`shtarki_localized_defect_nonneg`):**
    Prime defect `defect_ℓ(s) = J(s) - Δ_ℓ(s)` is non-negative at every prime `ℓ`. -/
theorem shtarki_localized_defect_nonneg {Gen : Type} (L : ShtarkiLocalizedSystem Gen)
    {ℓ : ℕ} (hℓ : ℓ.Prime) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (s : ShtarkiMatrixSystem Gen ρ κ) :
    0 ≤ L.defect ℓ s :=
  sub_nonneg.2 (L.delta_le_J ℓ hℓ s)

/-- **Theorem SF4b₁ (`shtarki_localized_defect_sum_le_of_forall_eps`):**
    Direct `ε → 0⁺` closure (`∀ ε > 0, A ≤ B + ε → A ≤ B`): for any finite set of primes `P` and
    Sinkhorn weights `(sh, w)` satisfying the `ε`-guarded `star` bound for all `ε > 0`,
    `∑_{ℓ ∈ P} (log ℓ) * defect_ℓ(s) ≤ sinkhornEntropy s.v w` holds with exact `ε = 0`. -/
theorem shtarki_localized_defect_sum_le_of_forall_eps {Gen : Type}
    (L : ShtarkiLocalizedSystem Gen) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (s : ShtarkiMatrixSystem Gen ρ κ) (P : Finset ℕ)
    (sh : κ → ℝ) (w : ρ → κ → ℝ) (_ : IsSinkhornWeight s.v sh w)
    (h_eps : ∀ ε : ℝ, 0 < ε →
      ∑ ℓ ∈ P, Real.log (ℓ : ℝ) * L.defect ℓ s ≤ sinkhornEntropy s.v w + ε) :
    ∑ ℓ ∈ P, Real.log (ℓ : ℝ) * L.defect ℓ s ≤ sinkhornEntropy s.v w :=
  le_of_forall_pos_le_add h_eps

/-- **Theorem SF4b₂ (`shtarki_localized_exact_star_witness` — Ultrafilter-Free Compact Closure):**
    For **every** finite set of primes `P` and row-supported system `s`, sequential compactness of
    `sinkhornPolytope s.v` and continuity of `sinkhornEntropy s.v` along `ε_m = 1 / (m + 1) → 0`
    extract an **exact `ε = 0` Sinkhorn subgradient witness `(sh, w)`** satisfying
    `IsSubgradient L.J s sh`, `IsSinkhornWeight s.v sh w`, and
    `∑_{ℓ ∈ P} (log ℓ) * defect_ℓ(s) ≤ sinkhornEntropy s.v w`. -/
theorem shtarki_localized_exact_star_witness {Gen : Type}
    (L : ShtarkiLocalizedSystem Gen) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (s : ShtarkiMatrixSystem Gen ρ κ) (hs : HasRowSupport s.v)
    (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) :
    ∃ (sh : κ → ℝ) (w : ρ → κ → ℝ),
      IsSubgradient (@L.J) s sh ∧
      IsSinkhornWeight s.v sh w ∧
      ∑ ℓ ∈ P, Real.log (ℓ : ℝ) * L.defect ℓ s ≤ sinkhornEntropy s.v w := by
  have h_seq : ∀ m : ℕ,
      ∃ (sh : κ → ℝ) (w : ρ → κ → ℝ),
        IsSubgradient (@L.J) s sh ∧
        IsSinkhornWeight s.v sh w ∧
        ∑ ℓ ∈ P, Real.log (ℓ : ℝ) * L.defect ℓ s ≤
          sinkhornEntropy s.v w + 1 / ((m : ℝ) + 1) := by
    intro m
    exact L.star_eps s hs P hP (1 / ((m : ℝ) + 1)) (by positivity)
  choose sh_seq w_seq h_sub h_sink h_star using h_seq
  obtain ⟨w_lim, hw_mem, φ, hφ_mono, hw_conv⟩ :=
    (isCompact_sinkhornPolytope s.v).tendsto_subseq
      (fun m => (h_sink m).mem_sinkhornPolytope)
  let sh_lim : κ → ℝ := fun i => ∑ j : ρ, w_lim j i
  have h_sink_lim : IsSinkhornWeight s.v sh_lim w_lim :=
    { nonneg := fun j i => (hw_mem.1 j i).1
      supp := hw_mem.2.2
      row := hw_mem.2.1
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
  have h_sub_lim : IsSubgradient (@L.J) s sh_lim := by
    intro β'
    have h_lhs :
        Tendsto
          (fun n : ℕ => L.J s + ∑ i : κ, sh_seq (φ n) i * (β' i - s.β i))
          atTop
          (𝓝 (L.J s + ∑ i : κ, sh_lim i * (β' i - s.β i))) :=
      tendsto_const_nhds.add
        (tendsto_finsetSum Finset.univ fun i _ => (hsh_conv i).mul_const (β' i - s.β i))
    exact le_of_tendsto_of_tendsto h_lhs tendsto_const_nhds
      (Eventually.of_forall fun n => h_sub (φ n) β')
  have h_inv_zero : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_top
  have h_rhs_ent :
      Tendsto (fun n : ℕ => sinkhornEntropy s.v (w_seq (φ n)) + 1 / ((φ n : ℝ) + 1))
        atTop (𝓝 (sinkhornEntropy s.v w_lim + 0)) :=
    (((continuous_sinkhornEntropy s.v).tendsto w_lim).comp hw_conv).add h_inv_zero
  rw [add_zero] at h_rhs_ent
  have h_star_lim : ∑ ℓ ∈ P, Real.log (ℓ : ℝ) * L.defect ℓ s ≤ sinkhornEntropy s.v w_lim :=
    le_of_tendsto_of_tendsto tendsto_const_nhds h_rhs_ent
      (Eventually.of_forall fun n => h_star (φ n))
  exact ⟨sh_lim, w_lim, h_sub_lim, h_sink_lim, h_star_lim⟩

/-- **Theorem SF4c (`shtarki_localized_chebyshev_good_prime`):**
    Chebyshev log-weighted pigeonhole principle on any nonempty finite set of good candidate primes
    `P_good`: given Sinkhorn weights `(sh, w)` with
    `∑_{ℓ ∈ P_good} (log ℓ) * defect_ℓ(s) ≤ sinkhornEntropy s.v w`, selects a prime `p ∈ P_good`
    (`[Fact p.Prime]`) satisfying the **exact non-strict ratio bound**
    `defect_p(s) ≤ sinkhornEntropy s.v w / (∑_{ℓ ∈ P_good} log ℓ)`. -/
theorem shtarki_localized_chebyshev_good_prime {Gen : Type}
    (L : ShtarkiLocalizedSystem Gen) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (s : ShtarkiMatrixSystem Gen ρ κ)
    (P_good : Finset ℕ) (h_ne : P_good.Nonempty) (hP : ∀ ℓ ∈ P_good, ℓ.Prime)
    (sh : κ → ℝ) (w : ρ → κ → ℝ) (_ : IsSinkhornWeight s.v sh w)
    (h_star : ∑ ℓ ∈ P_good, Real.log (ℓ : ℝ) * L.defect ℓ s ≤ sinkhornEntropy s.v w) :
    0 < (∑ ℓ ∈ P_good, Real.log (ℓ : ℝ)) ∧
      ∃ (p : ℕ) (_ : Fact p.Prime),
        p ∈ P_good ∧
        L.defect p s ≤ sinkhornEntropy s.v w / (∑ ℓ ∈ P_good, Real.log (ℓ : ℝ)) := by
  have hlog_pos : ∀ ℓ ∈ P_good, 0 < Real.log (ℓ : ℝ) := by
    intro ℓ hℓ
    have h2 : 2 ≤ ℓ := (hP ℓ hℓ).two_le
    exact Real.log_pos (by exact_mod_cast (by omega : 1 < ℓ))
  have ⟨p₀, hp₀⟩ := h_ne
  have hsum_pos : 0 < ∑ ℓ ∈ P_good, Real.log (ℓ : ℝ) :=
    lt_of_lt_of_le (hlog_pos p₀ hp₀)
      (Finset.single_le_sum (fun ℓ hℓ => (hlog_pos ℓ hℓ).le) hp₀)
  refine ⟨hsum_pos, ?_⟩
  by_contra h_none
  have h_gt : ∀ p ∈ P_good,
      sinkhornEntropy s.v w / (∑ ℓ ∈ P_good, Real.log (ℓ : ℝ)) < L.defect p s := by
    intro p hp
    by_contra hnot
    have hle : L.defect p s ≤ sinkhornEntropy s.v w / (∑ ℓ ∈ P_good, Real.log (ℓ : ℝ)) :=
      le_of_not_gt hnot
    exact h_none ⟨p, ⟨hP p hp⟩, hp, hle⟩
  have hsum_lt :
      (∑ p ∈ P_good, Real.log (p : ℝ) *
          (sinkhornEntropy s.v w / (∑ ℓ ∈ P_good, Real.log (ℓ : ℝ)))) <
        ∑ p ∈ P_good, Real.log (p : ℝ) * L.defect p s :=
    Finset.sum_lt_sum_of_nonempty h_ne fun p hp =>
      mul_lt_mul_of_pos_left (h_gt p hp) (hlog_pos p hp)
  rw [← Finset.sum_mul, mul_div_cancel₀ _ hsum_pos.ne'] at hsum_lt
  linarith

/-- End-to-End Decoupled Weld (`SF4a + SF4b₂ + SF4c + NoPositiveCycle`):
    directly from `L : ShtarkiLocalizedSystem Gen` and `HasRowSupport s.v`, extracts an exact
    `ε = 0` Sinkhorn subgradient witness `(sh, w)` and a good prime `p ∈ P_good` with
    `0 ≤ L.defect p s ≤ sinkhornEntropy s.v w / (∑_{ℓ ∈ P_good} log ℓ)`. -/
theorem shtarki_localized_end_to_end_good_prime_weld {Gen : Type}
    (L : ShtarkiLocalizedSystem Gen) {ρ κ : Type} [Fintype ρ] [Fintype κ]
    (s : ShtarkiMatrixSystem Gen ρ κ) (hs : HasRowSupport s.v)
    (P_good : Finset ℕ) (h_ne : P_good.Nonempty) (hP : ∀ ℓ ∈ P_good, ℓ.Prime) :
    ∃ (sh : κ → ℝ) (w : ρ → κ → ℝ) (p : ℕ) (_ : Fact p.Prime),
      IsSubgradient (@L.J) s sh ∧
      IsSinkhornWeight s.v sh w ∧
      p ∈ P_good ∧
      0 ≤ L.defect p s ∧
      L.defect p s ≤ sinkhornEntropy s.v w / (∑ ℓ ∈ P_good, Real.log (ℓ : ℝ)) := by
  obtain ⟨sh, w, hsub, hsink, hstar⟩ := shtarki_localized_exact_star_witness L s hs P_good hP
  obtain ⟨_, p, hp_fact, hp_mem, hp_bound⟩ :=
    shtarki_localized_chebyshev_good_prime L s P_good h_ne hP sh w hsink hstar
  exact ⟨sh, w, p, hp_fact, hsub, hsink, hp_mem,
    shtarki_localized_defect_nonneg L (hP p hp_mem) s, hp_bound⟩

/-- Non-negativity of `sinkhornEntropy v w` for any valid `IsSinkhornWeight v sh w` on integer
    matrices (`w j i > 0 ⇒ v j i ≠ 0 ⇒ 1 ≤ |v j i| ⇒ 0 ≤ log |v j i|`, plus `0 ≤ -w log w`). -/
lemma sinkhornEntropy_nonneg_of_isSinkhornWeight {ρ κ : Type} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ ℤ} {sh : κ → ℝ} {w : ρ → κ → ℝ} (hw : IsSinkhornWeight v sh w) :
    0 ≤ sinkhornEntropy v w := by
  unfold sinkhornEntropy
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => ?_
  have hmem := hw.mem_sinkhornPolytope.1 j i
  have hnegMul : 0 ≤ Real.negMulLog (w j i) :=
    Real.negMulLog_nonneg hmem.1 hmem.2
  by_cases hw0 : w j i = 0
  · simp [hw0]
  · have hv_ne : v j i ≠ 0 := fun hv0 => hw0 (hw.supp j i hv0)
    have hv1 : (1 : ℝ) ≤ |(v j i : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |v j i| := Int.one_le_abs hv_ne
      exact_mod_cast h1
    have hlog : 0 ≤ Real.log |(v j i : ℝ)| := Real.log_nonneg hv1
    exact add_nonneg (mul_nonneg hmem.1 hlog) hnegMul

/-- Lexicographic integer value `< 2^m` of an `m`-bit prefix `p : BitPrefix m` (MSB at index `0`),
    so `lexVal (m + 1) (snocBit p b) = 2 * lexVal m p + (if b then 1 else 0)`, making threshold
    intervals `{p | lexVal m p < k}` **100% invariant under dyadic doubling `k ↦ 2 * k`**! -/
def bitPrefixLexVal : ∀ {m : ℕ}, BitPrefix m → ℕ
  | 0, _ => 0
  | _ + 1, q => 2 * bitPrefixLexVal (initBits q) + (if lastBit q then 1 else 0)

lemma bitPrefixLexVal_lt {m : ℕ} (p : BitPrefix m) : bitPrefixLexVal p < 2 ^ m := by
  induction m with
  | zero => simp [bitPrefixLexVal]
  | succ m ih =>
    have hinit := ih (initBits p)
    dsimp [bitPrefixLexVal]
    rw [Nat.pow_succ]
    cases lastBit p <;> simp <;> omega

@[simp]
lemma bitPrefixLexVal_snocBit {m : ℕ} (p : BitPrefix m) (b : Bool) :
    bitPrefixLexVal (snocBit p b) = 2 * bitPrefixLexVal p + (if b then 1 else 0) := by
  simp [bitPrefixLexVal]

lemma bitPrefixLexVal_injective : ∀ {m : ℕ}, Function.Injective (@bitPrefixLexVal m)
  | 0 => fun p₁ p₂ _ => Subsingleton.elim p₁ p₂
  | _ + 1 => by
    intro q₁ q₂ h
    dsimp [bitPrefixLexVal] at h
    have hlast : lastBit q₁ = lastBit q₂ := by
      cases h1 : lastBit q₁ <;> cases h2 : lastBit q₂ <;> simp [h1, h2] at h <;> try rfl
      all_goals omega
    have hinit_val : bitPrefixLexVal (initBits q₁) = bitPrefixLexVal (initBits q₂) := by
      rw [hlast] at h
      cases lastBit q₂ <;> simp at h <;> omega
    have hinit : initBits q₁ = initBits q₂ := bitPrefixLexVal_injective hinit_val
    rw [← snocBit_initBits_lastBit q₁, ← snocBit_initBits_lastBit q₂, hinit, hlast]

/-- Canonical lexicographic dyadic interval subspace at level `m` of dimension `k ≤ |ι| * 2^m`,
    ordered by `(e_ι i).1 * 2^m + bitPrefixLexVal p < k`, which is strictly invariant under
    `m ↦ m + 1, k ↦ 2 * k`. -/
noncomputable def lexDyadicLevelSub (K : Type) [Field K] (m : ℕ) (ι : Type) [Fintype ι]
    (e_ι : ι ≃ Fin (Fintype.card ι)) (k : ℕ) :
    Submodule K (LevelVec K m ι) where
  carrier := {g : LevelVec K m ι |
    ∀ x : ι × BitPrefix m, k ≤ (e_ι x.1).1 * 2 ^ m + bitPrefixLexVal x.2 → g x = 0}
  add_mem' {_ _} hg₁ hg₂ x hx := by simp [hg₁ x hx, hg₂ x hx]
  zero_mem' _ _ := rfl
  smul_mem' c _ hg x hx := by simp [hg x hx]

lemma doubleLevelSub_lexDyadicLevelSub (K : Type) [Field K] (m : ℕ) (ι : Type) [Fintype ι]
    (e_ι : ι ≃ Fin (Fintype.card ι)) (k : ℕ) :
    doubleLevelSub (lexDyadicLevelSub K m ι e_ι k) =
      lexDyadicLevelSub K (m + 1) ι e_ι (2 * k) := by
  have hmul_i : ∀ i : ι, (e_ι i).1 * 2 ^ (m + 1) = 2 * ((e_ι i).1 * 2 ^ m) := by
    intro i; rw [Nat.pow_succ]; ring
  ext g
  simp only [doubleLevelSub, Submodule.mem_inf, Submodule.mem_comap]
  constructor
  · rintro ⟨hf, ht⟩ ⟨i, q⟩ hge
    change 2 * k ≤ (e_ι i).1 * 2 ^ (m + 1) + bitPrefixLexVal q at hge
    rw [← snocBit_initBits_lastBit q] at hge ⊢
    rw [bitPrefixLexVal_snocBit, hmul_i i] at hge
    have hc : (if lastBit q = true then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have hk_le : k ≤ (e_ι i).1 * 2 ^ m + bitPrefixLexVal (initBits q) := by omega
    cases lastBit q
    · exact hf (i, initBits q) hk_le
    · exact ht (i, initBits q) hk_le
  · intro hg
    refine ⟨fun ⟨i, p⟩ hge => ?_, fun ⟨i, p⟩ hge => ?_⟩
    · change k ≤ (e_ι i).1 * 2 ^ m + bitPrefixLexVal p at hge
      refine hg (i, snocBit p false) ?_
      change 2 * k ≤ (e_ι i).1 * 2 ^ (m + 1) + bitPrefixLexVal (snocBit p false)
      rw [bitPrefixLexVal_snocBit, hmul_i i]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      omega
    · change k ≤ (e_ι i).1 * 2 ^ m + bitPrefixLexVal p at hge
      refine hg (i, snocBit p true) ?_
      change 2 * k ≤ (e_ι i).1 * 2 ^ (m + 1) + bitPrefixLexVal (snocBit p true)
      rw [bitPrefixLexVal_snocBit, hmul_i i]
      simp only [↓reduceIte]
      omega

lemma lexDyadicLevelSub_mono (K : Type) [Field K] (m : ℕ) (ι : Type) [Fintype ι]
    (e_ι : ι ≃ Fin (Fintype.card ι)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    lexDyadicLevelSub K m ι e_ι k₁ ≤ lexDyadicLevelSub K m ι e_ι k₂ :=
  fun _ hg x hx => hg x (hk.trans hx)

lemma lexIdx_bijective (m : ℕ) {ι : Type} [Fintype ι] (e_ι : ι ≃ Fin (Fintype.card ι)) :
    Function.Bijective
      (fun x : ι × BitPrefix m =>
        (⟨(e_ι x.1).1 * 2 ^ m + bitPrefixLexVal x.2, by
          have hi := (e_ι x.1).2
          have hp := bitPrefixLexVal_lt x.2
          have h1 : ((e_ι x.1).1 + 1) * 2 ^ m ≤ Fintype.card ι * 2 ^ m :=
            Nat.mul_le_mul_right (2 ^ m) hi
          nlinarith⟩ : Fin (Fintype.card ι * 2 ^ m))) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨i₁, p₁⟩ ⟨i₂, p₂⟩ h
    have hval : (e_ι i₁).1 * 2 ^ m + bitPrefixLexVal p₁ =
        (e_ι i₂).1 * 2 ^ m + bitPrefixLexVal p₂ := congrArg Fin.val h
    have hp₁ := bitPrefixLexVal_lt p₁
    have hp₂ := bitPrefixLexVal_lt p₂
    have hi_eq : (e_ι i₁).1 = (e_ι i₂).1 := by
      have hdiv1 : ((e_ι i₁).1 * 2 ^ m + bitPrefixLexVal p₁) / 2 ^ m = (e_ι i₁).1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by norm_num)),
          Nat.div_eq_zero_iff.2 (Or.inr hp₁), zero_add]
      have hdiv2 : ((e_ι i₂).1 * 2 ^ m + bitPrefixLexVal p₂) / 2 ^ m = (e_ι i₂).1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by norm_num)),
          Nat.div_eq_zero_iff.2 (Or.inr hp₂), zero_add]
      rw [← hdiv1, hval, hdiv2]
    have hi : i₁ = i₂ := e_ι.injective (Fin.ext hi_eq)
    subst hi
    have hp_val : bitPrefixLexVal p₁ = bitPrefixLexVal p₂ := by omega
    exact Prod.ext rfl (bitPrefixLexVal_injective hp_val)
  · simp [Fintype.card_prod]

lemma levelRank_lexDyadicLevelSub (K : Type) [Field K] (m : ℕ) (ι : Type) [Fintype ι]
    (e_ι : ι ≃ Fin (Fintype.card ι)) {k : ℕ} (hk : k ≤ Fintype.card ι * 2 ^ m) :
    levelRank (lexDyadicLevelSub K m ι e_ι k) = (k : ℝ) / (2 ^ m : ℝ) := by
  let e_lex : (ι × BitPrefix m) ≃ Fin (Fintype.card ι * 2 ^ m) :=
    Equiv.ofBijective _ (lexIdx_bijective m e_ι)
  let equivFinK : ↥(lexDyadicLevelSub K m ι e_ι k) ≃ₗ[K] (Fin k → K) :=
    { toFun := fun u i => u.1 (e_lex.symm ⟨i.1, lt_of_lt_of_le i.2 hk⟩)
      invFun := fun g =>
        ⟨fun x => if h : (e_lex x).1 < k then g ⟨(e_lex x).1, h⟩ else 0, by
          intro x hx
          dsimp
          have hnot : ¬ ((e_lex x).1 < k) := not_lt.2 hx
          simp [hnot]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun u => by
        apply Subtype.ext
        ext x
        dsimp
        split_ifs with hlt
        · simp
        · exact (u.2 x (not_lt.1 hlt)).symm
      right_inv := fun g => by
        ext i
        dsimp
        simp [i.2] }
  unfold levelRank
  rw [equivFinK.finrank_eq, Module.finrank_fin_fun]

lemma cylSub_lexDyadic_mono_of_levelRank_le (K' : Type) [Field K'] {ι : Type} [Fintype ι]
    (e_ι : ι ≃ Fin (Fintype.card ι)) {m₁ m₂ : ℕ}
    (U₁ : Submodule ℚ (LevelVec ℚ m₁ ι)) (U₂ : Submodule ℚ (LevelVec ℚ m₂ ι))
    (hrk_le : levelRank U₁ ≤ levelRank U₂) :
    cylSub m₁ (lexDyadicLevelSub K' m₁ ι e_ι (Module.finrank ℚ ↥U₁)) ≤
      cylSub m₂ (lexDyadicLevelSub K' m₂ ι e_ι (Module.finrank ℚ ↥U₂)) := by
  have hiter : ∀ (m d k : ℕ),
      cylSub m (lexDyadicLevelSub K' m ι e_ι k) =
        cylSub (m + d) (lexDyadicLevelSub K' (m + d) ι e_ι (2 ^ d * k)) := by
    intro m d k
    induction d with
    | zero => simp
    | succ d ih =>
      have hmul : 2 * (2 ^ d * k) = 2 ^ (d + 1) * k := by rw [Nat.pow_succ]; ring
      exact ih.trans ((cylSub_doubleLevelSub _).symm.trans
        (congrArg (cylSub (m + (d + 1)))
          ((doubleLevelSub_lexDyadicLevelSub K' (m + d) ι e_ι (2 ^ d * k)).trans
            (congrArg (lexDyadicLevelSub K' (m + (d + 1)) ι e_ι) hmul))))
  rcases le_total m₁ m₂ with hm | hm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [hiter m₁ d (Module.finrank ℚ ↥U₁)]
    refine (cylSub_le_iff _ _).2 (lexDyadicLevelSub_mono K' (m₁ + d) ι e_ι ?_)
    unfold levelRank at hrk_le
    have h2a : (0 : ℝ) < (2 : ℝ) ^ m₁ := by positivity
    have h2b : (0 : ℝ) < (2 : ℝ) ^ (m₁ + d) := by positivity
    have hreal : ((2 ^ d * Module.finrank ℚ ↥U₁ : ℕ) : ℝ) ≤ (Module.finrank ℚ ↥U₂ : ℝ) := by
      push_cast
      have hmul := (div_le_div_iff₀ h2a h2b).1 hrk_le
      have hpow : (2 : ℝ) ^ (m₁ + d) = (2 : ℝ) ^ m₁ * (2 : ℝ) ^ d := pow_add 2 m₁ d
      rw [hpow] at hmul
      nlinarith
    exact_mod_cast hreal
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [hiter m₂ d (Module.finrank ℚ ↥U₂)]
    refine (cylSub_le_iff _ _).2 (lexDyadicLevelSub_mono K' (m₂ + d) ι e_ι ?_)
    unfold levelRank at hrk_le
    have h2a : (0 : ℝ) < (2 : ℝ) ^ (m₂ + d) := by positivity
    have h2b : (0 : ℝ) < (2 : ℝ) ^ m₂ := by positivity
    have hreal : (Module.finrank ℚ ↥U₁ : ℝ) ≤ ((2 ^ d * Module.finrank ℚ ↥U₂ : ℕ) : ℝ) := by
      push_cast
      have hmul := (div_le_div_iff₀ h2a h2b).1 hrk_le
      have hpow : (2 : ℝ) ^ (m₂ + d) = (2 : ℝ) ^ m₂ * (2 : ℝ) ^ d := pow_add 2 m₂ d
      rw [hpow] at hmul
      nlinarith
    exact_mod_cast hreal

/-- Well-defined, level-independent, monotone, rank-preserving lexicographic Cantor-interval map
    `DyadicSub ℚ ι →o DyadicSub K' ι` for any field `K'`.
    **Scope Note:** Models `Unit`-fiber rank preservation (`rk_red`) and fractional dyadic
    step-generator join preservation (`red_step_sup`, `P/M67195.w793857`). In MIT's full
    `P/M48605.v760493` / `P/M50916.v040221` pipeline, `directSum`- and `map`-compatible residue
    homomorphisms are obtained by factoring through the Sylvester `ℤ`-lattice `T`
    (`b : w530795 M T` composed with `r : T.w507421 (ZMod P)` and `BaseChange` to `𝔽̄_P`). -/
noncomputable def dyadicLexOrderHom (K' : Type) [Field K'] {ι : Type} [Fintype ι] :
    DyadicSub ℚ ι →o DyadicSub K' ι :=
  let e_ι := Fintype.equivFin ι
  { toFun := fun S =>
      let m := S.2.choose
      let U := S.2.choose_spec.choose
      ⟨cylSub m (lexDyadicLevelSub K' m ι e_ι (Module.finrank ℚ ↥U)),
        m, lexDyadicLevelSub K' m ι e_ι (Module.finrank ℚ ↥U), rfl⟩
    monotone' := fun S T hST => by
      have hrk_le : levelRank S.2.choose_spec.choose ≤ levelRank T.2.choose_spec.choose := by
        rw [← dyadicRank_eq_levelRank S S.2.choose_spec.choose S.2.choose_spec.choose_spec,
            ← dyadicRank_eq_levelRank T T.2.choose_spec.choose T.2.choose_spec.choose_spec]
        exact (dyadicContinuousModule ℚ).rk_mono hST
      exact cylSub_lexDyadic_mono_of_levelRank_le K' e_ι
        S.2.choose_spec.choose T.2.choose_spec.choose hrk_le }

lemma rk_dyadicLexOrderHom (K' : Type) [Field K'] {ι : Type} [Fintype ι]
    (S : DyadicSub ℚ ι) :
    (dyadicContinuousModule K').rk (dyadicLexOrderHom K' S) =
      (dyadicContinuousModule ℚ).rk S := by
  set m := S.2.choose
  set U := S.2.choose_spec.choose
  have hS : S.1 = cylSub m U := S.2.choose_spec.choose_spec
  change dyadicRank (dyadicLexOrderHom K' S) = dyadicRank S
  rw [dyadicRank_eq_levelRank (dyadicLexOrderHom K' S)
        (lexDyadicLevelSub K' m ι (Fintype.equivFin ι) (Module.finrank ℚ ↥U)) rfl,
      dyadicRank_eq_levelRank S U hS]
  have hk : Module.finrank ℚ ↥U ≤ Fintype.card ι * 2 ^ m := by
    have hle := Submodule.finrank_mono (le_top : U ≤ ⊤)
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, card_bitPrefix] at hle
    exact hle
  rw [levelRank_lexDyadicLevelSub K' m ι (Fintype.equivFin ι) hk]
  rfl

/-- MSB-first lexicographic dyadic step subspace in `DyadicSub K Unit` of rank
    `min(k, 2^m) / 2^m ∈ [0, 1] ∩ ℤ[1/2]`. Because `doubleLevelSub` maps `(m, k) ↦ (m + 1, 2k)`
    on `lexDyadicLevelSub`, these subspaces form a totally ordered chain across all `(m, k)`. -/
noncomputable def msbDyadicStepSub (K : Type) [Field K] (m k : ℕ) : DyadicSub K Unit :=
  let e_unit := Fintype.equivFin Unit
  let k' := min k (2 ^ m)
  ⟨cylSub m (lexDyadicLevelSub K m Unit e_unit k'),
    m, lexDyadicLevelSub K m Unit e_unit k', rfl⟩

lemma rk_msbDyadicStepSub (K : Type) [Field K] (m k : ℕ) (hk : k ≤ 2 ^ m) :
    (dyadicContinuousModule K).rk (msbDyadicStepSub K m k) = (k : ℝ) / (2 ^ m : ℝ) := by
  have hmin : min k (2 ^ m) = k := Nat.min_eq_left hk
  have hk_card : min k (2 ^ m) ≤ Fintype.card Unit * 2 ^ m := by
    simp [hk]
  change dyadicRank (msbDyadicStepSub K m k) = _
  rw [dyadicRank_eq_levelRank (msbDyadicStepSub K m k)
        (lexDyadicLevelSub K m Unit (Fintype.equivFin Unit) (min k (2 ^ m))) rfl,
      levelRank_lexDyadicLevelSub K m Unit (Fintype.equivFin Unit) hk_card, hmin]

lemma msbDyadicStepSub_le_total (K : Type) [Field K] (m₁ k₁ m₂ k₂ : ℕ) :
    msbDyadicStepSub K m₁ k₁ ≤ msbDyadicStepSub K m₂ k₂ ∨
      msbDyadicStepSub K m₂ k₂ ≤ msbDyadicStepSub K m₁ k₁ := by
  let e_unit := Fintype.equivFin Unit
  have hiter : ∀ (m d k : ℕ),
      cylSub m (lexDyadicLevelSub K m Unit e_unit k) =
        cylSub (m + d) (lexDyadicLevelSub K (m + d) Unit e_unit (2 ^ d * k)) := by
    intro m d k
    induction d with
    | zero => simp
    | succ d ih =>
      have hmul : 2 * (2 ^ d * k) = 2 ^ (d + 1) * k := by rw [Nat.pow_succ]; ring
      exact ih.trans ((cylSub_doubleLevelSub _).symm.trans
        (congrArg (cylSub (m + (d + 1)))
          ((doubleLevelSub_lexDyadicLevelSub K (m + d) Unit e_unit (2 ^ d * k)).trans
            (congrArg (lexDyadicLevelSub K (m + (d + 1)) Unit e_unit) hmul))))
  change cylSub m₁ (lexDyadicLevelSub K m₁ Unit e_unit (min k₁ (2 ^ m₁))) ≤
      cylSub m₂ (lexDyadicLevelSub K m₂ Unit e_unit (min k₂ (2 ^ m₂))) ∨
    cylSub m₂ (lexDyadicLevelSub K m₂ Unit e_unit (min k₂ (2 ^ m₂))) ≤
      cylSub m₁ (lexDyadicLevelSub K m₁ Unit e_unit (min k₁ (2 ^ m₁)))
  rcases le_total m₁ m₂ with hm | hm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [hiter m₁ d (min k₁ (2 ^ m₁))]
    rcases le_total (2 ^ d * min k₁ (2 ^ m₁)) (min k₂ (2 ^ (m₁ + d))) with hk | hk
    · exact Or.inl ((cylSub_le_iff _ _).2 (lexDyadicLevelSub_mono K (m₁ + d) Unit e_unit hk))
    · exact Or.inr ((cylSub_le_iff _ _).2 (lexDyadicLevelSub_mono K (m₁ + d) Unit e_unit hk))
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [hiter m₂ d (min k₂ (2 ^ m₂))]
    rcases le_total (min k₁ (2 ^ (m₂ + d))) (2 ^ d * min k₂ (2 ^ m₂)) with hk | hk
    · exact Or.inl ((cylSub_le_iff _ _).2 (lexDyadicLevelSub_mono K (m₂ + d) Unit e_unit hk))
    · exact Or.inr ((cylSub_le_iff _ _).2 (lexDyadicLevelSub_mono K (m₂ + d) Unit e_unit hk))

/-- Fractional dyadic step filtration indexed by `Gen := ℕ × ℕ` (`(m, k)` realizing rank `k / 2^m`
    for `b ≤ 0` and `⊥` for `b > 0`). -/
noncomputable def dyadicStepFiltration (mk : ℕ × ℕ) (b : ℝ) :
    (dyadicContinuousModule ℚ).Sub Unit :=
  if b ≤ 0 then msbDyadicStepSub ℚ mk.1 mk.2 else ⊥

lemma dyadicStepFiltration_le_total (x x' : ℕ × ℕ) (b b' : ℝ) :
    dyadicStepFiltration x b ≤ dyadicStepFiltration x' b' ∨
      dyadicStepFiltration x' b' ≤ dyadicStepFiltration x b := by
  by_cases hb : b ≤ 0 <;> by_cases hb' : b' ≤ 0
  · simp only [dyadicStepFiltration, hb, hb', ↓reduceIte]
    exact msbDyadicStepSub_le_total ℚ x.1 x.2 x'.1 x'.2
  · simp only [dyadicStepFiltration, hb, hb', ↓reduceIte]
    exact Or.inr (bot_le : (⊥ : DyadicSub ℚ Unit) ≤ _)
  · simp only [dyadicStepFiltration, hb, hb', ↓reduceIte]
    exact Or.inl (bot_le : (⊥ : DyadicSub ℚ Unit) ≤ _)
  · simp only [dyadicStepFiltration, hb, hb', ↓reduceIte]
    exact Or.inl (le_rfl : (⊥ : DyadicSub ℚ Unit) ≤ _)

/-- Column-scaling & threshold-shift operator (`w680292` in `P/M64137.lean:127-129`). -/
def ShtarkiMatrixSystem.scaleCol {Gen ρ κ : Type} [DecidableEq κ]
    (s : ShtarkiMatrixSystem Gen ρ κ) (i₀ : κ) (q : ℤ) (c : ℝ) :
    ShtarkiMatrixSystem Gen ρ κ where
  v j i := if i = i₀ then q * s.v j i else s.v j i
  x := s.x
  β i := if i = i₀ then s.β i + c else s.β i

/-- Row-wise tropical layer-cake maximum `max_{i : v j i ≠ 0} f(j, i)` (0 if row `j` is all-zero). -/
noncomputable def rowSuppMax {ρ κ : Type} [Fintype κ]
    (v : Matrix ρ κ ℤ) (f : ρ → κ → ℝ) (j : ρ) : ℝ :=
  by
    classical
    exact
      if h : (Finset.univ.filter fun i : κ => v j i ≠ 0).Nonempty then
        (Finset.univ.filter fun i : κ => v j i ≠ 0).sup' h (f j)
      else 0

/-- Product of prime powers `∏_{ℓ ∈ P} ℓ^{v_ℓ(n)}` over distinct primes `P` divides `n`. -/
lemma prod_pow_padicValNat_dvd (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) (n : ℕ) :
    (∏ ℓ ∈ P, ℓ ^ padicValNat ℓ n) ∣ n := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p S hp_not_mem ih =>
    rw [Finset.prod_insert hp_not_mem]
    have hp_prime : p.Prime := hP p (Finset.mem_insert_self p S)
    have hS_prime : ∀ ℓ ∈ S, ℓ.Prime := fun ℓ hℓ => hP ℓ (Finset.mem_insert_of_mem hℓ)
    have hS_dvd : (∏ ℓ ∈ S, ℓ ^ padicValNat ℓ n) ∣ n := ih hS_prime
    have hp_dvd : p ^ padicValNat p n ∣ n := pow_padicValNat_dvd
    have hcop : Nat.Coprime (p ^ padicValNat p n) (∏ ℓ ∈ S, ℓ ^ padicValNat ℓ n) := by
      refine Nat.Coprime.prod_right fun ℓ hℓ => ?_
      have hne : p ≠ ℓ := fun heq => hp_not_mem (heq ▸ hℓ)
      exact ((Nat.coprime_primes hp_prime (hS_prime ℓ hℓ)).2 hne).pow _ _
    exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd hS_dvd

/-- Exact fundamental `p`-adic height bound: for any finite set of primes `P` and non-zero integer
    `z`, `∑_{ℓ ∈ P} (log ℓ) * v_ℓ(|z|) ≤ log |z|`. -/
lemma sum_log_padicValNat_le_log_abs (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime)
    {z : ℤ} (hz : z ≠ 0) :
    (∑ ℓ ∈ P, Real.log (ℓ : ℝ) * ((padicValNat ℓ z.natAbs : ℕ) : ℝ)) ≤
      Real.log |(z : ℝ)| := by
  have h_ne_zero : ∀ ℓ ∈ P, ((ℓ : ℝ) ^ padicValNat ℓ z.natAbs) ≠ 0 := fun ℓ hℓ =>
    pow_ne_zero _ (Nat.cast_ne_zero.2 (hP ℓ hℓ).ne_zero)
  have hlog_eq :
      (∑ ℓ ∈ P, Real.log (ℓ : ℝ) * ((padicValNat ℓ z.natAbs : ℕ) : ℝ)) =
        Real.log (∏ ℓ ∈ P, ((ℓ : ℝ) ^ padicValNat ℓ z.natAbs)) := by
    rw [Real.log_prod h_ne_zero]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Real.log_pow, mul_comm]
  rw [hlog_eq]
  have hprod_pos : (0 : ℝ) < ∏ ℓ ∈ P, ((ℓ : ℝ) ^ padicValNat ℓ z.natAbs) :=
    Finset.prod_pos fun ℓ hℓ => pow_pos (Nat.cast_pos.2 (hP ℓ hℓ).pos) _
  have hn_pos : 0 < z.natAbs := Int.natAbs_pos.2 hz
  have hprod_le_nat : (∏ ℓ ∈ P, ℓ ^ padicValNat ℓ z.natAbs) ≤ z.natAbs :=
    Nat.le_of_dvd hn_pos (prod_pow_padicValNat_dvd P hP z.natAbs)
  have hprod_le_real : (∏ ℓ ∈ P, ((ℓ : ℝ) ^ padicValNat ℓ z.natAbs)) ≤ |(z : ℝ)| := by
    have habs : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
      rcases Int.natAbs_eq z with h | h
      · conv_rhs => rw [h]
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
      · conv_rhs => rw [h]
        rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [← habs]
    have hcast : ((∏ ℓ ∈ P, ℓ ^ padicValNat ℓ z.natAbs : ℕ) : ℝ) =
        ∏ ℓ ∈ P, ((ℓ : ℝ) ^ padicValNat ℓ z.natAbs) := by
      push_cast
      rfl
    rw [← hcast]
    exact_mod_cast hprod_le_nat
  exact Real.log_le_log hprod_pos hprod_le_real

/-- Non-trivial constructive habitation of `ShtarkiLocalizedSystem (ℕ × ℕ)` built on our
    infinite-rank dyadic continuous modules `dyadicContinuousModule ℚ` and
    `dyadicContinuousModule (AlgebraicClosure (ZMod p))`, equipped with:
    - Fractional dyadic step filtration `step_Q (m, k) b = dyadicStepFiltration (m, k) b`
      realizing **every** fractional dyadic rank `k / 2^m ∈ [0, 1]` and preserving binary joins
      `red_step_sup` (`w793857`) across all `(m₁, k₁), (m₂, k₂) ∈ ℕ × ℕ`,
    - Archimedean tropical layer-cake functional `J(s) = ∑_j max_{v_{j,i} ≠ 0} β_i`, and
    - Full `p`-adic valuation prime functionals
      `Δ_ℓ(s) = ∑_j max_{v_{j,i} ≠ 0} (β_i - padicValNat ℓ |v_{j,i}|)`,
      satisfying `w988133.prime` multi-power `ℓ`-adic valuation scaling and `star_eps`! -/
noncomputable def canonicalDyadicLocalizedSystem : ShtarkiLocalizedSystem (ℕ × ℕ) where
  M_Q := dyadicContinuousModule ℚ
  step_Q mk b := dyadicStepFiltration mk b
  J {_ _ _ _} s := ∑ j, rowSuppMax s.v (fun _ i => s.β i) j
  Δ ℓ {_ _ _ _} s :=
    ∑ j, rowSuppMax s.v
      (fun r i => s.β i - ((padicValNat ℓ (s.v r i).natAbs : ℕ) : ℝ)) j
  res p _ := dyadicContinuousModule (AlgebraicClosure (ZMod p))
  red p _ {_ _} := dyadicLexOrderHom (AlgebraicClosure (ZMod p))
  rk_red p _ {_ _} S := rk_dyadicLexOrderHom (AlgebraicClosure (ZMod p)) S
  red_step_sup p _ x x' b b' := by
    let f : (dyadicContinuousModule ℚ).Sub Unit →o
        (dyadicContinuousModule (AlgebraicClosure (ZMod p))).Sub Unit :=
      dyadicLexOrderHom (AlgebraicClosure (ZMod p))
    change f (dyadicStepFiltration x b ⊔ dyadicStepFiltration x' b') =
      f (dyadicStepFiltration x b) ⊔ f (dyadicStepFiltration x' b')
    rcases dyadicStepFiltration_le_total x x' b b' with hle | hle
    · rw [sup_eq_right.2 hle, sup_eq_right.2 (f.monotone hle)]
    · rw [sup_eq_left.2 hle, sup_eq_left.2 (f.monotone hle)]
  delta_le_J ℓ _ {_ _ _ _} s := by
    classical
    refine Finset.sum_le_sum fun j _ => ?_
    unfold rowSuppMax
    split_ifs with hne
    · refine Finset.sup'_le hne _ fun i hi => ?_
      have hnn : (0 : ℝ) ≤ ((padicValNat ℓ (s.v j i).natAbs : ℕ) : ℝ) := Nat.cast_nonneg _
      have hle : s.β i - ((padicValNat ℓ (s.v j i).natAbs : ℕ) : ℝ) ≤ s.β i := by linarith
      exact hle.trans (Finset.le_sup' (fun k => s.β k) hi)
    · exact le_rfl
  star_eps {ρ κ _ _} s hs P hP _ hε := by
    classical
    have hne : ∀ j : ρ, (Finset.univ.filter fun i : κ => s.v j i ≠ 0).Nonempty := fun j =>
      let ⟨i, hi⟩ := hs j
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
    have hmax_ex : ∀ j : ρ, ∃ i ∈ Finset.univ.filter (fun k : κ => s.v j k ≠ 0),
        (Finset.univ.filter fun k : κ => s.v j k ≠ 0).sup' (hne j) s.β = s.β i :=
      fun j => Finset.exists_mem_eq_sup' (hne j) s.β
    choose pick hpick_mem hpick_eq using hmax_ex
    let w : ρ → κ → ℝ := fun j i => if i = pick j then 1 else 0
    let sh : κ → ℝ := fun i => ∑ j : ρ, w j i
    have hpick_ne : ∀ j : ρ, s.v j (pick j) ≠ 0 :=
      fun j => (Finset.mem_filter.1 (hpick_mem j)).2
    have hsink : IsSinkhornWeight s.v sh w :=
      { nonneg := fun j i => by dsimp [w]; split_ifs <;> norm_num
        supp := fun j i hv0 => by
          dsimp [w]
          split_ifs with heq
          · exfalso; exact hpick_ne j (heq ▸ hv0)
          · rfl
        row := fun j => by simp [w]
        col := fun _ => rfl }
    have hJ_val : ∀ (β' : κ → ℝ) (j : ρ),
        rowSuppMax s.v (fun _ i => β' i) j =
          (Finset.univ.filter fun k : κ => s.v j k ≠ 0).sup' (hne j) β' := by
      intro β' j
      unfold rowSuppMax
      simp [hne j]
    have hsub : IsSubgradient
        (fun {ρ' κ' : Type} [Fintype ρ'] [Fintype κ']
          (s' : ShtarkiMatrixSystem (ℕ × ℕ) ρ' κ') =>
          ∑ j : ρ', rowSuppMax s'.v (fun _ i => s'.β i) j) s sh := by
      intro β'
      have hsum_sh :
          (∑ i : κ, sh i * (β' i - s.β i)) = ∑ j : ρ, (β' (pick j) - s.β (pick j)) := by
        dsimp [sh, w]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp
      rw [hsum_sh, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hJ_val s.β j, hpick_eq j, show (s.withBeta β').v = s.v from rfl,
        show (s.withBeta β').β = β' from rfl, hJ_val β' j]
      have h_cancel : s.β (pick j) + (β' (pick j) - s.β (pick j)) = β' (pick j) := by ring
      rw [h_cancel]
      exact Finset.le_sup' β' (hpick_mem j)
    have hent_eq : sinkhornEntropy s.v w = ∑ j : ρ, Real.log |(s.v j (pick j) : ℝ)| := by
      unfold sinkhornEntropy
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (pick j)]
      · simp [w, Real.negMulLog_one]
      · intro i _ hne_i
        simp [w, hne_i]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ (pick j)))
    have hdef_le : ∀ ℓ ∈ P,
        (∑ j : ρ, rowSuppMax s.v (fun _ i => s.β i) j) -
          (∑ j : ρ, rowSuppMax s.v
            (fun r i => s.β i - ((padicValNat ℓ (s.v r i).natAbs : ℕ) : ℝ)) j) ≤
          ∑ j : ρ, ((padicValNat ℓ (s.v j (pick j)).natAbs : ℕ) : ℝ) := by
      intro ℓ _
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [hJ_val s.β j, hpick_eq j]
      unfold rowSuppMax
      simp only [hne j, ↓reduceDIte]
      have hge := Finset.le_sup'
        (fun i : κ => s.β i - ((padicValNat ℓ (s.v j i).natAbs : ℕ) : ℝ)) (hpick_mem j)
      linarith
    have hsum_star :
        (∑ ℓ ∈ P, Real.log (ℓ : ℝ) *
          ((∑ j : ρ, rowSuppMax s.v (fun _ i => s.β i) j) -
           (∑ j : ρ, rowSuppMax s.v
             (fun r i => s.β i - ((padicValNat ℓ (s.v r i).natAbs : ℕ) : ℝ)) j))) ≤
          sinkhornEntropy s.v w := by
      calc _ ≤ ∑ ℓ ∈ P, Real.log (ℓ : ℝ) *
              (∑ j : ρ, ((padicValNat ℓ (s.v j (pick j)).natAbs : ℕ) : ℝ)) := by
            refine Finset.sum_le_sum fun ℓ hℓ => ?_
            have h2 : 2 ≤ ℓ := (hP ℓ hℓ).two_le
            have hlog_nn : 0 ≤ Real.log (ℓ : ℝ) :=
              (Real.log_pos (by exact_mod_cast (by omega : 1 < ℓ))).le
            exact mul_le_mul_of_nonneg_left (hdef_le ℓ hℓ) hlog_nn
        _ = ∑ j : ρ, ∑ ℓ ∈ P, Real.log (ℓ : ℝ) *
              ((padicValNat ℓ (s.v j (pick j)).natAbs : ℕ) : ℝ) := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_comm
        _ ≤ ∑ j : ρ, Real.log |(s.v j (pick j) : ℝ)| :=
            Finset.sum_le_sum fun j _ => sum_log_padicValNat_le_log_abs P hP (hpick_ne j)
        _ = sinkhornEntropy s.v w := hent_eq.symm
    exact ⟨sh, w, hsub, hsink, by linarith⟩

/-- Every fractional dyadic rank `k / 2^m ∈ [0, 1]` (`k ≤ 2^m`) is achieved by
    `canonicalDyadicLocalizedSystem.step_Q (m, k) 0` and preserved across every prime residue field
    `AlgebraicClosure (ZMod p)`. -/
theorem canonicalDyadicLocalizedSystem_step_realizes_all_dyadic_ranks
    (m k : ℕ) (hk : k ≤ 2 ^ m) :
    canonicalDyadicLocalizedSystem.M_Q.rk (canonicalDyadicLocalizedSystem.step_Q (m, k) 0) =
      (k : ℝ) / (2 ^ m : ℝ) ∧
    ∀ (p : ℕ) [Fact p.Prime],
      (canonicalDyadicLocalizedSystem.res p).rk
        (canonicalDyadicLocalizedSystem.red p (canonicalDyadicLocalizedSystem.step_Q (m, k) 0)) =
      (k : ℝ) / (2 ^ m : ℝ) := by
  have hQ : canonicalDyadicLocalizedSystem.M_Q.rk
      (canonicalDyadicLocalizedSystem.step_Q (m, k) 0) = (k : ℝ) / (2 ^ m : ℝ) := by
    change (dyadicContinuousModule ℚ).rk (dyadicStepFiltration (m, k) 0) = _
    simp only [dyadicStepFiltration, le_rfl, ↓reduceIte]
    exact rk_msbDyadicStepSub ℚ m k hk
  refine ⟨hQ, fun p _ => ?_⟩
  rw [canonicalDyadicLocalizedSystem.rk_red p, hQ]

/-- Exact `ℓ`-adic valuation scaling invariance (`w988133.prime` in `P/M64137.lean:175-176`):
    multiplying column `i₀` of `s.v` by prime `ℓ` while shifting `s.β i₀` by `+ 1` leaves
    `canonicalDyadicLocalizedSystem.Δ ℓ` **identically invariant**. -/
theorem canonicalDyadicLocalizedSystem_prime_scaling
    {ℓ : ℕ} (hℓ : ℓ.Prime) {ρ κ : Type} [Fintype ρ] [Fintype κ] [DecidableEq κ]
    (s : ShtarkiMatrixSystem (ℕ × ℕ) ρ κ) (i₀ : κ) :
    canonicalDyadicLocalizedSystem.Δ ℓ (s.scaleCol i₀ (ℓ : ℤ) 1) =
      canonicalDyadicLocalizedSystem.Δ ℓ s := by
  classical
  have : Fact ℓ.Prime := ⟨hℓ⟩
  change (∑ j : ρ, rowSuppMax (s.scaleCol i₀ (ℓ : ℤ) 1).v _ j) =
    ∑ j : ρ, rowSuppMax s.v _ j
  refine Finset.sum_congr rfl fun j _ => ?_
  have hfilt :
      (Finset.univ.filter fun i : κ => (s.scaleCol i₀ (ℓ : ℤ) 1).v j i ≠ 0) =
        (Finset.univ.filter fun i : κ => s.v j i ≠ 0) := by
    ext i
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, ShtarkiMatrixSystem.scaleCol]
    by_cases hi : i = i₀
    · simp [hi, hℓ.ne_zero]
    · simp [hi]
  have hval : ∀ i ∈ Finset.univ.filter (fun k : κ => s.v j k ≠ 0),
      (s.scaleCol i₀ (ℓ : ℤ) 1).β i -
          ((padicValNat ℓ ((s.scaleCol i₀ (ℓ : ℤ) 1).v j i).natAbs : ℕ) : ℝ) =
        s.β i - ((padicValNat ℓ (s.v j i).natAbs : ℕ) : ℝ) := by
    intro i hi
    have hv_ne : s.v j i ≠ 0 := (Finset.mem_filter.1 hi).2
    dsimp only [ShtarkiMatrixSystem.scaleCol]
    split_ifs with heq
    · have hnat_ne : (s.v j i).natAbs ≠ 0 := Int.natAbs_ne_zero.2 hv_ne
      have habs_mul : ((ℓ : ℤ) * s.v j i).natAbs = ℓ * (s.v j i).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
      have hpadic : padicValNat ℓ (ℓ * (s.v j i).natAbs) =
          1 + padicValNat ℓ (s.v j i).natAbs := by
        rw [padicValNat.mul hℓ.ne_zero hnat_ne, padicValNat.self hℓ.one_lt]
      rw [habs_mul, hpadic, Nat.cast_add, Nat.cast_one]
      ring
    · rfl
  unfold rowSuppMax
  by_cases hne : (Finset.univ.filter fun i : κ => s.v j i ≠ 0).Nonempty
  · have hne' : (Finset.univ.filter fun i : κ => (s.scaleCol i₀ (ℓ : ℤ) 1).v j i ≠ 0).Nonempty := by
      rwa [hfilt]
    simp only [hne', hne, ↓reduceDIte]
    exact Finset.sup'_congr hne' hfilt fun i hi => hval i (hfilt ▸ hi)
  · have hne' : ¬ (Finset.univ.filter fun i : κ => (s.scaleCol i₀ (ℓ : ℤ) 1).v j i ≠ 0).Nonempty := by
      rwa [hfilt]
    simp only [hne', hne, ↓reduceDIte]

/-- **Wall #12 Decoupling Split Theorem (`wall12_prime_slope_naive_vs_sylvester_decoupling`):**
    Demonstrates formally why decoupling `M_ℚ` and `M_{𝔽̄_P}` via Sylvester localization resolves
    Wall #12 (for every odd prime `P ≥ 3`, e.g., Mersenne prime `P = 2^31 - 1 = 2147483647`):
    1. **Naive `(U ∩ ℤ^2) mod P` blowup:** The two 1D rational lines `U₁ = span_ℚ {(1, P)}` and
       `U₂ = span_ℚ {(1, 0)}` satisfy `finrank_ℚ (U₁ ⊔ U₂) = 2` in `ℚ²`, yet reducing those
       integer generators modulo `P` collapses `(1, P) ≡ (1, 0) (mod P)` so
       `finrank_{ZMod P} (U₁_modP ⊔ U₂_modP) = 1`, producing a full-unit log-weighted join drop
       `Real.log P * (2 - 1) = Real.log P > Real.log 2` that exceeds the maximum Sinkhorn entropy
       `sinkhornEntropy !![1, 1] !![1/2, 1/2] = Real.log 2` of the binary-join matrix `v = !![1, 1]`.
    2. **Decoupled Sylvester localization (`canonicalDyadicLocalizedSystem`):** On the binary-join
       matrix `v = !![1, 1]`, `canonicalDyadicLocalizedSystem.defect P s = 0` at **every** prime
       `P` across all fractional dyadic generators `g : Fin 2 → ℕ × ℕ`, and
       `ShtarkiLocalizedSystem (ℕ × ℕ)` is constructively inhabited with zero cross-prime coupling. -/
theorem wall12_prime_slope_naive_vs_sylvester_decoupling
    (P : ℕ) [Fact P.Prime] (hP3 : 3 ≤ P) :
    let u₁_Q : Fin 2 → ℚ := ![1, (P : ℚ)]
    let u₂_Q : Fin 2 → ℚ := ![1, 0]
    let u₁_Fp : Fin 2 → ZMod P := ![1, (P : ZMod P)]
    let u₂_Fp : Fin 2 → ZMod P := ![1, 0]
    let v_join : Matrix Unit (Fin 2) ℤ := fun _ _ => 1
    let w_half : Unit → Fin 2 → ℝ := fun _ _ => 1 / 2
    Module.finrank ℚ ↥(Submodule.span ℚ {u₁_Q} ⊔ Submodule.span ℚ {u₂_Q}) = 2 ∧
    Module.finrank (ZMod P)
      ↥(Submodule.span (ZMod P) {u₁_Fp} ⊔ Submodule.span (ZMod P) {u₂_Fp}) = 1 ∧
    sinkhornEntropy v_join w_half = Real.log 2 ∧
    sinkhornEntropy v_join w_half < Real.log (P : ℝ) ∧
    (∀ (g : Fin 2 → ℕ × ℕ) (β : Fin 2 → ℝ),
      canonicalDyadicLocalizedSystem.defect P ⟨v_join, g, β⟩ = 0) ∧
    Nonempty (ShtarkiLocalizedSystem (ℕ × ℕ)) := by
  intro u₁_Q u₂_Q u₁_Fp u₂_Fp v_join w_half
  have hP_ne_zero_Q : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have htop_Q : Submodule.span ℚ {u₁_Q} ⊔ Submodule.span ℚ {u₂_Q} = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    have hdecomp : x = ((x 1 / (P : ℚ)) • u₁_Q) + ((x 0 - x 1 / (P : ℚ)) • u₂_Q) := by
      ext i
      fin_cases i
      · dsimp [u₁_Q, u₂_Q]; ring
      · dsimp [u₁_Q, u₂_Q]
        simp [div_mul_cancel₀ _ hP_ne_zero_Q]
    rw [hdecomp]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  have hfin_Q : Module.finrank ℚ ↥(Submodule.span ℚ {u₁_Q} ⊔ Submodule.span ℚ {u₂_Q}) = 2 := by
    rw [htop_Q, finrank_top, Module.finrank_fin_fun]
  have hu_Fp_eq : u₁_Fp = u₂_Fp := by
    ext i
    fin_cases i <;> simp [u₁_Fp, u₂_Fp]
  have hu₂_ne : u₂_Fp ≠ 0 := by
    intro h0
    have h10 : (1 : ZMod P) = 0 := congrFun h0 0
    exact one_ne_zero h10
  have hfin_Fp :
      Module.finrank (ZMod P)
        ↥(Submodule.span (ZMod P) {u₁_Fp} ⊔ Submodule.span (ZMod P) {u₂_Fp}) = 1 := by
    rw [hu_Fp_eq, sup_idem, finrank_span_singleton hu₂_ne]
  have hent_join : sinkhornEntropy v_join w_half = Real.log 2 := by
    unfold sinkhornEntropy
    rw [Fintype.sum_unique, Fin.sum_univ_two]
    dsimp [v_join, w_half, Real.negMulLog]
    simp only [Int.cast_one, abs_one, Real.log_one, mul_zero, zero_add]
    rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one]
    ring
  have hent_lt_logP : sinkhornEntropy v_join w_half < Real.log (P : ℝ) := by
    rw [hent_join]
    exact Real.log_lt_log (by norm_num) (by exact_mod_cast (by omega : 2 < P))
  have hdef_zero : ∀ (g : Fin 2 → ℕ × ℕ) (β : Fin 2 → ℝ),
      canonicalDyadicLocalizedSystem.defect P ⟨v_join, g, β⟩ = 0 := by
    intro g β
    unfold ShtarkiLocalizedSystem.defect canonicalDyadicLocalizedSystem
    dsimp [v_join]
    simp
  exact ⟨hfin_Q, hfin_Fp, hent_join, hent_lt_logP, hdef_zero, ⟨canonicalDyadicLocalizedSystem⟩⟩

end ShtarkiSylvesterFunctor

/-!
## Kernel Axiom Audit (`#print axioms` on Main Theorems `SF1`–`SF4`)
-/

#print axioms ShtarkiSylvesterFunctor.sylvesterFiltration_mono
#print axioms ShtarkiSylvesterFunctor.sylvesterFiltration_top
#print axioms ShtarkiSylvesterFunctor.sylvester_pp_solution_of_retraction
#print axioms ShtarkiSylvesterFunctor.sylvester_universal_pp_solution
#print axioms ShtarkiSylvesterFunctor.sylvester_universal_pp_over_Z_Q_Fp_Fpbar
#print axioms ShtarkiSylvesterFunctor.dyadicRank_eq_levelRank
#print axioms ShtarkiSylvesterFunctor.dyadicContinuousModule
#print axioms ShtarkiSylvesterFunctor.dyadicContinuousModule_spectrum_and_density
#print axioms ShtarkiSylvesterFunctor.IsBoundedRankProfile.integrable_layerCake
#print axioms ShtarkiSylvesterFunctor.sylvester_layerCake_scale_covariance
#print axioms ShtarkiSylvesterFunctor.sylvester_fundamental_threshold_integral
#print axioms ShtarkiSylvesterFunctor.sylvester_diag_threshold_integral
#print axioms ShtarkiSylvesterFunctor.sylvester_layerCake_from_scale_sandwich
#print axioms ShtarkiSylvesterFunctor.shtarki_subgradient_no_positive_cycle
#print axioms ShtarkiSylvesterFunctor.shtarki_localized_defect_nonneg
#print axioms ShtarkiSylvesterFunctor.shtarki_localized_defect_sum_le_of_forall_eps
#print axioms ShtarkiSylvesterFunctor.shtarki_localized_exact_star_witness
#print axioms ShtarkiSylvesterFunctor.shtarki_localized_chebyshev_good_prime
#print axioms ShtarkiSylvesterFunctor.shtarki_localized_end_to_end_good_prime_weld
#print axioms ShtarkiSylvesterFunctor.canonicalDyadicLocalizedSystem
#print axioms ShtarkiSylvesterFunctor.canonicalDyadicLocalizedSystem_step_realizes_all_dyadic_ranks
#print axioms ShtarkiSylvesterFunctor.canonicalDyadicLocalizedSystem_prime_scaling
#print axioms ShtarkiSylvesterFunctor.wall12_prime_slope_naive_vs_sylvester_decoupling

