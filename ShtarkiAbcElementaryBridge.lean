import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.NatPrime
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# ShtarkiAbcElementaryBridge.lean — Zero-`sorry` Clean-Room Elementary Rational `abc` Middle Bridge

Self-contained, zero-`sorry`, zero-obfuscation Lean 4.34.1 formalization de-obfuscating and proving
unconditionally the three concrete algebraic and number-theoretic engines hidden inside the
`ShtarkiAbcWittBridge` jumper cable (`ShtarkiWaist.lean:431-450`) along the elementary Tower-4
route (`P/M69642` -> `P/M56484` `v285448` -> `P/M81580` `w607789` / `P/M19792` `w611123` ->
`P/M42316` / `P/M34862` / `P/M41697` -> `P/M63695` / `P/M53227` -> `P/M03901`):

- **Section 1 (Clean-Room Shtarki Waist & `logRad` / Radical Bucketing Arithmetic):**
  Recaps `ShtarkiContinuousModule`, `ShtarkiGeometry`, `ShtarkiArakelovDegree`, Theorems W1–W5,
  and `finDimContinuousModule`, then defines `natRad n := ∏ p ∈ n.primeFactors, p` and
  `logRad n := ∑ p ∈ n.primeFactors, Real.log (p : ℝ)` and proves coprime additivity, divisor
  monotonicity (`logRad (b * c) ≤ logRad (a * b * c)`), and prime-multiplicity bucketing
  (`P/M63695.w533247`).
- **Section 2 (Engine B1 — Unconditional Chebyshev Prime-Window & Bad-Prime Sieving Engine):**
  Constructs `P_good := P_all.filter (fun p => ¬ (p : ℤ) ∣ M_bad)` explicitly from any prime window
  `P_all` (`L_all ≤ ∑ p ∈ P_all, Real.log (p : ℝ)`) and proves unconditionally:
  `∑ p ∈ P_all.filter (fun p => (p : ℤ) ∣ M_bad), Real.log (p : ℝ) ≤ logRad M_bad.natAbs`
  and `L_all - logRad (b * c) ≤ ∑ p ∈ P_good, Real.log (p : ℝ)`.
- **Section 3 (Engine B2 — Unconditional Dimension-Excess / Siegel Auxiliary Kernel Existence):**
  Proves how `(A, d : ShtarkiArakelovDegree A)` + `resDefect p g S < ε` transfers positive kernel
  rank into `ZMod p` at a sieved good prime `p ∈ P_good`, and proves on `finDimContinuousModule F`
  (`F = ℚ` and `F = ZMod p`) that `0 < (Module.finrank F K : ℝ) → ∃ v : ι → F, v ≠ 0 ∧ v ∈ K`,
  extracting an explicit nonzero Siegel auxiliary coefficient vector `v ≠ 0` in `ZMod p`.
- **Section 4 (Engine B3 — Unconditional Multiplicity/Grid Contradiction & Homogeneous Resultant
  Elimination Over `ZMod p`):**
  1. Univariate root-multiplicity (`D < Q.rootMultiplicity x` / `D < ∑ x ∈ S, Q.rootMultiplicity x`)
     and grid-vanishing (`D < S.card`) contradictions over any field `F`,
  2. Full `d`-dimensional `[0, D]^d` grid extrapolation zero-forcing over `[CharP K p]` (`D < p`,
     clean-room `P/M19792.w611123` & `P/M81580.w611123`),
  3. Constructive vector-to-binary-form bridge `homogPolyOfVec δ v` (`v ≠ 0 → h ≠ 0 ∧ IsHomogeneous`),
  4. Exact homogeneous bivariate resultant / Bézout elimination (`P/M42316.w088942` & `w542028`,
     `P/M34862.w483675`) deriving `(X₁ * (X₀ + X₁))^(2κ + 1) = h * q₁ + ℓ^(3κ + 2) * q₂` for both
     `ℓ = X₁` and `ℓ = X₀ + X₁` whenever `δ ≤ κ`.
- **Section 5 (Master End-to-End Elementary Bridge Theorem):**
  Wires Engines B1 + B2 + B3 + Theorems W1–W5 together so `P_good` construction, `logRad` sieving,
  `𝔽_p` Siegel kernel vector extraction, and bivariate resultant elimination into
  `abcEliminationPoly κ` are 100% proved Lean 4.34.1 code rather than `Prop` assumptions.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open scoped BigOperators NNRat

namespace ShtarkiAbcElementaryBridge

/-! ## Section 1: Clean-Room Shtarki Waist Foundation & `logRad` Arithmetic -/

/-- Continuous-dimension modular subspace system over a field `K` (`w322504 K` in `P/M96269`). -/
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

/-- Rational matrix pushforward `map_ℚ` (`w373349` in `P/M33392.lean:35`). -/
def ShtarkiContinuousModule.map_Q (M : ShtarkiContinuousModule ℚ)
    {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : M.Sub ι) : M.Sub κ :=
  M.map (g.map Int.cast) S

/-- Rational restricted kernel `ker_ℚ` (`v569334` in `P/M33392.lean:36`). -/
def ShtarkiContinuousModule.ker_Q (M : ShtarkiContinuousModule ℚ)
    {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : M.Sub ι) : M.Sub ι :=
  M.ker (g.map Int.cast) S

/-- De-obfuscated core of `v746865` (`P/M32461.lean:26-67`) over `ZMod p`, synced with Trap-1
    `stepSet` (`A.v160903`) and `IsGenerated` (`A.v968609`) so true metric-completed arithmetic
    geometries inhabit `(A, d)`. -/
structure ShtarkiGeometry where
  M : ShtarkiContinuousModule ℚ
  stepSet : Set (M.Sub Unit)
  bot_mem_stepSet : (⊥ : M.Sub Unit) ∈ stepSet
  top_mem_stepSet : (⊤ : M.Sub Unit) ∈ stepSet
  IsGenerated : ∀ {ι : Type} [Fintype ι], M.Sub ι → Prop
  isGenerated_of_mem_stepSet : ∀ {U : M.Sub Unit}, U ∈ stepSet → IsGenerated U
  isGenerated_bot : ∀ {ι : Type} [Fintype ι], IsGenerated (⊥ : M.Sub ι)
  isGenerated_top : ∀ {ι : Type} [Fintype ι], IsGenerated (⊤ : M.Sub ι)
  isGenerated_inf : ∀ {ι : Type} [Fintype ι] {S T : M.Sub ι},
    IsGenerated S → IsGenerated T → IsGenerated (S ⊓ T)
  isGenerated_sup : ∀ {ι : Type} [Fintype ι] {S T : M.Sub ι},
    IsGenerated S → IsGenerated T → IsGenerated (S ⊔ T)
  isGenerated_directSum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    {S : M.Sub ι} {T : M.Sub κ},
    IsGenerated S → IsGenerated T → IsGenerated (M.directSum S T)
  isGenerated_map : ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι ℚ) {S : M.Sub ι},
    IsGenerated S → IsGenerated (M.map t S)
  isGenerated_comap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι ℚ) {S : M.Sub κ},
    IsGenerated S → IsGenerated (M.comap t S)
  primeDefect : ℕ → ∀ {ι κ : Type} [Fintype ι] [Fintype κ], Matrix κ ι ℤ → M.Sub ι → ℝ
  primeDefect_nonneg : ∀ (ℓ : ℕ) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι ℤ) (S : M.Sub ι), 0 ≤ primeDefect ℓ t S
  res : ∀ (p : ℕ) [Fact p.Prime], ShtarkiContinuousModule (ZMod p)
  red : ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι], M.Sub ι →o (res p).Sub ι
  rk_red : ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] (S : M.Sub ι),
    (res p).rk (red p S) = M.rk S
  red_directSum : ∀ (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : M.Sub ι) (T : M.Sub κ),
    red p (M.directSum S T) = (res p).directSum (red p S) (red p T)
  red_map_le : ∀ (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (res p).map (t.map Int.cast) (red p S) ≤ red p (M.map_Q t S)
  resDefect_le_primeDefect : ∀ (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (res p).rk (red p (M.map_Q t S)) -
      (res p).rk ((res p).map (t.map Int.cast) (red p S)) ≤ primeDefect p t S

/-- Residue pushforward rank-drop `rk(red_p(map_ℚ t S)) - rk(map_{𝔽_p} t (red_p S))`. -/
def ShtarkiGeometry.resDefect (A : ShtarkiGeometry) (p : ℕ) [Fact p.Prime]
    {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : ℝ :=
  (A.res p).rk (A.red p (A.M.map_Q t S)) -
    (A.res p).rk ((A.res p).map (t.map Int.cast) (A.red p S))

lemma ShtarkiGeometry.resDefect_nonneg (A : ShtarkiGeometry) (p : ℕ) [Fact p.Prime]
    {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    0 ≤ A.resDefect p t S := by
  unfold ShtarkiGeometry.resDefect
  linarith [(A.res p).rk_mono (A.red_map_le p t S)]

lemma ShtarkiGeometry.resDefect_le (A : ShtarkiGeometry) (p : ℕ) [Fact p.Prime]
    {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.resDefect p t S ≤ A.primeDefect p t S :=
  A.resDefect_le_primeDefect p t S

/-- Entrywise `ℓ^∞` supremum norm of an integer matrix (`v232916` in `P/M33392.lean:13-14`). -/
def supNormInt {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) : ℕ :=
  Finset.univ.sup fun p : κ × ι => (t p.1 p.2).natAbs

open Classical in
/-- Left coordinate projection `ι ⊕ κ → ι` (`w179921` in `P/M33392.lean:16`). -/
def inlProjMatrix (ι κ : Type) : Matrix ι (ι ⊕ κ) ℤ :=
  fun i j => if j = Sum.inl i then 1 else 0

open Classical in
/-- Right coordinate inclusion `κ → ι ⊕ κ` (`w788089` in `P/M33392.lean:18`). -/
def inrInclMatrix (ι κ : Type) : Matrix (ι ⊕ κ) κ ℤ :=
  fun j k => if j = Sum.inr k then 1 else 0

open Classical in
/-- Coordinate permutation matrix for `e : ι ≃ κ` (`w223589` in `P/M33392.lean:21`). -/
def reindexMatrix (R : Type) [CommRing R] {ι κ : Type} (e : ι ≃ κ) : Matrix κ ι R :=
  fun k i => if e i = k then 1 else 0

/-- Logarithmic row-sparsity penalty (`w522081` in `P/M33392.lean:23-24`). -/
def rowSparsityLog {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) : ℝ :=
  ∑ k : κ, Real.log (1 + ((Finset.univ.filter fun i : ι => g k i ≠ 0).card : ℝ))

/-- Right-fiber slice (`flat` in `P/M33392.lean:37`). -/
def ShtarkiGeometry.sliceRight (A : ShtarkiGeometry) {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub κ :=
  A.M.comap ((inrInclMatrix ι κ).map Int.cast) S

/-- Left-coordinate projection (`w771921` in `P/M33392.lean:38`). -/
def ShtarkiGeometry.projLeft (A : ShtarkiGeometry) {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : A.M.Sub (ι ⊕ κ)) : A.M.Sub ι :=
  A.M.map_Q (inlProjMatrix ι κ) S

/-- Coordinate reindexing along `e : ι ≃ κ` (`v639631` in `P/M33392.lean:39`). -/
def ShtarkiGeometry.reindexSub (A : ShtarkiGeometry) {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (S : A.M.Sub ι) : A.M.Sub κ :=
  A.M.map (reindexMatrix ℚ e) S

lemma ShtarkiGeometry.isGenerated_map_Q (A : ShtarkiGeometry) {ι κ : Type} [Fintype ι] [Fintype κ]
    (g : Matrix κ ι ℤ) {S : A.M.Sub ι} (hS : A.IsGenerated S) :
    A.IsGenerated (A.M.map_Q g S) :=
  A.isGenerated_map (g.map Int.cast) hS

lemma ShtarkiGeometry.isGenerated_sliceRight (A : ShtarkiGeometry)
    {ι κ : Type} [Fintype ι] [Fintype κ]
    {S : A.M.Sub (ι ⊕ κ)} (hS : A.IsGenerated S) :
    A.IsGenerated (A.sliceRight S) :=
  A.isGenerated_comap ((inrInclMatrix ι κ).map Int.cast) hS

lemma ShtarkiGeometry.isGenerated_projLeft (A : ShtarkiGeometry)
    {ι κ : Type} [Fintype ι] [Fintype κ]
    {S : A.M.Sub (ι ⊕ κ)} (hS : A.IsGenerated S) :
    A.IsGenerated (A.projLeft S) :=
  A.isGenerated_map_Q (inlProjMatrix ι κ) hS

lemma ShtarkiGeometry.isGenerated_reindexSub (A : ShtarkiGeometry)
    {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) {S : A.M.Sub ι} (hS : A.IsGenerated S) :
    A.IsGenerated (A.reindexSub e S) :=
  A.isGenerated_map (reindexMatrix ℚ e) hS

/-- De-obfuscated Arakelov degree structure (`v622112 A` in `P/M33392.lean:45-59`), guarding
    every degree law by `A.IsGenerated` (`A.v968609`) and `deg_step_entropy` by `U ∈ A.stepSet`
    (`A.v160903`) so real metric-completed arithmetic models `(A, d)` (`P/M55384.lean`) inhabit it. -/
structure ShtarkiArakelovDegree (A : ShtarkiGeometry) where
  deg : ∀ {ι : Type} [Fintype ι], A.M.Sub ι → ℝ
  nonpos : ∀ {ι : Type} [Fintype ι] (S : A.M.Sub ι), A.IsGenerated S → deg S ≤ 0
  deg_directSum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : A.M.Sub ι) (T : A.M.Sub κ),
    A.IsGenerated S → A.IsGenerated T →
    deg (A.M.directSum S T) = deg S + deg T
  deg_reindex : ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (S : A.M.Sub ι),
    A.IsGenerated S → deg (A.reindexSub e S) = deg S
  deg_step_entropy : ∀ (U : A.M.Sub Unit), U ∈ A.stepSet →
    -Real.binEntropy (A.M.rk U) ≤ deg U
  deg_pushforward : ∀ (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) →
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι),
      A.IsGenerated S →
      Function.Injective g.mulVec →
      deg S + (∑ ℓ ∈ P, Real.log (ℓ : ℝ) * A.primeDefect ℓ g S) -
        A.M.rk S * Real.log (supNormInt g : ℝ) - rowSparsityLog g ≤
        deg (A.M.map_Q g S)
  deg_cut : ∀ (P : Finset ℕ), (∀ ℓ ∈ P, ℓ.Prime) →
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)),
      A.IsGenerated S →
      deg S + (∑ ℓ ∈ P, Real.log (ℓ : ℝ) * A.primeDefect ℓ (inlProjMatrix ι κ) S) -
        (Fintype.card (ι ⊕ κ) : ℝ) * Real.log 2 ≤
        deg (A.sliceRight S) + deg (A.projLeft S)

/-- Theorem W1: Global prime-sum defect bound from `d.deg_pushforward` and `d.nonpos`. -/
theorem shtarki_global_prime_defect_bound
    (A : ShtarkiGeometry) (d : ShtarkiArakelovDegree A)
    {ι κ : Type} [Fintype ι] [Fintype κ]
    (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime)
    (g : Matrix κ ι ℤ) (hg : Function.Injective g.mulVec)
    (S : A.M.Sub ι) (hS : A.IsGenerated S) :
    ∑ ℓ ∈ P, Real.log (ℓ : ℝ) * A.primeDefect ℓ g S ≤
      -d.deg S + A.M.rk S * Real.log (supNormInt g : ℝ) + rowSparsityLog g := by
  have hpush := d.deg_pushforward P hP g S hS hg
  have hnonpos := d.nonpos (A.M.map_Q g S) (A.isGenerated_map_Q g hS)
  linarith

/-- Theorem W2: Chebyshev log-weighted prime-selection pigeonhole (`w062420` in `P/M24522`). -/
theorem shtarki_good_prime_selection
    (A : ShtarkiGeometry) {ι κ : Type} [Fintype ι] [Fintype κ]
    (P_good : Finset ℕ) (hP : ∀ p ∈ P_good, p.Prime)
    (g : Matrix κ ι ℤ) (S : A.M.Sub ι) {B ε : ℝ} (hε : 0 < ε)
    (hB : ∑ p ∈ P_good, Real.log (p : ℝ) * A.primeDefect p g S ≤ B)
    (hCheb : B < ε * ∑ p ∈ P_good, Real.log (p : ℝ)) :
    ∃ (p : ℕ) (_ : Fact p.Prime),
      p ∈ P_good ∧ A.primeDefect p g S < ε ∧ A.resDefect p g S < ε := by
  have _ := hε
  have hpig : ∃ p ∈ P_good, A.primeDefect p g S < ε := by
    by_contra h_none
    have h_ge : ∀ p ∈ P_good, ε ≤ A.primeDefect p g S :=
      fun p hp => le_of_not_gt fun hlt => h_none ⟨p, hp, hlt⟩
    have h_sum_ge : ∑ p ∈ P_good, Real.log (p : ℝ) * ε ≤
        ∑ p ∈ P_good, Real.log (p : ℝ) * A.primeDefect p g S := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp1 : (1 : ℝ) < (p : ℝ) := by
        have hp2 := (hP p hp).two_le
        exact_mod_cast (by omega : 1 < p)
      exact mul_le_mul_of_nonneg_left (h_ge p hp) (Real.log_pos hp1).le
    rw [← Finset.sum_mul, mul_comm _ ε] at h_sum_ge
    linarith
  obtain ⟨p, hp_mem, hp_lt⟩ := hpig
  have : Fact p.Prime := ⟨hP p hp_mem⟩
  exact ⟨p, inferInstance, hp_mem, hp_lt, (A.resDefect_le p g S).trans_lt hp_lt⟩

/-- Exact `ℚ → 𝔽_p` rank-nullity identity: `rk_{𝔽_p}(ker) - rk_ℚ(ker) = resDefect`. -/
theorem shtarki_residue_kernel_excess_eq
    (A : ShtarkiGeometry) (p : ℕ) [Fact p.Prime]
    {ι κ : Type} [Fintype ι] [Fintype κ]
    (g : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.res p).rk ((A.res p).ker (g.map Int.cast) (A.red p S)) -
      A.M.rk (A.M.ker_Q g S) = A.resDefect p g S := by
  have hrn_Q := A.M.rk_rank_nullity (g.map Int.cast) S
  have hrn_Fp := (A.res p).rk_rank_nullity (g.map Int.cast) (A.red p S)
  have hred_S := A.rk_red p S
  have hred_map := A.rk_red p (A.M.map_Q g S)
  unfold ShtarkiGeometry.resDefect ShtarkiContinuousModule.map_Q ShtarkiContinuousModule.ker_Q at *
  linarith

/-- Theorem W3: Image survival and two-sided kernel rank sandwich from `resDefect < ε`. -/
theorem shtarki_residue_kernel_survival
    (A : ShtarkiGeometry) (p : ℕ) [Fact p.Prime]
    {ι κ : Type} [Fintype ι] [Fintype κ]
    (g : Matrix κ ι ℤ) (S : A.M.Sub ι) {ε : ℝ}
    (hdef : A.resDefect p g S < ε) :
    A.M.rk (A.M.map_Q g S) - ε <
      (A.res p).rk ((A.res p).map (g.map Int.cast) (A.red p S)) ∧
    A.M.rk (A.M.ker_Q g S) ≤
      (A.res p).rk ((A.res p).ker (g.map Int.cast) (A.red p S)) ∧
    (A.res p).rk ((A.res p).ker (g.map Int.cast) (A.red p S)) <
      A.M.rk (A.M.ker_Q g S) + ε := by
  have hred_map := A.rk_red p (A.M.map_Q g S)
  have hexcess := shtarki_residue_kernel_excess_eq A p g S
  have hnonneg := A.resDefect_nonneg p g S
  unfold ShtarkiGeometry.resDefect at hdef hnonneg hexcess
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Theorem W4: Inductive Freshman's-Dream identity `a^(p^m) + b^(p^m) = c^(p^m)` in `ZMod p`. -/
theorem shtarki_freshmans_dream_pow_mod_p
    (p : ℕ) [Fact p.Prime] (m : ℕ) {a b c : ℤ} (hc : a + b = c) :
    ((a : ZMod p) ^ (p ^ m)) + ((b : ZMod p) ^ (p ^ m)) = ((c : ZMod p) ^ (p ^ m)) := by
  induction m with
  | zero =>
    simp only [pow_zero, pow_one]
    rw [← Int.cast_add, hc]
  | succ m ih =>
    simp only [pow_add p m 1, pow_one p, pow_mul]
    rw [← add_pow_char, ih]

/-- Frobenius-power point `(a^(p^m), b^(p^m)) ∈ (ZMod p)^2` (`w636162` in `P/M03901.lean:13`). -/
def frobPoint (p m : ℕ) (a b : ℤ) : Fin 2 → ZMod p :=
  fun i => if i = 0 then (a : ZMod p) ^ (p ^ m) else (b : ZMod p) ^ (p ^ m)

/-- Eliminated bivariate resultant `(X₁ * (X₀ + X₁))^(2κ + 1)` (`w747859` in `P/M41697.lean:85`). -/
def abcEliminationPoly (κ : ℕ) : MvPolynomial (Fin 2) ℤ :=
  (MvPolynomial.X 1 * (MvPolynomial.X 0 + MvPolynomial.X 1)) ^ (2 * κ + 1)

lemma aeval_abcEliminationPoly (p : ℕ) [Fact p.Prime] (m κ : ℕ) (a b : ℤ) :
    MvPolynomial.aeval (frobPoint p m a b) (abcEliminationPoly κ) =
      (((b : ZMod p) ^ (p ^ m)) *
        (((a : ZMod p) ^ (p ^ m)) + ((b : ZMod p) ^ (p ^ m)))) ^ (2 * κ + 1) := by
  simp only [abcEliminationPoly, map_pow, map_mul, map_add, MvPolynomial.aeval_X]
  have h0 : frobPoint p m a b 0 = (a : ZMod p) ^ (p ^ m) := rfl
  have h1 : frobPoint p m a b 1 = (b : ZMod p) ^ (p ^ m) := rfl
  rw [h1, h0]

/-- Theorem W5 (`P/M03901.lean:72-84`): `abcEliminationPoly κ` cannot vanish at `frobPoint p m a b`
    in `ZMod p` when `a + b = c` and `¬ (p : ℤ) ∣ b * c`. -/
theorem shtarki_abc_auxiliary_contradiction
    (p : ℕ) [Fact p.Prime] (m κ : ℕ) {a b c : ℤ}
    (hc : a + b = c) (hndvd : ¬ (p : ℤ) ∣ b * c) :
    MvPolynomial.aeval (frobPoint p m a b) (abcEliminationPoly κ) ≠ 0 := by
  rw [aeval_abcEliminationPoly]
  have hpb : ¬ (p : ℤ) ∣ b := fun h => hndvd (dvd_mul_of_dvd_left h c)
  have hpc : ¬ (p : ℤ) ∣ c := fun h => hndvd (dvd_mul_of_dvd_right h b)
  have hb_ne : (b : ZMod p) ≠ 0 :=
    fun h0 => hpb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).1 h0)
  have hc_ne : (c : ZMod p) ≠ 0 :=
    fun h0 => hpc ((ZMod.intCast_zmod_eq_zero_iff_dvd c p).1 h0)
  rw [shtarki_freshmans_dream_pow_mod_p p m hc]
  exact pow_ne_zero (2 * κ + 1)
    (mul_ne_zero (pow_ne_zero (p ^ m) hb_ne) (pow_ne_zero (p ^ m) hc_ne))

/-- Constructive finite-dimensional model of `ShtarkiContinuousModule K` on `Submodule K (ι → K)`. -/
abbrev projInlLin (K : Type) [Semiring K] (ι κ : Type) : (ι ⊕ κ → K) →ₗ[K] (ι → K) where
  toFun z i := z (Sum.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev projInrLin (K : Type) [Semiring K] (ι κ : Type) : (ι ⊕ κ → K) →ₗ[K] (κ → K) where
  toFun z k := z (Sum.inr k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev directSumSubmodule {K : Type} [Semiring K] {ι κ : Type}
    (S : Submodule K (ι → K)) (T : Submodule K (κ → K)) : Submodule K (ι ⊕ κ → K) :=
  S.comap (projInlLin K ι κ) ⊓ T.comap (projInrLin K ι κ)

def directSumSubmoduleEquiv {K : Type} [Semiring K] {ι κ : Type}
    (S : Submodule K (ι → K)) (T : Submodule K (κ → K)) :
    ↥(directSumSubmodule S T) ≃ₗ[K] ↥S × ↥T where
  toFun z :=
    (⟨fun i => z.1 (Sum.inl i), Submodule.mem_comap.1 (Submodule.mem_inf.1 z.2).1⟩,
     ⟨fun k => z.1 (Sum.inr k), Submodule.mem_comap.1 (Submodule.mem_inf.1 z.2).2⟩)
  invFun p :=
    ⟨Sum.elim p.1.1 p.2.1,
      Submodule.mem_inf.2 ⟨Submodule.mem_comap.2 p.1.2, Submodule.mem_comap.2 p.2.2⟩⟩
  map_add' _ _ := by apply Prod.ext <;> apply Subtype.ext <;> ext <;> rfl
  map_smul' _ _ := by apply Prod.ext <;> apply Subtype.ext <;> ext <;> rfl
  left_inv z := by apply Subtype.ext; ext (i | k) <;> rfl
  right_inv p := by apply Prod.ext <;> apply Subtype.ext <;> ext <;> rfl

def kerDomRestrictEquiv {K : Type} [Semiring K] {V W : Type}
    [AddCommMonoid V] [AddCommMonoid W] [Module K V] [Module K W]
    (f : V →ₗ[K] W) (S : Submodule K V) :
    ↥(LinearMap.ker (f.comp S.subtype)) ≃ₗ[K] ↥(S ⊓ (⊥ : Submodule K W).comap f) where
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

/-- Explicit constructive `ShtarkiContinuousModule K` on `Submodule K (ι → K)` with `rk = finrank`. -/
def finDimContinuousModule (K : Type) [Field K] : ShtarkiContinuousModule K where
  Sub ι := Submodule K (ι → K)
  directSum S T := directSumSubmodule S T
  map t S := S.map t.mulVecLin
  comap t T := T.comap t.mulVecLin
  ker t S := S ⊓ (⊥ : Submodule K (_ → K)).comap t.mulVecLin
  map_le_iff_le_comap _ _ _ := Submodule.map_le_iff_le_comap
  ker_eq _ _ := rfl
  rk S := (Module.finrank K S : ℝ)
  rk_nonneg _ := Nat.cast_nonneg _
  rk_bot := by intro ι _; simp [finrank_bot]
  rk_unit_top := by
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_unit, Nat.cast_one]
  rk_mono := by
    intro ι _ S T hST
    exact Nat.cast_le.2 (Submodule.finrank_strictMono.monotone hST)
  rk_modular := by
    intro ι _ S T
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq S T
  rk_directSum := by
    intro ι κ _ _ S T
    have heq : Module.finrank K ↥(directSumSubmodule S T) =
        Module.finrank K S + Module.finrank K T := by
      rw [(directSumSubmoduleEquiv S T).finrank_eq, Module.finrank_prod]
    exact_mod_cast heq
  rk_rank_nullity := by
    intro ι κ _ _ t S
    let f : (ι → K) →ₗ[K] (κ → K) := t.mulVecLin
    let fS : ↥S →ₗ[K] (κ → K) := f.comp S.subtype
    have hrange : LinearMap.range fS = S.map f := by
      ext y
      rw [LinearMap.mem_range, Submodule.mem_map]
      constructor
      · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    have hker : Module.finrank K ↥(LinearMap.ker fS) =
        Module.finrank K ↥(S ⊓ (⊥ : Submodule K (κ → K)).comap f) :=
      (kerDomRestrictEquiv f S).finrank_eq
    have hrn : Module.finrank K ↥(S.map f) +
        Module.finrank K ↥(S ⊓ (⊥ : Submodule K (κ → K)).comap f) = Module.finrank K ↥S := by
      rw [← hrange, ← hker]
      exact LinearMap.finrank_range_add_finrank_ker fS
    exact_mod_cast hrn

/-- Radical `rad(n) = ∏_{p ∈ primeFactors(n)} p` (`w856042` in `P/M51623.lean:10`). -/
def natRad (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p

/-- Logarithmic radical `logRad(n) = ∑_{p ∈ primeFactors(n)} log p`. -/
def logRad (n : ℕ) : ℝ :=
  ∑ p ∈ n.primeFactors, Real.log (p : ℝ)

lemma natRad_pos (n : ℕ) : 0 < natRad n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

/-- Exact identity `logRad n = Real.log (natRad n)` (`P/M63695.lean:99-100`). -/
theorem logRad_eq_log_natRad (n : ℕ) : logRad n = Real.log (natRad n : ℝ) := by
  unfold logRad natRad
  rw [Nat.cast_prod, Real.log_prod]
  intro p hp
  exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero

lemma logRad_nonneg (n : ℕ) : 0 ≤ logRad n :=
  Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p

/-- Divisor monotonicity of `logRad`: if `m ∣ n` and `n ≠ 0`, then `logRad m ≤ logRad n`. -/
theorem logRad_mono_of_dvd {m n : ℕ} (hmn : m ∣ n) (hn : n ≠ 0) :
    logRad m ≤ logRad n := by
  unfold logRad
  exact Finset.sum_le_sum_of_subset_of_nonneg (Nat.primeFactors_mono hmn hn)
    fun p _ _ => Real.log_natCast_nonneg p

/-- Coprime additivity of `logRad` (`P/M53227.lean:9-13, 174-182`). -/
theorem logRad_mul_of_coprime {x y : ℕ} (h : x.Coprime y) :
    logRad (x * y) = logRad x + logRad y := by
  unfold logRad
  rw [h.primeFactors_mul, Finset.sum_union h.disjoint_primeFactors]

/-- For `0 < a`, `0 < b`, `0 < c`, `logRad (b * c) ≤ logRad (a * b * c)`. -/
theorem logRad_bc_le_logRad_abc {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    logRad (b * c) ≤ logRad (a * b * c) := by
  refine logRad_mono_of_dvd ⟨a, ?_⟩ (mul_ne_zero (mul_ne_zero ha.ne' hb.ne') hc.ne')
  ring

/-- Clean-room Prime-Multiplicity Bucketing (`w533247` in `P/M63695.lean:48-128`):
    partitions the prime-power factorization of any `x > 0` into `r > 0` pairwise-coprime
    buckets `u : Fin r → ℕ` and remainder `w` so `x = w * ∏ e, (u e)^(e + 1)` and
    `(1 - 2 / r) * log x - logRad x ≤ ∑ e, e * log (u e)`. -/
theorem shtarki_prime_multiplicity_bucketing (x r : ℕ) (hx : 0 < x) (hr : 0 < r) :
    ∃ (w : ℕ) (u : Fin r → ℕ),
      x = w * ∏ e : Fin r, u e ^ ((e : ℕ) + 1) ∧
      (∀ e e' : Fin r, e ≠ e' → (u e).Coprime (u e')) ∧
      (1 - 2 / (r : ℝ)) * Real.log (x : ℝ) - logRad x ≤
        ∑ e : Fin r, ((e : ℕ) : ℝ) * Real.log (u e : ℝ) := by
  have hdiv : ∀ v : ℕ, 0 < v →
      1 ≤ v / ((v + r - 1) / r) ∧ v / ((v + r - 1) / r) ≤ r ∧
      ((v + r - 1) / r) * (v / ((v + r - 1) / r)) ≤ v ∧
      (1 - 2 / (r : ℝ)) * (v : ℝ) - 1 ≤
        ((v / ((v + r - 1) / r) - 1 : ℕ) : ℝ) * (((v + r - 1) / r : ℕ) : ℝ) := by
    intro v hv
    set q := (v + r - 1) / r with hq
    set k := v / q with hk
    have h1q : 1 ≤ q := by rw [hq, Nat.le_div_iff_mul_le hr]; omega
    have hrq : r * q ≤ v + r - 1 := by rw [hq, mul_comm]; exact Nat.div_mul_le_self _ _
    have hvrq : v ≤ r * q := by
      have hlt_q := Nat.lt_mul_div_succ (v + r - 1) hr
      rw [← hq, Nat.mul_succ] at hlt_q
      omega
    have hqv : q ≤ v := by
      have hrq_add : r * q + 1 ≤ v + r := by omega
      have hmulZ : (r : ℤ) * (q : ℤ) ≤ (r : ℤ) * (v : ℤ) := by
        have hr1 : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
        have hv1 : (1 : ℤ) ≤ (v : ℤ) := by exact_mod_cast hv
        have haddZ : (r : ℤ) * (q : ℤ) + 1 ≤ (v : ℤ) + (r : ℤ) := by exact_mod_cast hrq_add
        nlinarith
      have hmul : r * q ≤ r * v := by exact_mod_cast hmulZ
      exact Nat.le_of_mul_le_mul_left hmul hr
    have h1k : 1 ≤ k := by rw [hk, Nat.le_div_iff_mul_le h1q, one_mul]; exact hqv
    have hkr : k ≤ r := by rw [hk]; apply Nat.div_le_of_le_mul; linarith
    have hqkv : q * k ≤ v := by rw [hk, mul_comm]; exact Nat.div_mul_le_self _ _
    have hlt_k : v < q * (k + 1) := Nat.lt_mul_div_succ v (by omega)
    refine ⟨h1k, hkr, hqkv, ?_⟩
    have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hlt' : (v : ℝ) + 1 ≤ (q : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hlt_k
    have hrq' : (r : ℝ) * (q : ℝ) + 1 ≤ (v : ℝ) + (r : ℝ) := by
      have hnat : r * q + 1 ≤ v + r := by omega
      exact_mod_cast hnat
    rw [Nat.cast_sub h1k, Nat.cast_one]
    have hmul_lhs : ((1 - 2 / (r : ℝ)) * (v : ℝ) - 1) * (r : ℝ) =
        ((r : ℝ) - 2) * (v : ℝ) - (r : ℝ) := by
      calc ((1 - 2 / (r : ℝ)) * (v : ℝ) - 1) * (r : ℝ)
          = (1 * (r : ℝ) - (2 / (r : ℝ)) * (r : ℝ)) * (v : ℝ) - (r : ℝ) := by ring
        _ = ((r : ℝ) - 2) * (v : ℝ) - (r : ℝ) := by rw [one_mul, div_mul_cancel₀ 2 hrR.ne']
    have hmul_le : ((1 - 2 / (r : ℝ)) * (v : ℝ) - 1) * (r : ℝ) ≤
        (((k : ℝ) - 1) * (q : ℝ)) * (r : ℝ) := by
      rw [hmul_lhs]
      nlinarith [mul_le_mul_of_nonneg_left hlt' hrR.le]
    exact le_of_mul_le_mul_right hmul_le hrR
  set S := x.primeFactors
  set v := x.factorization
  let q : ℕ → ℕ := fun p => (v p + r - 1) / r
  let k : ℕ → ℕ := fun p => v p / q p
  let c : ℕ → Fin r := fun p => ⟨min (k p - 1) (r - 1), by omega⟩
  let u : Fin r → ℕ := fun e => ∏ p ∈ S.filter (fun p => c p = e), p ^ q p
  let w : ℕ := ∏ p ∈ S, p ^ (v p - q p * k p)
  have hpos : ∀ p ∈ S, 0 < v p := fun p hp =>
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 (by rw [Nat.support_factorization]; exact hp))
  have hprime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hbounds : ∀ p ∈ S, 1 ≤ k p ∧ k p ≤ r ∧ q p * k p ≤ v p ∧
      (1 - 2 / (r : ℝ)) * (v p : ℝ) - 1 ≤ ((k p - 1 : ℕ) : ℝ) * (q p : ℝ) :=
    fun p hp => hdiv (v p) (hpos p hp)
  have hcp : ∀ p ∈ S, ((c p : Fin r) : ℕ) = k p - 1 := by
    intro p hp
    obtain ⟨h1, h2, -, -⟩ := hbounds p hp
    simp only [c]
    omega
  have hfact_prod : x = ∏ p ∈ S, p ^ v p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hx.ne']
    rw [Nat.prod_factorization_eq_prod_primeFactors]
  refine ⟨w, u, ?_, ?_, ?_⟩
  · have hU : ∏ e : Fin r, u e ^ ((e : ℕ) + 1) = ∏ p ∈ S, p ^ (q p * k p) := by
      calc ∏ e : Fin r, u e ^ ((e : ℕ) + 1)
          = ∏ e : Fin r, ∏ p ∈ S.filter (fun p => c p = e),
              p ^ (q p * (((c p : Fin r) : ℕ) + 1)) := by
            refine Finset.prod_congr rfl fun e _ => ?_
            dsimp [u]
            rw [← Finset.prod_pow]
            refine Finset.prod_congr rfl fun p hp => ?_
            rw [(Finset.mem_filter.1 hp).2, pow_mul]
        _ = ∏ p ∈ S, p ^ (q p * (((c p : Fin r) : ℕ) + 1)) := Finset.prod_fiberwise S c _
        _ = ∏ p ∈ S, p ^ (q p * k p) := by
            refine Finset.prod_congr rfl fun p hp => ?_
            rw [hcp p hp, Nat.sub_add_cancel (hbounds p hp).1]
    rw [hU]
    dsimp [w]
    rw [← Finset.prod_mul_distrib]
    conv_lhs => rw [hfact_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [← pow_add, Nat.sub_add_cancel (hbounds p hp).2.2.1]
  · intro e e' hee'
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun p' hp' => ?_
    have hp1 := Finset.mem_filter.1 hp
    have hp2 := Finset.mem_filter.1 hp'
    refine Nat.Coprime.pow _ _ ((Nat.coprime_primes (hprime p hp1.1) (hprime p' hp2.1)).2 ?_)
    rintro rfl
    exact hee' (hp1.2.symm.trans hp2.2)
  · have hp_ne : ∀ p ∈ S, (p : ℝ) ≠ 0 := fun p hp => by
      exact_mod_cast (hprime p hp).ne_zero
    have hlog_x : Real.log (x : ℝ) = ∑ p ∈ S, (v p : ℝ) * Real.log (p : ℝ) := by
      conv_lhs => rw [hfact_prod]
      rw [Nat.cast_prod, Real.log_prod]
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Nat.cast_pow, Real.log_pow]
      · intro p hp
        rw [Nat.cast_pow]
        exact pow_ne_zero _ (hp_ne p hp)
    have hlog_u : ∀ e : Fin r,
        Real.log (u e : ℝ) = ∑ p ∈ S.filter (fun p => c p = e), (q p : ℝ) * Real.log (p : ℝ) := by
      intro e
      dsimp [u]
      rw [Nat.cast_prod, Real.log_prod]
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Nat.cast_pow, Real.log_pow]
      · intro p hp
        rw [Nat.cast_pow]
        exact pow_ne_zero _ (hp_ne p (Finset.mem_filter.1 hp).1)
    have hsum : ∑ e : Fin r, ((e : ℕ) : ℝ) * Real.log (u e : ℝ) =
        ∑ p ∈ S, ((k p - 1 : ℕ) : ℝ) * ((q p : ℝ) * Real.log (p : ℝ)) := by
      calc ∑ e : Fin r, ((e : ℕ) : ℝ) * Real.log (u e : ℝ)
          = ∑ e : Fin r, ∑ p ∈ S.filter (fun p => c p = e),
              (((c p : Fin r) : ℕ) : ℝ) * ((q p : ℝ) * Real.log (p : ℝ)) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [hlog_u e, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [(Finset.mem_filter.1 hp).2]
        _ = ∑ p ∈ S, (((c p : Fin r) : ℕ) : ℝ) * ((q p : ℝ) * Real.log (p : ℝ)) :=
            Finset.sum_fiberwise S c _
        _ = ∑ p ∈ S, ((k p - 1 : ℕ) : ℝ) * ((q p : ℝ) * Real.log (p : ℝ)) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            rw [hcp p hp]
    rw [hsum, hlog_x]
    unfold logRad
    change (1 - 2 / (r : ℝ)) * (∑ p ∈ S, (v p : ℝ) * Real.log (p : ℝ)) -
        (∑ p ∈ S, Real.log (p : ℝ)) ≤
      ∑ p ∈ S, ((k p - 1 : ℕ) : ℝ) * ((q p : ℝ) * Real.log (p : ℝ))
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hl : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    have hmul := mul_le_mul_of_nonneg_right (hbounds p hp).2.2.2 hl
    nlinarith

/-! ## Section 2: Engine B1 — Unconditional Chebyshev Prime-Window & Bad-Prime Sieving Engine -/

open Classical in
/-- Good primes sieved from `P_all`: those primes in `P_all` NOT dividing `M_bad`. -/
def sieveGoodPrimes (P_all : Finset ℕ) (M_bad : ℤ) : Finset ℕ :=
  P_all.filter (fun p => ¬ (p : ℤ) ∣ M_bad)

open Classical in
/-- Bad primes sieved from `P_all`: those primes in `P_all` dividing `M_bad`. -/
def sieveBadPrimes (P_all : Finset ℕ) (M_bad : ℤ) : Finset ℕ :=
  P_all.filter (fun p => (p : ℤ) ∣ M_bad)

lemma sieveGoodPrimes_prime {P_all : Finset ℕ} (hP : ∀ p ∈ P_all, p.Prime) (M_bad : ℤ) :
    ∀ p ∈ sieveGoodPrimes P_all M_bad, p.Prime :=
  fun p hp => hP p (Finset.mem_filter.1 hp).1

lemma sieveGoodPrimes_not_dvd (P_all : Finset ℕ) (M_bad : ℤ) :
    ∀ p ∈ sieveGoodPrimes P_all M_bad, ¬ (p : ℤ) ∣ M_bad :=
  fun _ hp => (Finset.mem_filter.1 hp).2

/-- Every prime `p ∈ P_all` with `(p : ℤ) ∣ M_bad` (`M_bad ≠ 0`) lies in `M_bad.natAbs.primeFactors`. -/
theorem sieveBadPrimes_subset_primeFactors
    {P_all : Finset ℕ} (hP : ∀ p ∈ P_all, p.Prime)
    {M_bad : ℤ} (hM : M_bad ≠ 0) :
    sieveBadPrimes P_all M_bad ⊆ M_bad.natAbs.primeFactors := by
  intro p hp
  have hp_mem : p ∈ P_all := (Finset.mem_filter.1 hp).1
  have hdvd_int : (p : ℤ) ∣ M_bad := (Finset.mem_filter.1 hp).2
  have hdvd_nat : p ∣ M_bad.natAbs := Int.natCast_dvd.1 hdvd_int
  have hM_nat : M_bad.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hM
  exact Nat.mem_primeFactors.2 ⟨hP p hp_mem, hdvd_nat, hM_nat⟩

open Classical in
/-- **Engine B1a (`engine_B1_bad_prime_log_sum_le_logRad`):**
    The total logarithmic weight of bad primes in `P_all` dividing `M_bad ≠ 0` is bounded above by
    `logRad M_bad.natAbs`. -/
theorem engine_B1_bad_prime_log_sum_le_logRad
    {P_all : Finset ℕ} (hP : ∀ p ∈ P_all, p.Prime)
    {M_bad : ℤ} (hM : M_bad ≠ 0) :
    ∑ p ∈ P_all.filter (fun p : ℕ => (p : ℤ) ∣ M_bad), Real.log (p : ℝ) ≤
      logRad M_bad.natAbs := by
  change ∑ p ∈ sieveBadPrimes P_all M_bad, Real.log (p : ℝ) ≤ logRad M_bad.natAbs
  unfold logRad
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (sieveBadPrimes_subset_primeFactors hP hM)
    fun p _ _ => Real.log_natCast_nonneg p

open Classical in
/-- **Engine B1b (`engine_B1_chebyshev_good_prime_window_sieve`):**
    Sieving prime divisors of `M_bad ≠ 0` out of a candidate prime window `P_all` with Chebyshev
    lower bound `L_all ≤ ∑ p ∈ P_all, Real.log p` leaves at least `L_all - logRad M_bad.natAbs`
    in logarithmic weight on `P_good := sieveGoodPrimes P_all M_bad`. -/
theorem engine_B1_chebyshev_good_prime_window_sieve
    {P_all : Finset ℕ} (hP : ∀ p ∈ P_all, p.Prime)
    {L_all : ℝ} (hCheb_all : L_all ≤ ∑ p ∈ P_all, Real.log (p : ℝ))
    {M_bad : ℤ} (hM : M_bad ≠ 0) :
    L_all - logRad M_bad.natAbs ≤
      ∑ p ∈ sieveGoodPrimes P_all M_bad, Real.log (p : ℝ) := by
  have hsplit :
      (∑ p ∈ P_all.filter (fun p : ℕ => (p : ℤ) ∣ M_bad), Real.log (p : ℝ)) +
        (∑ p ∈ P_all.filter (fun p : ℕ => ¬ (p : ℤ) ∣ M_bad), Real.log (p : ℝ)) =
      ∑ p ∈ P_all, Real.log (p : ℝ) :=
    Finset.sum_filter_add_sum_filter_not P_all (fun p : ℕ => (p : ℤ) ∣ M_bad)
      (fun p => Real.log (p : ℝ))
  have hbad :
      ∑ p ∈ P_all.filter (fun p : ℕ => (p : ℤ) ∣ M_bad), Real.log (p : ℝ) ≤
        logRad M_bad.natAbs :=
    engine_B1_bad_prime_log_sum_le_logRad hP hM
  unfold sieveGoodPrimes
  linarith

/-- **Engine B1c (`engine_B1_abc_good_prime_sieve`):**
    Specialized to `M_bad = (b : ℤ) * (c : ℤ)` for `0 < a`, `0 < b`, `0 < c`, constructs
    `P_good := sieveGoodPrimes P_all ((b : ℤ) * (c : ℤ))` and proves unconditionally:
    1. `L_all - logRad (b * c) ≤ ∑ p ∈ P_good, Real.log (p : ℝ)`, and
    2. `L_all - logRad (a * b * c) ≤ ∑ p ∈ P_good, Real.log (p : ℝ)`. -/
theorem engine_B1_abc_good_prime_sieve
    {P_all : Finset ℕ} (hP : ∀ p ∈ P_all, p.Prime)
    {L_all : ℝ} (hCheb_all : L_all ≤ ∑ p ∈ P_all, Real.log (p : ℝ))
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    L_all - logRad (b * c) ≤
      ∑ p ∈ sieveGoodPrimes P_all ((b : ℤ) * (c : ℤ)), Real.log (p : ℝ) ∧
    L_all - logRad (a * b * c) ≤
      ∑ p ∈ sieveGoodPrimes P_all ((b : ℤ) * (c : ℤ)), Real.log (p : ℝ) := by
  have hM : ((b : ℤ) * (c : ℤ)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hb.ne') (by exact_mod_cast hc.ne')
  have hnatAbs : ((b : ℤ) * (c : ℤ)).natAbs = b * c := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  have hsieve := engine_B1_chebyshev_good_prime_window_sieve hP hCheb_all hM
  rw [hnatAbs] at hsieve
  have hmono := logRad_bc_le_logRad_abc ha hb hc
  exact ⟨hsieve, by linarith⟩

/-! ## Section 3: Engine B2 — Unconditional Dimension-Excess / Siegel Auxiliary Kernel Existence -/

/-- **Engine B2a (`engine_B2_kernel_rank_excess`):**
    On any `M : ShtarkiContinuousModule K`, if `M.rk (M.map t S) ≤ κ_target` and `κ_target < M.rk S`,
    then `0 < M.rk S - κ_target ≤ M.rk (M.ker t S)`. -/
theorem engine_B2_kernel_rank_excess {K : Type} [Field K]
    (M : ShtarkiContinuousModule K) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (S : M.Sub ι) {κ_target : ℝ}
    (hmap_le : M.rk (M.map t S) ≤ κ_target) (hS_gt : κ_target < M.rk S) :
    M.rk S - κ_target ≤ M.rk (M.ker t S) ∧ 0 < M.rk (M.ker t S) := by
  have hrn := M.rk_rank_nullity t S
  exact ⟨by linarith, by linarith⟩

/-- **Engine B2b (`engine_B2_residue_kernel_pos_transfer`):**
    Given `(A : ShtarkiGeometry)`, if a Siegel constraint matrix `t_jet : Matrix κ_jet ι ℤ` has
    `A.M.rk (A.M.map_Q t_jet S) ≤ κ_target < A.M.rk S`, then at any prime `p` (`[Fact p.Prime]`):
    1. `0 < A.M.rk S - κ_target ≤ (A.res p).rk ((A.res p).ker (t_jet.map Int.cast) (A.red p S))`
       unconditionally (since `0 ≤ A.resDefect p t_jet S`), and
    2. when `A.resDefect p t_jet S < ε`, the `𝔽_p`-kernel rank is further bounded above by
       `A.M.rk (A.M.ker_Q t_jet S) + ε`. -/
theorem engine_B2_residue_kernel_pos_transfer
    (A : ShtarkiGeometry) (p : ℕ) [Fact p.Prime]
    {ι κ_jet : Type} [Fintype ι] [Fintype κ_jet]
    (t_jet : Matrix κ_jet ι ℤ) (S : A.M.Sub ι) {κ_target ε : ℝ}
    (hmap_le : A.M.rk (A.M.map_Q t_jet S) ≤ κ_target)
    (hS_gt : κ_target < A.M.rk S)
    (hdef : A.resDefect p t_jet S < ε) :
    0 < (A.res p).rk ((A.res p).ker (t_jet.map Int.cast) (A.red p S)) ∧
    A.M.rk S - κ_target ≤
      (A.res p).rk ((A.res p).ker (t_jet.map Int.cast) (A.red p S)) ∧
    (A.res p).rk ((A.res p).ker (t_jet.map Int.cast) (A.red p S)) <
      A.M.rk (A.M.ker_Q t_jet S) + ε := by
  have hQ := engine_B2_kernel_rank_excess A.M (t_jet.map Int.cast) S hmap_le hS_gt
  have hsurv := shtarki_residue_kernel_survival A p t_jet S hdef
  unfold ShtarkiContinuousModule.ker_Q at hsurv
  exact ⟨by linarith [hQ.2, hsurv.2.1], by linarith [hQ.1, hsurv.2.1], hsurv.2.2⟩

/-- **Engine B2c (`engine_B2_arakelov_sieved_prime_and_kernel_transfer`):**
    Combines Engine B1 + `(A, d : ShtarkiArakelovDegree A)` (`d.deg_pushforward` + `d.nonpos`) to
    construct `P_good := sieveGoodPrimes P_all ((b : ℤ) * (c : ℤ))` directly from an unfiltered
    prime window `P_all`, select a good prime `p ∈ P_good` (`¬ (p : ℤ) ∣ b * c`) with
    `A.resDefect p g_eval S < ε`, and transfer positive Siegel kernel rank for `t_jet` into `ZMod p`. -/
theorem engine_B2_arakelov_sieved_prime_and_kernel_transfer
    (A : ShtarkiGeometry) (d : ShtarkiArakelovDegree A)
    {ι κ_eval κ_jet : Type} [Fintype ι] [Fintype κ_eval] [Fintype κ_jet]
    (P_all : Finset ℕ) (hP : ∀ p ∈ P_all, p.Prime)
    {L_all : ℝ} (hCheb_all : L_all ≤ ∑ p ∈ P_all, Real.log (p : ℝ))
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (g_eval : Matrix κ_eval ι ℤ) (hg_inj : Function.Injective g_eval.mulVec)
    (t_jet : Matrix κ_jet ι ℤ) (S : A.M.Sub ι) (hS : A.IsGenerated S)
    {κ_target ε : ℝ} (hε : 0 < ε)
    (hmap_le : A.M.rk (A.M.map_Q t_jet S) ≤ κ_target)
    (hS_gt : κ_target < A.M.rk S)
    (hBudget : -d.deg S + A.M.rk S * Real.log (supNormInt g_eval : ℝ) + rowSparsityLog g_eval <
      ε * (L_all - logRad (b * c))) :
    ∃ (p : ℕ) (_ : Fact p.Prime),
      p ∈ sieveGoodPrimes P_all ((b : ℤ) * (c : ℤ)) ∧
      ¬ (p : ℤ) ∣ (b : ℤ) * (c : ℤ) ∧
      A.resDefect p g_eval S < ε ∧
      A.M.rk (A.M.map_Q g_eval S) - ε <
        (A.res p).rk ((A.res p).map (g_eval.map Int.cast) (A.red p S)) ∧
      0 < (A.res p).rk ((A.res p).ker (t_jet.map Int.cast) (A.red p S)) ∧
      A.M.rk S - κ_target ≤
        (A.res p).rk ((A.res p).ker (t_jet.map Int.cast) (A.red p S)) := by
  let P_good := sieveGoodPrimes P_all ((b : ℤ) * (c : ℤ))
  have hP_good : ∀ p ∈ P_good, p.Prime := sieveGoodPrimes_prime hP ((b : ℤ) * (c : ℤ))
  have hsieve := (engine_B1_abc_good_prime_sieve hP hCheb_all ha hb hc).1
  have hCheb_good :
      -d.deg S + A.M.rk S * Real.log (supNormInt g_eval : ℝ) + rowSparsityLog g_eval <
        ε * ∑ p ∈ P_good, Real.log (p : ℝ) :=
    lt_of_lt_of_le hBudget (mul_le_mul_of_nonneg_left hsieve hε.le)
  have hW1 := shtarki_global_prime_defect_bound A d P_good hP_good g_eval hg_inj S hS
  obtain ⟨p, hp_fact, hp_mem, _, hres_lt⟩ :=
    shtarki_good_prime_selection A P_good hP_good g_eval S hε hW1 hCheb_good
  have : Fact p.Prime := hp_fact
  have hsurv_eval := (shtarki_residue_kernel_survival A p g_eval S hres_lt).1
  have hQ_ker := engine_B2_kernel_rank_excess A.M (t_jet.map Int.cast) S hmap_le hS_gt
  have hexcess_jet := shtarki_residue_kernel_excess_eq A p t_jet S
  have hnonneg_jet := A.resDefect_nonneg p t_jet S
  unfold ShtarkiContinuousModule.ker_Q at hexcess_jet
  exact ⟨p, hp_fact, hp_mem, sieveGoodPrimes_not_dvd P_all _ p hp_mem,
    hres_lt, hsurv_eval, by linarith, by linarith⟩

/-- **Engine B2d (`engine_B2_finrank_pos_exists_nonzero_vec`):**
    On `Submodule F (ι → F)` over ANY field `F` (`F = ℚ` or `F = ZMod p`), positive `finrank`
    unconditionally produces an explicit nonzero vector `v ≠ 0` in `K`. -/
theorem engine_B2_finrank_pos_exists_nonzero_vec
    (F : Type) [Field F] {ι : Type}
    (K : Submodule F (ι → F))
    (hpos : 0 < (Module.finrank F K : ℝ)) :
    ∃ v : ι → F, v ≠ 0 ∧ v ∈ K := by
  have hpos_nat : 0 < Module.finrank F K := by exact_mod_cast hpos
  have hne_bot : K ≠ ⊥ := by
    rintro rfl
    rw [finrank_bot] at hpos_nat
    exact Nat.lt_irrefl 0 hpos_nat
  by_contra h_none
  refine hne_bot ((Submodule.eq_bot_iff K).2 fun v hv => ?_)
  by_contra hv0
  exact h_none ⟨v, hv0, hv⟩

/-- **Engine B2e (`engine_B2_finDim_kernel_nonzero_vec`):**
    On `finDimContinuousModule F` (`F = ℚ` or `F = ZMod p`), positive continuous kernel rank
    `0 < (finDimContinuousModule F).rk ((finDimContinuousModule F).ker t S)` produces an actual
    nonzero coefficient vector `v : ι → F` satisfying `v ≠ 0`, `v ∈ S`, and `t.mulVec v = 0`. -/
theorem engine_B2_finDim_kernel_nonzero_vec
    (F : Type) [Field F] {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι F) (S : Submodule F (ι → F))
    (hpos : 0 < (finDimContinuousModule F).rk ((finDimContinuousModule F).ker t S)) :
    ∃ v : ι → F, v ≠ 0 ∧ v ∈ S ∧ t.mulVec v = 0 := by
  obtain ⟨v, hv_ne, hv_ker⟩ :=
    engine_B2_finrank_pos_exists_nonzero_vec F ((finDimContinuousModule F).ker t S) hpos
  have hvS : v ∈ S := (Submodule.mem_inf.1 hv_ker).1
  have htv : t.mulVecLin v = 0 :=
    (Submodule.mem_bot F).1 (Submodule.mem_comap.1 (Submodule.mem_inf.1 hv_ker).2)
  exact ⟨v, hv_ne, hvS, htv⟩

/-- **Engine B2f (`engine_B2_siegel_box_principle_mod_p` — Unconditional Siegel Solver in `ZMod p`):**
    Over `ZMod p`, whenever a subspace `S : Submodule (ZMod p) (ι → ZMod p)` has dimension
    `(Fintype.card κ : ℝ) < (finDimContinuousModule (ZMod p)).rk S` (more unknowns than homogeneous
    linear jet equations `t : Matrix κ ι (ZMod p)`), there exists a nonzero vector `v : ι → ZMod p`
    with `v ≠ 0`, `v ∈ S`, and `t.mulVec v = 0`. -/
theorem engine_B2_siegel_box_principle_mod_p
    (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (ZMod p)) (S : Submodule (ZMod p) (ι → ZMod p))
    (hdim : (Fintype.card κ : ℝ) < (finDimContinuousModule (ZMod p)).rk S) :
    ∃ v : ι → ZMod p, v ≠ 0 ∧ v ∈ S ∧ t.mulVec v = 0 := by
  let M := finDimContinuousModule (ZMod p)
  have htop : M.rk (⊤ : M.Sub κ) = (Fintype.card κ : ℝ) := by
    change (Module.finrank (ZMod p) ↥(⊤ : Submodule (ZMod p) (κ → ZMod p)) : ℝ) =
      (Fintype.card κ : ℝ)
    rw [finrank_top, Module.finrank_fintype_fun_eq_card]
  have hmap_le : M.rk (M.map t S) ≤ (Fintype.card κ : ℝ) := by
    rw [← htop]
    exact M.rk_mono le_top
  have hker_pos := (engine_B2_kernel_rank_excess M t S hmap_le hdim).2
  exact engine_B2_finDim_kernel_nonzero_vec (ZMod p) t S hker_pos

/-! ## Section 4: Engine B3 — Multiplicity/Grid Contradiction & Homogeneous Resultant Elimination -/

/-- Helper multiset bound: summing element multiplicities over any `S : Finset α` never exceeds
    `Multiset.card m`. -/
lemma finset_sum_multiset_count_le_card {α : Type} [DecidableEq α]
    (m : Multiset α) (S : Finset α) :
    ∑ x ∈ S, m.count x ≤ Multiset.card m := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    by_cases ha : a ∈ S
    · have hsplit :
          ∑ x ∈ S, (a ::ₘ m).count x = (∑ x ∈ S, m.count x) + 1 := by
        rw [← Finset.add_sum_erase S _ ha, ← Finset.add_sum_erase S (fun x => m.count x) ha]
        rw [Multiset.count_cons_self]
        have herase : ∑ x ∈ S.erase a, (a ::ₘ m).count x = ∑ x ∈ S.erase a, m.count x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          exact Multiset.count_cons_of_ne (Finset.mem_erase.1 hx).1 m
        rw [herase]
        omega
      rw [hsplit, Multiset.card_cons]
      omega
    · have hsame : ∑ x ∈ S, (a ::ₘ m).count x = ∑ x ∈ S, m.count x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : x ≠ a := fun h => ha (h ▸ hx)
        exact Multiset.count_cons_of_ne hne m
      rw [hsame, Multiset.card_cons]
      omega

/-- **Engine B3a-1 (`engine_B3_univariate_sum_rootMultiplicity_le_natDegree`):**
    Over any field `F` (e.g. `F = ZMod p`), the sum of Hasse/Taylor root multiplicities of any
    polynomial `Q : Polynomial F` across any finite set `S : Finset F` is at most `Q.natDegree`. -/
theorem engine_B3_univariate_sum_rootMultiplicity_le_natDegree
    {F : Type} [Field F] (Q : Polynomial F) (S : Finset F) :
    ∑ x ∈ S, Polynomial.rootMultiplicity x Q ≤ Q.natDegree := by
  have : DecidableEq F := Classical.decEq F
  have hcount : ∑ x ∈ S, Polynomial.rootMultiplicity x Q = ∑ x ∈ S, Q.roots.count x := by
    refine Finset.sum_congr rfl fun x _ => ?_
    exact (Polynomial.count_roots Q).symm
  rw [hcount]
  exact (finset_sum_multiset_count_le_card Q.roots S).trans (Polynomial.card_roots' Q)

/-- **Engine B3a-2 (`engine_B3_univariate_taylor_jet_contradiction`):**
    Over any field `F` (in particular `F = ZMod p`), a nonzero polynomial `Q : Polynomial F` of
    `Q.natDegree ≤ D` cannot be divisible by `(X - C x) ^ (D + 1)` (nor vanish to root multiplicity
    `> D` at `x`, nor have total multiplicity `> D` across a finite set `S`). -/
theorem engine_B3_univariate_taylor_jet_contradiction
    {F : Type} [Field F] {Q : Polynomial F} {D : ℕ} (hQ : Q ≠ 0) (hdeg : Q.natDegree ≤ D)
    (x : F) (hdvd : (Polynomial.X - Polynomial.C x) ^ (D + 1) ∣ Q) :
    False := by
  have hmon : ((Polynomial.X - Polynomial.C x) ^ (D + 1)).Monic :=
    (Polynomial.monic_X_sub_C x).pow (D + 1)
  have hnd : ((Polynomial.X - Polynomial.C x) ^ (D + 1)).natDegree = D + 1 := by
    simpa [sub_eq_add_neg] using Polynomial.natDegree_pow_X_add_C (D + 1) (-x)
  have hle : D + 1 ≤ Q.natDegree := by
    rw [← hnd]
    exact hmon.natDegree_le_of_dvd hQ hdvd
  omega

theorem engine_B3_univariate_rootMultiplicity_contradiction
    {F : Type} [Field F] {Q : Polynomial F} {D : ℕ} (hQ : Q ≠ 0) (hdeg : Q.natDegree ≤ D)
    (x : F) (hmult : D < Polynomial.rootMultiplicity x Q) :
    False := by
  have hdvd : (Polynomial.X - Polynomial.C x) ^ (D + 1) ∣ Q :=
    (Polynomial.le_rootMultiplicity_iff hQ).1 hmult
  exact engine_B3_univariate_taylor_jet_contradiction hQ hdeg x hdvd

theorem engine_B3_univariate_grid_vanishing_eq_zero
    {F : Type} [Field F] {Q : Polynomial F} {D : ℕ} (hdeg : Q.natDegree ≤ D)
    {S : Finset F} (hcard : D < S.card) (hvanish : ∀ x ∈ S, Q.eval x = 0) :
    Q = 0 := by
  by_contra hQ
  have hsub : S.val ⊆ Q.roots := fun x hx => (Polynomial.mem_roots hQ).2 (hvanish x hx)
  have hle : S.card ≤ Q.natDegree := Polynomial.card_le_degree_of_subset_roots hsub
  omega

/-- **Engine B3b (`engine_B3_multivariate_grid_vanishing_charP` — Clean-Room `P/M19792.w611123`
    & `P/M81580.w611123`):**
    Over any field `K` of characteristic `p` (specifically `K = ZMod p`), if `D < p` and a
    `d`-variate polynomial `H : MvPolynomial (Fin d) K` of `H.totalDegree ≤ D` vanishes at every
    integer grid point `ω ∈ [0, D]^d`, then `H = 0`. -/
theorem engine_B3_multivariate_grid_vanishing_charP
    {K : Type} [Field K] {p d D : ℕ} [CharP K p] (hDp : D < p)
    {H : MvPolynomial (Fin d) K} (hH : H.totalDegree ≤ D)
    (hgrid : ∀ ω : Fin d → ℤ, (∀ i : Fin d, 0 ≤ ω i ∧ ω i ≤ (D : ℤ)) →
      MvPolynomial.eval (fun i => (ω i : K)) H = 0) :
    H = 0 := by
  have : DecidableEq K := Classical.decEq K
  by_contra hH_ne
  let S : Finset K := (Finset.range (D + 1)).image (fun k : ℕ => (k : K))
  have hinj : Set.InjOn (fun k : ℕ => (k : K)) (Finset.range (D + 1) : Set ℕ) := by
    intro a ha_mem b hb_mem hab
    have ha : a < p := by
      have ha' : a < D + 1 := Finset.mem_range.1 ha_mem
      omega
    have hb : b < p := by
      have hb' : b < D + 1 := Finset.mem_range.1 hb_mem
      omega
    rw [CharP.cast_eq_iff_mod_eq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hab
    exact hab
  have hcard : S.card = D + 1 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hfilt :
      Finset.filter (fun f : Fin d → K => MvPolynomial.eval f H = 0)
        (Fintype.piFinset fun _ : Fin d => S) =
      Fintype.piFinset fun _ : Fin d => S := by
    refine Finset.filter_true_of_mem fun f hf => ?_
    have hf_mem : ∀ i : Fin d, ∃ k ∈ Finset.range (D + 1), (k : K) = f i :=
      fun i => Finset.mem_image.1 (Fintype.mem_piFinset.1 hf i)
    choose k hk hkf using hf_mem
    have hω := hgrid (fun i => (k i : ℤ)) fun i => by
      have hlt : k i < D + 1 := Finset.mem_range.1 (hk i)
      omega
    have hfeq : (fun i : Fin d => ((k i : ℤ) : K)) = f := by
      funext i
      rw [Int.cast_natCast, hkf i]
    rwa [hfeq] at hω
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hH_ne S
  rw [hfilt, Fintype.card_piFinset_const, hcard] at hsz
  have hD_pos : (0 : NNRat) < (D : NNRat) + 1 := by positivity
  have hpow_ne : ((D : NNRat) + 1) ^ d ≠ 0 := pow_ne_zero d hD_pos.ne'
  push_cast at hsz
  rw [div_self hpow_ne, le_div_iff₀ hD_pos, one_mul] at hsz
  have hdeg_lt : D + 1 ≤ H.totalDegree := by exact_mod_cast hsz
  omega

/-- Homogeneous degree-`δ` exponent `(i, δ - i) : Fin 2 →₀ ℕ` for `i : Fin (δ + 1)`. -/
def homogExp (δ : ℕ) (i : Fin (δ + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single (0 : Fin 2) (i : ℕ) + Finsupp.single (1 : Fin 2) (δ - (i : ℕ))

lemma homogExp_apply_zero (δ : ℕ) (i : Fin (δ + 1)) :
    homogExp δ i 0 = (i : ℕ) := by
  rw [homogExp, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide), add_zero]

lemma homogExp_apply_one (δ : ℕ) (i : Fin (δ + 1)) :
    homogExp δ i 1 = δ - (i : ℕ) := by
  rw [homogExp, Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide),
    Finsupp.single_eq_same, zero_add]

lemma homogExp_injective (δ : ℕ) : Function.Injective (homogExp δ) := by
  intro i j hij
  have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) hij
  simp only [homogExp_apply_zero] at h0
  exact Fin.ext h0

lemma homogExp_degree (δ : ℕ) (i : Fin (δ + 1)) :
    (homogExp δ i).degree = δ := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two, homogExp_apply_zero, homogExp_apply_one]
  have hi : (i : ℕ) < δ + 1 := i.2
  omega

/-- **Engine B3c (`homogPolyOfVec`):**
    Constructive bridge mapping any Siegel kernel vector `v : Fin (δ + 1) → F` (`v ≠ 0`) to the
    nonzero homogeneous binary form `∑_{i=0}^δ v_i * X₀^i * X₁^(δ - i)` of degree `δ`. -/
def homogPolyOfVec {F : Type} [CommRing F] (δ : ℕ) (v : Fin (δ + 1) → F) :
    MvPolynomial (Fin 2) F :=
  ∑ i : Fin (δ + 1), MvPolynomial.monomial (homogExp δ i) (v i)

theorem homogPolyOfVec_eq_sum_X_pow {F : Type} [CommRing F] (δ : ℕ) (v : Fin (δ + 1) → F) :
    homogPolyOfVec δ v =
      ∑ i : Fin (δ + 1),
        MvPolynomial.C (v i) * MvPolynomial.X 0 ^ (i : ℕ) *
          MvPolynomial.X 1 ^ (δ - (i : ℕ)) := by
  unfold homogPolyOfVec
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
    homogExp_apply_zero, homogExp_apply_one, mul_assoc]

theorem homogPolyOfVec_isHomogeneous {F : Type} [CommRing F] (δ : ℕ) (v : Fin (δ + 1) → F) :
    (homogPolyOfVec δ v).IsHomogeneous δ := by
  unfold homogPolyOfVec
  exact MvPolynomial.IsHomogeneous.sum Finset.univ _ δ fun i _ =>
    MvPolynomial.isHomogeneous_monomial (v i) (homogExp_degree δ i)

lemma coeff_homogPolyOfVec {F : Type} [CommRing F] (δ : ℕ) (v : Fin (δ + 1) → F)
    (j : Fin (δ + 1)) :
    (homogPolyOfVec δ v).coeff (homogExp δ j) = v j := by
  unfold homogPolyOfVec
  rw [MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single j]
  · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
  · intro i _ hij
    have hne : homogExp δ i ≠ homogExp δ j := fun h => hij (homogExp_injective δ h)
    rw [MvPolynomial.coeff_monomial, ite_eq_right hne]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

theorem homogPolyOfVec_ne_zero {F : Type} [CommRing F] (δ : ℕ) {v : Fin (δ + 1) → F}
    (hv : v ≠ 0) :
    homogPolyOfVec δ v ≠ 0 := by
  intro hzero
  apply hv
  funext j
  have hcj := coeff_homogPolyOfVec δ v j
  rw [hzero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcj
  exact hcj.symm

section HomogeneousBivariateElimination

open MvPolynomial

/-- Clean-room `P/M42316.w810712`: every homogeneous binary form `F` of degree `n` decomposes as
    `F = C c * X 0 ^ n + X 1 * r` with `r` homogeneous of degree `n - 1`. -/
theorem homog_fin2_decomp {K : Type} [Field K] {n : ℕ} {F : MvPolynomial (Fin 2) K}
    (hF : F.IsHomogeneous n) :
    ∃ (c : K) (r : MvPolynomial (Fin 2) K),
      r.IsHomogeneous (n - 1) ∧ (n = 0 → r = 0) ∧
      F = C c * X 0 ^ n + X 1 * r := by
  have key : ∀ s : Finset (Fin 2 →₀ ℕ), (∀ d ∈ s, d.degree = n) →
      ∃ (c : K) (r : MvPolynomial (Fin 2) K),
        r.IsHomogeneous (n - 1) ∧ (n = 0 → r = 0) ∧
        ∑ d ∈ s, monomial d (F.coeff d) = C c * X 0 ^ n + X 1 * r := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact fun _ => ⟨0, 0, isHomogeneous_zero _ _ _, fun _ => rfl, by simp⟩
    | insert d s hd ih =>
      intro hs
      obtain ⟨c, r, hr, hr0, e⟩ := ih fun d' hd' => hs d' (Finset.mem_insert_of_mem hd')
      have hdn : d 0 + d 1 = n := by
        have hdeg := hs d (Finset.mem_insert_self _ _)
        rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hdeg
      have hm : ∀ a : K, monomial d a = C a * X 0 ^ d 0 * X 1 ^ d 1 := fun a => by
        rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, mul_assoc]
      rw [Finset.sum_insert hd, e, hm]
      rcases Nat.eq_zero_or_eq_succ_pred (d 1) with h1 | h1
      · refine ⟨F.coeff d + c, r, hr, hr0, ?_⟩
        rw [h1, add_zero] at hdn
        rw [h1, hdn, map_add]
        ring
      · obtain ⟨k, hk⟩ : ∃ k, d 1 = k + 1 := ⟨_, h1⟩
        refine ⟨c, C (F.coeff d) * X 0 ^ d 0 * X 1 ^ k + r,
          IsHomogeneous.add ?_ hr, fun _ => by omega, ?_⟩
        · have hmon := ((isHomogeneous_C (Fin 2) (F.coeff d)).mul
            (isHomogeneous_X_pow (0 : Fin 2) (d 0))).mul
            (isHomogeneous_X_pow (1 : Fin 2) k)
          convert hmon using 1
          omega
        · rw [hk]
          ring
  obtain ⟨c, r, hr, hr0, e⟩ := key F.support fun d hd => by
    rw [Finsupp.degree_eq_weight_one]
    exact hF (mem_support_iff.1 hd)
  exact ⟨c, r, hr, hr0, by rw [← e]; exact F.as_sum⟩

/-- Clean-room `P/M42316.w466492`: homogeneous Weierstrass division modulo `X 1 ^ k` by a binary
    form `C a * X 0 ^ d + X 1 * s` with `X 0 ^ d`-leading coefficient `a ≠ 0`. -/
theorem homog_fin2_weierstrass_div {K : Type} [Field K] {d N : ℕ} {a : K} (ha : a ≠ 0)
    {s F : MvPolynomial (Fin 2) K} (hs : s.IsHomogeneous (d - 1))
    (hs0 : d = 0 → s = 0) (hF : F.IsHomogeneous N) (k : ℕ) (hk : d + k ≤ N) :
    ∃ q₁ q₂ : MvPolynomial (Fin 2) K,
      q₁.IsHomogeneous (N - d) ∧ q₂.IsHomogeneous (N - k) ∧
      F = (C a * X 0 ^ d + X 1 * s) * q₁ + X 1 ^ k * q₂ := by
  induction k with
  | zero =>
    exact ⟨0, F, isHomogeneous_zero _ _ _, hF, by simp⟩
  | succ k ih =>
    obtain ⟨q₁, q₂, h₁, h₂, e⟩ := ih (by omega)
    obtain ⟨c, r, hr, -, e₂⟩ := homog_fin2_decomp h₂
    obtain ⟨t, ht⟩ : ∃ t, N - k = t + d := ⟨N - k - d, by omega⟩
    have hX : (C (c / a) * X 0 ^ t : MvPolynomial (Fin 2) K).IsHomogeneous t := by
      simpa using (isHomogeneous_C (Fin 2) (c / a)).mul (isHomogeneous_X_pow (0 : Fin 2) t)
    refine ⟨q₁ + X 1 ^ k * (C (c / a) * X 0 ^ t), r - C (c / a) * X 0 ^ t * s,
      h₁.add ?_, IsHomogeneous.sub hr ?_, ?_⟩
    · convert (isHomogeneous_X_pow (1 : Fin 2) k).mul hX using 1
      omega
    · rcases Nat.eq_zero_or_pos d with hd | hd
      · rw [hs0 hd, mul_zero]
        exact isHomogeneous_zero _ _ _
      · convert hX.mul hs using 1
        omega
    · have hc : (C c : MvPolynomial (Fin 2) K) = C a * C (c / a) := by
        rw [← map_mul, mul_div_cancel₀ _ ha]
      rw [e, e₂, hc, ht]
      ring

/-- Clean-room `P/M42316.w556696`: after stripping any `X 1`-power factor from a nonzero
    homogeneous binary form `h` of degree `δ`, `X 1 ^ δ * F` lies in the ideal `(h, X 1 ^ G)`. -/
theorem homog_fin2_bezout_X1 {K : Type} [Field K] {δ M : ℕ}
    {h F : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hF : F.IsHomogeneous M) {G : ℕ} (hG : G ≤ M) :
    ∃ q₁ q₂ : MvPolynomial (Fin 2) K,
      q₁.IsHomogeneous M ∧ q₂.IsHomogeneous (M + δ - G) ∧
      X 1 ^ δ * F = h * q₁ + X 1 ^ G * q₂ := by
  induction δ generalizing h G with
  | zero =>
    obtain ⟨c, r, hr, hr0, e⟩ := homog_fin2_decomp hh
    have hc : c ≠ 0 := by
      rintro rfl
      exact h0 (by rw [e, hr0 rfl]; simp)
    obtain ⟨q₁, q₂, h₁, h₂, e'⟩ := homog_fin2_weierstrass_div hc hr hr0 hF G (by omega)
    exact ⟨q₁, q₂, h₁, h₂, by rw [pow_zero, one_mul, e, ← e']⟩
  | succ δ ih =>
    have hXF := (isHomogeneous_X_pow (1 : Fin 2) (δ + 1)).mul hF
    obtain ⟨c, r, hr, hr0, e⟩ := homog_fin2_decomp hh
    by_cases hc : c = 0
    · have heq : h = X 1 * r := by rw [e, hc]; simp
      have hr' : r ≠ 0 := by
        rintro rfl
        exact h0 (by rw [heq, mul_zero])
      rcases G with _ | G
      · exact ⟨0, X 1 ^ (δ + 1) * F, isHomogeneous_zero _ _ _,
          by simpa [add_comm] using hXF, by simp⟩
      · obtain ⟨q₁, q₂, h₁, h₂, e'⟩ := ih hr' hr (G := G) (by omega)
        refine ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, ?_⟩
        rw [heq]
        linear_combination X 1 * e'
    · obtain ⟨q₁, q₂, h₁, h₂, e'⟩ := homog_fin2_weierstrass_div hc hr hr0 hXF G (by omega)
      exact ⟨q₁, q₂, by convert h₁ using 1; omega, by convert h₂ using 1; omega,
        by rw [e', ← e]⟩

/-- **Engine B3d-1 (`engine_B3_homog_elimination_X1` — Clean-Room `P/M42316.w088942`):**
    For ANY nonzero homogeneous binary form `h` of degree `δ ≤ G'` with `δ + G ≤ 2 * G'`,
    `(X 1 * (X 0 + X 1)) ^ G'` lies in the homogeneous ideal `(h, X 1 ^ G)`. -/
theorem engine_B3_homog_elimination_X1 {K : Type} [Field K]
    {h : MvPolynomial (Fin 2) K} {δ G G' : ℕ}
    (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) (h1 : δ ≤ G') (h2 : δ + G ≤ 2 * G') :
    ∃ q₁ q₂ : MvPolynomial (Fin 2) K,
      q₁.IsHomogeneous (2 * G' - δ) ∧ q₂.IsHomogeneous (2 * G' - G) ∧
      (X 1 * (X 0 + X 1)) ^ G' = h * q₁ + X 1 ^ G * q₂ := by
  have hl : (X 0 + X 1 : MvPolynomial (Fin 2) K).IsHomogeneous 1 :=
    (isHomogeneous_X K 0).add (isHomogeneous_X K 1)
  have hF := (isHomogeneous_X_pow (R := K) (1 : Fin 2) (G' - δ)).mul (hl.pow G')
  obtain ⟨q₁, q₂, h₁, h₂, e⟩ := homog_fin2_bezout_X1 h0 hh hF (G := G) (by omega)
  refine ⟨q₁, q₂, by convert h₁ using 1; omega, by convert h₂ using 1; omega, ?_⟩
  rw [← e, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' h1, mul_pow]

/-- `GL₂` involution `(X 0, X 1) ↦ (-X 0, X 0 + X 1)` swapping `X 1` and `X 0 + X 1` (`w662225`). -/
def abcSwapInvolution (K : Type) [Field K] :
    MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval ![-X 0, X 0 + X 1]

lemma abcSwapInvolution_involutive {K : Type} [Field K] (f : MvPolynomial (Fin 2) K) :
    abcSwapInvolution K (abcSwapInvolution K f) = f := by
  have hcomp : (abcSwapInvolution K).comp (abcSwapInvolution K) = AlgHom.id K _ :=
    algHom_ext fun i => by
      fin_cases i <;> simp [abcSwapInvolution]
  exact DFunLike.congr_fun hcomp f

lemma abcSwapInvolution_isHomogeneous {K : Type} [Field K]
    {f : MvPolynomial (Fin 2) K} {n : ℕ} (hf : f.IsHomogeneous n) :
    (abcSwapInvolution K f).IsHomogeneous n := by
  have haev := hf.aeval (![-X 0, X 0 + X 1] : Fin 2 → MvPolynomial (Fin 2) K) (n := 1) fun i => by
    fin_cases i
    · exact (isHomogeneous_X K 0).neg
    · exact (isHomogeneous_X K 0).add (isHomogeneous_X K 1)
  simpa [abcSwapInvolution] using haev

/-- **Engine B3d-2 (`engine_B3_homog_elimination_X0_add_X1` — Clean-Room `P/M42316.w542028`):**
    Applying `abcSwapInvolution` yields the symmetric elimination identity
    `(X 1 * (X 0 + X 1)) ^ G' = h * q₁ + (X 0 + X 1) ^ G * q₂`. -/
theorem engine_B3_homog_elimination_X0_add_X1 {K : Type} [Field K]
    {h : MvPolynomial (Fin 2) K} {δ G G' : ℕ}
    (h0 : h ≠ 0) (hh : h.IsHomogeneous δ) (h1 : δ ≤ G') (h2 : δ + G ≤ 2 * G') :
    ∃ q₁ q₂ : MvPolynomial (Fin 2) K,
      q₁.IsHomogeneous (2 * G' - δ) ∧ q₂.IsHomogeneous (2 * G' - G) ∧
      (X 1 * (X 0 + X 1)) ^ G' = h * q₁ + (X 0 + X 1) ^ G * q₂ := by
  have hswap_ne : abcSwapInvolution K h ≠ 0 :=
    fun e => h0 (by rw [← abcSwapInvolution_involutive h, e, map_zero])
  obtain ⟨q₁, q₂, h₁, h₂, e⟩ :=
    engine_B3_homog_elimination_X1 hswap_ne (abcSwapInvolution_isHomogeneous hh) h1 h2
  refine ⟨abcSwapInvolution K q₁, abcSwapInvolution K q₂,
    abcSwapInvolution_isHomogeneous h₁, abcSwapInvolution_isHomogeneous h₂, ?_⟩
  have hb : abcSwapInvolution K (X 1) = X 0 + X 1 := by simp [abcSwapInvolution]
  have hc : abcSwapInvolution K (X 0 + X 1) = X 1 := by simp [abcSwapInvolution]
  have heq := congrArg (abcSwapInvolution K) e
  rw [map_pow, map_mul, hc, hb, map_add, map_mul, map_mul, map_pow, hb,
    abcSwapInvolution_involutive] at heq
  rw [← heq, mul_comm]

/-- **Engine B3d-3 (`engine_B3_abc_elimination_from_siegel_vec` — Clean-Room `P/M34862.w483675`):**
    Connecting Engine B2's nonzero vector `v : Fin (δ + 1) → ZMod p` (`v ≠ 0`, `δ ≤ κ`) to
    `abcEliminationPoly κ = (X₁ * (X₀ + X₁))^(2κ + 1)`:
    if `I_null : Ideal (MvPolynomial (Fin 2) (ZMod p))` contains `homogPolyOfVec δ v` (Stage 1)
    and either `X 1 ^ (3 * κ + 2)` or `(X 0 + X 1) ^ (3 * κ + 2)` (Stage 2), and every element of
    `I_null` vanishes at `frobPoint p m a b`, then
    `MvPolynomial.aeval (frobPoint p m a b) (abcEliminationPoly κ) = 0`. -/
theorem engine_B3_abc_elimination_from_siegel_vec
    (p : ℕ) [Fact p.Prime] (m κ δ : ℕ) (hδ : δ ≤ κ)
    {v : Fin (δ + 1) → ZMod p} (hv : v ≠ 0)
    (I_null : Ideal (MvPolynomial (Fin 2) (ZMod p)))
    (hStage1 : homogPolyOfVec δ v ∈ I_null)
    (hStage2 : (X 1 : MvPolynomial (Fin 2) (ZMod p)) ^ (3 * κ + 2) ∈ I_null ∨
      (X 0 + X 1 : MvPolynomial (Fin 2) (ZMod p)) ^ (3 * κ + 2) ∈ I_null)
    {a b : ℤ}
    (hNullEval : ∀ P ∈ I_null, MvPolynomial.eval (frobPoint p m a b) P = 0) :
    MvPolynomial.aeval (frobPoint p m a b) (abcEliminationPoly κ) = 0 := by
  let h : MvPolynomial (Fin 2) (ZMod p) := homogPolyOfVec δ v
  have hh_ne : h ≠ 0 := homogPolyOfVec_ne_zero δ hv
  have hh_hom : h.IsHomogeneous δ := homogPolyOfVec_isHomogeneous δ v
  have h1 : δ ≤ 2 * κ + 1 := by omega
  have h2 : δ + (3 * κ + 2) ≤ 2 * (2 * κ + 1) := by omega
  have hmem :
      ((X 1 * (X 0 + X 1) : MvPolynomial (Fin 2) (ZMod p)) ^ (2 * κ + 1)) ∈ I_null := by
    rcases hStage2 with hX1 | hX01
    · obtain ⟨q₁, q₂, -, -, heq⟩ :=
        engine_B3_homog_elimination_X1 hh_ne hh_hom h1 h2
      rw [heq]
      exact I_null.add_mem (I_null.mul_mem_right q₁ hStage1) (I_null.mul_mem_right q₂ hX1)
    · obtain ⟨q₁, q₂, -, -, heq⟩ :=
        engine_B3_homog_elimination_X0_add_X1 hh_ne hh_hom h1 h2
      rw [heq]
      exact I_null.add_mem (I_null.mul_mem_right q₁ hStage1) (I_null.mul_mem_right q₂ hX01)
  have hev0 := hNullEval ((X 1 * (X 0 + X 1)) ^ (2 * κ + 1)) hmem
  simp only [map_pow, map_mul, map_add, eval_X] at hev0
  rw [aeval_abcEliminationPoly]
  have h0 : frobPoint p m a b 0 = (a : ZMod p) ^ (p ^ m) := rfl
  have h1' : frobPoint p m a b 1 = (b : ZMod p) ^ (p ^ m) := rfl
  rw [h0, h1'] at hev0
  exact hev0

end HomogeneousBivariateElimination

/-! ## Section 5: Master End-to-End Elementary Bridge Theorem (`B1 + B2 + B3 + W1–W5`) -/

/-- Threshold deduction `2 ≤ Real.log c → 4 ≤ c` (`w148024` in `P/M03901.lean:32-39`). -/
lemma four_le_of_two_le_log {c : ℕ} (hc_pos : 0 < c) (hL : (2 : ℝ) ≤ Real.log (c : ℝ)) :
    4 ≤ c := by
  have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
  have hexp : Real.exp 2 ≤ (c : ℝ) := by
    rw [← Real.exp_log hc0]
    exact Real.exp_le_exp.2 hL
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have h2 := Real.two_mul_le_exp (x := (2 : ℝ))
    linarith
  exact_mod_cast (h4.trans hexp)

/-- Thresholded Witt-jet hypothesis above `(A, d)` at explicit effective cutoff `B : ℕ`
    (`(B : ℝ) ≤ Real.log (c : ℝ)`, e.g. `B ≤ tower 2 (12 * j + 65)` in `P/M03901` / `P/M12451`):
    - **Why `(B : ℝ) ≤ Real.log (c : ℝ)` is mandatory (Catalan `1 + 8 = 9` sharpness):**
      Without `(B : ℝ) ≤ Real.log (c : ℝ)` (e.g. assuming only `4 ≤ c`), at `j = 10` the Catalan
      triple `(a, b, c) = (1, 8, 9)` satisfies `4 ≤ 9` and `(2 : ℝ) ≤ Real.log 9` while
      `logRad (1 * 8 * 9) = Real.log 6 < 0.9 * Real.log 9` (proved in `catalan_1_8_9_requires_effective_threshold_B` below!).
    - `P_good` and `logRad` bad-prime subtraction are **no longer assumed** (proved by Engine B1
      from an unfiltered Chebyshev prime window `P_all` with `L_all ≤ ∑ p ∈ P_all, Real.log p`,
      which is itself discharged unconditionally by `ShtarkiChebyshevPrimeSieve`),
    - Nonzero auxiliary polynomial existence `v ≠ 0` over `ZMod p` is **no longer assumed** (proved
      by Engine B2 via Siegel dimension excess `Fintype.card κ_jet < δ + 1` on `ZMod p`),
    - Vanishing of `abcEliminationPoly κ = (X₁ * (X₀ + X₁))^(2κ + 1)` at `frobPoint p m a b` is
      **no longer assumed** (proved by Engine B3's homogeneous Bézout resultant elimination from any
      Siegel kernel vector `v ≠ 0` with `homogPolyOfVec δ v ∈ I_null` and Stage-2 power in `I_null`). -/
def ShtarkiAbcReducedJetCertificate
    (A : ShtarkiGeometry) (d : ShtarkiArakelovDegree A) (j B : ℕ) : Prop :=
  ∀ {a b c : ℕ}, 0 < a → a ≤ b → a.Coprime b → a + b = c → 4 ≤ c →
    (B : ℝ) ≤ Real.log (c : ℝ) →
    logRad (a * b * c) ≤ (1 - 1 / (j : ℝ)) * Real.log (c : ℝ) →
    ∃ (ι κ_eval κ_jet : Type) (_ : Fintype ι) (_ : Fintype κ_eval) (_ : Fintype κ_jet)
      (S : A.M.Sub ι) (g_eval : Matrix κ_eval ι ℤ) (ε L_all : ℝ)
      (m κ δ : ℕ) (P_all : Finset ℕ),
      A.IsGenerated S ∧
      Function.Injective g_eval.mulVec ∧
      0 < ε ∧
      δ ≤ κ ∧
      Fintype.card κ_jet < δ + 1 ∧
      (∀ p ∈ P_all, p.Prime) ∧
      (L_all ≤ ∑ p ∈ P_all, Real.log (p : ℝ)) ∧
      (-d.deg S + A.M.rk S * Real.log (supNormInt g_eval : ℝ) + rowSparsityLog g_eval <
        ε * (L_all - (1 - 1 / (j : ℝ)) * Real.log (c : ℝ))) ∧
      (∀ (p : ℕ) [Fact p.Prime],
        p ∈ sieveGoodPrimes P_all ((b : ℤ) * (c : ℤ)) →
        A.M.rk (A.M.map_Q g_eval S) - ε <
          (A.res p).rk ((A.res p).map (g_eval.map Int.cast) (A.red p S)) →
        ∃ (t_jet : Matrix κ_jet (Fin (δ + 1)) (ZMod p))
          (I_null : Ideal (MvPolynomial (Fin 2) (ZMod p))),
          (∀ v : Fin (δ + 1) → ZMod p, t_jet.mulVec v = 0 → homogPolyOfVec δ v ∈ I_null) ∧
          ((MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod p)) ^ (3 * κ + 2) ∈ I_null ∨
            (MvPolynomial.X 0 + MvPolynomial.X 1 :
              MvPolynomial (Fin 2) (ZMod p)) ^ (3 * κ + 2) ∈ I_null) ∧
          (∀ P ∈ I_null, MvPolynomial.eval (frobPoint p m (a : ℤ) (b : ℤ)) P = 0))

/-- **Catalan `1 + 8 = 9` Threshold Sharpness Theorem (`catalan_1_8_9_requires_effective_threshold_B`):**
    Proves unconditionally that an unthresholded `B = 2` bound cannot hold uniformly for all `j`:
    at `j = 10`, Catalan's coprime triple `(a, b, c) = (1, 8, 9)` (`1 + 2^3 = 3^2`) satisfies
    `4 ≤ 9` and `(2 : ℝ) ≤ Real.log 9`, yet `logRad (1 * 8 * 9) = Real.log 6 < (1 - 1 / 10) * Real.log 9`
    (because `6 ^ 10 = 60,466,176 < 387,420,489 = 9 ^ 9`). Hence the effective threshold `B = B(j)` in
    `ShtarkiAbcReducedJetCertificate A d j B` MUST grow with `j`. -/
theorem catalan_1_8_9_requires_effective_threshold_B :
    Nat.Coprime 1 8 ∧ 1 + 8 = 9 ∧ (2 : ℝ) ≤ Real.log (9 : ℝ) ∧
      logRad (1 * 8 * 9) < (1 - 1 / (10 : ℝ)) * Real.log (9 : ℝ) := by
  refine ⟨by decide, rfl, ?_, ?_⟩
  · have h1 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6 : ℝ) := by
      have := Real.add_one_le_exp (-1 / 6 : ℝ)
      linarith
    have h12 : (5 / 6 : ℝ) ^ (12 : ℕ) ≤ Real.exp (-1 / 6 : ℝ) ^ (12 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) h1 12
    rw [← Real.exp_nat_mul] at h12
    have hexp_neg2 : (5 / 6 : ℝ) ^ (12 : ℕ) ≤ Real.exp (-2 : ℝ) := by
      convert h12 using 2
      norm_num
    have hprod : (5 / 6 : ℝ) ^ (12 : ℕ) * Real.exp 2 ≤ 1 := by
      calc (5 / 6 : ℝ) ^ (12 : ℕ) * Real.exp 2
          ≤ Real.exp (-2 : ℝ) * Real.exp 2 :=
            mul_le_mul_of_nonneg_right hexp_neg2 (Real.exp_pos 2).le
        _ = Real.exp 0 := by rw [← Real.exp_add]; norm_num
        _ = 1 := Real.exp_zero
    have h_exp2 : Real.exp 2 ≤ (9 : ℝ) := by
      have hnum : (1 : ℝ) < 9 * (5 / 6 : ℝ) ^ (12 : ℕ) := by norm_num
      nlinarith [Real.exp_pos 2]
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 9)]
    exact h_exp2
  · have hrad72 : natRad 72 = 6 := by
      have hpf : (72 : ℕ).primeFactors = {2, 3} := by
        ext p
        simp only [Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hp, hdvd, -⟩
          have hpow : p ∣ 2 ^ 3 * 3 ^ 2 := hdvd
          rcases hp.dvd_mul.mp hpow with h2 | h3
          · left
            have hp_dvd2 : p ∣ 2 := hp.dvd_of_dvd_pow h2
            have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hp_dvd2
            have hp2 : 2 ≤ p := hp.two_le
            omega
          · right
            have hp_dvd3 : p ∣ 3 := hp.dvd_of_dvd_pow h3
            have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hp_dvd3
            have hp2 : 2 ≤ p := hp.two_le
            have hne2 : p ≠ 2 := by
              rintro rfl
              norm_num at hp_dvd3
            omega
        · rintro (rfl | rfl)
          · exact ⟨Nat.prime_two, by norm_num, by norm_num⟩
          · exact ⟨Nat.prime_three, by norm_num, by norm_num⟩
      rw [natRad, hpf, Finset.prod_pair (by norm_num)]
      norm_num
    have hlog72 : logRad (1 * 8 * 9) = Real.log (6 : ℝ) := by
      rw [show (1 * 8 * 9 : ℕ) = 72 by norm_num, logRad_eq_log_natRad 72, hrad72]
      norm_num
    rw [hlog72]
    have hpow : (6 : ℝ) ^ (10 : ℕ) < (9 : ℝ) ^ (9 : ℕ) := by norm_num
    have hlog_pow : Real.log ((6 : ℝ) ^ (10 : ℕ)) < Real.log ((9 : ℝ) ^ (9 : ℕ)) :=
      Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog_pow
    push_cast at hlog_pow
    linarith

/-- **Master Theorem (`shtarki_abc_elementary_bridge_end_to_end`):**
    Proves unconditionally that `ShtarkiAbcReducedJetCertificate A d j B` implies the rational `abc`
    inequality `(1 - 1 / j) * log c < logRad (a * b * c)` for `logRad n = ∑_{p | n} log p`, chaining
    **Engine B1** (bad-prime sieving) + **Theorems W1–W3** (Arakelov prime selection) +
    **Engine B2** (Siegel `𝔽_p` kernel vector extraction `v ≠ 0`) + **Engine B3** (`homogPolyOfVec`
    + homogeneous Bézout resultant elimination into `abcEliminationPoly κ`) + **Theorems W4–W5**
    (Freshman's Dream & Frobenius non-vanishing contradiction). -/
theorem shtarki_abc_elementary_bridge_end_to_end
    (A : ShtarkiGeometry) (d : ShtarkiArakelovDegree A)
    {j B : ℕ} (hB : 2 ≤ B)
    (hCert : ShtarkiAbcReducedJetCertificate A d j B)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b)
    (hc : a + b = c) (hBc : (B : ℝ) ≤ Real.log (c : ℝ)) :
    (1 - 1 / (j : ℝ)) * Real.log (c : ℝ) < logRad (a * b * c) := by
  have h_ord : ∀ {x y : ℕ}, 0 < x → x ≤ y → x.Coprime y → x + y = c →
      logRad (x * y * c) ≤ (1 - 1 / (j : ℝ)) * Real.log (c : ℝ) → False := by
    intro x y hx hxy hxy_cop hxy_c hrad_le
    have hL : (2 : ℝ) ≤ Real.log (c : ℝ) := le_trans (by exact_mod_cast hB) hBc
    have hc_pos : 0 < c := by omega
    have hc4 : 4 ≤ c := four_le_of_two_le_log hc_pos hL
    have hy : 0 < y := lt_of_lt_of_le hx hxy
    obtain ⟨ι, κ_eval, κ_jet, hfin_ι, hfin_eval, hfin_jet, S, g_eval, ε, L_all,
        m, κ, δ, P_all, hS_gen, hg_inj, hε, hδ, hcard_jet, hP_all, hCheb_all, hBudget_j, hJet⟩ :=
      hCert hx hxy hxy_cop hxy_c hc4 hBc hrad_le
    let _ : Fintype ι := hfin_ι
    let _ : Fintype κ_eval := hfin_eval
    let _ : Fintype κ_jet := hfin_jet
    -- Step 1 (Engine B1): Construct `P_good` by sieving out prime divisors of `y * c`!
    let P_good := sieveGoodPrimes P_all ((y : ℤ) * (c : ℤ))
    have hP_good : ∀ p ∈ P_good, p.Prime := sieveGoodPrimes_prime hP_all ((y : ℤ) * (c : ℤ))
    have hsieve_abc := (engine_B1_abc_good_prime_sieve hP_all hCheb_all hx hy hc_pos).2
    have hsieve_j : L_all - (1 - 1 / (j : ℝ)) * Real.log (c : ℝ) ≤
        ∑ p ∈ P_good, Real.log (p : ℝ) := by
      linarith
    have hCheb_good :
        -d.deg S + A.M.rk S * Real.log (supNormInt g_eval : ℝ) + rowSparsityLog g_eval <
          ε * ∑ p ∈ P_good, Real.log (p : ℝ) :=
      lt_of_lt_of_le hBudget_j (mul_le_mul_of_nonneg_left hsieve_j hε.le)
    -- Step 2 (Waist W1 + W2 + W3): Select good prime `p ∈ P_good` (`¬ p ∣ y * c`) with survival!
    have hW1 := shtarki_global_prime_defect_bound A d P_good hP_good g_eval hg_inj S hS_gen
    obtain ⟨p, hp_fact, hp_mem, _, hres_lt⟩ :=
      shtarki_good_prime_selection A P_good hP_good g_eval S hε hW1 hCheb_good
    have : Fact p.Prime := hp_fact
    have hrk_surv := (shtarki_residue_kernel_survival A p g_eval S hres_lt).1
    have hndvd : ¬ (p : ℤ) ∣ (y : ℤ) * (c : ℤ) :=
      sieveGoodPrimes_not_dvd P_all ((y : ℤ) * (c : ℤ)) p hp_mem
    -- Step 3 (Engine B2): Extract nonzero Siegel auxiliary vector `v : Fin (δ + 1) → ZMod p`!
    obtain ⟨t_jet, I_null, hStage1_ker, hStage2, hNullEval⟩ := hJet p hp_mem hrk_surv
    have htop_fin :
        (finDimContinuousModule (ZMod p)).rk
          (⊤ : (finDimContinuousModule (ZMod p)).Sub (Fin (δ + 1))) = ((δ + 1 : ℕ) : ℝ) := by
      change (Module.finrank (ZMod p)
        ↥(⊤ : Submodule (ZMod p) (Fin (δ + 1) → ZMod p)) : ℝ) = ((δ + 1 : ℕ) : ℝ)
      rw [finrank_top, Module.finrank_fin_fun]
    have hdim_excess :
        (Fintype.card κ_jet : ℝ) <
          (finDimContinuousModule (ZMod p)).rk
            (⊤ : (finDimContinuousModule (ZMod p)).Sub (Fin (δ + 1))) := by
      rw [htop_fin]
      exact_mod_cast hcard_jet
    obtain ⟨v, hv_ne, -, hv_ker⟩ :=
      engine_B2_siegel_box_principle_mod_p p t_jet ⊤ hdim_excess
    -- Step 4 (Engine B3): Eliminate `homogPolyOfVec δ v` into `abcEliminationPoly κ`!
    have hvanish :
        MvPolynomial.aeval (frobPoint p m (x : ℤ) (y : ℤ)) (abcEliminationPoly κ) = 0 :=
      engine_B3_abc_elimination_from_siegel_vec p m κ δ hδ hv_ne I_null
        (hStage1_ker v hv_ker) hStage2 hNullEval
    -- Step 5 (Waist W4 + W5): Contradict Freshman's-Dream non-vanishing at `frobPoint p m x y`!
    have hc_int : (x : ℤ) + (y : ℤ) = (c : ℤ) := by exact_mod_cast hxy_c
    exact shtarki_abc_auxiliary_contradiction p m κ hc_int hndvd hvanish
  by_contra hnot
  have hle : logRad (a * b * c) ≤ (1 - 1 / (j : ℝ)) * Real.log (c : ℝ) := le_of_not_gt hnot
  rcases le_total a b with hab | hba
  · exact h_ord ha hab hcop hc hle
  · refine h_ord hb hba hcop.symm (by omega) ?_
    rwa [mul_comm b a]

end ShtarkiAbcElementaryBridge

#print axioms ShtarkiAbcElementaryBridge.logRad_eq_log_natRad
#print axioms ShtarkiAbcElementaryBridge.logRad_mul_of_coprime
#print axioms ShtarkiAbcElementaryBridge.shtarki_prime_multiplicity_bucketing
#print axioms ShtarkiAbcElementaryBridge.engine_B1_bad_prime_log_sum_le_logRad
#print axioms ShtarkiAbcElementaryBridge.engine_B1_chebyshev_good_prime_window_sieve
#print axioms ShtarkiAbcElementaryBridge.engine_B1_abc_good_prime_sieve
#print axioms ShtarkiAbcElementaryBridge.engine_B2_residue_kernel_pos_transfer
#print axioms ShtarkiAbcElementaryBridge.engine_B2_arakelov_sieved_prime_and_kernel_transfer
#print axioms ShtarkiAbcElementaryBridge.engine_B2_finrank_pos_exists_nonzero_vec
#print axioms ShtarkiAbcElementaryBridge.engine_B2_finDim_kernel_nonzero_vec
#print axioms ShtarkiAbcElementaryBridge.engine_B2_siegel_box_principle_mod_p
#print axioms ShtarkiAbcElementaryBridge.engine_B3_univariate_sum_rootMultiplicity_le_natDegree
#print axioms ShtarkiAbcElementaryBridge.engine_B3_univariate_taylor_jet_contradiction
#print axioms ShtarkiAbcElementaryBridge.engine_B3_univariate_rootMultiplicity_contradiction
#print axioms ShtarkiAbcElementaryBridge.engine_B3_univariate_grid_vanishing_eq_zero
#print axioms ShtarkiAbcElementaryBridge.engine_B3_multivariate_grid_vanishing_charP
#print axioms ShtarkiAbcElementaryBridge.homogPolyOfVec_isHomogeneous
#print axioms ShtarkiAbcElementaryBridge.homogPolyOfVec_ne_zero
#print axioms ShtarkiAbcElementaryBridge.engine_B3_homog_elimination_X1
#print axioms ShtarkiAbcElementaryBridge.engine_B3_homog_elimination_X0_add_X1
#print axioms ShtarkiAbcElementaryBridge.engine_B3_abc_elimination_from_siegel_vec
#print axioms ShtarkiAbcElementaryBridge.catalan_1_8_9_requires_effective_threshold_B
#print axioms ShtarkiAbcElementaryBridge.shtarki_abc_elementary_bridge_end_to_end
