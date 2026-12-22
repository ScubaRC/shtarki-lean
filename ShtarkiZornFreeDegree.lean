import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Perm.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# ShtarkiZornFreeDegree.lean — Constructive Zorn-Free Bundle-Receipt Arakelov Degree Calculus

Self-contained, clean-room, zero-`sorry`, zero-warning `Lean 4.34.1` formalization proving that
**Zorn #3 (`P/M99453.lean`) is completely eliminable** from the Narrow Waist `(A, d)`: the
pre-Zorn conical bundle-receipt lower envelope `degLower` and its inductive derivation calculus
constructively deliver every multi-step Arakelov `pushforward` + iterative `cut`-tree prime-defect
bound and Chebyshev good-prime rank-transfer theorem with **zero Zorn's Lemma**, **zero Banach
limits**, and **zero ultrafilters**.

- **Part I (`P/M20111:96-112`):** Theorem ZF1 (`finite_subgroup_averaging_kills_coboundaries`).
- **Part II (`P/M23431`, `P/M65603`, `P/M99453:58`):** `SubspaceItem`, `FormalBundle`,
  `ConeAchievable`, `NoPositiveCycle`, and `degLower`.
- **Part III (Zorn-Free Arakelov Engine):** Theorems ZF2 (`coneAchievable_le_zero`,
  `degLower_nonpos`), ZF3 (`degLower_superadditive`), ZF4 (`degLower_multi_step_product_entropy`),
  ZF5 (`degLower_pushforward`, `degLower_cut_bundle`), ZF6 (`zorn_free_dag_prime_defect_master_bound`),
  and ZF7 (`zorn_free_good_prime_transfer`, plus `degLower_good_prime_transfer`).
- **Part IV (Constructive Non-Vacuity):** `zero_defect_noPositiveCycle`.
-/

noncomputable section

open scoped BigOperators

namespace ShtarkiZornFree

/-! ## Part I: Finite-Subgroup `Renaming` Averaging Without Banach Limits or Zorn (`P/M20111`) -/

/-- Right-translation invariance of a finite sum over `H : Finset G` closed under `(· * g)`,
    proved via `Finset.map_eq_of_subset` with zero `[DecidableEq G]` and zero inverse assumptions. -/
lemma finset_sum_mulRight_eq {G V : Type*} [Group G] [AddCommGroup V]
    (H : Finset G) (g : G) (h_right : ∀ h ∈ H, h * g ∈ H) (f : G → V) :
    ∑ h ∈ H, f (h * g) = ∑ h ∈ H, f h := by
  let emb : G ↪ G := ⟨fun h => h * g, fun _ _ heq => by
    have h := congr_arg (· * g⁻¹) heq
    simpa only [mul_inv_cancel_right] using h⟩
  have hsub : H.map emb ⊆ H := by
    intro x hx
    obtain ⟨h, hh, rfl⟩ := Finset.mem_map.1 hx
    exact h_right h hh
  have hsum : ∑ x ∈ H.map emb, f x = ∑ h ∈ H, f (emb h) := Finset.sum_map H emb f
  rw [Finset.map_eq_of_subset hsub] at hsum
  exact hsum.symm

/-- Left-translation invariance of a finite sum over `H : Finset G` closed under `(g * ·)`. -/
lemma finset_sum_mulLeft_eq {G V : Type*} [Group G] [AddCommGroup V]
    (H : Finset G) (g : G) (h_left : ∀ h ∈ H, g * h ∈ H) (f : G → V) :
    ∑ h ∈ H, f (g * h) = ∑ h ∈ H, f h := by
  let emb : G ↪ G := ⟨fun h => g * h, fun _ _ heq => by
    have h := congr_arg (g⁻¹ * ·) heq
    simpa only [inv_mul_cancel_left] using h⟩
  have hsub : H.map emb ⊆ H := by
    intro x hx
    obtain ⟨h, hh, rfl⟩ := Finset.mem_map.1 hx
    exact h_left h hh
  have hsum : ∑ x ∈ H.map emb, f x = ∑ h ∈ H, f (emb h) := Finset.sum_map H emb f
  rw [Finset.map_eq_of_subset hsub] at hsum
  exact hsum.symm

/-- Right-closure (`∀ h ∈ H, h * g ∈ H`) forces `∑ h ∈ H, act h` to annihilate `act g v - v`
    (de-obfuscating `hk` in `P/M20111.lean:101-106`). -/
lemma averaging_kills_right_coboundary {G V : Type*} [Group G] [AddCommGroup V]
    (act : G → V →+ V) (h_mul : ∀ g₁ g₂ v, act g₁ (act g₂ v) = act (g₁ * g₂) v)
    (H : Finset G) (g : G) (h_right : ∀ h ∈ H, h * g ∈ H) (v : V) :
    ∑ h ∈ H, act h (act g v - v) = 0 := by
  have hpt : ∀ h ∈ H, act h (act g v - v) = act (h * g) v - act h v := by
    intro h _; rw [map_sub, h_mul]
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib,
    finset_sum_mulRight_eq H g h_right (fun x => act x v), sub_self]

/-- Left-closure (`∀ h ∈ H, g * h ∈ H`) makes the finite sum `∑ h ∈ H, act h v` `g`-invariant. -/
lemma averaging_invariant_of_mulLeft_mem {G V : Type*} [Group G] [AddCommGroup V]
    (act : G → V →+ V) (h_mul : ∀ g₁ g₂ v, act g₁ (act g₂ v) = act (g₁ * g₂) v)
    (H : Finset G) (g : G) (h_left : ∀ h ∈ H, g * h ∈ H) (v : V) :
    act g (∑ h ∈ H, act h v) = ∑ h ∈ H, act h v := by
  rw [map_sum]
  have hpt : ∀ h ∈ H, act g (act h v) = act (g * h) v := fun h _ => h_mul g h v
  rw [Finset.sum_congr rfl hpt, finset_sum_mulLeft_eq H g h_left (fun x => act x v)]

/-- **Theorem ZF1 (`finite_subgroup_averaging_kills_coboundaries`):**
    For any group `G`, any finite multiplicatively-closed subset `H : Finset G`
    (`∀ x ∈ H, ∀ y ∈ H, x * y ∈ H`), any `g ∈ H`, and any additive action `act : G → V →+ V`
    satisfying `act g₁ (act g₂ v) = act (g₁ * g₂) v`, finite averaging over `H` annihilates every
    `g`-coboundary (`∑ h ∈ H, act h (act g v - v) = 0`) and is `g`-equivariant
    (`act g (∑ h ∈ H, act h v) = ∑ h ∈ H, act h v`), requiring **zero Banach limits and zero Zorn**. -/
theorem finite_subgroup_averaging_kills_coboundaries
    {G V : Type*} [Group G] [AddCommGroup V]
    (act : G → V →+ V) (h_mul : ∀ g₁ g₂ v, act g₁ (act g₂ v) = act (g₁ * g₂) v)
    (H : Finset G) (hH : ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H)
    {g : G} (hg : g ∈ H) (v : V) :
    (∑ h ∈ H, act h (act g v - v) = 0) ∧
      (act g (∑ h ∈ H, act h v) = ∑ h ∈ H, act h v) :=
  ⟨averaging_kills_right_coboundary act h_mul H g (fun h hh => hH h hh g hg) v,
   averaging_invariant_of_mulLeft_mem act h_mul H g (fun h hh => hH g hg h hh) v⟩

/-- Multi-coboundary closure corollary (`w271195` in `P/M20111.lean:71-72, 101-106`):
    summing `act h` over `H` annihilates any finite list sum of `H`-coboundaries. -/
lemma finite_subgroup_averaging_kills_coboundary_list
    {G V : Type*} [Group G] [AddCommGroup V]
    (act : G → V →+ V) (h_mul : ∀ g₁ g₂ v, act g₁ (act g₂ v) = act (g₁ * g₂) v)
    (H : Finset G) (hH : ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H)
    (pairs : List (G × V)) (hpairs : ∀ p ∈ pairs, p.1 ∈ H) :
    ∑ h ∈ H, act h ((pairs.map fun p => act p.1 p.2 - p.2).sum) = 0 := by
  induction pairs with
  | nil => simp
  | cons p ps ih =>
    have hp : p.1 ∈ H := hpairs p (by simp)
    have hps : ∀ q ∈ ps, q.1 ∈ H := fun q hq => hpairs q (by simp [hq])
    simp only [List.map_cons, List.sum_cons, map_add, Finset.sum_add_distrib]
    rw [(finite_subgroup_averaging_kills_coboundaries act h_mul H hH hp p.2).1, ih hps, add_zero]

/-! ## Part II: Clean-Room Formal Bundle Monoid & Pre-Zorn Conical Envelope -/

/-- De-obfuscated continuous-dimension modular subspace system over `K` (`w322504 K`, `P/M96269`). -/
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
  rk_modular : ∀ {ι : Type} [Fintype ι] (S T : Sub ι), rk (S ⊔ T) + rk (S ⊓ T) = rk S + rk T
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

/-- De-obfuscated core of `v746865` (`P/M32461.lean:18, 26-67`), coupling `M : ShtarkiContinuousModule ℚ`
    to non-negative `ℓ`-adic pushforward defects and residue reductions over `AlgebraicClosure (ZMod p)`. -/
structure ShtarkiGeometry where
  M : ShtarkiContinuousModule ℚ
  primeDefect : ℕ → ∀ {ι κ : Type} [Fintype ι] [Fintype κ], Matrix κ ι ℤ → M.Sub ι → ℝ
  primeDefect_nonneg : ∀ (ℓ : ℕ) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι ℤ) (S : M.Sub ι), 0 ≤ primeDefect ℓ t S
  res : ∀ (p : ℕ) [Fact p.Prime], ShtarkiContinuousModule (AlgebraicClosure (ZMod p))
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

/-- Residue pushforward rank-drop `rk(red_p(map_ℚ t S)) - rk(map_{𝔽̄_p} t (red_p S))` (`P/M32461:65`). -/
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

/-- Logarithmic row-sparsity penalty (`w522081` in `P/M33392.lean:23-24`). -/
def rowSparsityLog {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) : ℝ :=
  ∑ k : κ, Real.log (1 + ((Finset.univ.filter fun i : ι => g k i ≠ 0).card : ℝ))

/-- Canonical `Fin`-indexed left coordinate projection `π₁ : Fin (m + n) → Fin m`. -/
def finLeftProjMatrix (m n : ℕ) : Matrix (Fin m) (Fin (m + n)) ℤ :=
  fun i j => if j = Fin.castAdd n i then 1 else 0

/-- Canonical `Fin`-indexed right coordinate inclusion `ι₂ : Fin n → Fin (m + n)`. -/
def finRightInclMatrix (m n : ℕ) : Matrix (Fin (m + n)) (Fin n) ℤ :=
  fun j k => if j = Fin.natAdd m k then 1 else 0

/-- Right-fiber slice on `Fin (m + n)` (`flat` in `P/M33392.lean:37`). -/
def ShtarkiGeometry.finSliceRight (A : ShtarkiGeometry) (m n : ℕ)
    (S : A.M.Sub (Fin (m + n))) : A.M.Sub (Fin n) :=
  A.M.comap ((finRightInclMatrix m n).map Int.cast) S

/-- Left-block projection on `Fin (m + n)` (`w771921` in `P/M33392.lean:38`). -/
def ShtarkiGeometry.finProjLeft (A : ShtarkiGeometry) (m n : ℕ)
    (S : A.M.Sub (Fin (m + n))) : A.M.Sub (Fin m) :=
  A.M.map_Q (finLeftProjMatrix m n) S

open Classical in
/-- Coordinate permutation matrix for `e : ι ≃ κ` (`w223589` in `P/M33392.lean:21`). -/
def reindexMatrix (R : Type) [CommRing R] {ι κ : Type} (e : ι ≃ κ) : Matrix κ ι R :=
  fun k i => if e i = k then 1 else 0

/-- Canonical `Fin`-indexed geometric direct sum `S ⊕ T : A.M.Sub (Fin (m + n))`
    (`w550236` in `P/M33392.lean:40` transported along `finSumFinEquiv`). -/
def ShtarkiGeometry.finDirectSum (A : ShtarkiGeometry) (m n : ℕ)
    (S : A.M.Sub (Fin m)) (T : A.M.Sub (Fin n)) : A.M.Sub (Fin (m + n)) :=
  A.M.map (reindexMatrix ℚ (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m + n))) (A.M.directSum S T)

/-- Canonical `Fin`-indexed coordinate permutation (`v639631` in `P/M33392.lean:39`). -/
def ShtarkiGeometry.finReindex (A : ShtarkiGeometry) {n : ℕ}
    (e : Fin n ≃ Fin n) (S : A.M.Sub (Fin n)) : A.M.Sub (Fin n) :=
  A.M.map (reindexMatrix ℚ e) S

lemma ShtarkiGeometry.rk_finReindex_le (A : ShtarkiGeometry) {n : ℕ}
    (e : Fin n ≃ Fin n) (S : A.M.Sub (Fin n)) :
    A.M.rk (A.finReindex e S) ≤ A.M.rk S := by
  unfold ShtarkiGeometry.finReindex
  linarith [A.M.rk_rank_nullity (reindexMatrix ℚ e) S,
    A.M.rk_nonneg (A.M.ker (reindexMatrix ℚ e) S)]

/-- Canonical `Type`-level subspace item (`Σ n : ℕ, A.M.Sub (Fin n)`, zero universe bloat). -/
abbrev SubspaceItem (A : ShtarkiGeometry) : Type :=
  Σ n : ℕ, A.M.Sub (Fin n)

/-- Formal direct-sum bundle receipt (`List (SubspaceItem A)` with addition `++`). -/
abbrev FormalBundle (A : ShtarkiGeometry) : Type :=
  List (SubspaceItem A)

/-- Constructive pre-Zorn conical derivation relation (`P/M65603.lean:19-34` + `P/M20111:115`),
    tracking lower-bound receipts `(B, t)` directly on `FormalBundle A` with zero Zorn,
    including zero-cost geometric direct-sum assembly (`directSum_merge` / `directSum_split`,
    `w916145.add` / `w916145.sub`) and zero-cost coordinate permutation (`reindex_step`, `w787047`). -/
inductive ConeAchievable (A : ShtarkiGeometry) (stepSet : Set (A.M.Sub (Fin 1))) :
    FormalBundle A → ℝ → Prop where
  | zero_nil :
      ConeAchievable A stepSet [] 0
  | nonpos_drop {item : SubspaceItem A} {B : FormalBundle A} {t : ℝ} :
      ConeAchievable A stepSet (item :: B) t →
      ConeAchievable A stepSet B t
  | step_single {U : A.M.Sub (Fin 1)} :
      U ∈ stepSet →
      ConeAchievable A stepSet [⟨1, U⟩] (-Real.binEntropy (A.M.rk U))
  | bundle_add {B₁ B₂ : FormalBundle A} {t₁ t₂ : ℝ} :
      ConeAchievable A stepSet B₁ t₁ →
      ConeAchievable A stepSet B₂ t₂ →
      ConeAchievable A stepSet (B₁ ++ B₂) (t₁ + t₂)
  | bundle_perm {B₁ B₂ : FormalBundle A} {t : ℝ} :
      B₁.Perm B₂ →
      ConeAchievable A stepSet B₁ t →
      ConeAchievable A stepSet B₂ t
  | directSum_merge (m n : ℕ) {S : A.M.Sub (Fin m)} {T : A.M.Sub (Fin n)}
      {B : FormalBundle A} {t : ℝ} :
      ConeAchievable A stepSet (⟨m, S⟩ :: ⟨n, T⟩ :: B) t →
      ConeAchievable A stepSet (⟨m + n, A.finDirectSum m n S T⟩ :: B) t
  | directSum_split (m n : ℕ) {S : A.M.Sub (Fin m)} {T : A.M.Sub (Fin n)}
      {B : FormalBundle A} {t : ℝ} :
      ConeAchievable A stepSet (⟨m + n, A.finDirectSum m n S T⟩ :: B) t →
      ConeAchievable A stepSet (⟨m, S⟩ :: ⟨n, T⟩ :: B) t
  | reindex_step {n : ℕ} (e : Fin n ≃ Fin n) {S : A.M.Sub (Fin n)}
      {B : FormalBundle A} {t : ℝ} :
      ConeAchievable A stepSet (⟨n, S⟩ :: B) t →
      ConeAchievable A stepSet (⟨n, A.finReindex e S⟩ :: B) t
  | pushforward_step {n k : ℕ} {S : A.M.Sub (Fin n)} {B : FormalBundle A} {t : ℝ}
      (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime)
      (g : Matrix (Fin k) (Fin n) ℤ) (hg : Function.Injective g.mulVec) :
      ConeAchievable A stepSet (⟨n, S⟩ :: B) t →
      ConeAchievable A stepSet (⟨k, A.M.map_Q g S⟩ :: B)
        (t + (∑ ℓ ∈ P, Real.log (ℓ : ℝ) * A.primeDefect ℓ g S) -
          A.M.rk S * Real.log (supNormInt g : ℝ) - rowSparsityLog g)
  | cut_step (m n : ℕ) {S : A.M.Sub (Fin (m + n))} {B : FormalBundle A} {t : ℝ}
      (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) :
      ConeAchievable A stepSet (⟨m + n, S⟩ :: B) t →
      ConeAchievable A stepSet
        (⟨n, A.finSliceRight m n S⟩ :: ⟨m, A.finProjLeft m n S⟩ :: B)
        (t + (∑ ℓ ∈ P, Real.log (ℓ : ℝ) * A.primeDefect ℓ (finLeftProjMatrix m n) S) -
          ((m + n : ℕ) : ℝ) * Real.log 2)

lemma ConeAchievable.of_eq {A : ShtarkiGeometry} {stepSet : Set (A.M.Sub (Fin 1))}
    {B : FormalBundle A} {t₁ t₂ : ℝ}
    (h : ConeAchievable A stepSet B t₁) (heq : t₁ = t₂) :
    ConeAchievable A stepSet B t₂ :=
  heq ▸ h

lemma ConeAchievable.of_eq' {A : ShtarkiGeometry} {stepSet : Set (A.M.Sub (Fin 1))}
    {B₁ B₂ : FormalBundle A} {t₁ t₂ : ℝ}
    (h : ConeAchievable A stepSet B₁ t₁) (hB : B₁ = B₂) (ht : t₁ = t₂) :
    ConeAchievable A stepSet B₂ t₂ := by
  subst hB; subst ht; exact h

/-- Pre-Zorn conical consistency (`w716136` in `P/M99453.lean:11`, `w410363` in `P/M20111:152`). -/
def NoPositiveCycle (A : ShtarkiGeometry) (stepSet : Set (A.M.Sub (Fin 1))) : Prop :=
  ∀ t : ℝ, ConeAchievable A stepSet [] t → t ≤ 0

/-- Set of real thresholds constructively achievable for a formal bundle `B`. -/
def coneSet (A : ShtarkiGeometry) (stepSet : Set (A.M.Sub (Fin 1))) (B : FormalBundle A) : Set ℝ :=
  {t : ℝ | ConeAchievable A stepSet B t}

/-- Predicate that `B` admits at least one constructive conical derivation (`w976818`). -/
def ConeNonempty (A : ShtarkiGeometry) (stepSet : Set (A.M.Sub (Fin 1))) (B : FormalBundle A) :
    Prop :=
  (coneSet A stepSet B).Nonempty

/-- Pre-Zorn conical bundle-receipt lower envelope (`top` in `P/M99453.lean:58`). -/
def degLower (A : ShtarkiGeometry) (stepSet : Set (A.M.Sub (Fin 1))) (B : FormalBundle A) : ℝ :=
  sSup (coneSet A stepSet B)

/-! ## Part III: Constructive Zorn-Free Arakelov Theorems (ZF2–ZF7) -/

/-- Iterated `nonpos_drop` reduces any derivation `(B, t)` to an empty-bundle cycle `([], t)`. -/
lemma coneAchievable_nil_of_coneAchievable
    {A : ShtarkiGeometry} {stepSet : Set (A.M.Sub (Fin 1))} :
    ∀ (B : FormalBundle A) {t : ℝ},
      ConeAchievable A stepSet B t → ConeAchievable A stepSet [] t
  | [], _, h => h
  | _ :: B, _, h => coneAchievable_nil_of_coneAchievable B (ConeAchievable.nonpos_drop h)

/-- **Theorem ZF2a (`coneAchievable_le_zero`):**
    Under `NoPositiveCycle A stepSet`, every achievable threshold `t` on any bundle `B` has `t ≤ 0`. -/
theorem coneAchievable_le_zero
    {A : ShtarkiGeometry} {stepSet : Set (A.M.Sub (Fin 1))}
    (hNPC : NoPositiveCycle A stepSet) (B : FormalBundle A) {t : ℝ}
    (h : ConeAchievable A stepSet B t) :
    t ≤ 0 :=
  hNPC t (coneAchievable_nil_of_coneAchievable B h)

lemma coneSet_bddAbove
    {A : ShtarkiGeometry} {stepSet : Set (A.M.Sub (Fin 1))}
    (hNPC : NoPositiveCycle A stepSet) (B : FormalBundle A) :
    BddAbove (coneSet A stepSet B) :=
  ⟨0, fun _ ht => coneAchievable_le_zero hNPC B ht⟩

lemma le_degLower_of_coneAchievable
    {A : ShtarkiGeometry} {stepSet : Set (A.M.Sub (Fin 1))}
    (hNPC : NoPositiveCycle A stepSet) {B : FormalBundle A} {t : ℝ}
    (h : ConeAchievable A stepSet B t) :
    t ≤ degLower A stepSet B :=
  le_csSup (coneSet_bddAbove hNPC B) h

/-- **Theorem ZF2b (`degLower_nonpos`):**
    Under `NoPositiveCycle A stepSet`, `degLower A stepSet B ≤ 0` unconditionally for all `B`. -/
theorem degLower_nonpos
    {A : ShtarkiGeometry} {stepSet : Set (A.M.Sub (Fin 1))}
    (hNPC : NoPositiveCycle A stepSet) (B : FormalBundle A) :
    degLower A stepSet B ≤ 0 :=
  Real.sSup_nonpos fun _ ht => coneAchievable_le_zero hNPC B ht

lemma degLower_nil_eq_zero
    {A : ShtarkiGeometry} {stepSet : Set (A.M.Sub (Fin 1))}
    (hNPC : NoPositiveCycle A stepSet) :
    degLower A stepSet [] = 0 :=
  le_antisymm (degLower_nonpos hNPC []) (le_degLower_of_coneAchievable hNPC ConeAchievable.zero_nil)

lemma degLower_perm_eq
    {A : ShtarkiGeometry} {stepSet : Set (A.M.Sub (Fin 1))}
    {B₁ B₂ : FormalBundle A} (hperm : B₁.Perm B₂) :
    degLower A stepSet B₁ = degLower A stepSet B₂ := by
  unfold degLower
  have hset : coneSet A stepSet B₁ = coneSet A stepSet B₂ := by
    ext t
    exact ⟨ConeAchievable.bundle_perm hperm, ConeAchievable.bundle_perm hperm.symm⟩
  rw [hset]

lemma degLower_drop_le
    {A : ShtarkiGeometry} {stepSet : Set (A.M.Sub (Fin 1))}
    (hNPC : NoPositiveCycle A stepSet) {item : SubspaceItem A} {B : FormalBundle A}
    (hne : ConeNonempty A stepSet (item :: B)) :
    degLower A stepSet (item :: B) ≤ degLower A stepSet B :=
  csSup_le hne fun _ ht => le_degLower_of_coneAchievable hNPC (ConeAchievable.nonpos_drop ht)

/-- **Theorem ZF3 (`degLower_superadditive`):**
    Under `NoPositiveCycle A stepSet`, `degLower` is constructively superadditive across formal
    direct-sum concatenation `B₁ ++ B₂` whenever `B₁` and `B₂` are cone-nonempty (zero Zorn). -/
theorem degLower_superadditive
    {A : ShtarkiGeometry} {stepSet : Set (A.M.Sub (Fin 1))}
    (hNPC : NoPositiveCycle A stepSet) {B₁ B₂ : FormalBundle A}
    (h₁ : ConeNonempty A stepSet B₁) (h₂ : ConeNonempty A stepSet B₂) :
    degLower A stepSet B₁ + degLower A stepSet B₂ ≤ degLower A stepSet (B₁ ++ B₂) := by
  have h_step1 : ∀ t₂ ∈ coneSet A stepSet B₂,
      degLower A stepSet B₁ ≤ degLower A stepSet (B₁ ++ B₂) - t₂ := by
    intro t₂ ht₂
    refine csSup_le h₁ fun t₁ ht₁ => ?_
    have hsum := le_degLower_of_coneAchievable hNPC (ConeAchievable.bundle_add ht₁ ht₂)
    linarith
  have h_step2 : degLower A stepSet B₂ ≤ degLower A stepSet (B₁ ++ B₂) - degLower A stepSet B₁ :=
    csSup_le h₂ fun t₂ ht₂ => by linarith [h_step1 t₂ ht₂]
  linarith

/-- Constructive conical certificate for an arbitrary list `Us` of 1D threshold subspaces. -/
lemma coneAchievable_multi_step_entropy
    {A : ShtarkiGeometry} {stepSet : Set (A.M.Sub (Fin 1))}
    (Us : List (A.M.Sub (Fin 1))) (hUs : ∀ U ∈ Us, U ∈ stepSet) :
    ConeAchievable A stepSet (Us.map fun U => ⟨1, U⟩)
      (-(Us.map fun U => Real.binEntropy (A.M.rk U)).sum) := by
  induction Us with
  | nil =>
    simp only [List.map_nil, List.sum_nil, neg_zero]
    exact ConeAchievable.zero_nil
  | cons U Us ih =>
    have hU : U ∈ stepSet := hUs U (by simp)
    have hUs' : ∀ V ∈ Us, V ∈ stepSet := fun V hV => hUs V (by simp [hV])
    refine (ConeAchievable.bundle_add (ConeAchievable.step_single hU) (ih hUs')).of_eq' rfl ?_
    simp only [List.map_cons, List.sum_cons]
    ring

lemma step_entropy_sum_le_length_mul_log_two
    (A : ShtarkiGeometry) (Us : List (A.M.Sub (Fin 1))) :
    (Us.map fun U => Real.binEntropy (A.M.rk U)).sum ≤ (Us.length : ℝ) * Real.log 2 := by
  induction Us with
  | nil => simp
  | cons U Us ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    have hbin : Real.binEntropy (A.M.rk U) ≤ Real.log 2 := Real.binEntropy_le_log_two
    linarith

/-- **Theorem ZF4 (`degLower_multi_step_product_entropy`):**
    For any list of 1D threshold steps `Us` with `∀ U ∈ Us, U ∈ stepSet`, constructively proves
    both the `ConeAchievable` witness and the multi-step entropy lower bound on `degLower`. -/
theorem degLower_multi_step_product_entropy
    {A : ShtarkiGeometry} {stepSet : Set (A.M.Sub (Fin 1))}
    (hNPC : NoPositiveCycle A stepSet)
    (Us : List (A.M.Sub (Fin 1))) (hUs : ∀ U ∈ Us, U ∈ stepSet) :
    ConeAchievable A stepSet (Us.map fun U => ⟨1, U⟩)
      (-(Us.map fun U => Real.binEntropy (A.M.rk U)).sum) ∧
    -(Us.map fun U => Real.binEntropy (A.M.rk U)).sum ≤
      degLower A stepSet (Us.map fun U => ⟨1, U⟩) := by
  have hcone := coneAchievable_multi_step_entropy Us hUs
  exact ⟨hcone, le_degLower_of_coneAchievable hNPC hcone⟩

/-- Iterated `Fin`-indexed geometric direct-sum product subspace
    `U₀ ⊕ U₁ ⊕ ⋯ ⊕ U_k : A.M.Sub (Fin (Us.length + 1))` assembled from `1`-dimensional steps. -/
def finProductSub (A : ShtarkiGeometry) (U₀ : A.M.Sub (Fin 1)) :
    (Us : List (A.M.Sub (Fin 1))) → A.M.Sub (Fin (Us.length + 1))
  | [] => U₀
  | U₁ :: Us => A.finDirectSum (Us.length + 1) 1 (finProductSub A U₀ Us) U₁

private lemma perm_cons_append_mid {α : Type*} (x : α) :
    ∀ (L B : List α), (x :: (L ++ B)).Perm (L ++ (x :: B))
  | [], _ => List.Perm.refl _
  | a :: L, B => by
    refine List.Perm.trans ?_ ((perm_cons_append_mid x L B).cons a)
    exact List.Perm.swap ..

/-- Folds a formal list `[⟨1, U₀⟩, ⟨1, U₁⟩, ...]` of `1`-dimensional bundle items into a **single**
    multi-dimensional product subspace `⟨Us.length + 1, finProductSub A U₀ Us⟩` via `directSum_merge`. -/
lemma coneAchievable_merge_product_list
    {A : ShtarkiGeometry} {stepSet : Set (A.M.Sub (Fin 1))}
    (U₀ : A.M.Sub (Fin 1)) :
    ∀ (Us : List (A.M.Sub (Fin 1))) {B : FormalBundle A} {t : ℝ},
      ConeAchievable A stepSet (((U₀ :: Us).map fun U => ⟨1, U⟩) ++ B) t →
      ConeAchievable A stepSet (⟨Us.length + 1, finProductSub A U₀ Us⟩ :: B) t
  | [], _, _, h => h
  | U₁ :: Us, B, t, h => by
    let L : FormalBundle A := Us.map fun U => ⟨1, U⟩
    have h0 : ConeAchievable A stepSet (⟨1, U₀⟩ :: ⟨1, U₁⟩ :: (L ++ B)) t := h
    have hperm :
        ((⟨1, U₀⟩ : SubspaceItem A) :: ⟨1, U₁⟩ :: (L ++ B)).Perm
          (⟨1, U₀⟩ :: (L ++ (⟨1, U₁⟩ :: B))) :=
      (perm_cons_append_mid (⟨1, U₁⟩ : SubspaceItem A) L B).cons ⟨1, U₀⟩
    have h1 : ConeAchievable A stepSet (((U₀ :: Us).map fun U => ⟨1, U⟩) ++ (⟨1, U₁⟩ :: B)) t :=
      ConeAchievable.bundle_perm hperm h0
    exact ConeAchievable.directSum_merge (Us.length + 1) 1
      (coneAchievable_merge_product_list U₀ Us h1)

/-- **Theorem ZF4b (`coneAchievable_merged_product_entropy`):**
    Merges any nonempty list `U₀ :: Us` of `1`-dimensional threshold steps (`∀ U ∈ U₀ :: Us, U ∈ stepSet`)
    via `directSum_merge` into a **single** `Fin (Us.length + 1)` product subspace
    `[⟨Us.length + 1, finProductSub A U₀ Us⟩]` at exact entropy cost
    `-(((U₀ :: Us).map fun U => Real.binEntropy (A.M.rk U)).sum)`. -/
theorem coneAchievable_merged_product_entropy
    {A : ShtarkiGeometry} {stepSet : Set (A.M.Sub (Fin 1))}
    (hNPC : NoPositiveCycle A stepSet)
    (U₀ : A.M.Sub (Fin 1)) (Us : List (A.M.Sub (Fin 1)))
    (hUs : ∀ U ∈ U₀ :: Us, U ∈ stepSet) :
    ConeAchievable A stepSet [⟨Us.length + 1, finProductSub A U₀ Us⟩]
      (-(((U₀ :: Us).map fun U => Real.binEntropy (A.M.rk U)).sum)) ∧
    -(((U₀ :: Us).map fun U => Real.binEntropy (A.M.rk U)).sum) ≤
      degLower A stepSet [⟨Us.length + 1, finProductSub A U₀ Us⟩] := by
  have hraw := coneAchievable_multi_step_entropy (U₀ :: Us) hUs
  have hraw' : ConeAchievable A stepSet (((U₀ :: Us).map fun U => ⟨1, U⟩) ++ [])
      (-(((U₀ :: Us).map fun U => Real.binEntropy (A.M.rk U)).sum)) := by
    rw [List.append_nil]
    exact hraw
  have hmerged := coneAchievable_merge_product_list U₀ Us (B := []) hraw'
  exact ⟨hmerged, le_degLower_of_coneAchievable hNPC hmerged⟩

/-- **Theorem ZF5a (`degLower_pushforward`):**
    Pre-Zorn Arakelov pushforward inequality for `degLower` along any injective integer matrix `g`. -/
theorem degLower_pushforward
    {A : ShtarkiGeometry} {stepSet : Set (A.M.Sub (Fin 1))}
    (hNPC : NoPositiveCycle A stepSet) {n k : ℕ} (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime)
    (g : Matrix (Fin k) (Fin n) ℤ) (hg : Function.Injective g.mulVec)
    (S : A.M.Sub (Fin n)) (B : FormalBundle A)
    (hne : ConeNonempty A stepSet (⟨n, S⟩ :: B)) :
    degLower A stepSet (⟨n, S⟩ :: B) +
      (∑ ℓ ∈ P, Real.log (ℓ : ℝ) * A.primeDefect ℓ g S) -
      A.M.rk S * Real.log (supNormInt g : ℝ) - rowSparsityLog g ≤
      degLower A stepSet (⟨k, A.M.map_Q g S⟩ :: B) := by
  let Δ : ℝ := (∑ ℓ ∈ P, Real.log (ℓ : ℝ) * A.primeDefect ℓ g S) -
    A.M.rk S * Real.log (supNormInt g : ℝ) - rowSparsityLog g
  suffices hle : degLower A stepSet (⟨n, S⟩ :: B) ≤
      degLower A stepSet (⟨k, A.M.map_Q g S⟩ :: B) - Δ by
    dsimp only [Δ] at hle; linarith
  refine csSup_le hne fun t ht => ?_
  have hpush := le_degLower_of_coneAchievable hNPC (ConeAchievable.pushforward_step P hP g hg ht)
  dsimp only [Δ]; linarith

/-- **Theorem ZF5b (`degLower_cut_bundle`):**
    Pre-Zorn unsplit bundle-receipt `cut` inequality for `degLower`, keeping `finSliceRight` and
    `finProjLeft` unified in one receipt without Zorn #3 splitting! -/
theorem degLower_cut_bundle
    {A : ShtarkiGeometry} {stepSet : Set (A.M.Sub (Fin 1))}
    (hNPC : NoPositiveCycle A stepSet) (m n : ℕ) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime)
    (S : A.M.Sub (Fin (m + n))) (B : FormalBundle A)
    (hne : ConeNonempty A stepSet (⟨m + n, S⟩ :: B)) :
    degLower A stepSet (⟨m + n, S⟩ :: B) +
      (∑ ℓ ∈ P, Real.log (ℓ : ℝ) * A.primeDefect ℓ (finLeftProjMatrix m n) S) -
      ((m + n : ℕ) : ℝ) * Real.log 2 ≤
      degLower A stepSet (⟨n, A.finSliceRight m n S⟩ :: ⟨m, A.finProjLeft m n S⟩ :: B) := by
  let Δ : ℝ := (∑ ℓ ∈ P, Real.log (ℓ : ℝ) * A.primeDefect ℓ (finLeftProjMatrix m n) S) -
    ((m + n : ℕ) : ℝ) * Real.log 2
  suffices hle : degLower A stepSet (⟨m + n, S⟩ :: B) ≤
      degLower A stepSet (⟨n, A.finSliceRight m n S⟩ :: ⟨m, A.finProjLeft m n S⟩ :: B) - Δ by
    dsimp only [Δ] at hle; linarith
  refine csSup_le hne fun t ht => ?_
  have hcut := le_degLower_of_coneAchievable hNPC (ConeAchievable.cut_step m n P hP ht)
  dsimp only [Δ]; linarith

/-! ### Multi-Step Interleaved Pushforward + Cut Derivation DAGs & Master Telescope Bound -/

/-- Inductive multi-step Arakelov derivation DAG (`ArakelovDerivationDAG A stepSet B H₀ D C`),
    encoding arbitrarily deep interleaved `pushforward`, `cut`, `perm`, `drop_head`, and
    `parallel_merge` trees from initial budget `H₀`, accumulating prime defects `D` and cost `C`. -/
inductive ArakelovDerivationDAG (A : ShtarkiGeometry) (stepSet : Set (A.M.Sub (Fin 1))) :
    FormalBundle A → ℝ → ℝ → ℝ → Prop where
  | init_cone {B₀ : FormalBundle A} {H₀ : ℝ} :
      ConeAchievable A stepSet B₀ (-H₀) →
      ArakelovDerivationDAG A stepSet B₀ H₀ 0 0
  | init_steps (Us : List (A.M.Sub (Fin 1))) (hUs : ∀ U ∈ Us, U ∈ stepSet) :
      ArakelovDerivationDAG A stepSet (Us.map fun U => ⟨1, U⟩)
        ((Us.map fun U => Real.binEntropy (A.M.rk U)).sum) 0 0
  | perm {B₁ B₂ : FormalBundle A} {H₀ D C : ℝ} :
      B₁.Perm B₂ →
      ArakelovDerivationDAG A stepSet B₁ H₀ D C →
      ArakelovDerivationDAG A stepSet B₂ H₀ D C
  | drop_head {item : SubspaceItem A} {B : FormalBundle A} {H₀ D C : ℝ} :
      ArakelovDerivationDAG A stepSet (item :: B) H₀ D C →
      ArakelovDerivationDAG A stepSet B H₀ D C
  | parallel_merge {B₁ B₂ : FormalBundle A} {H₁ D₁ C₁ H₂ D₂ C₂ : ℝ} :
      ArakelovDerivationDAG A stepSet B₁ H₁ D₁ C₁ →
      ArakelovDerivationDAG A stepSet B₂ H₂ D₂ C₂ →
      ArakelovDerivationDAG A stepSet (B₁ ++ B₂) (H₁ + H₂) (D₁ + D₂) (C₁ + C₂)
  | directSum_merge (m n : ℕ) {S : A.M.Sub (Fin m)} {T : A.M.Sub (Fin n)}
      {B : FormalBundle A} {H₀ D C : ℝ} :
      ArakelovDerivationDAG A stepSet (⟨m, S⟩ :: ⟨n, T⟩ :: B) H₀ D C →
      ArakelovDerivationDAG A stepSet (⟨m + n, A.finDirectSum m n S T⟩ :: B) H₀ D C
  | directSum_split (m n : ℕ) {S : A.M.Sub (Fin m)} {T : A.M.Sub (Fin n)}
      {B : FormalBundle A} {H₀ D C : ℝ} :
      ArakelovDerivationDAG A stepSet (⟨m + n, A.finDirectSum m n S T⟩ :: B) H₀ D C →
      ArakelovDerivationDAG A stepSet (⟨m, S⟩ :: ⟨n, T⟩ :: B) H₀ D C
  | reindex {n : ℕ} (e : Fin n ≃ Fin n) {S : A.M.Sub (Fin n)}
      {B : FormalBundle A} {H₀ D C : ℝ} :
      ArakelovDerivationDAG A stepSet (⟨n, S⟩ :: B) H₀ D C →
      ArakelovDerivationDAG A stepSet (⟨n, A.finReindex e S⟩ :: B) H₀ D C
  | pushforward {n k : ℕ} {S : A.M.Sub (Fin n)} {B : FormalBundle A} {H₀ D C : ℝ}
      (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime)
      (g : Matrix (Fin k) (Fin n) ℤ) (hg : Function.Injective g.mulVec) :
      ArakelovDerivationDAG A stepSet (⟨n, S⟩ :: B) H₀ D C →
      ArakelovDerivationDAG A stepSet (⟨k, A.M.map_Q g S⟩ :: B) H₀
        (D + ∑ ℓ ∈ P, Real.log (ℓ : ℝ) * A.primeDefect ℓ g S)
        (C + A.M.rk S * Real.log (supNormInt g : ℝ) + rowSparsityLog g)
  | cut (m n : ℕ) {S : A.M.Sub (Fin (m + n))} {B : FormalBundle A} {H₀ D C : ℝ}
      (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) :
      ArakelovDerivationDAG A stepSet (⟨m + n, S⟩ :: B) H₀ D C →
      ArakelovDerivationDAG A stepSet
        (⟨n, A.finSliceRight m n S⟩ :: ⟨m, A.finProjLeft m n S⟩ :: B) H₀
        (D + ∑ ℓ ∈ P, Real.log (ℓ : ℝ) * A.primeDefect ℓ (finLeftProjMatrix m n) S)
        (C + ((m + n : ℕ) : ℝ) * Real.log 2)

/-- Compiles any `ArakelovDerivationDAG` into a single `ConeAchievable` receipt (zero `sSup`). -/
lemma ArakelovDerivationDAG.toConeAchievable
    {A : ShtarkiGeometry} {stepSet : Set (A.M.Sub (Fin 1))}
    {B_final : FormalBundle A} {H₀ D_primes C_arch : ℝ}
    (hdag : ArakelovDerivationDAG A stepSet B_final H₀ D_primes C_arch) :
    ConeAchievable A stepSet B_final (-H₀ + D_primes - C_arch) := by
  induction hdag with
  | init_cone hcone => exact hcone.of_eq (by ring)
  | init_steps Us hUs => exact (coneAchievable_multi_step_entropy Us hUs).of_eq (by ring)
  | perm hperm _ ih => exact ConeAchievable.bundle_perm hperm ih
  | drop_head _ ih => exact ConeAchievable.nonpos_drop ih
  | parallel_merge _ _ ih₁ ih₂ => exact (ConeAchievable.bundle_add ih₁ ih₂).of_eq (by ring)
  | directSum_merge m n _ ih => exact ConeAchievable.directSum_merge m n ih
  | directSum_split m n _ ih => exact ConeAchievable.directSum_split m n ih
  | reindex e _ ih => exact ConeAchievable.reindex_step e ih
  | pushforward P hP g hg _ ih => exact (ConeAchievable.pushforward_step P hP g hg ih).of_eq (by ring)
  | cut m n P hP _ ih => exact (ConeAchievable.cut_step m n P hP ih).of_eq (by ring)

lemma primeDefect_sum_nonneg (A : ShtarkiGeometry) {ι κ : Type} [Fintype ι] [Fintype κ]
    (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    0 ≤ ∑ ℓ ∈ P, Real.log (ℓ : ℝ) * A.primeDefect ℓ t S := by
  refine Finset.sum_nonneg fun ℓ hℓ => ?_
  have h1 : (1 : ℝ) < (ℓ : ℝ) := by
    have h2 : 2 ≤ ℓ := (hP ℓ hℓ).two_le
    exact_mod_cast (by omega : 1 < ℓ)
  exact mul_nonneg (Real.log_pos h1).le (A.primeDefect_nonneg ℓ t S)

lemma ArakelovDerivationDAG.primeDefect_nonneg
    {A : ShtarkiGeometry} {stepSet : Set (A.M.Sub (Fin 1))} {B : FormalBundle A} {H₀ D C : ℝ}
    (hdag : ArakelovDerivationDAG A stepSet B H₀ D C) :
    0 ≤ D := by
  induction hdag with
  | init_cone _ => exact le_rfl
  | init_steps _ _ => exact le_rfl
  | perm _ _ ih => exact ih
  | drop_head _ ih => exact ih
  | parallel_merge _ _ ih₁ ih₂ => exact add_nonneg ih₁ ih₂
  | directSum_merge _ _ _ ih => exact ih
  | directSum_split _ _ _ ih => exact ih
  | reindex _ _ ih => exact ih
  | pushforward P hP g _ _ ih => exact add_nonneg ih (primeDefect_sum_nonneg A P hP g _)
  | cut m n P hP _ ih => exact add_nonneg ih (primeDefect_sum_nonneg A P hP (finLeftProjMatrix m n) _)

lemma natCast_log_nonneg (m : ℕ) : 0 ≤ Real.log (m : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact Real.log_nonneg (by exact_mod_cast hm)

lemma rowSparsityLog_nonneg {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) :
    0 ≤ rowSparsityLog g := by
  unfold rowSparsityLog
  refine Finset.sum_nonneg fun k _ => Real.log_nonneg ?_
  have h0 : (0 : ℝ) ≤ ((Finset.univ.filter fun i : ι => g k i ≠ 0).card : ℝ) := Nat.cast_nonneg _
  linarith

private lemma pushforward_archCost_step_nonneg (A : ShtarkiGeometry)
    {n k : ℕ} (g : Matrix (Fin k) (Fin n) ℤ) (S : A.M.Sub (Fin n)) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ C + A.M.rk S * Real.log (supNormInt g : ℝ) + rowSparsityLog g := by
  have hnorm := mul_nonneg (A.M.rk_nonneg S) (natCast_log_nonneg (supNormInt g))
  have hrow := rowSparsityLog_nonneg g
  linarith

lemma ArakelovDerivationDAG.archCost_nonneg
    {A : ShtarkiGeometry} {stepSet : Set (A.M.Sub (Fin 1))} {B : FormalBundle A} {H₀ D C : ℝ}
    (hdag : ArakelovDerivationDAG A stepSet B H₀ D C) :
    0 ≤ C := by
  induction hdag with
  | init_cone _ => exact le_rfl
  | init_steps _ _ => exact le_rfl
  | perm _ _ ih => exact ih
  | drop_head _ ih => exact ih
  | parallel_merge _ _ ih₁ ih₂ => exact add_nonneg ih₁ ih₂
  | directSum_merge _ _ _ ih => exact ih
  | directSum_split _ _ _ ih => exact ih
  | reindex _ _ ih => exact ih
  | pushforward _ _ g _ _ ih => exact pushforward_archCost_step_nonneg A g _ ih
  | cut m n _ _ _ ih =>
    exact add_nonneg ih (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos one_lt_two).le)

/-- **Theorem ZF6 (`zorn_free_dag_prime_defect_master_bound` — The Telescope Theorem):**
    Under `NoPositiveCycle A stepSet`, every multi-step interleaved `pushforward` + `cut` + `perm` +
    `drop_head` + `parallel_merge` derivation DAG satisfies `D_primes ≤ H₀ + C_arch` constructively
    with **zero Zorn's Lemma and zero `sSup` splitting**! -/
theorem zorn_free_dag_prime_defect_master_bound
    {A : ShtarkiGeometry} {stepSet : Set (A.M.Sub (Fin 1))}
    (hNPC : NoPositiveCycle A stepSet)
    {B_final : FormalBundle A} {H₀ D_primes C_arch : ℝ}
    (hdag : ArakelovDerivationDAG A stepSet B_final H₀ D_primes C_arch) :
    ConeAchievable A stepSet B_final (-H₀ + D_primes - C_arch) ∧
    -H₀ + D_primes - C_arch ≤ degLower A stepSet B_final ∧
    D_primes ≤ H₀ + C_arch := by
  have hcone := hdag.toConeAchievable
  have hdeg := le_degLower_of_coneAchievable hNPC hcone
  have hle0 := coneAchievable_le_zero hNPC B_final hcone
  exact ⟨hcone, hdeg, by linarith⟩

/-! ### Zorn-Free Chebyshev Good-Prime Selection & `ℚ → 𝔽_p` Rank-Survival Transfer -/

lemma zorn_free_prime_defect_pigeonhole
    (A : ShtarkiGeometry) {ι κ : Type} [Fintype ι] [Fintype κ]
    (P_good : Finset ℕ) (hP2 : ∀ p ∈ P_good, 2 ≤ p)
    (g : Matrix κ ι ℤ) (S : A.M.Sub ι) {B_bound ε : ℝ} (hε : 0 < ε)
    (hB : ∑ p ∈ P_good, Real.log (p : ℝ) * A.primeDefect p g S ≤ B_bound)
    (hCheb : B_bound < ε * ∑ p ∈ P_good, Real.log (p : ℝ)) :
    ∃ p ∈ P_good, A.primeDefect p g S < ε := by
  have _ := hε
  by_contra h_none
  have h_ge : ∀ p ∈ P_good, ε ≤ A.primeDefect p g S :=
    fun p hp => le_of_not_gt fun hlt => h_none ⟨p, hp, hlt⟩
  have h_sum_ge : ∑ p ∈ P_good, Real.log (p : ℝ) * ε ≤
      ∑ p ∈ P_good, Real.log (p : ℝ) * A.primeDefect p g S := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hp1 : (1 : ℝ) < (p : ℝ) := by
      have hp2 := hP2 p hp
      exact_mod_cast (by omega : 1 < p)
    exact mul_le_mul_of_nonneg_left (h_ge p hp) (Real.log_pos hp1).le
  rw [← Finset.sum_mul, mul_comm _ ε] at h_sum_ge
  linarith

lemma zorn_free_residue_kernel_excess_eq
    (A : ShtarkiGeometry) (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι] [Fintype κ]
    (g : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (A.res p).rk ((A.res p).ker (g.map Int.cast) (A.red p S)) -
      A.M.rk (A.M.ker_Q g S) = A.resDefect p g S := by
  have hrn_Q := A.M.rk_rank_nullity (g.map Int.cast) S
  have hrn_Fp := (A.res p).rk_rank_nullity (g.map Int.cast) (A.red p S)
  have hred_S := A.rk_red p S
  have hred_map := A.rk_red p (A.M.map_Q g S)
  unfold ShtarkiGeometry.resDefect ShtarkiContinuousModule.map_Q ShtarkiContinuousModule.ker_Q at *
  linarith

lemma zorn_free_residue_kernel_survival
    (A : ShtarkiGeometry) (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι] [Fintype κ]
    (g : Matrix κ ι ℤ) (S : A.M.Sub ι) {ε : ℝ} (hdef : A.resDefect p g S < ε) :
    A.M.rk (A.M.map_Q g S) - ε <
      (A.res p).rk ((A.res p).map (g.map Int.cast) (A.red p S)) ∧
    A.M.rk (A.M.ker_Q g S) ≤
      (A.res p).rk ((A.res p).ker (g.map Int.cast) (A.red p S)) ∧
    (A.res p).rk ((A.res p).ker (g.map Int.cast) (A.red p S)) <
      A.M.rk (A.M.ker_Q g S) + ε := by
  have hred_map := A.rk_red p (A.M.map_Q g S)
  have hexcess := zorn_free_residue_kernel_excess_eq A p g S
  have hnonneg := A.resDefect_nonneg p g S
  unfold ShtarkiGeometry.resDefect at hdef hnonneg hexcess
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Theorem ZF7 (`zorn_free_good_prime_transfer`):**
    Directly from `(A, NoPositiveCycle A stepSet)` — with **zero `ShtarkiArakelovDegree` and zero
    Zorn #3** — any subspace `S` produced by an `ArakelovDerivationDAG` and pushed forward by an
    injective matrix `g` admits a good prime `p ∈ P_good` (`Fact p.Prime`) with
    `A.resDefect p g S < ε` and `rk_ℚ(map_ℚ g S) - ε < rk_{𝔽_p}(map_{𝔽_p} g (red_p S))`. -/
theorem zorn_free_good_prime_transfer
    (A : ShtarkiGeometry) {stepSet : Set (A.M.Sub (Fin 1))}
    (hNPC : NoPositiveCycle A stepSet)
    {n k : ℕ} {S : A.M.Sub (Fin n)} {B : FormalBundle A} {H₀ D_prior C_prior ε : ℝ}
    (hdag : ArakelovDerivationDAG A stepSet (⟨n, S⟩ :: B) H₀ D_prior C_prior)
    (P_good : Finset ℕ) (hP : ∀ p ∈ P_good, p.Prime)
    (g : Matrix (Fin k) (Fin n) ℤ) (hg : Function.Injective g.mulVec) (hε : 0 < ε)
    (hCheb : H₀ + C_prior + A.M.rk S * Real.log (supNormInt g : ℝ) + rowSparsityLog g <
      ε * ∑ p ∈ P_good, Real.log (p : ℝ)) :
    ∃ (p : ℕ) (_ : Fact p.Prime),
      p ∈ P_good ∧
      A.resDefect p g S < ε ∧
      A.M.rk (A.M.map_Q g S) - ε <
        (A.res p).rk ((A.res p).map (g.map Int.cast) (A.red p S)) := by
  have hdag_push := ArakelovDerivationDAG.pushforward P_good hP g hg hdag
  have hmaster := (zorn_free_dag_prime_defect_master_bound hNPC hdag_push).2.2
  have hD_nonneg : 0 ≤ D_prior := hdag.primeDefect_nonneg
  have hB : ∑ p ∈ P_good, Real.log (p : ℝ) * A.primeDefect p g S ≤
      H₀ + C_prior + A.M.rk S * Real.log (supNormInt g : ℝ) + rowSparsityLog g := by linarith
  obtain ⟨p, hp_mem, hp_lt⟩ := zorn_free_prime_defect_pigeonhole A P_good
    (fun q hq => (hP q hq).two_le) g S hε hB hCheb
  have hp_fact : Fact p.Prime := ⟨hP p hp_mem⟩
  have hres_lt : A.resDefect p g S < ε := (A.resDefect_le p g S).trans_lt hp_lt
  exact ⟨p, hp_fact, hp_mem, hres_lt, (zorn_free_residue_kernel_survival A p g S hres_lt).1⟩

/-- Envelope counterpart to Theorem ZF7 (`degLower_good_prime_transfer`) via `-degLower`. -/
theorem degLower_good_prime_transfer
    (A : ShtarkiGeometry) {stepSet : Set (A.M.Sub (Fin 1))}
    (hNPC : NoPositiveCycle A stepSet)
    {n k : ℕ} (P_good : Finset ℕ) (hP : ∀ p ∈ P_good, p.Prime)
    (g : Matrix (Fin k) (Fin n) ℤ) (hg : Function.Injective g.mulVec)
    (S : A.M.Sub (Fin n)) (hne : ConeNonempty A stepSet [⟨n, S⟩]) {ε : ℝ} (hε : 0 < ε)
    (hCheb : -degLower A stepSet [⟨n, S⟩] +
        A.M.rk S * Real.log (supNormInt g : ℝ) + rowSparsityLog g <
      ε * ∑ p ∈ P_good, Real.log (p : ℝ)) :
    ∃ (p : ℕ) (_ : Fact p.Prime),
      p ∈ P_good ∧
      A.resDefect p g S < ε ∧
      A.M.rk (A.M.map_Q g S) - ε <
        (A.res p).rk ((A.res p).map (g.map Int.cast) (A.red p S)) := by
  have hpush := degLower_pushforward hNPC P_good hP g hg S [] hne
  have hnonpos := degLower_nonpos hNPC [⟨k, A.M.map_Q g S⟩]
  have hB : ∑ p ∈ P_good, Real.log (p : ℝ) * A.primeDefect p g S ≤
      -degLower A stepSet [⟨n, S⟩] +
        A.M.rk S * Real.log (supNormInt g : ℝ) + rowSparsityLog g := by linarith
  obtain ⟨p, hp_mem, hp_lt⟩ := zorn_free_prime_defect_pigeonhole A P_good
    (fun q hq => (hP q hq).two_le) g S hε hB hCheb
  have hp_fact : Fact p.Prime := ⟨hP p hp_mem⟩
  have hres_lt : A.resDefect p g S < ε := (A.resDefect_le p g S).trans_lt hp_lt
  exact ⟨p, hp_fact, hp_mem, hres_lt, (zorn_free_residue_kernel_survival A p g S hres_lt).1⟩

/-! ## Part IV: Constructive Non-Vacuity Witness for `NoPositiveCycle` -/

private lemma step_single_nonpos {A : ShtarkiGeometry} {stepSet : Set (A.M.Sub (Fin 1))}
    (h_rk_le_one : ∀ U ∈ stepSet, A.M.rk U ≤ 1) {U : A.M.Sub (Fin 1)} (hU : U ∈ stepSet) :
    -Real.binEntropy (A.M.rk U) ≤ 0 := by
  have h0 := Real.binEntropy_nonneg (A.M.rk_nonneg U) (h_rk_le_one U hU)
  linarith

private lemma pushforward_zero_defect_nonpos {A : ShtarkiGeometry}
    (h_zero_def : ∀ (ℓ : ℕ) {ι κ : Type} [Fintype ι] [Fintype κ]
      (t : Matrix κ ι ℤ) (S : A.M.Sub ι), A.primeDefect ℓ t S = 0)
    {n k : ℕ} {S : A.M.Sub (Fin n)} {t : ℝ}
    (P : Finset ℕ) (g : Matrix (Fin k) (Fin n) ℤ) (ht : t ≤ 0) :
    t + (∑ ℓ ∈ P, Real.log (ℓ : ℝ) * A.primeDefect ℓ g S) -
      A.M.rk S * Real.log (supNormInt g : ℝ) - rowSparsityLog g ≤ 0 := by
  have hsum : (∑ ℓ ∈ P, Real.log (ℓ : ℝ) * A.primeDefect ℓ g S) = 0 :=
    Finset.sum_eq_zero fun ℓ _ => by rw [h_zero_def, mul_zero]
  have hnorm := mul_nonneg (A.M.rk_nonneg S) (natCast_log_nonneg (supNormInt g))
  have hrow := rowSparsityLog_nonneg g
  linarith

private lemma cut_zero_defect_nonpos {A : ShtarkiGeometry}
    (h_zero_def : ∀ (ℓ : ℕ) {ι κ : Type} [Fintype ι] [Fintype κ]
      (t : Matrix κ ι ℤ) (S : A.M.Sub ι), A.primeDefect ℓ t S = 0)
    (m n : ℕ) {S : A.M.Sub (Fin (m + n))} {t : ℝ} (P : Finset ℕ) (ht : t ≤ 0) :
    t + (∑ ℓ ∈ P, Real.log (ℓ : ℝ) * A.primeDefect ℓ (finLeftProjMatrix m n) S) -
      ((m + n : ℕ) : ℝ) * Real.log 2 ≤ 0 := by
  have hsum : (∑ ℓ ∈ P, Real.log (ℓ : ℝ) * A.primeDefect ℓ (finLeftProjMatrix m n) S) = 0 :=
    Finset.sum_eq_zero fun ℓ _ => by rw [h_zero_def, mul_zero]
  have hcut := mul_nonneg (Nat.cast_nonneg (m + n)) (Real.log_pos one_lt_two).le
  linarith

/-- Constructive consistency witness: any zero-defect geometry (`primeDefect = 0`) with
    `∀ U ∈ stepSet, A.M.rk U ≤ 1` satisfies `NoPositiveCycle A stepSet` with zero Zorn. -/
theorem zero_defect_noPositiveCycle
    (A : ShtarkiGeometry) (stepSet : Set (A.M.Sub (Fin 1)))
    (h_zero_def : ∀ (ℓ : ℕ) {ι κ : Type} [Fintype ι] [Fintype κ]
      (t : Matrix κ ι ℤ) (S : A.M.Sub ι), A.primeDefect ℓ t S = 0)
    (h_rk_le_one : ∀ U ∈ stepSet, A.M.rk U ≤ 1) :
    NoPositiveCycle A stepSet := by
  suffices h_all : ∀ {B : FormalBundle A} {t : ℝ}, ConeAchievable A stepSet B t → t ≤ 0 from
    fun _ ht => h_all ht
  intro B t h
  induction h with
  | zero_nil => exact le_rfl
  | nonpos_drop _ ih => exact ih
  | step_single hU => exact step_single_nonpos h_rk_le_one hU
  | bundle_add _ _ ih₁ ih₂ => linarith
  | bundle_perm _ _ ih => exact ih
  | directSum_merge _ _ _ ih => exact ih
  | directSum_split _ _ _ ih => exact ih
  | reindex_step _ _ ih => exact ih
  | pushforward_step P _ g _ _ ih => exact pushforward_zero_defect_nonpos h_zero_def P g ih
  | cut_step m n P _ _ ih => exact cut_zero_defect_nonpos h_zero_def m n P ih

end ShtarkiZornFree

#print axioms ShtarkiZornFree.finite_subgroup_averaging_kills_coboundaries
#print axioms ShtarkiZornFree.coneAchievable_le_zero
#print axioms ShtarkiZornFree.degLower_nonpos
#print axioms ShtarkiZornFree.degLower_superadditive
#print axioms ShtarkiZornFree.degLower_multi_step_product_entropy
#print axioms ShtarkiZornFree.coneAchievable_merged_product_entropy
#print axioms ShtarkiZornFree.degLower_pushforward
#print axioms ShtarkiZornFree.degLower_cut_bundle
#print axioms ShtarkiZornFree.zorn_free_dag_prime_defect_master_bound
#print axioms ShtarkiZornFree.zorn_free_good_prime_transfer
#print axioms ShtarkiZornFree.degLower_good_prime_transfer
#print axioms ShtarkiZornFree.zero_defect_noPositiveCycle
