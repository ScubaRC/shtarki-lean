/-
Clean-Room Shtarki Mark IX — Task 3 (`Box 6 → Box 7` Final Weld):
Ultrafilter-Free Rank-Metric Completion to `[0, 1]` & Full Functorial Residue Bridge `red`
(De-obfuscating and upgrading MIT `P/M96269`, `P/M54380`, `P/M48605`, `P/M50916`, `P/M32461`).

Closes the two exact items left open in `ShtarkiSylvesterFunctor.lean` (`Mark VIII`):

1. **Section 1 (`CG1`) — Ultrafilter-Free Intrinsic Rank-Metric Completion to `[0, 1]`
   (`P/M96269`, `P/M49428`, `P/M54380`, replacing `P/M68011`'s `Ultrafilter ℕ` ultrapower shortcut):**
   - Over any `ModularRankedLattice L` (`rk (a ⊔ b) + rk (a ⊓ b) = rk a + rk b`, `Monotone rk`,
     `rk ⊥ = 0`), defines `rkRel a b := rk a - rk (a ⊓ b)` and `rkDist a b := rk (a ⊔ b) - rk (a ⊓ b)`,
     proving `rkDist_self`, `rkDist_comm`, `rkDist_nonneg`, the **modular rank-metric triangle
     inequality** `rkDist a c ≤ rkDist a b + rkDist b c`, `|rk a - rk b| ≤ rkDist a b`, and
     **1-Lipschitz continuity of `⊔` and `⊓`**.
   - Constructs the direct Cauchy completion quotient `CompletedRankLattice L` with **zero
     ultrafilters and zero Zorn's Lemma**, lifting `≤` (`[A] ≤ [B] ↔ [A ⊓ B] = [A]`), `⊔`, `⊓`,
     `⊥`, `⊤`, and `rkHat : CompletedRankLattice L → ℝ`.
   - Proves the modular rank law on `CompletedRankLattice L`, **`StrictMono rkHat`**, true
     `MetricSpace` and **diagonal Cauchy `CompleteSpace`**, **`IsModularLattice`**, **monotone &
     antitone Cauchy order-completeness (`IsLUB` / `IsGLB`, `P/M96269.w892116` & `w496739`)**,
     and **full continuous `[0, 1]` spectrum surjectivity** on `DyadicSub K Unit` via explicit
     monotone binary-floor sequences `⌊2^m * α⌋₊ / 2^m → α` for every `α ∈ [0, 1]` (explicitly
     instantiating `α = 1 - 3 * Real.log 3 / (8 * Real.log 2)`).

2. **Section 2 (`CG2`) — True Multi-Fiber Functorial Integral-Saturation Residue Bridge `red`
   (`P/M48605.v760493`, upgrading Mark VIII's toy `dyadicLexOrderHom`):**
   - Defines `intSat U := U.comap intToRatLin` (`U ∩ ℤ^α`) and
     `redFin p U := (intSat U) mod p ≤ (α → ZMod p)` at every prime `p`.
   - Proves all five pillars of `P/M48605.v760493`:
     (i)   `redFin_mono`, `redFin_bot`, `redFin_top`;
     (ii)  Morphism functoriality `(redFin p U).map T_p ≤ redFin p (U.map T_ℚ)` for every integral
           matrix `t : Matrix β α ℤ` and every `ℤ`-linear map `T : (α → ℤ) →ₗ[ℤ] (β → ℤ)` (plus
           explicit counterexample proving toy `dyadicLexOrderHom` violates this on `T = diag(1, 0)`);
     (iii) Direct-sum / product preservation `redFin_sumDirectSum` & `redFin_prod`;
     (iv)  **Unconditional rank preservation `finrank_redFin_eq`**:
           `basisCount (ZMod p) ↥(redFin p U) = basisCount ℚ ↥U` for **every**
           `U : Submodule ℚ (α → ℚ)` via PID `ℤ`-basis + denominator clearing + `p`-saturation;
     (v)   Exact on-the-nose commutation with dyadic block refinement `m → m + 1` (both
           `doubleLevelSub : U ↦ U × U` and `pullbackFstLin : v ↦ v ∘ Prod.fst`), lifting `redFin p`
           to `redDyadic p : DyadicSub ℚ ι →o DyadicSub (ZMod p) ι` preserving `rk`, `directSum`,
           `map_le`, and `{0, 1}` coordinate step joins (`red_step_sup`), while exhibiting strict
           `p`-defect `2 - 1 = 1` on `(1, 0)` vs `(1, p)`.

3. **Section 3 (`CG3`) — Unified `CompletedShtarkiGeometry` Assembly (`P/M50916` & `P/M32461`):**
   - Proves the adjoint relative-rank identity `rkRel (dyadicMap t A) B = rkRel A (dyadicComap t B)`
     and 1-Lipschitz continuity of `dyadicMap`, `dyadicComap`, `dyadicDirectSum`, and `redDyadic p`.
   - Lifts the entire `16/16` `ShtarkiContinuousModule K` interface to `completedContinuousModule K`
     and lifts `redDyadic p` to `redCompleted p` across all completed `[0, 1]` subspaces,
     inhabiting `CompletedShtarkiGeometry` constructively with **zero `Ultrafilter` and zero Zorn**.
-/

import Mathlib

set_option autoImplicit false

open Filter Topology Classical
open scoped BigOperators

namespace ShtarkiCompletedGeometry

-- Keep field synthesis on the direct instance, without a detour through regular local rings.
attribute [-instance] IsRegularLocalRing.toIsLocalRing

/-!
## Section 1 (`CG1`): Intrinsic Rank-Metric Completion of Modular Ranked Lattices (`P/M96269`)
-/

/-- Abstract modular ranked bounded lattice (`w919496` / `w694147` core in `P/M49428.lean`).
    Note that `StrictMono rk` and `IsModularLattice L` are **not** assumed a priori: they emerge
    automatically on the Cauchy completion quotient `CompletedRankLattice L`! -/
class ModularRankedLattice (L : Type*) extends Lattice L, BoundedOrder L where
  rk : L → ℝ
  rk_bot : rk ⊥ = 0
  rk_mono : Monotone rk
  rk_modular : ∀ a b : L, rk (a ⊔ b) + rk (a ⊓ b) = rk a + rk b

section ModularRankedLatticeInequalities

open ModularRankedLattice

/-- Asymmetric relative rank `rel(a, b) = rk(a) - rk(a ⊓ b)` (`w919496.rel` in `P/M49428`). -/
def rkRel {L : Type*} [ModularRankedLattice L] (a b : L) : ℝ :=
  rk a - rk (a ⊓ b)

/-- Intrinsic symmetric rank distance `d(a, b) = rk(a ⊔ b) - rk(a ⊓ b)`
    (`w919496.v560712` in `P/M49428` / `P/M96269`). -/
def rkDist {L : Type*} [ModularRankedLattice L] (a b : L) : ℝ :=
  rk (a ⊔ b) - rk (a ⊓ b)

lemma rk_nonneg {L : Type*} [ModularRankedLattice L] (a : L) : 0 ≤ rk a := by
  rw [← rk_bot (L := L)]
  exact rk_mono bot_le

lemma rk_le_top {L : Type*} [ModularRankedLattice L] (a : L) : rk a ≤ rk (⊤ : L) :=
  rk_mono le_top

lemma rk_sup_add_le_of_le_inf {L : Type*} [ModularRankedLattice L] {x y z : L} (h : z ≤ x ⊓ y) :
    rk (x ⊔ y) + rk z ≤ rk x + rk y := by
  linarith [rk_modular x y, rk_mono h]

lemma rk_add_le_of_sup_le {L : Type*} [ModularRankedLattice L] {x y w : L} (h : x ⊔ y ≤ w) :
    rk x + rk y ≤ rk w + rk (x ⊓ y) := by
  linarith [rk_modular x y, rk_mono h]

lemma rkRel_nonneg {L : Type*} [ModularRankedLattice L] (a b : L) : 0 ≤ rkRel a b := by
  unfold rkRel
  linarith [rk_mono (inf_le_left : a ⊓ b ≤ a)]

lemma rkRel_eq_sup_sub {L : Type*} [ModularRankedLattice L] (a b : L) :
    rkRel a b = rk (a ⊔ b) - rk b := by
  unfold rkRel
  linarith [rk_modular a b]

lemma rkRel_of_le {L : Type*} [ModularRankedLattice L] {a b : L} (h : a ≤ b) : rkRel a b = 0 := by
  unfold rkRel
  rw [inf_eq_left.2 h, sub_self]

lemma rkRel_self {L : Type*} [ModularRankedLattice L] (a : L) : rkRel a a = 0 :=
  rkRel_of_le le_rfl

lemma rkRel_mono_left {L : Type*} [ModularRankedLattice L] {a a' : L} (h : a ≤ a') (b : L) :
    rkRel a b ≤ rkRel a' b := by
  rw [rkRel_eq_sup_sub, rkRel_eq_sup_sub]
  linarith [rk_mono (sup_le_sup_right h b)]

lemma rkRel_anti_right {L : Type*} [ModularRankedLattice L] (a : L) {b b' : L} (h : b ≤ b') :
    rkRel a b' ≤ rkRel a b := by
  unfold rkRel
  linarith [rk_mono (inf_le_inf_left a h)]

lemma rkRel_inf_right {L : Type*} [ModularRankedLattice L] (a b c : L) :
    rkRel (a ⊓ c) (b ⊓ c) ≤ rkRel a b := by
  unfold rkRel
  have h1 : (a ⊓ c) ⊔ (a ⊓ b) ≤ a := sup_le inf_le_left inf_le_left
  have h2 : (a ⊓ c) ⊓ (a ⊓ b) ≤ (a ⊓ c) ⊓ (b ⊓ c) :=
    le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans inf_le_right))
  linarith [rk_add_le_of_sup_le h1, rk_mono h2]

lemma rkRel_sup_right {L : Type*} [ModularRankedLattice L] (a b c : L) :
    rkRel (a ⊔ c) (b ⊔ c) ≤ rkRel a b := by
  rw [rkRel_eq_sup_sub, rkRel_eq_sup_sub]
  have h1 : b ≤ (a ⊔ b) ⊓ (b ⊔ c) := le_inf le_sup_right le_sup_left
  have h2 : (a ⊔ c) ⊔ (b ⊔ c) ≤ (a ⊔ b) ⊔ (b ⊔ c) :=
    sup_le (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_right)) le_sup_right
  linarith [rk_sup_add_le_of_le_inf h1, rk_mono h2]

/-- Asymmetric triangle inequality `rel(a, c) ≤ rel(a, b) + rel(b, c)` (`P/M49428.w668624`). -/
theorem rkRel_triangle {L : Type*} [ModularRankedLattice L] (a b c : L) :
    rkRel a c ≤ rkRel a b + rkRel b c := by
  unfold rkRel
  have h1 : (a ⊓ b) ⊔ (b ⊓ c) ≤ b := sup_le inf_le_right inf_le_left
  have h2 : (a ⊓ b) ⊓ (b ⊓ c) ≤ a ⊓ c :=
    le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)
  linarith [rk_add_le_of_sup_le h1, rk_mono h2]

theorem rkDist_eq_rkRel_add {L : Type*} [ModularRankedLattice L] (a b : L) :
    rkDist a b = rkRel a b + rkRel b a := by
  unfold rkDist rkRel
  rw [inf_comm b a]
  linarith [rk_modular a b]

@[simp]
theorem rkDist_self {L : Type*} [ModularRankedLattice L] (a : L) : rkDist a a = 0 := by
  simp [rkDist]

theorem rkDist_comm {L : Type*} [ModularRankedLattice L] (a b : L) : rkDist a b = rkDist b a := by
  unfold rkDist
  rw [sup_comm, inf_comm]

theorem rkDist_nonneg {L : Type*} [ModularRankedLattice L] (a b : L) : 0 ≤ rkDist a b := by
  rw [rkDist_eq_rkRel_add]
  linarith [rkRel_nonneg a b, rkRel_nonneg b a]

theorem rkDist_of_le {L : Type*} [ModularRankedLattice L] {a b : L} (h : a ≤ b) :
    rkDist a b = rk b - rk a := by
  unfold rkDist
  rw [sup_eq_right.2 h, inf_eq_left.2 h]

theorem rkDist_inf_self_left {L : Type*} [ModularRankedLattice L] (a b : L) :
    rkDist (a ⊓ b) a = rkRel a b := by
  rw [rkDist_of_le inf_le_left]
  rfl

/-- **Modular Rank-Metric Triangle Inequality** (`P/M49428.w654087` / `P/M96269`). -/
theorem rkDist_triangle {L : Type*} [ModularRankedLattice L] (a b c : L) :
    rkDist a c ≤ rkDist a b + rkDist b c := by
  rw [rkDist_eq_rkRel_add a c, rkDist_eq_rkRel_add a b, rkDist_eq_rkRel_add b c]
  linarith [rkRel_triangle a b c, rkRel_triangle c b a]

/-- **1-Lipschitz Continuity of `rk` under `rkDist`** (`P/M49428.w318761`). -/
theorem abs_rk_sub_le_rkDist {L : Type*} [ModularRankedLattice L] (a b : L) :
    |rk a - rk b| ≤ rkDist a b := by
  have hdiff : rk a - rk b = rkRel a b - rkRel b a := by
    unfold rkRel
    rw [inf_comm b a]
    ring
  rw [abs_le, rkDist_eq_rkRel_add, hdiff]
  constructor <;> linarith [rkRel_nonneg a b, rkRel_nonneg b a]

lemma rkDist_sup_right {L : Type*} [ModularRankedLattice L] (a b c : L) :
    rkDist (a ⊔ c) (b ⊔ c) ≤ rkDist a b := by
  rw [rkDist_eq_rkRel_add, rkDist_eq_rkRel_add]
  linarith [rkRel_sup_right a b c, rkRel_sup_right b a c]

lemma rkDist_inf_right {L : Type*} [ModularRankedLattice L] (a b c : L) :
    rkDist (a ⊓ c) (b ⊓ c) ≤ rkDist a b := by
  rw [rkDist_eq_rkRel_add, rkDist_eq_rkRel_add]
  linarith [rkRel_inf_right a b c, rkRel_inf_right b a c]

/-- **1-Lipschitz Continuity of `⊔` under `rkDist`** (`P/M49428.w954965`). -/
theorem rkDist_sup_le {L : Type*} [ModularRankedLattice L] (a₁ b₁ a₂ b₂ : L) :
    rkDist (a₁ ⊔ b₁) (a₂ ⊔ b₂) ≤ rkDist a₁ a₂ + rkDist b₁ b₂ := by
  have h1 : rkDist (a₁ ⊔ b₁) (a₂ ⊔ b₁) ≤ rkDist a₁ a₂ := rkDist_sup_right a₁ a₂ b₁
  have h2 : rkDist (a₂ ⊔ b₁) (a₂ ⊔ b₂) ≤ rkDist b₁ b₂ := by
    rw [sup_comm a₂ b₁, sup_comm a₂ b₂]
    exact rkDist_sup_right b₁ b₂ a₂
  exact (rkDist_triangle (a₁ ⊔ b₁) (a₂ ⊔ b₁) (a₂ ⊔ b₂)).trans (add_le_add h1 h2)

/-- **1-Lipschitz Continuity of `⊓` under `rkDist`** (`P/M49428.w323846`). -/
theorem rkDist_inf_le {L : Type*} [ModularRankedLattice L] (a₁ b₁ a₂ b₂ : L) :
    rkDist (a₁ ⊓ b₁) (a₂ ⊓ b₂) ≤ rkDist a₁ a₂ + rkDist b₁ b₂ := by
  have h1 : rkDist (a₁ ⊓ b₁) (a₂ ⊓ b₁) ≤ rkDist a₁ a₂ := rkDist_inf_right a₁ a₂ b₁
  have h2 : rkDist (a₂ ⊓ b₁) (a₂ ⊓ b₂) ≤ rkDist b₁ b₂ := by
    rw [inf_comm a₂ b₁, inf_comm a₂ b₂]
    exact rkDist_inf_right b₁ b₂ a₂
  exact (rkDist_triangle (a₁ ⊓ b₁) (a₂ ⊓ b₁) (a₂ ⊓ b₂)).trans (add_le_add h1 h2)

/-- Any monotone, rank-preserving map between modular ranked lattices is 1-Lipschitz (non-expansive)
    with respect to both `rkRel` and `rkDist` (`P/M49428.w112482` & `w446086`). -/
theorem rkRel_map_le_of_mono_rk {L L' : Type*} [ModularRankedLattice L] [ModularRankedLattice L']
    {f : L → L'} (hf : Monotone f) (hrk : ∀ a : L, rk (f a) = rk a) (a b : L) :
    rkRel (f a) (f b) ≤ rkRel a b := by
  unfold rkRel
  have hinf : f (a ⊓ b) ≤ f a ⊓ f b := le_inf (hf inf_le_left) (hf inf_le_right)
  linarith [hrk a, hrk (a ⊓ b), rk_mono hinf]

theorem rkDist_map_le_of_mono_rk {L L' : Type*} [ModularRankedLattice L] [ModularRankedLattice L']
    {f : L → L'} (hf : Monotone f) (hrk : ∀ a : L, rk (f a) = rk a) (a b : L) :
    rkDist (f a) (f b) ≤ rkDist a b := by
  rw [rkDist_eq_rkRel_add, rkDist_eq_rkRel_add]
  linarith [rkRel_map_le_of_mono_rk hf hrk a b, rkRel_map_le_of_mono_rk hf hrk b a]

end ModularRankedLatticeInequalities

/-!
### Direct Ultrafilter-Free Cauchy Completion `CompletedRankLattice L`
-/

section CompletedRankLatticeConstruction

open ModularRankedLattice

/-- `rkDist`-Cauchy sequence predicate on `L` (zero ultrafilters). -/
def IsRkCauchy {L : Type*} [ModularRankedLattice L] (A : ℕ → L) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, rkDist (A m) (A n) < ε

/-- Bundled `rkDist`-Cauchy sequences in `L`. -/
abbrev RkCauchySeq (L : Type*) [ModularRankedLattice L] : Type _ :=
  { A : ℕ → L // IsRkCauchy A }

def constRkCauchy {L : Type*} [ModularRankedLattice L] (a : L) : RkCauchySeq L :=
  ⟨fun _ => a, fun _ hε => ⟨0, fun _ _ _ _ => by rwa [rkDist_self]⟩⟩

lemma isRkCauchy_sup {L : Type*} [ModularRankedLattice L] {A B : ℕ → L}
    (hA : IsRkCauchy A) (hB : IsRkCauchy B) : IsRkCauchy (fun n => A n ⊔ B n) := by
  intro ε hε
  obtain ⟨NA, hNA⟩ := hA (ε / 2) (half_pos hε)
  obtain ⟨NB, hNB⟩ := hB (ε / 2) (half_pos hε)
  refine ⟨max NA NB, fun m hm n hn => ?_⟩
  have h1 := hNA m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
  have h2 := hNB m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
  linarith [rkDist_sup_le (A m) (B m) (A n) (B n)]

lemma isRkCauchy_inf {L : Type*} [ModularRankedLattice L] {A B : ℕ → L}
    (hA : IsRkCauchy A) (hB : IsRkCauchy B) : IsRkCauchy (fun n => A n ⊓ B n) := by
  intro ε hε
  obtain ⟨NA, hNA⟩ := hA (ε / 2) (half_pos hε)
  obtain ⟨NB, hNB⟩ := hB (ε / 2) (half_pos hε)
  refine ⟨max NA NB, fun m hm n hn => ?_⟩
  have h1 := hNA m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
  have h2 := hNB m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
  linarith [rkDist_inf_le (A m) (B m) (A n) (B n)]

/-- Cauchy equivalence relation `rkDist (A n) (B n) → 0`. -/
def RkEquiv {L : Type*} [ModularRankedLattice L] (A B : RkCauchySeq L) : Prop :=
  Tendsto (fun n => rkDist (A.1 n) (B.1 n)) atTop (𝓝 0)

lemma rkEquiv_refl {L : Type*} [ModularRankedLattice L] (A : RkCauchySeq L) : RkEquiv A A := by
  simp [RkEquiv, rkDist_self]

lemma rkEquiv_symm {L : Type*} [ModularRankedLattice L] {A B : RkCauchySeq L}
    (h : RkEquiv A B) : RkEquiv B A := by
  unfold RkEquiv at h ⊢
  simpa [rkDist_comm] using h

lemma rkEquiv_trans {L : Type*} [ModularRankedLattice L] {A B C : RkCauchySeq L}
    (hAB : RkEquiv A B) (hBC : RkEquiv B C) : RkEquiv A C := by
  unfold RkEquiv at hAB hBC ⊢
  have hsum : Tendsto (fun n => rkDist (A.1 n) (B.1 n) + rkDist (B.1 n) (C.1 n)) atTop (𝓝 0) := by
    simpa using hAB.add hBC
  exact squeeze_zero (fun n => rkDist_nonneg (A.1 n) (C.1 n))
    (fun n => rkDist_triangle (A.1 n) (B.1 n) (C.1 n)) hsum

instance rkCauchySetoid (L : Type*) [ModularRankedLattice L] : Setoid (RkCauchySeq L) where
  r := RkEquiv
  iseqv := ⟨rkEquiv_refl, rkEquiv_symm, rkEquiv_trans⟩

/-- **Ultrafilter-Free Rank-Metric Completion** of a modular ranked lattice `L`. -/
def CompletedRankLattice (L : Type*) [ModularRankedLattice L] : Type _ :=
  Quotient (rkCauchySetoid L)

/-- Typed quotient constructor into `CompletedRankLattice L`. -/
def mkCompleted {L : Type*} [ModularRankedLattice L] (A : RkCauchySeq L) :
    CompletedRankLattice L :=
  Quotient.mk (rkCauchySetoid L) A

lemma completed_sound {L : Type*} [ModularRankedLattice L] {A B : RkCauchySeq L}
    (h : RkEquiv A B) : mkCompleted A = mkCompleted B :=
  Quotient.sound h

lemma completed_out_eq {L : Type*} [ModularRankedLattice L] (x : CompletedRankLattice L) :
    mkCompleted (Quotient.out x) = x :=
  Quotient.out_eq x

lemma exists_mkCompleted {L : Type*} [ModularRankedLattice L] (x : CompletedRankLattice L) :
    ∃ A : RkCauchySeq L, mkCompleted A = x :=
  ⟨Quotient.out x, completed_out_eq x⟩

/-- Canonical isometric lattice embedding `L → CompletedRankLattice L`. -/
def embedCompleted {L : Type*} [ModularRankedLattice L] (a : L) : CompletedRankLattice L :=
  mkCompleted (constRkCauchy a)

def rkCauchySup {L : Type*} [ModularRankedLattice L] (A B : RkCauchySeq L) : RkCauchySeq L :=
  ⟨fun n => A.1 n ⊔ B.1 n, isRkCauchy_sup A.2 B.2⟩

def rkCauchyInf {L : Type*} [ModularRankedLattice L] (A B : RkCauchySeq L) : RkCauchySeq L :=
  ⟨fun n => A.1 n ⊓ B.1 n, isRkCauchy_inf A.2 B.2⟩

lemma rkEquiv_sup_congr {L : Type*} [ModularRankedLattice L] {A A' B B' : RkCauchySeq L}
    (hA : RkEquiv A A') (hB : RkEquiv B B') :
    RkEquiv (rkCauchySup A B) (rkCauchySup A' B') := by
  have hsum : Tendsto (fun n => rkDist (A.1 n) (A'.1 n) + rkDist (B.1 n) (B'.1 n)) atTop (𝓝 0) := by
    simpa using hA.add hB
  exact squeeze_zero (fun n => rkDist_nonneg _ _)
    (fun n => rkDist_sup_le (A.1 n) (B.1 n) (A'.1 n) (B'.1 n)) hsum

lemma rkEquiv_inf_congr {L : Type*} [ModularRankedLattice L] {A A' B B' : RkCauchySeq L}
    (hA : RkEquiv A A') (hB : RkEquiv B B') :
    RkEquiv (rkCauchyInf A B) (rkCauchyInf A' B') := by
  have hsum : Tendsto (fun n => rkDist (A.1 n) (A'.1 n) + rkDist (B.1 n) (B'.1 n)) atTop (𝓝 0) := by
    simpa using hA.add hB
  exact squeeze_zero (fun n => rkDist_nonneg _ _)
    (fun n => rkDist_inf_le (A.1 n) (B.1 n) (A'.1 n) (B'.1 n)) hsum

instance instMaxCompletedRankLattice (L : Type*) [ModularRankedLattice L] :
    Max (CompletedRankLattice L) where
  max := Quotient.lift₂ (fun A B => mkCompleted (rkCauchySup A B))
    (fun _ _ _ _ hA hB => completed_sound (rkEquiv_sup_congr hA hB))

instance instMinCompletedRankLattice (L : Type*) [ModularRankedLattice L] :
    Min (CompletedRankLattice L) where
  min := Quotient.lift₂ (fun A B => mkCompleted (rkCauchyInf A B))
    (fun _ _ _ _ hA hB => completed_sound (rkEquiv_inf_congr hA hB))

private lemma completed_sup_comm {L : Type*} [ModularRankedLattice L]
    (x y : CompletedRankLattice L) : x ⊔ y = y ⊔ x := by
  rcases exists_mkCompleted x with ⟨A, rfl⟩
  rcases exists_mkCompleted y with ⟨B, rfl⟩
  apply completed_sound
  have heq : rkCauchySup A B = rkCauchySup B A :=
    Subtype.ext (funext fun n => sup_comm (A.1 n) (B.1 n))
  rw [heq]
  exact rkEquiv_refl _

private lemma completed_sup_assoc {L : Type*} [ModularRankedLattice L]
    (x y z : CompletedRankLattice L) : (x ⊔ y) ⊔ z = x ⊔ (y ⊔ z) := by
  rcases exists_mkCompleted x with ⟨A, rfl⟩
  rcases exists_mkCompleted y with ⟨B, rfl⟩
  rcases exists_mkCompleted z with ⟨C, rfl⟩
  apply completed_sound
  have heq : rkCauchySup (rkCauchySup A B) C = rkCauchySup A (rkCauchySup B C) :=
    Subtype.ext (funext fun n => sup_assoc (A.1 n) (B.1 n) (C.1 n))
  rw [heq]
  exact rkEquiv_refl _

private lemma completed_inf_idem {L : Type*} [ModularRankedLattice L]
    (x : CompletedRankLattice L) : x ⊓ x = x := by
  rcases exists_mkCompleted x with ⟨A, rfl⟩
  apply completed_sound
  have heq : rkCauchyInf A A = A :=
    Subtype.ext (funext fun n => inf_idem (A.1 n))
  rw [heq]
  exact rkEquiv_refl _

private lemma completed_inf_comm {L : Type*} [ModularRankedLattice L]
    (x y : CompletedRankLattice L) : x ⊓ y = y ⊓ x := by
  rcases exists_mkCompleted x with ⟨A, rfl⟩
  rcases exists_mkCompleted y with ⟨B, rfl⟩
  apply completed_sound
  have heq : rkCauchyInf A B = rkCauchyInf B A :=
    Subtype.ext (funext fun n => inf_comm (A.1 n) (B.1 n))
  rw [heq]
  exact rkEquiv_refl _

private lemma completed_inf_assoc {L : Type*} [ModularRankedLattice L]
    (x y z : CompletedRankLattice L) : (x ⊓ y) ⊓ z = x ⊓ (y ⊓ z) := by
  rcases exists_mkCompleted x with ⟨A, rfl⟩
  rcases exists_mkCompleted y with ⟨B, rfl⟩
  rcases exists_mkCompleted z with ⟨C, rfl⟩
  apply completed_sound
  have heq : rkCauchyInf (rkCauchyInf A B) C = rkCauchyInf A (rkCauchyInf B C) :=
    Subtype.ext (funext fun n => inf_assoc (A.1 n) (B.1 n) (C.1 n))
  rw [heq]
  exact rkEquiv_refl _

private lemma completed_sup_inf_self {L : Type*} [ModularRankedLattice L]
    (x y : CompletedRankLattice L) : x ⊔ (x ⊓ y) = x := by
  rcases exists_mkCompleted x with ⟨A, rfl⟩
  rcases exists_mkCompleted y with ⟨B, rfl⟩
  apply completed_sound
  have heq : rkCauchySup A (rkCauchyInf A B) = A :=
    Subtype.ext (funext fun _ => sup_inf_self)
  rw [heq]
  exact rkEquiv_refl _

private lemma completed_inf_sup_self {L : Type*} [ModularRankedLattice L]
    (x y : CompletedRankLattice L) : x ⊓ (x ⊔ y) = x := by
  rcases exists_mkCompleted x with ⟨A, rfl⟩
  rcases exists_mkCompleted y with ⟨B, rfl⟩
  apply completed_sound
  have heq : rkCauchyInf A (rkCauchySup A B) = A :=
    Subtype.ext (funext fun _ => inf_sup_self)
  rw [heq]
  exact rkEquiv_refl _

private lemma completed_inf_eq_left_iff_sup_eq_right {L : Type*} [ModularRankedLattice L]
    (x y : CompletedRankLattice L) : x ⊓ y = x ↔ x ⊔ y = y := by
  constructor
  · intro h
    calc x ⊔ y = (x ⊓ y) ⊔ y := by rw [h]
      _ = y ⊔ (y ⊓ x) := by rw [completed_sup_comm, completed_inf_comm]
      _ = y := completed_sup_inf_self y x
  · intro h
    calc x ⊓ y = x ⊓ (x ⊔ y) := by rw [h]
      _ = x := completed_inf_sup_self x y

/-- Lattice structure on `CompletedRankLattice L` with `[A] ≤ [B] ↔ [A ⊓ B] = [A]`. -/
instance instLatticeCompletedRankLattice (L : Type*) [ModularRankedLattice L] :
    Lattice (CompletedRankLattice L) where
  le x y := x ⊓ y = x
  lt x y := (x ⊓ y = x) ∧ ¬ (y ⊓ x = y)
  le_refl x := completed_inf_idem x
  le_trans x y z hxy hyz := by
    calc x ⊓ z = (x ⊓ y) ⊓ z := by rw [hxy]
      _ = x ⊓ (y ⊓ z) := completed_inf_assoc x y z
      _ = x ⊓ y := by rw [hyz]
      _ = x := hxy
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y hxy hyx := by
    calc x = x ⊓ y := hxy.symm
      _ = y ⊓ x := completed_inf_comm x y
      _ = y := hyx
  sup := (· ⊔ ·)
  le_sup_left x y := completed_inf_sup_self x y
  le_sup_right x y := by
    rw [completed_sup_comm]
    exact completed_inf_sup_self y x
  sup_le x y z hxz hyz := by
    rw [completed_inf_eq_left_iff_sup_eq_right] at hxz hyz ⊢
    calc (x ⊔ y) ⊔ z = x ⊔ (y ⊔ z) := completed_sup_assoc x y z
      _ = x ⊔ z := by rw [hyz]
      _ = z := hxz
  inf := (· ⊓ ·)
  inf_le_left x y := by
    calc (x ⊓ y) ⊓ x = x ⊓ (x ⊓ y) := completed_inf_comm (x ⊓ y) x
      _ = (x ⊓ x) ⊓ y := (completed_inf_assoc x x y).symm
      _ = x ⊓ y := by rw [completed_inf_idem]
  inf_le_right x y := by
    calc (x ⊓ y) ⊓ y = x ⊓ (y ⊓ y) := completed_inf_assoc x y y
      _ = x ⊓ y := by rw [completed_inf_idem]
  le_inf x y z hxy hxz := by
    calc x ⊓ (y ⊓ z) = (x ⊓ y) ⊓ z := (completed_inf_assoc x y z).symm
      _ = x ⊓ z := by rw [hxy]
      _ = x := hxz

theorem completed_le_iff_inf_eq {L : Type*} [ModularRankedLattice L]
    (x y : CompletedRankLattice L) : x ≤ y ↔ x ⊓ y = x :=
  Iff.rfl

instance instBoundedOrderCompletedRankLattice (L : Type*) [ModularRankedLattice L] :
    BoundedOrder (CompletedRankLattice L) where
  top := embedCompleted ⊤
  le_top x := by
    rcases exists_mkCompleted x with ⟨A, rfl⟩
    apply completed_sound
    have heq : rkCauchyInf A (constRkCauchy ⊤) = A :=
      Subtype.ext (funext fun n => inf_top_eq (A.1 n))
    rw [heq]
    exact rkEquiv_refl _
  bot := embedCompleted ⊥
  bot_le x := by
    rcases exists_mkCompleted x with ⟨A, rfl⟩
    apply completed_sound
    have heq : rkCauchyInf (constRkCauchy ⊥) A = constRkCauchy ⊥ :=
      Subtype.ext (funext fun n => bot_inf_eq (A.1 n))
    rw [heq]
    exact rkEquiv_refl _

lemma cauchySeq_rk_of_isRkCauchy {L : Type*} [ModularRankedLattice L] (A : RkCauchySeq L) :
    CauchySeq (fun n => rk (A.1 n)) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := A.2 ε hε
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [Real.dist_eq]
  exact (abs_rk_sub_le_rkDist (A.1 m) (A.1 n)).trans_lt (hN m hm n hn)

noncomputable def rkCauchyLim {L : Type*} [ModularRankedLattice L] (A : RkCauchySeq L) : ℝ :=
  (cauchySeq_tendsto_of_complete (cauchySeq_rk_of_isRkCauchy A)).choose

lemma tendsto_rk_rkCauchyLim {L : Type*} [ModularRankedLattice L] (A : RkCauchySeq L) :
    Tendsto (fun n => rk (A.1 n)) atTop (𝓝 (rkCauchyLim A)) :=
  (cauchySeq_tendsto_of_complete (cauchySeq_rk_of_isRkCauchy A)).choose_spec

lemma rkCauchyLim_congr {L : Type*} [ModularRankedLattice L] {A B : RkCauchySeq L}
    (hAB : RkEquiv A B) : rkCauchyLim A = rkCauchyLim B := by
  have hdiff : Tendsto (fun n => rk (A.1 n) - rk (B.1 n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by
      simpa [Real.norm_eq_abs] using abs_rk_sub_le_rkDist (A.1 n) (B.1 n)) hAB
  have hdiff' : Tendsto (fun n => rk (A.1 n) - rk (B.1 n)) atTop
      (𝓝 (rkCauchyLim A - rkCauchyLim B)) :=
    (tendsto_rk_rkCauchyLim A).sub (tendsto_rk_rkCauchyLim B)
  exact sub_eq_zero.1 (tendsto_nhds_unique hdiff' hdiff)

/-- Lifted continuous rank functional `rkHat : CompletedRankLattice L → ℝ`. -/
noncomputable def rkHat {L : Type*} [ModularRankedLattice L] : CompletedRankLattice L → ℝ :=
  Quotient.lift rkCauchyLim (fun _ _ h => rkCauchyLim_congr h)

lemma tendsto_rk_rkHat {L : Type*} [ModularRankedLattice L] (A : RkCauchySeq L) :
    Tendsto (fun n => rk (A.1 n)) atTop (𝓝 (rkHat (mkCompleted A))) :=
  tendsto_rk_rkCauchyLim A

@[simp]
theorem rkHat_embed {L : Type*} [ModularRankedLattice L] (a : L) :
    rkHat (embedCompleted a) = rk a :=
  tendsto_nhds_unique (tendsto_rk_rkHat (constRkCauchy a)) tendsto_const_nhds

@[simp]
theorem rkHat_bot {L : Type*} [ModularRankedLattice L] :
    rkHat (⊥ : CompletedRankLattice L) = 0 :=
  (rkHat_embed (⊥ : L)).trans rk_bot

@[simp]
theorem rkHat_top {L : Type*} [ModularRankedLattice L] :
    rkHat (⊤ : CompletedRankLattice L) = rk (⊤ : L) :=
  rkHat_embed (⊤ : L)

/-- **Modular Rank Identity on `CompletedRankLattice L`**. -/
theorem rkHat_modular {L : Type*} [ModularRankedLattice L] (x y : CompletedRankLattice L) :
    rkHat (x ⊔ y) + rkHat (x ⊓ y) = rkHat x + rkHat y := by
  rcases exists_mkCompleted x with ⟨A, rfl⟩
  rcases exists_mkCompleted y with ⟨B, rfl⟩
  have h1 : Tendsto (fun n => rk (A.1 n ⊔ B.1 n) + rk (A.1 n ⊓ B.1 n)) atTop
      (𝓝 (rkHat (mkCompleted A ⊔ mkCompleted B) + rkHat (mkCompleted A ⊓ mkCompleted B))) :=
    (tendsto_rk_rkHat (rkCauchySup A B)).add (tendsto_rk_rkHat (rkCauchyInf A B))
  have h2 : Tendsto (fun n => rk (A.1 n) + rk (B.1 n)) atTop
      (𝓝 (rkHat (mkCompleted A) + rkHat (mkCompleted B))) :=
    (tendsto_rk_rkHat A).add (tendsto_rk_rkHat B)
  have heq : (fun n => rk (A.1 n ⊔ B.1 n) + rk (A.1 n ⊓ B.1 n)) =
      (fun n => rk (A.1 n) + rk (B.1 n)) :=
    funext fun n => rk_modular (A.1 n) (B.1 n)
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

lemma tendsto_rkDist_completed {L : Type*} [ModularRankedLattice L] (A B : RkCauchySeq L) :
    Tendsto (fun n => rkDist (A.1 n) (B.1 n)) atTop
      (𝓝 (rkHat (mkCompleted A ⊔ mkCompleted B) - rkHat (mkCompleted A ⊓ mkCompleted B))) := by
  change Tendsto (fun n => rk (A.1 n ⊔ B.1 n) - rk (A.1 n ⊓ B.1 n)) atTop _
  exact (tendsto_rk_rkHat (rkCauchySup A B)).sub (tendsto_rk_rkHat (rkCauchyInf A B))

theorem rkHat_mono {L : Type*} [ModularRankedLattice L] :
    Monotone (rkHat : CompletedRankLattice L → ℝ) := by
  intro x y hxy
  have hsup : x ⊔ y = y := (completed_inf_eq_left_iff_sup_eq_right x y).1 hxy
  have hinf : x ⊓ y = x := hxy
  rcases exists_mkCompleted x with ⟨A, rfl⟩
  rcases exists_mkCompleted y with ⟨B, rfl⟩
  have htend := tendsto_rkDist_completed A B
  have htend' : Tendsto (fun n => rkDist (A.1 n) (B.1 n)) atTop
      (𝓝 (rkHat (mkCompleted B) - rkHat (mkCompleted A))) := by
    rwa [hsup, hinf] at htend
  have hnn : 0 ≤ rkHat (mkCompleted B) - rkHat (mkCompleted A) :=
    ge_of_tendsto' htend' (fun n => rkDist_nonneg (A.1 n) (B.1 n))
  linarith

/-- `CompletedRankLattice L` is itself a `ModularRankedLattice`. -/
noncomputable instance instModularRankedLatticeCompleted (L : Type*) [ModularRankedLattice L] :
    ModularRankedLattice (CompletedRankLattice L) where
  rk := rkHat
  rk_bot := rkHat_bot
  rk_mono := rkHat_mono
  rk_modular := rkHat_modular

@[simp]
lemma rk_completed_eq {L : Type*} [ModularRankedLattice L] (x : CompletedRankLattice L) :
    ModularRankedLattice.rk x = rkHat x :=
  rfl

/-- Exact zero-distance separation on `CompletedRankLattice L`: `x = y ↔ rkDist x y = 0`. -/
theorem completed_eq_iff_rkDist_eq_zero {L : Type*} [ModularRankedLattice L]
    (x y : CompletedRankLattice L) : x = y ↔ rkDist x y = 0 := by
  rcases exists_mkCompleted x with ⟨A, rfl⟩
  rcases exists_mkCompleted y with ⟨B, rfl⟩
  have htend : Tendsto (fun n => rkDist (A.1 n) (B.1 n)) atTop
      (𝓝 (rkDist (mkCompleted A) (mkCompleted B))) :=
    tendsto_rkDist_completed A B
  constructor
  · intro h
    rw [h, rkDist_self]
  · intro h0
    apply completed_sound
    unfold RkEquiv
    rwa [← h0]

/-- **`StrictMono rkHat`** on `CompletedRankLattice L` (`P/M96269.w367611`). -/
theorem rkHat_strictMono {L : Type*} [ModularRankedLattice L] :
    StrictMono (rkHat : CompletedRankLattice L → ℝ) := by
  intro x y hlt
  have hle : rkHat x ≤ rkHat y := rkHat_mono hlt.le
  refine lt_of_le_of_ne hle fun heq => hlt.ne ?_
  apply (completed_eq_iff_rkDist_eq_zero x y).2
  rw [rkDist_of_le hlt.le, rk_completed_eq, rk_completed_eq, heq, sub_self]

theorem completed_eq_of_le_of_rkHat_ge {L : Type*} [ModularRankedLattice L]
    {x y : CompletedRankLattice L} (hle : x ≤ y) (hrk : rkHat y ≤ rkHat x) : x = y :=
  hle.eq_of_not_lt fun hlt => not_lt.2 hrk (rkHat_strictMono hlt)

/-- **Dedekind Modularity Law on `CompletedRankLattice L`** (`P/M49428.w950182`):
    `x ≤ z → (x ⊔ y) ⊓ z = x ⊔ (y ⊓ z)`. -/
theorem completed_modular_law {L : Type*} [ModularRankedLattice L]
    {x z : CompletedRankLattice L} (y : CompletedRankLattice L) (hxz : x ≤ z) :
    (x ⊔ y) ⊓ z = x ⊔ (y ⊓ z) := by
  have hle : x ⊔ (y ⊓ z) ≤ (x ⊔ y) ⊓ z :=
    sup_le (le_inf le_sup_left hxz) (le_inf (inf_le_left.trans le_sup_right) inf_le_right)
  refine (completed_eq_of_le_of_rkHat_ge hle ?_).symm
  have hm1 := rkHat_modular (x ⊔ y) z
  have hm2 := rkHat_modular x (y ⊓ z)
  have hm3 := rkHat_modular x y
  have hm4 := rkHat_modular y z
  have hi1 : rkHat (x ⊓ (y ⊓ z)) ≤ rkHat (x ⊓ y) :=
    rkHat_mono (le_inf inf_le_left (inf_le_right.trans inf_le_left))
  have hs1 : rkHat (y ⊔ z) ≤ rkHat ((x ⊔ y) ⊔ z) :=
    rkHat_mono (sup_le (le_sup_right.trans le_sup_left) le_sup_right)
  linarith

instance instIsModularLatticeCompleted (L : Type*) [ModularRankedLattice L] :
    IsModularLattice (CompletedRankLattice L) where
  sup_inf_le_assoc_of_le := fun {x} y {z} hxz =>
    (completed_modular_law (x := x) (z := z) y hxz).le

/-- True `MetricSpace` structure on `CompletedRankLattice L` with `dist := rkDist`. -/
noncomputable instance instMetricSpaceCompletedRankLattice (L : Type*) [ModularRankedLattice L] :
    MetricSpace (CompletedRankLattice L) where
  dist := rkDist
  dist_self := rkDist_self
  dist_comm := rkDist_comm
  dist_triangle := rkDist_triangle
  eq_of_dist_eq_zero h := (completed_eq_iff_rkDist_eq_zero _ _).2 h

@[simp]
theorem rkDist_embed {L : Type*} [ModularRankedLattice L] (a b : L) :
    rkDist (embedCompleted a) (embedCompleted b) = rkDist a b := by
  change rkHat (embedCompleted a ⊔ embedCompleted b) - rkHat (embedCompleted a ⊓ embedCompleted b) = _
  have hsup : embedCompleted a ⊔ embedCompleted b = embedCompleted (a ⊔ b) := rfl
  have hinf : embedCompleted a ⊓ embedCompleted b = embedCompleted (a ⊓ b) := rfl
  rw [hsup, hinf, rkHat_embed, rkHat_embed]
  rfl

/-- Each Cauchy class `mkCompleted A` is the `rkDist`-limit of its embedded approximants. -/
theorem tendsto_embed_rkCauchySeq {L : Type*} [ModularRankedLattice L] (A : RkCauchySeq L) :
    Tendsto (fun n => rkDist (embedCompleted (A.1 n)) (mkCompleted A))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := A.2 (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (rkDist_nonneg _ _)]
  have htend := tendsto_rkDist_completed (constRkCauchy (A.1 n)) A
  have hle : rkDist (embedCompleted (A.1 n)) (mkCompleted A) ≤ ε / 2 := by
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop N] with m hm
    exact (hN n hn m hm).le
  linarith

/-- **Ultrafilter-Free Diagonal Cauchy Completeness of `CompletedRankLattice L`**:
    Every `rkDist`-Cauchy sequence in `CompletedRankLattice L` converges to an explicit diagonal
    limit in `CompletedRankLattice L` (replacing `P/M68011`'s `Ultrafilter ℕ` construction). -/
theorem completed_cauchy_converges {L : Type*} [ModularRankedLattice L]
    (x : ℕ → CompletedRankLattice L) (hx : IsRkCauchy x) :
    ∃ y : CompletedRankLattice L, Tendsto (fun k => rkDist (x k) y) atTop (𝓝 0) := by
  have hex_approx : ∀ k : ℕ, ∃ a : L,
      rkDist (embedCompleted a) (x k) < 1 / ((k : ℝ) + 1) := by
    intro k
    let A := Quotient.out (x k)
    have hA : mkCompleted A = x k := completed_out_eq (x k)
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have htend := tendsto_embed_rkCauchySeq A
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend (1 / ((k : ℝ) + 1)) hpos
    refine ⟨A.1 N, ?_⟩
    have hN' := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (rkDist_nonneg _ _), hA] at hN'
    exact hN'
  choose D hD using hex_approx
  have hD_cauchy : IsRkCauchy D := by
    intro ε hε
    obtain ⟨K₁, hK₁⟩ := hx (ε / 3) (by linarith)
    obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℕ, 1 / ((K₂ : ℝ) + 1) < ε / 3 := by
      obtain ⟨M, hM⟩ := exists_nat_gt (3 / ε)
      refine ⟨M, ?_⟩
      have hM_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ hM_pos (by norm_num : (0 : ℝ) < 3)]
      have h3 : 3 / ε < (M : ℝ) := hM
      have hmul := (div_lt_iff₀ hε).1 h3
      nlinarith
    refine ⟨max K₁ K₂, fun m hm n hn => ?_⟩
    have hm1 : K₁ ≤ m := (le_max_left _ _).trans hm
    have hn1 : K₁ ≤ n := (le_max_left _ _).trans hn
    have hm2 : (K₂ : ℝ) + 1 ≤ (m : ℝ) + 1 := by
      have : K₂ ≤ m := (le_max_right _ _).trans hm
      exact_mod_cast Nat.add_le_add_right this 1
    have hn2 : (K₂ : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : K₂ ≤ n := (le_max_right _ _).trans hn
      exact_mod_cast Nat.add_le_add_right this 1
    have hDm : rkDist (embedCompleted (D m)) (x m) < ε / 3 :=
      (hD m).trans ((one_div_le_one_div (by positivity) (by positivity)).2 hm2 |>.trans_lt hK₂)
    have hDn : rkDist (embedCompleted (D n)) (x n) < ε / 3 :=
      (hD n).trans ((one_div_le_one_div (by positivity) (by positivity)).2 hn2 |>.trans_lt hK₂)
    have hmn : rkDist (x m) (x n) < ε / 3 := hK₁ m hm1 n hn1
    rw [← rkDist_embed]
    have htri1 := rkDist_triangle (embedCompleted (D m)) (x m) (embedCompleted (D n))
    have htri2 := rkDist_triangle (x m) (x n) (embedCompleted (D n))
    rw [rkDist_comm (x n) (embedCompleted (D n))] at htri2
    linarith
  let y : CompletedRankLattice L := mkCompleted ⟨D, hD_cauchy⟩
  refine ⟨y, ?_⟩
  have h1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : Tendsto (fun k : ℕ => rkDist (embedCompleted (D k)) y) atTop (𝓝 0) :=
    tendsto_embed_rkCauchySeq ⟨D, hD_cauchy⟩
  have hsum : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1) + rkDist (embedCompleted (D k)) y)
      atTop (𝓝 0) := by
    simpa using h1.add h2
  refine squeeze_zero (fun k => rkDist_nonneg (x k) y) (fun k => ?_) hsum
  have htri := rkDist_triangle (x k) (embedCompleted (D k)) y
  rw [rkDist_comm (x k) (embedCompleted (D k))] at htri
  linarith [hD k]

noncomputable instance instCompleteSpaceCompletedRankLattice
    (L : Type*) [ModularRankedLattice L] : CompleteSpace (CompletedRankLattice L) := by
  refine Metric.complete_of_convergent_controlled_sequences (fun N => (1 / 2 : ℝ) ^ N)
    (fun _ => by positivity) fun u hu => ?_
  have hcauchy : IsRkCauchy u := by
    intro ε hε
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 / 2 : ℝ) ^ N < ε :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually
        (gt_mem_nhds hε)).exists
    exact ⟨N, fun m hm n hn => (hu N m n hm hn).trans hN⟩
  obtain ⟨y, hy⟩ := completed_cauchy_converges u hcauchy
  exact ⟨y, tendsto_iff_dist_tendsto_zero.2 hy⟩

/-- Order-closedness under `rkDist` convergence (`P/M49428.w313745`). -/
theorem completed_le_of_tendsto {L : Type*} [ModularRankedLattice L]
    {u v : ℕ → CompletedRankLattice L} {x y : CompletedRankLattice L}
    (hu : Tendsto (fun n => rkDist (u n) x) atTop (𝓝 0))
    (hv : Tendsto (fun n => rkDist (v n) y) atTop (𝓝 0))
    (huv : ∀ᶠ n in atTop, u n ≤ v n) : x ≤ y := by
  rw [completed_le_iff_inf_eq]
  apply (completed_eq_iff_rkDist_eq_zero (x ⊓ y) x).2
  have hsum : Tendsto (fun n => 2 * rkDist (u n) x + rkDist (v n) y) atTop (𝓝 0) := by
    simpa using (hu.const_mul 2).add hv
  have hbound : ∀ᶠ n in atTop, rkDist (x ⊓ y) x ≤ 2 * rkDist (u n) x + rkDist (v n) y := by
    refine huv.mono fun n hn => ?_
    have hinf_n : u n ⊓ v n = u n := inf_eq_left.2 hn
    have hlip : rkDist (x ⊓ y) (u n ⊓ v n) ≤ rkDist x (u n) + rkDist y (v n) :=
      rkDist_inf_le x y (u n) (v n)
    have hux : rkDist (u n ⊓ v n) x = rkDist (u n) x :=
      congrArg (fun z => rkDist z x) hinf_n
    calc rkDist (x ⊓ y) x
        ≤ rkDist (x ⊓ y) (u n ⊓ v n) + rkDist (u n ⊓ v n) x :=
          rkDist_triangle (x ⊓ y) (u n ⊓ v n) x
      _ ≤ (rkDist x (u n) + rkDist y (v n)) + rkDist (u n ⊓ v n) x :=
          add_le_add hlip le_rfl
      _ = (rkDist (u n) x + rkDist (v n) y) + rkDist (u n) x := by
          rw [hux, rkDist_comm x (u n), rkDist_comm y (v n)]
      _ = 2 * rkDist (u n) x + rkDist (v n) y := by ring
  exact le_antisymm (ge_of_tendsto hsum hbound) (rkDist_nonneg _ _)

/-- **Monotone Cauchy Order-Completeness (`P/M96269.w892116`):**
    Every monotone sequence `x₀ ≤ x₁ ≤ ...` in `CompletedRankLattice L` is `rkDist`-Cauchy and
    converges to its least upper bound `b`, with `rkHat b = ⨆ n, rkHat (x n)`. -/
theorem completed_monotone_tendsto_lub {L : Type*} [ModularRankedLattice L]
    (x : ℕ → CompletedRankLattice L) (hx : Monotone x) :
    ∃ b : CompletedRankLattice L,
      IsLUB (Set.range x) b ∧
      Tendsto (fun n => rkDist (x n) b) atTop (𝓝 0) ∧
      Tendsto (fun n => rkHat (x n)) atTop (𝓝 (rkHat b)) ∧
      rkHat b = ⨆ n, rkHat (x n) := by
  have hbdd : BddAbove (Set.range fun n => rkHat (x n)) :=
    ⟨rkHat (⊤ : CompletedRankLattice L), by
      rintro _ ⟨n, rfl⟩
      exact rkHat_mono le_top⟩
  have hrk_mono : Monotone (fun n => rkHat (x n)) := fun _ _ hmn => rkHat_mono (hx hmn)
  have hrk_tend : Tendsto (fun n => rkHat (x n)) atTop (𝓝 (⨆ n, rkHat (x n))) :=
    tendsto_atTop_ciSup hrk_mono hbdd
  have hrk_cauchy : CauchySeq (fun n => rkHat (x n)) := hrk_tend.cauchySeq
  rw [Metric.cauchySeq_iff] at hrk_cauchy
  have hx_cauchy : IsRkCauchy x := by
    intro ε hε
    obtain ⟨N, hN⟩ := hrk_cauchy ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hdist_eq : rkDist (x m) (x n) = dist (rkHat (x m)) (rkHat (x n)) := by
      rw [Real.dist_eq]
      rcases le_total m n with hmn | hnm
      · rw [rkDist_of_le (hx hmn), rk_completed_eq, rk_completed_eq, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 (hrk_mono hmn))]
      · rw [rkDist_comm, rkDist_of_le (hx hnm), rk_completed_eq, rk_completed_eq,
          abs_of_nonneg (sub_nonneg.2 (hrk_mono hnm))]
    rw [hdist_eq]
    exact hN m hm n hn
  obtain ⟨b, hb_dist⟩ := completed_cauchy_converges x hx_cauchy
  have h_ub : ∀ n, x n ≤ b := fun n =>
    completed_le_of_tendsto
      (by simp [rkDist_self])
      hb_dist
      ((eventually_ge_atTop n).mono fun m hnm => hx hnm)
  have h_lub : IsLUB (Set.range x) b := by
    refine ⟨?_, fun c hc => ?_⟩
    · rintro _ ⟨n, rfl⟩; exact h_ub n
    · exact completed_le_of_tendsto hb_dist
        (by simp [rkDist_self])
        (Eventually.of_forall fun n => hc ⟨n, rfl⟩)
  have hrk_b : Tendsto (fun n => rkHat (x n)) atTop (𝓝 (rkHat b)) := by
    have hdiff : Tendsto (fun n => rkHat (x n) - rkHat b) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => by
        simpa only [Real.norm_eq_abs, rk_completed_eq] using abs_rk_sub_le_rkDist (x n) b) hb_dist
    simpa using hdiff.add (tendsto_const_nhds (x := rkHat b))
  exact ⟨b, h_lub, hb_dist, hrk_b, tendsto_nhds_unique hrk_b hrk_tend⟩

/-- **Antitone Cauchy Order-Completeness (`P/M96269.w496739`):**
    Every antitone sequence `x₀ ≥ x₁ ≥ ...` in `CompletedRankLattice L` is `rkDist`-Cauchy and
    converges to its greatest lower bound `b`, with `rkHat b = ⨅ n, rkHat (x n)`. -/
theorem completed_antitone_tendsto_glb {L : Type*} [ModularRankedLattice L]
    (x : ℕ → CompletedRankLattice L) (hx : Antitone x) :
    ∃ b : CompletedRankLattice L,
      IsGLB (Set.range x) b ∧
      Tendsto (fun n => rkDist (x n) b) atTop (𝓝 0) ∧
      Tendsto (fun n => rkHat (x n)) atTop (𝓝 (rkHat b)) ∧
      rkHat b = ⨅ n, rkHat (x n) := by
  have hbdd : BddBelow (Set.range fun n => rkHat (x n)) :=
    ⟨0, by
      rintro _ ⟨n, rfl⟩
      exact rk_nonneg (x n)⟩
  have hrk_anti : Antitone (fun n => rkHat (x n)) := fun _ _ hmn => rkHat_mono (hx hmn)
  have hrk_tend : Tendsto (fun n => rkHat (x n)) atTop (𝓝 (⨅ n, rkHat (x n))) :=
    tendsto_atTop_ciInf hrk_anti hbdd
  have hrk_cauchy : CauchySeq (fun n => rkHat (x n)) := hrk_tend.cauchySeq
  rw [Metric.cauchySeq_iff] at hrk_cauchy
  have hx_cauchy : IsRkCauchy x := by
    intro ε hε
    obtain ⟨N, hN⟩ := hrk_cauchy ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hdist_eq : rkDist (x m) (x n) = dist (rkHat (x m)) (rkHat (x n)) := by
      rw [Real.dist_eq]
      rcases le_total m n with hmn | hnm
      · rw [rkDist_comm, rkDist_of_le (hx hmn), rk_completed_eq, rk_completed_eq,
          abs_of_nonneg (sub_nonneg.2 (hrk_anti hmn))]
      · rw [rkDist_of_le (hx hnm), rk_completed_eq, rk_completed_eq, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 (hrk_anti hnm))]
    rw [hdist_eq]
    exact hN m hm n hn
  obtain ⟨b, hb_dist⟩ := completed_cauchy_converges x hx_cauchy
  have h_lb : ∀ n, b ≤ x n := fun n =>
    completed_le_of_tendsto hb_dist
      (by simp [rkDist_self])
      ((eventually_ge_atTop n).mono fun m hnm => hx hnm)
  have h_glb : IsGLB (Set.range x) b := by
    refine ⟨?_, fun c hc => ?_⟩
    · rintro _ ⟨n, rfl⟩; exact h_lb n
    · exact completed_le_of_tendsto
        (by simp [rkDist_self])
        hb_dist
        (Eventually.of_forall fun n => hc ⟨n, rfl⟩)
  have hrk_b : Tendsto (fun n => rkHat (x n)) atTop (𝓝 (rkHat b)) := by
    have hdiff : Tendsto (fun n => rkHat (x n) - rkHat b) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => by
        simpa only [Real.norm_eq_abs, rk_completed_eq] using abs_rk_sub_le_rkDist (x n) b) hb_dist
    simpa using hdiff.add (tendsto_const_nhds (x := rkHat b))
  exact ⟨b, h_glb, hb_dist, hrk_b, tendsto_nhds_unique hrk_b hrk_tend⟩

end CompletedRankLatticeConstruction

/-!
### Dyadic Continuous Subspace Lattice `DyadicSub K ι` & Full `[0, 1]` Spectrum Surjectivity
-/

section DyadicContinuousLatticeAndSpectrum

/-- Clean-room 16-field `ShtarkiContinuousModule K` interface (`ShtarkiWaist` / `Mark VIII`). -/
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

abbrev BitStream : Type := ℕ → Bool
abbrev BitPrefix (m : ℕ) : Type := Fin m → Bool

lemma card_bitPrefix (m : ℕ) : Fintype.card (BitPrefix m) = 2 ^ m := by
  simp [BitPrefix]

abbrev LevelVec (K : Type) (m : ℕ) (ι : Type) : Type := ι × BitPrefix m → K
abbrev CantorVec (K : Type) (ι : Type) : Type := ι × BitStream → K

def prefixBits (m : ℕ) (ω : BitStream) : BitPrefix m := fun k => ω k.1
def tailBits (m : ℕ) (ω : BitStream) : BitStream := fun n => ω (n + m)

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
  split_ifs
  · rfl
  · congr 1
    omega

def initBits {m : ℕ} (q : BitPrefix (m + 1)) : BitPrefix m :=
  fun k => q ⟨k.1, Nat.lt_succ_of_lt k.2⟩

def lastBit {m : ℕ} (q : BitPrefix (m + 1)) : Bool :=
  q ⟨m, Nat.lt_succ_self m⟩

def snocBit {m : ℕ} (p : BitPrefix m) (b : Bool) : BitPrefix (m + 1) :=
  fun k => if h : k.1 < m then p ⟨k.1, h⟩ else b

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

def sliceLin (K : Type) [Semiring K] (m : ℕ) (ι : Type) (τ : BitStream) :
    CantorVec K ι →ₗ[K] LevelVec K m ι where
  toFun f x := f (x.1, glueBits m x.2 τ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cylSub {K : Type} [Field K] (m : ℕ) {ι : Type}
    (U : Submodule K (LevelVec K m ι)) : Submodule K (CantorVec K ι) :=
  ⨅ τ : BitStream, U.comap (sliceLin K m ι τ)

lemma mem_cylSub_iff {K : Type} [Field K] {m : ℕ} {ι : Type}
    (U : Submodule K (LevelVec K m ι)) (f : CantorVec K ι) :
    f ∈ cylSub m U ↔ ∀ τ : BitStream, sliceLin K m ι τ f ∈ U :=
  Submodule.mem_iInf _

def constTailExtend (m : ℕ) {K ι : Type} (u : LevelVec K m ι) : CantorVec K ι :=
  fun x => u (x.1, prefixBits m x.2)

@[simp]
lemma sliceLin_constTailExtend {K : Type} [Semiring K] (m : ℕ) {ι : Type}
    (τ : BitStream) (u : LevelVec K m ι) :
    sliceLin K m ι τ (constTailExtend m u) = u := by
  ext ⟨i, p⟩
  change u (i, prefixBits m (glueBits m p τ)) = u (i, p)
  rw [prefixBits_glueBits]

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
    {U V : Submodule K (LevelVec K m ι)} (h : cylSub m U = cylSub m V) : U = V :=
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

def branchLin (K : Type) [Semiring K] (m : ℕ) (ι : Type) (b : Bool) :
    LevelVec K (m + 1) ι →ₗ[K] LevelVec K m ι where
  toFun g x := g (x.1, snocBit x.2 b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def doubleLevelSub {K : Type} [CommRing K] {m : ℕ} {ι : Type}
    (U : Submodule K (LevelVec K m ι)) : Submodule K (LevelVec K (m + 1) ι) :=
  U.comap (branchLin K m ι false) ⊓ U.comap (branchLin K m ι true)

def doubleLevelSubEquiv {K : Type} [CommRing K] {m : ℕ} {ι : Type}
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

/- Mark XI. Keep dimension calculations at finite indices, including the
   bound used by the PID induction. Choosing a witness to an existence
   proof here uses ordinary Classical.choice. -/

theorem count_le_basis {R M ι κ : Type*} [CommRing R] [Nontrivial R]
    [AddCommMonoid M] [Module R M] [Fintype ι] [Fintype κ]
    (b : Module.Basis ι R M) {v : κ → M} (h : LinearIndependent R v) :
    Fintype.card κ ≤ Fintype.card ι := by
  let := commRing_strongRankCondition R
  exact card_le_of_injective' R (b.repr.toLinearMap.comp (Finsupp.linearCombination R v))
    (b.repr.injective.comp h)

noncomputable def basisCount (K M : Type*) [Field K] [AddCommMonoid M] [Module K M] : ℕ :=
  sInf {n : ℕ | Nonempty (Module.Basis (Fin n) K M)}

theorem basisCount_of_basis {K M ι : Type*} [Field K] [AddCommMonoid M] [Module K M]
    [Fintype ι] (b : Module.Basis ι K M) : basisCount K M = Fintype.card ι := by
  let s := {n : ℕ | Nonempty (Module.Basis (Fin n) K M)}
  have hx : Fintype.card ι ∈ s := ⟨b.reindex (Fintype.equivFin ι)⟩
  apply le_antisymm (Nat.sInf_le hx)
  refine le_csInf (show s.Nonempty from ⟨_, hx⟩) ?_
  rintro n ⟨c⟩
  simpa using count_le_basis c b.linearIndependent

theorem basisCount_map {K M N : Type*} [Field K] [AddCommMonoid M] [Module K M]
    [AddCommMonoid N] [Module K N] (e : M ≃ₗ[K] N) : basisCount K M = basisCount K N := by
  unfold basisCount
  apply congrArg sInf
  ext n
  exact ⟨fun ⟨b⟩ => ⟨b.map e⟩, fun ⟨b⟩ => ⟨b.map e.symm⟩⟩

@[simp] theorem basisCount_bot {K M : Type*} [Field K] [AddCommMonoid M] [Module K M] :
    basisCount K ↥(⊥ : Submodule K M) = 0 := by
  simpa using basisCount_of_basis
    (Module.Basis.empty _ : Module.Basis (Fin 0) K ↥(⊥ : Submodule K M))

theorem basisCount_top {K M : Type*} [Field K] [AddCommMonoid M] [Module K M] :
    basisCount K ↥(⊤ : Submodule K M) = basisCount K M :=
  basisCount_map Submodule.topEquiv

/-- The finite bound for the integral lattice is obtained before passing to any cardinal. -/
theorem exists_integral_basis {α : Type} [Fintype α] [DecidableEq α]
    (U : Submodule ℤ (α → ℤ)) : ∃ n : ℕ, Nonempty (Module.Basis (Fin n) ℤ U) := by
  let b := Pi.basisFun ℤ α
  refine Submodule.inductionOnRankAux b
    (fun N => ∃ n : ℕ, Nonempty (Module.Basis (Fin n) ℤ N)) ?_ (Fintype.card α) U ?_
  · intro N ih
    by_cases h : N = ⊥
    · subst N
      exact ⟨0, ⟨Module.Basis.empty _⟩⟩
    obtain ⟨_, _, _, ha, _, _, N', hle, _, _, hdir, hstep⟩ :=
      Submodule.basis_of_pid_aux ⊤ N (b.map (LinearEquiv.ofTop _ rfl).symm) h le_top
    obtain ⟨n, ⟨bn⟩⟩ := ih N' hle _ ha hdir
    exact ⟨n+1, ⟨(hstep n bn).choose⟩⟩
  · intro m v hv
    simpa using count_le_basis b hv

lemma card_le_of_linearIndependent_pi {K : Type*} [Field K] {α : Type*} [Fintype α]
    {U : Submodule K (α → K)} {r : ℕ} {v : Fin r → ↥U} (hv : LinearIndependent K v) :
    r ≤ Fintype.card α := by
  classical
  have hv_amb : LinearIndependent K (fun i : Fin r => (v i : α → K)) :=
    hv.map' U.subtype U.ker_subtype
  have hcard := count_le_basis (Pi.basisFun K α) hv_amb
  simpa using hcard

lemma linearIndependent_snoc_of_not_mem_span {K : Type*} [Field K] {M : Type*}
    [AddCommGroup M] [Module K M] {r : ℕ} {v : Fin r → M} (hv : LinearIndependent K v)
    {x : M} (hx : x ∉ Submodule.span K (Set.range v)) :
    LinearIndependent K (Fin.snoc v x) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_castSucc] at hc
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
  have hclast : c (Fin.last r) = 0 := by
    by_contra hne
    have hcx : c (Fin.last r) • x = - ∑ i : Fin r, c (Fin.castSucc i) • v i := by
      rw [← add_zero (c (Fin.last r) • x),
          ← sub_self (∑ i : Fin r, c (Fin.castSucc i) • v i),
          ← add_sub_assoc, add_comm (c (Fin.last r) • x), hc, zero_sub]
    have hx_eq : x = (c (Fin.last r))⁻¹ • (- ∑ i : Fin r, c (Fin.castSucc i) • v i) := by
      rw [← hcx, inv_smul_smul₀ hne]
    have hmem : x ∈ Submodule.span K (Set.range v) := by
      rw [hx_eq]
      exact Submodule.smul_mem _ _ (Submodule.neg_mem _
        (Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
    exact hx hmem
  rw [hclast, zero_smul, add_zero] at hc
  have hprev : ∀ i : Fin r, c (Fin.castSucc i) = 0 :=
    (Fintype.linearIndependent_iff.1 hv) (fun i => c (Fin.castSucc i)) hc
  intro j
  exact Fin.lastCases hclast hprev j

private lemma exists_fin_basis_extension_pi_aux {K : Type*} [Field K] {α : Type*} [Fintype α]
    (U : Submodule K (α → K)) :
    ∀ (rem : ℕ) {r : ℕ} (v : Fin r → ↥U),
      LinearIndependent K v →
      Fintype.card α - r ≤ rem →
      ∃ (d : ℕ) (w : Module.Basis (Fin (r + d)) K ↥U),
        ∀ i : Fin r, w (Fin.castAdd d i) = v i
  | 0, r, v, hv, hrem => by
    by_cases hspan : ⊤ ≤ Submodule.span K (Set.range v)
    · refine ⟨0, Module.Basis.mk hv hspan, fun i => ?_⟩
      have hi : Fin.castAdd 0 i = i := Fin.ext rfl
      rw [hi, Module.Basis.mk_apply]
    · have hex : ∃ x : ↥U, x ∉ Submodule.span K (Set.range v) := by
        by_contra! hall
        exact hspan fun x _ => hall x
      obtain ⟨x, hx⟩ := hex
      have hv' := linearIndependent_snoc_of_not_mem_span hv hx
      have hle := card_le_of_linearIndependent_pi hv'
      omega
  | rem + 1, r, v, hv, hrem => by
    by_cases hspan : ⊤ ≤ Submodule.span K (Set.range v)
    · refine ⟨0, Module.Basis.mk hv hspan, fun i => ?_⟩
      have hi : Fin.castAdd 0 i = i := Fin.ext rfl
      rw [hi, Module.Basis.mk_apply]
    · have hex : ∃ x : ↥U, x ∉ Submodule.span K (Set.range v) := by
        by_contra! hall
        exact hspan fun x _ => hall x
      obtain ⟨x, hx⟩ := hex
      have hv' := linearIndependent_snoc_of_not_mem_span hv hx
      have hle := card_le_of_linearIndependent_pi hv'
      have hrem' : Fintype.card α - (r + 1) ≤ rem := by omega
      obtain ⟨d, w', hw'⟩ :=
        exists_fin_basis_extension_pi_aux U rem (Fin.snoc v x) hv' hrem'
      let e : Fin ((r + 1) + d) ≃ Fin (r + (1 + d)) := finCongr (Nat.add_assoc r 1 d)
      refine ⟨1 + d, w'.reindex e, fun i => ?_⟩
      rw [Module.Basis.reindex_apply]
      have he : e.symm (Fin.castAdd (1 + d) i) = Fin.castAdd d (Fin.castSucc i) := Fin.ext rfl
      rw [he, hw' (Fin.castSucc i), Fin.snoc_castSucc]

/-- Zorn-free finite greedy basis extension in `U : Submodule K (α → K)`. -/
theorem exists_fin_basis_extension_pi {K : Type*} [Field K] {α : Type*} [Fintype α]
    (U : Submodule K (α → K)) {r : ℕ} (v : Fin r → ↥U) (hv : LinearIndependent K v) :
    ∃ (d : ℕ) (w : Module.Basis (Fin (r + d)) K ↥U),
      ∀ i : Fin r, w (Fin.castAdd d i) = v i :=
  exists_fin_basis_extension_pi_aux U (Fintype.card α - r) v hv le_rfl

/-- Zorn-free finite greedy basis existence for every `U : Submodule K (α → K)`. -/
theorem exists_fin_basis_pi {K : Type*} [Field K] {α : Type*} [Fintype α]
    (U : Submodule K (α → K)) :
    ∃ (r : ℕ), Nonempty (Module.Basis (Fin r) K ↥U) := by
  have h0 : LinearIndependent K (Fin.elim0 : Fin 0 → ↥U) :=
    Fintype.linearIndependent_iff.2 fun _ _ i => Fin.elim0 i
  obtain ⟨d, w, _⟩ := exists_fin_basis_extension_pi U Fin.elim0 h0
  exact ⟨0 + d, ⟨w⟩⟩

theorem finrank_pi_fintype_fun (K : Type*) [Field K] (α : Type*) [Fintype α] :
    basisCount K (α → K) = Fintype.card α := by
  classical
  exact basisCount_of_basis (Pi.basisFun K α)

theorem finrank_span_singleton_pi {K : Type*} [Field K] {M : Type*}
    [AddCommGroup M] [Module K M] {v : M} (hv : v ≠ 0) :
    basisCount K ↥(Submodule.span K {v}) = 1 := by
  let bFn : Unit → ↥(Submodule.span K {v}) := fun _ => ⟨v, Submodule.subset_span rfl⟩
  have hli : LinearIndependent K bFn := by
    rw [Fintype.linearIndependent_iff]
    intro c hc u
    cases u
    rw [Fintype.sum_unique] at hc
    have hcv : c () • v = 0 := congrArg Subtype.val hc
    exact (smul_eq_zero.1 hcv).resolve_right hv
  have hsp : ⊤ ≤ Submodule.span K (Set.range bFn) := by
    rintro ⟨x, hx⟩ _
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have heq : (⟨c • v, hx⟩ : ↥(Submodule.span K {v})) = c • bFn () := by
      apply Subtype.ext; rfl
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩)
  let b : Module.Basis Unit K ↥(Submodule.span K {v}) := Module.Basis.mk hli hsp
  rw [basisCount_of_basis b, Fintype.card_unique]

theorem finrank_mono_pi {K : Type*} [Field K] {α : Type*} [Fintype α]
    {U V : Submodule K (α → K)} (hUV : U ≤ V) :
    basisCount K ↥U ≤ basisCount K ↥V := by
  obtain ⟨rU, ⟨bU⟩⟩ := exists_fin_basis_pi U
  obtain ⟨rV, ⟨bV⟩⟩ := exists_fin_basis_pi V
  rw [basisCount_of_basis bU, basisCount_of_basis bV]
  exact count_le_basis bV
    (bU.linearIndependent.map_injOn (Submodule.inclusion hUV)
      (U.inclusion_injective hUV).injOn)

/-- Zorn-free direct-product dimension law for finite-coordinate subspaces. -/
theorem finrank_prod_pi {K : Type*} [Field K] {α β : Type*} [Fintype α] [Fintype β]
    (U : Submodule K (α → K)) (V : Submodule K (β → K)) :
    basisCount K (↥U × ↥V) = basisCount K ↥U + basisCount K ↥V := by
  obtain ⟨rU, ⟨bU⟩⟩ := exists_fin_basis_pi U
  obtain ⟨rV, ⟨bV⟩⟩ := exists_fin_basis_pi V
  rw [basisCount_of_basis (bU.prod bV), basisCount_of_basis bU,
      basisCount_of_basis bV, Fintype.card_sum]

/-- Zorn-free rank-nullity theorem for any linear map out of `↥U` (`U : Submodule K (α → K)`). -/
theorem finrank_range_add_finrank_ker_pi {K : Type} [Field K] {α : Type} [Fintype α]
    {W : Type} [AddCommGroup W] [Module K W]
    (U : Submodule K (α → K)) (f : ↥U →ₗ[K] W) :
    basisCount K ↥(LinearMap.range f) + basisCount K ↥(LinearMap.ker f) =
      basisCount K ↥U := by
  let K_amb : Submodule K (α → K) :=
    { carrier := { x : α → K | ∃ hx : x ∈ U, f ⟨x, hx⟩ = 0 }
      zero_mem' := ⟨U.zero_mem, f.map_zero⟩
      add_mem' := fun ⟨hx, hfx⟩ ⟨hy, hfy⟩ =>
        ⟨U.add_mem hx hy, by
          change f (⟨_, hx⟩ + ⟨_, hy⟩) = 0
          rw [f.map_add, hfx, hfy, add_zero]⟩
      smul_mem' := fun c _ ⟨hx, hfx⟩ =>
        ⟨U.smul_mem c hx, by
          change f (c • ⟨_, hx⟩) = 0
          rw [f.map_smul, hfx, smul_zero]⟩ }
  let eKer : ↥(LinearMap.ker f) ≃ₗ[K] ↥K_amb :=
    { toFun := fun x => ⟨x.1.1, ⟨x.1.2, LinearMap.mem_ker.1 x.2⟩⟩
      invFun := fun y => ⟨⟨y.1, y.2.choose⟩, LinearMap.mem_ker.2 y.2.choose_spec⟩
      map_add' := fun _ _ => by apply Subtype.ext; rfl
      map_smul' := fun _ _ => by apply Subtype.ext; rfl
      left_inv := fun _ => by apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := fun _ => by apply Subtype.ext; rfl }
  obtain ⟨r, ⟨bK_amb⟩⟩ := exists_fin_basis_pi K_amb
  have hfin_ker : basisCount K ↥(LinearMap.ker f) = r := by
    rw [basisCount_map eKer, basisCount_of_basis bK_amb, Fintype.card_fin]
  let v₀ : Fin r → ↥U := fun i => ⟨(bK_amb i).1, (bK_amb i).2.choose⟩
  have hbK_amb_li : LinearIndependent K (fun i : Fin r => (bK_amb i).1) :=
    bK_amb.linearIndependent.map' K_amb.subtype K_amb.ker_subtype
  have hv₀ : LinearIndependent K v₀ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : ∑ i : Fin r, c i • (bK_amb i).1 = 0 := by
      have h0 := congrArg Subtype.val hc
      rwa [AddSubmonoidClass.coe_finsetSum] at h0
    exact (Fintype.linearIndependent_iff.1 hbK_amb_li) c hc'
  obtain ⟨d, bU, hbU⟩ := exists_fin_basis_extension_pi U v₀ hv₀
  have hfin_U : basisCount K ↥U = r + d := by
    rw [basisCount_of_basis bU, Fintype.card_fin]
  let u : Fin d → ↥(LinearMap.range f) :=
    fun j => ⟨f (bU (Fin.natAdd r j)), ⟨bU (Fin.natAdd r j), rfl⟩⟩
  have hu_indep : LinearIndependent K u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let zU : ↥U := ∑ j : Fin d, c j • bU (Fin.natAdd r j)
    have hfz : f zU = 0 := by
      have hval : (∑ j : Fin d, c j • u j).1 = 0 := congrArg Subtype.val hc
      dsimp [zU]
      rw [map_sum]
      simpa only [map_smul, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, u] using hval
    let z : ↥K_amb := ⟨zU.1, ⟨zU.2, hfz⟩⟩
    have hz_repr : (∑ i : Fin r, (bK_amb.repr z i) • bU (Fin.castAdd d i)) = zU := by
      apply Subtype.ext
      have hsum := congrArg Subtype.val (bK_amb.sum_repr z)
      rw [AddSubmonoidClass.coe_finsetSum] at hsum
      rw [AddSubmonoidClass.coe_finsetSum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans hsum
      rw [hbU i]
      rfl
    let coeff : Fin (r + d) → K := fun k =>
      if hk : k.1 < r then - bK_amb.repr z ⟨k.1, hk⟩ else c ⟨k.1 - r, by omega⟩
    have hcoeff_cast : ∀ i : Fin r, coeff (Fin.castAdd d i) = - bK_amb.repr z i := by
      intro i
      dsimp [coeff]
      simp [i.2]
    have hcoeff_nat : ∀ j : Fin d, coeff (Fin.natAdd r j) = c j := by
      intro j
      dsimp [coeff]
      have hnot : ¬ (r + j.1 < r) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1
      apply Fin.ext
      dsimp
      omega
    have hcomb : ∑ k : Fin (r + d), coeff k • bU k = 0 := by
      rw [Fin.sum_univ_add]
      have hs1 : (∑ i : Fin r, coeff (Fin.castAdd d i) • bU (Fin.castAdd d i)) = - zU := by
        rw [← hz_repr, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hcoeff_cast i]
        apply Subtype.ext
        ext a
        dsimp
        ring
      have hs2 : (∑ j : Fin d, coeff (Fin.natAdd r j) • bU (Fin.natAdd r j)) = zU := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hcoeff_nat j]
      rw [hs1, hs2, neg_add_cancel]
    have hall := (Fintype.linearIndependent_iff.1 bU.linearIndependent) coeff hcomb
    intro j
    rw [← hcoeff_nat j]
    exact hall (Fin.natAdd r j)
  have hu_span : ⊤ ≤ Submodule.span K (Set.range u) := by
    intro y_sub _
    obtain ⟨x, hxy⟩ := y_sub.2
    have hx_eq : x = ∑ k : Fin (r + d), (bU.repr x k) • bU k := (bU.sum_repr x).symm
    have hfx : f x = ∑ j : Fin d, (bU.repr x (Fin.natAdd r j)) • f (bU (Fin.natAdd r j)) := by
      conv_lhs => rw [hx_eq, Fin.sum_univ_add, map_add, map_sum, map_sum]
      have hker0 : ∑ i : Fin r, f ((bU.repr x (Fin.castAdd d i)) • bU (Fin.castAdd d i)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hbU i, map_smul, (bK_amb i).2.choose_spec, smul_zero]
      rw [hker0, zero_add]
      refine Finset.sum_congr rfl fun j _ => map_smul f _ _
    have hy_eq : y_sub = ∑ j : Fin d, (bU.repr x (Fin.natAdd r j)) • u j := by
      apply Subtype.ext
      rw [← hxy, hfx, AddSubmonoidClass.coe_finsetSum]
      rfl
    rw [hy_eq]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let bRange : Module.Basis (Fin d) K ↥(LinearMap.range f) := Module.Basis.mk hu_indep hu_span
  have hfin_range : basisCount K ↥(LinearMap.range f) = d := by
    rw [basisCount_of_basis bRange, Fintype.card_fin]
  rw [hfin_range, hfin_ker, hfin_U, Nat.add_comm]

/-- Zorn-free modular Grassmann dimension identity for finite-coordinate subspaces. -/
theorem finrank_sup_add_finrank_inf_pi {K : Type} [Field K] {α : Type} [Fintype α]
    (U V : Submodule K (α → K)) :
    basisCount K ↥(U ⊔ V) + basisCount K ↥(U ⊓ V) =
      basisCount K ↥U + basisCount K ↥V := by
  let P : Submodule K (α ⊕ α → K) :=
    { carrier := { z : α ⊕ α → K | (fun i => z (Sum.inl i)) ∈ U ∧ (fun i => z (Sum.inr i)) ∈ V }
      zero_mem' := ⟨U.zero_mem, V.zero_mem⟩
      add_mem' := fun h₁ h₂ => ⟨U.add_mem h₁.1 h₂.1, V.add_mem h₁.2 h₂.2⟩
      smul_mem' := fun c _ h => ⟨U.smul_mem c h.1, V.smul_mem c h.2⟩ }
  let eProd : ↥P ≃ₗ[K] ↥U × ↥V :=
    { toFun := fun z => (⟨fun i => z.1 (Sum.inl i), z.2.1⟩, ⟨fun i => z.1 (Sum.inr i), z.2.2⟩)
      invFun := fun uv => ⟨Sum.elim uv.1.1 uv.2.1, ⟨uv.1.2, uv.2.2⟩⟩
      map_add' := fun _ _ => by apply Prod.ext <;> apply Subtype.ext <;> rfl
      map_smul' := fun _ _ => by apply Prod.ext <;> apply Subtype.ext <;> rfl
      left_inv := fun z => by apply Subtype.ext; ext (i | i) <;> rfl
      right_inv := fun _ => by apply Prod.ext <;> apply Subtype.ext <;> rfl }
  let subMap : ↥P →ₗ[K] (α → K) :=
    { toFun := fun z i => z.1 (Sum.inl i) - z.1 (Sum.inr i)
      map_add' := fun x y => by ext i; dsimp; ring
      map_smul' := fun c x => by ext i; dsimp; ring }
  have hrange : LinearMap.range subMap = U ⊔ V := by
    apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      have hdecomp : subMap z = (fun i => z.1 (Sum.inl i)) + (-(fun i => z.1 (Sum.inr i))) := by
        ext i; dsimp [subMap]; ring
      rw [hdecomp]
      exact Submodule.add_mem_sup z.2.1 (V.neg_mem z.2.2)
    · intro w hw
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hw
      refine ⟨⟨Sum.elim u (-v), ⟨hu, V.neg_mem hv⟩⟩, ?_⟩
      ext i
      dsimp [subMap]
      ring
  let eKer : ↥(LinearMap.ker subMap) ≃ₗ[K] ↥(U ⊓ V) :=
    { toFun := fun z =>
        ⟨fun i => z.1.1 (Sum.inl i), Submodule.mem_inf.2 ⟨z.1.2.1, by
          have heq : (fun i => z.1.1 (Sum.inl i)) = (fun i => z.1.1 (Sum.inr i)) := by
            ext i
            have hi := congrFun (LinearMap.mem_ker.1 z.2) i
            exact sub_eq_zero.1 hi
          rw [heq]
          exact z.1.2.2⟩⟩
      invFun := fun x =>
        ⟨⟨Sum.elim x.1 x.1, ⟨(Submodule.mem_inf.1 x.2).1, (Submodule.mem_inf.1 x.2).2⟩⟩,
          LinearMap.mem_ker.2 (by ext i; exact sub_self (x.1 i))⟩
      map_add' := fun _ _ => by apply Subtype.ext; rfl
      map_smul' := fun _ _ => by apply Subtype.ext; rfl
      left_inv := fun z => by
        apply Subtype.ext; apply Subtype.ext
        ext (i | i)
        · rfl
        · exact sub_eq_zero.1 (congrFun (LinearMap.mem_ker.1 z.2) i)
      right_inv := fun _ => by apply Subtype.ext; rfl }
  have hrn := finrank_range_add_finrank_ker_pi P subMap
  have hc := basisCount_map eKer
  have hd := basisCount_map eProd
  rw [basisCount_map (LinearEquiv.ofEq _ _ hrange), hc, hd,
      finrank_prod_pi U V] at hrn
  exact hrn

noncomputable def levelRank {K : Type} [Field K] {m : ℕ} {ι : Type}
    (U : Submodule K (LevelVec K m ι)) : ℝ :=
  (basisCount K U : ℝ) / (2 ^ m : ℝ)

lemma levelRank_doubleLevelSub {K : Type} [Field K] {m : ℕ} {ι : Type} [Fintype ι]
    (U : Submodule K (LevelVec K m ι)) :
    levelRank (doubleLevelSub U) = levelRank U := by
  unfold levelRank
  have hfin : basisCount K ↥(doubleLevelSub U) = 2 * basisCount K ↥U := by
    rw [basisCount_map (doubleLevelSubEquiv U), finrank_prod_pi U U, two_mul]
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  rw [hfin]
  push_cast
  rw [pow_succ', div_eq_mul_inv, mul_inv_rev, div_eq_mul_inv]
  calc 2 * (basisCount K ↥U : ℝ) * (((2 : ℝ) ^ m)⁻¹ * 2⁻¹)
      = (2 * 2⁻¹) * ((basisCount K ↥U : ℝ) * ((2 : ℝ) ^ m)⁻¹) := by ring
    _ = 1 * ((basisCount K ↥U : ℝ) * ((2 : ℝ) ^ m)⁻¹) := by rw [mul_inv_cancel₀ h2]
    _ = (basisCount K ↥U : ℝ) * ((2 : ℝ) ^ m)⁻¹ := one_mul _

def iterDoubleSub {K : Type} [CommRing K] {m : ℕ} {ι : Type} :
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

def IsDyadicCylSub (K : Type) [Field K] (ι : Type)
    (S : Submodule K (CantorVec K ι)) : Prop :=
  ∃ (m : ℕ) (U : Submodule K (LevelVec K m ι)), S = cylSub m U

/-- Direct-limit dyadic continuous-dimension subspace lattice over `K` and index type `ι`. -/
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

noncomputable def dyadicRank {K : Type} [Field K] {ι : Type} (S : DyadicSub K ι) : ℝ :=
  levelRank S.2.choose_spec.choose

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

lemma dyadicRank_bot {K : Type} [Field K] {ι : Type} [Fintype ι] :
    dyadicRank (⊥ : DyadicSub K ι) = 0 := by
  rw [dyadicRank_eq_levelRank (⊥ : DyadicSub K ι)
    (⊥ : Submodule K (LevelVec K 0 ι)) (cylSub_bot 0 ι).symm]
  simp [levelRank]

lemma dyadicRank_top {K : Type} [Field K] (ι : Type) [Fintype ι] :
    dyadicRank (⊤ : DyadicSub K ι) = (Fintype.card ι : ℝ) := by
  rw [dyadicRank_eq_levelRank (⊤ : DyadicSub K ι)
    (⊤ : Submodule K (LevelVec K 0 ι)) (cylSub_top 0 ι).symm]
  unfold levelRank
  rw [basisCount_top, finrank_pi_fintype_fun, Fintype.card_prod, card_bitPrefix]
  simp

lemma dyadicRank_mono {K : Type} [Field K] {ι : Type} [Fintype ι] :
    Monotone (dyadicRank : DyadicSub K ι → ℝ) := by
  intro S T hST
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
  exact div_le_div_of_nonneg_right (Nat.cast_le.2 (finrank_mono_pi hUV)) (by positivity)

lemma dyadicRank_modular {K : Type} [Field K] {ι : Type} [Fintype ι]
    (S T : DyadicSub K ι) :
    dyadicRank (S ⊔ T) + dyadicRank (S ⊓ T) = dyadicRank S + dyadicRank T := by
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
  have hmod : (basisCount K ↥(U' ⊔ V') : ℝ) + (basisCount K ↥(U' ⊓ V') : ℝ) =
      (basisCount K ↥U' : ℝ) + (basisCount K ↥V' : ℝ) := by
    exact_mod_cast finrank_sup_add_finrank_inf_pi U' V'
  rw [← add_div, ← add_div, hmod]

/-- Concrete `ModularRankedLattice` instance on `DyadicSub K ι` over every field `K`. -/
noncomputable instance instModularRankedLatticeDyadicSub
    (K : Type) [Field K] (ι : Type) [Fintype ι] :
    ModularRankedLattice (DyadicSub K ι) where
  rk := dyadicRank
  rk_bot := dyadicRank_bot
  rk_mono := dyadicRank_mono
  rk_modular := dyadicRank_modular

@[simp]
lemma rk_dyadic_eq {K : Type} [Field K] {ι : Type} [Fintype ι] (S : DyadicSub K ι) :
    ModularRankedLattice.rk S = dyadicRank S :=
  rfl

/-- MSB-first lexicographic integer value `< 2^m` of an `m`-bit prefix. -/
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

/-- MSB-first coordinate prefix subspace on `Unit × BitPrefix m` of dimension `min(k, 2^m)`. -/
def msbUnitLevelSub (K : Type) [Field K] (m k : ℕ) :
    Submodule K (LevelVec K m Unit) where
  carrier := {g : LevelVec K m Unit | ∀ p : BitPrefix m, k ≤ bitPrefixLexVal p → g ((), p) = 0}
  add_mem' {_ _} hg₁ hg₂ p hp := by simp [hg₁ p hp, hg₂ p hp]
  zero_mem' _ _ := rfl
  smul_mem' c _ hg p hp := by simp [hg p hp]

lemma msbUnitLevelSub_mono (K : Type) [Field K] (m : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    msbUnitLevelSub K m k₁ ≤ msbUnitLevelSub K m k₂ :=
  fun _ hg p hp => hg p (hk.trans hp)

lemma doubleLevelSub_msbUnitLevelSub (K : Type) [Field K] (m k : ℕ) :
    doubleLevelSub (msbUnitLevelSub K m k) = msbUnitLevelSub K (m + 1) (2 * k) := by
  ext g
  simp only [doubleLevelSub, Submodule.mem_inf, Submodule.mem_comap]
  constructor
  · rintro ⟨hf, ht⟩ q hge
    rw [← snocBit_initBits_lastBit q] at hge ⊢
    rw [bitPrefixLexVal_snocBit] at hge
    have hc : (if lastBit q = true then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have hk_le : k ≤ bitPrefixLexVal (initBits q) := by omega
    cases lastBit q
    · exact hf (initBits q) hk_le
    · exact ht (initBits q) hk_le
  · intro hg
    refine ⟨fun p hge => ?_, fun p hge => ?_⟩
    · refine hg (snocBit p false) ?_
      rw [bitPrefixLexVal_snocBit]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      omega
    · refine hg (snocBit p true) ?_
      rw [bitPrefixLexVal_snocBit]
      simp only [↓reduceIte]
      omega

lemma levelRank_msbUnitLevelSub (K : Type) [Field K] (m : ℕ) {k : ℕ} (hk : k ≤ 2 ^ m) :
    levelRank (msbUnitLevelSub K m k) = (k : ℝ) / (2 ^ m : ℝ) := by
  have hbij : Function.Bijective
      (fun p : BitPrefix m => (⟨bitPrefixLexVal p, bitPrefixLexVal_lt p⟩ : Fin (2 ^ m))) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, by simp⟩
    intro p₁ p₂ h
    exact bitPrefixLexVal_injective (congrArg Fin.val h)
  let e_bit : BitPrefix m ≃ Fin (2 ^ m) := Equiv.ofBijective _ hbij
  let equivFinK : ↥(msbUnitLevelSub K m k) ≃ₗ[K] (Fin k → K) :=
    { toFun := fun u i => u.1 ((), e_bit.symm ⟨i.1, lt_of_lt_of_le i.2 hk⟩)
      invFun := fun g =>
        ⟨fun x => if h : (e_bit x.2).1 < k then g ⟨(e_bit x.2).1, h⟩ else 0, by
          intro p hp
          dsimp
          have hval : (e_bit p).1 = bitPrefixLexVal p := rfl
          have hnot : ¬ ((e_bit p).1 < k) := by rw [hval]; exact not_lt.2 hp
          simp [hnot]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun u => by
        apply Subtype.ext
        ext ⟨⟨⟩, p⟩
        dsimp
        split_ifs with hlt
        · simp
        · have hval : (e_bit p).1 = bitPrefixLexVal p := rfl
          rw [hval] at hlt
          exact (u.2 p (not_lt.1 hlt)).symm
      right_inv := fun g => by
        ext i
        dsimp
        simp [i.2] }
  unfold levelRank
  rw [basisCount_map equivFinK, finrank_pi_fintype_fun, Fintype.card_fin]

/-- MSB-first coordinate dyadic step subspace in `DyadicSub K Unit` of rank `min(k, 2^m) / 2^m`. -/
def msbDyadicStepSub (K : Type) [Field K] (m k : ℕ) : DyadicSub K Unit :=
  ⟨cylSub m (msbUnitLevelSub K m (min k (2 ^ m))),
    m, msbUnitLevelSub K m (min k (2 ^ m)), rfl⟩

lemma rk_msbDyadicStepSub (K : Type) [Field K] (m : ℕ) {k : ℕ} (hk : k ≤ 2 ^ m) :
    dyadicRank (msbDyadicStepSub K m k) = (k : ℝ) / (2 ^ m : ℝ) := by
  have hmin : min k (2 ^ m) = k := Nat.min_eq_left hk
  rw [dyadicRank_eq_levelRank (msbDyadicStepSub K m k)
        (msbUnitLevelSub K m (min k (2 ^ m))) rfl,
      hmin, levelRank_msbUnitLevelSub K m hk]

lemma msbDyadicStepSub_le_total (K : Type) [Field K] (m₁ k₁ m₂ k₂ : ℕ) :
    msbDyadicStepSub K m₁ k₁ ≤ msbDyadicStepSub K m₂ k₂ ∨
      msbDyadicStepSub K m₂ k₂ ≤ msbDyadicStepSub K m₁ k₁ := by
  have hiter : ∀ (m d k : ℕ),
      cylSub m (msbUnitLevelSub K m k) =
        cylSub (m + d) (msbUnitLevelSub K (m + d) (2 ^ d * k)) := by
    intro m d k
    induction d with
    | zero => simp
    | succ d ih =>
      have hmul : 2 * (2 ^ d * k) = 2 ^ (d + 1) * k := by rw [Nat.pow_succ]; ring
      exact ih.trans ((cylSub_doubleLevelSub _).symm.trans
        (congrArg (cylSub (m + (d + 1)))
          ((doubleLevelSub_msbUnitLevelSub K (m + d) (2 ^ d * k)).trans
            (congrArg (msbUnitLevelSub K (m + (d + 1))) hmul))))
  change cylSub m₁ (msbUnitLevelSub K m₁ (min k₁ (2 ^ m₁))) ≤
      cylSub m₂ (msbUnitLevelSub K m₂ (min k₂ (2 ^ m₂))) ∨
    cylSub m₂ (msbUnitLevelSub K m₂ (min k₂ (2 ^ m₂))) ≤
      cylSub m₁ (msbUnitLevelSub K m₁ (min k₁ (2 ^ m₁)))
  rcases le_total m₁ m₂ with hm | hm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [hiter m₁ d (min k₁ (2 ^ m₁))]
    rcases le_total (2 ^ d * min k₁ (2 ^ m₁)) (min k₂ (2 ^ (m₁ + d))) with hk | hk
    · exact Or.inl ((cylSub_le_iff _ _).2 (msbUnitLevelSub_mono K (m₁ + d) hk))
    · exact Or.inr ((cylSub_le_iff _ _).2 (msbUnitLevelSub_mono K (m₁ + d) hk))
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [hiter m₂ d (min k₂ (2 ^ m₂))]
    rcases le_total (min k₁ (2 ^ (m₂ + d))) (2 ^ d * min k₂ (2 ^ m₂)) with hk | hk
    · exact Or.inl ((cylSub_le_iff _ _).2 (msbUnitLevelSub_mono K (m₂ + d) hk))
    · exact Or.inr ((cylSub_le_iff _ _).2 (msbUnitLevelSub_mono K (m₂ + d) hk))

/-- Explicit binary-expansion monotone dyadic approximant sequence `E_m(α)` of rank
    `⌊2^m * α⌋₊ / 2^m` for any real `α ∈ [0, 1]` over any `Field K`. -/
noncomputable def dyadicFloorStepSeq (K : Type) [Field K] (α : ℝ) (m : ℕ) : DyadicSub K Unit :=
  msbDyadicStepSub K m ⌊(2 : ℝ) ^ m * α⌋₊

lemma floor_two_pow_mul_le (m : ℕ) {α : ℝ} (hα1 : α ≤ 1) :
    ⌊(2 : ℝ) ^ m * α⌋₊ ≤ 2 ^ m := by
  have hle : (2 : ℝ) ^ m * α ≤ ((2 ^ m : ℕ) : ℝ) := by
    push_cast
    exact mul_le_of_le_one_right (by positivity) hα1
  exact Nat.floor_le_of_le hle

theorem dyadicFloorStepSeq_mono (K : Type) [Field K] {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Monotone (dyadicFloorStepSeq K α) := by
  refine monotone_nat_of_le_succ fun m => ?_
  have hk_m : ⌊(2 : ℝ) ^ m * α⌋₊ ≤ 2 ^ m := floor_two_pow_mul_le m hα.2
  have hk_m1 : ⌊(2 : ℝ) ^ (m + 1) * α⌋₊ ≤ 2 ^ (m + 1) := floor_two_pow_mul_le (m + 1) hα.2
  have h2floor : 2 * ⌊(2 : ℝ) ^ m * α⌋₊ ≤ ⌊(2 : ℝ) ^ (m + 1) * α⌋₊ := by
    apply Nat.le_floor
    have hfl : ((⌊(2 : ℝ) ^ m * α⌋₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ m * α :=
      Nat.floor_le (mul_nonneg (by positivity) hα.1)
    push_cast
    rw [pow_succ']
    linarith
  change cylSub m (msbUnitLevelSub K m (min ⌊(2 : ℝ) ^ m * α⌋₊ (2 ^ m))) ≤
    cylSub (m + 1) (msbUnitLevelSub K (m + 1) (min ⌊(2 : ℝ) ^ (m + 1) * α⌋₊ (2 ^ (m + 1))))
  rw [Nat.min_eq_left hk_m, Nat.min_eq_left hk_m1,
      ← cylSub_doubleLevelSub (msbUnitLevelSub K m ⌊(2 : ℝ) ^ m * α⌋₊),
      doubleLevelSub_msbUnitLevelSub]
  exact (cylSub_le_iff _ _).2 (msbUnitLevelSub_mono K (m + 1) h2floor)

lemma rk_dyadicFloorStepSeq_bounds (K : Type) [Field K] {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (m : ℕ) :
    α - (1 / 2 : ℝ) ^ m ≤ dyadicRank (dyadicFloorStepSeq K α m) ∧
      dyadicRank (dyadicFloorStepSeq K α m) ≤ α := by
  have hk : ⌊(2 : ℝ) ^ m * α⌋₊ ≤ 2 ^ m := floor_two_pow_mul_le m hα.2
  rw [dyadicFloorStepSeq, rk_msbDyadicStepSub K m hk]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hle : ((⌊(2 : ℝ) ^ m * α⌋₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ m * α :=
    Nat.floor_le (mul_nonneg h2pos.le hα.1)
  have hlt : (2 : ℝ) ^ m * α < ((⌊(2 : ℝ) ^ m * α⌋₊ : ℕ) : ℝ) + 1 :=
    Nat.lt_floor_add_one ((2 : ℝ) ^ m * α)
  have hpow_inv : (1 : ℝ) / (2 : ℝ) ^ m = (1 / 2 : ℝ) ^ m := by
    rw [one_div_pow]
  constructor
  · have hdiv : ((2 : ℝ) ^ m * α - 1) / (2 : ℝ) ^ m ≤
        ((⌊(2 : ℝ) ^ m * α⌋₊ : ℕ) : ℝ) / (2 : ℝ) ^ m :=
      div_le_div_of_nonneg_right (by linarith) h2pos.le
    have hsplit : ((2 : ℝ) ^ m * α - 1) / (2 : ℝ) ^ m = α - (1 / 2 : ℝ) ^ m := by
      rw [sub_div, mul_div_cancel_left₀ α h2pos.ne', hpow_inv]
    linarith
  · rw [div_le_iff₀ h2pos]
    linarith

lemma tendsto_rk_dyadicFloorStepSeq (K : Type) [Field K] {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun m => dyadicRank (dyadicFloorStepSeq K α m)) atTop (𝓝 α) := by
  have hdiff : Tendsto (fun m => α - dyadicRank (dyadicFloorStepSeq K α m)) atTop (𝓝 0) := by
    refine squeeze_zero
      (fun m => sub_nonneg.2 (rk_dyadicFloorStepSeq_bounds K hα m).2)
      (fun m => by linarith [(rk_dyadicFloorStepSeq_bounds K hα m).1])
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hsub := (tendsto_const_nhds (x := α)).sub hdiff
  simpa using hsub

theorem dyadicFloorStepSeq_isRkCauchy (K : Type) [Field K] {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IsRkCauchy (dyadicFloorStepSeq K α) := by
  intro ε hε
  have hcauchy := (tendsto_rk_dyadicFloorStepSeq K hα).cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨N, hN⟩ := hcauchy ε hε
  refine ⟨N, fun m hm n hn => ?_⟩
  have hmono := dyadicFloorStepSeq_mono K hα
  have hdist_eq : rkDist (dyadicFloorStepSeq K α m) (dyadicFloorStepSeq K α n) =
      dist (dyadicRank (dyadicFloorStepSeq K α m)) (dyadicRank (dyadicFloorStepSeq K α n)) := by
    rw [Real.dist_eq]
    rcases le_total m n with hmn | hnm
    · rw [rkDist_of_le (hmono hmn), rk_dyadic_eq, rk_dyadic_eq, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 (dyadicRank_mono (hmono hmn)))]
    · rw [rkDist_comm, rkDist_of_le (hmono hnm), rk_dyadic_eq, rk_dyadic_eq,
        abs_of_nonneg (sub_nonneg.2 (dyadicRank_mono (hmono hnm)))]
  rw [hdist_eq]
  exact hN m hm n hn

/-- Completed real-rank step subspace `E_α ∈ CompletedRankLattice (DyadicSub K Unit)` for any
    `α ∈ [0, 1]` and any `Field K` (`ℚ`, `ZMod p`, `AlgebraicClosure (ZMod p)`). -/
noncomputable def completedStep (K : Type) [Field K] (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    CompletedRankLattice (DyadicSub K Unit) :=
  mkCompleted ⟨dyadicFloorStepSeq K α, dyadicFloorStepSeq_isRkCauchy K hα⟩

/-- **Exact Real Rank Realization on the Cauchy Completion**: `rkHat (completedStep K α hα) = α`. -/
@[simp]
theorem rkHat_completedStep (K : Type) [Field K] (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    rkHat (completedStep K α hα) = α :=
  tendsto_nhds_unique
    (tendsto_rk_rkHat ⟨dyadicFloorStepSeq K α, dyadicFloorStepSeq_isRkCauchy K hα⟩)
    (tendsto_rk_dyadicFloorStepSeq K hα)

theorem completedStep_mono (K : Type) [Field K] {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hαβ : α ≤ β) :
    completedStep K α hα ≤ completedStep K β hβ := by
  change completedStep K α hα ⊓ completedStep K β hβ = completedStep K α hα
  apply completed_sound
  have heq : ∀ m : ℕ,
      dyadicFloorStepSeq K α m ⊓ dyadicFloorStepSeq K β m = dyadicFloorStepSeq K α m := by
    intro m
    refine inf_eq_left.2 ?_
    have hfl : ⌊(2 : ℝ) ^ m * α⌋₊ ≤ ⌊(2 : ℝ) ^ m * β⌋₊ :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left hαβ (by positivity))
    change cylSub m _ ≤ cylSub m _
    exact (cylSub_le_iff _ _).2 (msbUnitLevelSub_mono K m (min_le_min_right (2 ^ m) hfl))
  unfold RkEquiv
  simp [rkCauchyInf, heq, rkDist_self]

/-- **Full Continuous `[0, 1]` Spectrum Theorem** (`CG1`, closing `[0, 1] ∩ ℤ[1/2] → [0, 1]`
    over every `Field K` with zero ultrafilters and zero Zorn). -/
theorem completedDyadicUnit_spectrum_eq_Icc (K : Type) [Field K] :
    Set.range (rkHat : CompletedRankLattice (DyadicSub K Unit) → ℝ) = Set.Icc 0 1 := by
  ext α
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨rk_nonneg x, ?_⟩
    have hle := rkHat_mono (le_top : x ≤ ⊤)
    rw [rkHat_top, rk_dyadic_eq] at hle
    have htop1 : dyadicRank (⊤ : DyadicSub K Unit) = 1 := by
      simpa using dyadicRank_top (K := K) Unit
    rwa [htop1] at hle
  · intro hα
    exact ⟨completedStep K α hα, rkHat_completedStep K α hα⟩

/-- Concrete Shtarki transcendental target `α = 1 - 3 log 3 / (8 log 2) ≈ 0.405639... ∈ [0, 1]`. -/
noncomputable def shtarkiTranscendentalAlpha : ℝ :=
  1 - 3 * Real.log 3 / (8 * Real.log 2)

theorem shtarkiTranscendentalAlpha_mem_Icc :
    shtarkiTranscendentalAlpha ∈ Set.Icc (0 : ℝ) 1 := by
  unfold shtarkiTranscendentalAlpha
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h27_lt_256 : Real.log ((3 : ℝ) ^ 3) < Real.log ((2 : ℝ) ^ 8) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h27_lt_256
  push_cast at h27_lt_256
  have hdiv_pos : 0 < 3 * Real.log 3 / (8 * Real.log 2) := by positivity
  have hdiv_lt_one : 3 * Real.log 3 / (8 * Real.log 2) < 1 :=
    (div_lt_one (by positivity)).2 h27_lt_256
  constructor <;> linarith

/-- Explicit irrational/transcendental rank realization over every `Field K`. -/
theorem rkHat_completedShtarkiAlpha (K : Type) [Field K] :
    rkHat (completedStep K shtarkiTranscendentalAlpha shtarkiTranscendentalAlpha_mem_Icc) =
      1 - 3 * Real.log 3 / (8 * Real.log 2) :=
  rkHat_completedStep K shtarkiTranscendentalAlpha shtarkiTranscendentalAlpha_mem_Icc

end DyadicContinuousLatticeAndSpectrum

/-!
## Section 2 (`CG2`): True Multi-Fiber Functorial Integral-Saturation Residue Bridge (`P/M48605`)
-/

section IntegralSaturationResidueBridge

open Module

/-- Canonical coordinatewise `ℤ`-linear inclusion `(α → ℤ) →ₗ[ℤ] (α → ℚ)`. -/
def intToRatLin (α : Type) : (α → ℤ) →ₗ[ℤ] (α → ℚ) where
  toFun v i := (v i : ℚ)
  map_add' u v := by ext i; simp
  map_smul' c v := by ext i; simp

/-- Canonical coordinatewise `ℤ`-linear mod-`p` reduction `(α → ℤ) →ₗ[ℤ] (α → ZMod p)`. -/
def intToZModLin (p : ℕ) (α : Type) : (α → ℤ) →ₗ[ℤ] (α → ZMod p) where
  toFun v i := (v i : ZMod p)
  map_add' u v := by ext i; simp
  map_smul' c v := by ext i; simp

/-- Saturated integral lattice `intSat U = U ∩ ℤ^α` of a rational subspace `U ≤ (α → ℚ)`. -/
def intSat {α : Type} (U : Submodule ℚ (α → ℚ)) : Submodule ℤ (α → ℤ) :=
  (U.restrictScalars ℤ).comap (intToRatLin α)

lemma mem_intSat_iff {α : Type} (U : Submodule ℚ (α → ℚ)) (v : α → ℤ) :
    v ∈ intSat U ↔ intToRatLin α v ∈ U :=
  Iff.rfl

/-- **`p`-Saturation of `intSat U`**: `(p : ℤ) • v ∈ intSat U ↔ v ∈ intSat U` for every `p ≠ 0`. -/
theorem intSat_smul_iff {p : ℕ} (hp : p ≠ 0) {α : Type} (U : Submodule ℚ (α → ℚ)) (v : α → ℤ) :
    (p : ℤ) • v ∈ intSat U ↔ v ∈ intSat U := by
  constructor
  · intro h
    have hq_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp
    have hmem : (p : ℚ) • intToRatLin α v ∈ U := by
      have heq : (p : ℚ) • intToRatLin α v = intToRatLin α ((p : ℤ) • v) := by
        ext i
        simp [intToRatLin]
      rw [heq]
      exact h
    have hinv := U.smul_mem (p : ℚ)⁻¹ hmem
    rwa [inv_smul_smul₀ hq_ne] at hinv
  · intro hv
    exact (intSat U).smul_mem (p : ℤ) hv

/-- **True Integral-Saturation Residue Reduction** `redFin p U := ((U ∩ ℤ^α) mod p) ≤ (α → ZMod p)`. -/
def redFin (p : ℕ) {α : Type} (U : Submodule ℚ (α → ℚ)) :
    Submodule (ZMod p) (α → ZMod p) where
  carrier := { w : α → ZMod p | ∃ v ∈ intSat U, intToZModLin p α v = w }
  zero_mem' := ⟨0, (intSat U).zero_mem, map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨v₁, hv₁, rfl⟩ ⟨v₂, hv₂, rfl⟩
    exact ⟨v₁ + v₂, (intSat U).add_mem hv₁ hv₂, map_add _ v₁ v₂⟩
  smul_mem' := by
    rintro c _ ⟨v, hv, rfl⟩
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective c
    refine ⟨z • v, (intSat U).smul_mem z hv, ?_⟩
    ext i
    simp [intToZModLin]

lemma mem_redFin_iff (p : ℕ) {α : Type} (U : Submodule ℚ (α → ℚ)) (w : α → ZMod p) :
    w ∈ redFin p U ↔ ∃ v ∈ intSat U, intToZModLin p α v = w :=
  Iff.rfl

/-- **Pillar 1 (`redFin_mono`, `redFin_bot`, `redFin_top`)**. -/
theorem redFin_mono (p : ℕ) {α : Type} :
    Monotone (redFin p : Submodule ℚ (α → ℚ) → Submodule (ZMod p) (α → ZMod p)) :=
  fun _ _ hUV _ ⟨v, hv, hw⟩ => ⟨v, hUV hv, hw⟩

def redFinOrderHom (p : ℕ) (α : Type) :
    Submodule ℚ (α → ℚ) →o Submodule (ZMod p) (α → ZMod p) where
  toFun := redFin p
  monotone' := redFin_mono p

@[simp]
theorem redFin_bot (p : ℕ) (α : Type) :
    redFin p (⊥ : Submodule ℚ (α → ℚ)) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro w ⟨v, hv, rfl⟩
  have hv0 : v = 0 := by
    ext i
    have hi : (v i : ℚ) = 0 := congrFun ((Submodule.mem_bot ℚ).1 hv) i
    exact_mod_cast hi
  rw [hv0, map_zero]

@[simp]
theorem redFin_top (p : ℕ) (α : Type) :
    redFin p (⊤ : Submodule ℚ (α → ℚ)) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro w
  choose v hv using fun i => ZMod.intCast_surjective (w i)
  refine ⟨v, Submodule.mem_top, ?_⟩
  ext i
  exact hv i

/-- **Pillar 2 (`redFin_map_le`: True Morphism Functoriality `(red S).map T_p ≤ red (S.map T_ℚ)`)**. -/
theorem redFin_map_intertwine (p : ℕ) {α β : Type}
    (T_Z : (α → ℤ) →ₗ[ℤ] (β → ℤ))
    (T_Q : (α → ℚ) →ₗ[ℚ] (β → ℚ))
    (T_Fp : (α → ZMod p) →ₗ[ZMod p] (β → ZMod p))
    (hQ : ∀ v : α → ℤ, intToRatLin β (T_Z v) = T_Q (intToRatLin α v))
    (hFp : ∀ v : α → ℤ, intToZModLin p β (T_Z v) = T_Fp (intToZModLin p α v))
    (U : Submodule ℚ (α → ℚ)) :
    (redFin p U).map T_Fp ≤ redFin p (U.map T_Q) := by
  rintro _ ⟨w, ⟨v, hv, rfl⟩, rfl⟩
  refine ⟨T_Z v, ?_, hFp v⟩
  rw [mem_intSat_iff, hQ v]
  exact Submodule.mem_map_of_mem hv

/-- Matrix linear operator `(α → R) →ₗ[R] (β → R)` induced by an integral matrix `t : Matrix β α ℤ`. -/
def finMatLin (R : Type) [CommRing R] {α β : Type} [Fintype α]
    (t : Matrix β α ℤ) : (α → R) →ₗ[R] (β → R) where
  toFun u j := ∑ i : α, (t j i : R) * u i
  map_add' u v := by ext j; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

theorem redFin_map_matrix_le (p : ℕ) {α β : Type} [Fintype α]
    (t : Matrix β α ℤ) (U : Submodule ℚ (α → ℚ)) :
    (redFin p U).map (finMatLin (ZMod p) t) ≤ redFin p (U.map (finMatLin ℚ t)) := by
  refine redFin_map_intertwine p (finMatLin ℤ t) (finMatLin ℚ t) (finMatLin (ZMod p) t)
    (fun v => ?_) (fun v => ?_) U
  · ext j; simp [intToRatLin, finMatLin]
  · ext j; simp [intToZModLin, finMatLin]

/-- Standard-basis matrix representation of an arbitrary `ℤ`-linear map `T : (α → ℤ) →ₗ[ℤ] (β → ℤ)`. -/
def zLinMatrix {α β : Type} [DecidableEq α] (T : (α → ℤ) →ₗ[ℤ] (β → ℤ)) : Matrix β α ℤ :=
  fun j i => T (Pi.single i 1) j

/-- Canonical `ℚ`-extension of `T : (α → ℤ) →ₗ[ℤ] (β → ℤ)`. -/
def extendZLinToRat {α β : Type} [Fintype α] [DecidableEq α]
    (T : (α → ℤ) →ₗ[ℤ] (β → ℤ)) : (α → ℚ) →ₗ[ℚ] (β → ℚ) :=
  finMatLin ℚ (zLinMatrix T)

/-- Canonical `ZMod p`-reduction of `T : (α → ℤ) →ₗ[ℤ] (β → ℤ)`. -/
def reduceZLinToZMod (p : ℕ) {α β : Type} [Fintype α] [DecidableEq α]
    (T : (α → ℤ) →ₗ[ℤ] (β → ℤ)) : (α → ZMod p) →ₗ[ZMod p] (β → ZMod p) :=
  finMatLin (ZMod p) (zLinMatrix T)

lemma finMatLin_zLinMatrix_eq {α β : Type} [Fintype α] [DecidableEq α]
    (T : (α → ℤ) →ₗ[ℤ] (β → ℤ)) (v : α → ℤ) :
    finMatLin ℤ (zLinMatrix T) v = T v := by
  have hv : v = ∑ i : α, v i • Pi.single i (1 : ℤ) := by
    ext i₀
    simp [Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  ext j
  simp only [finMatLin, zLinMatrix, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [T.map_smul]
  simp [mul_comm]

theorem redFin_map_zlin_le (p : ℕ) {α β : Type} [Fintype α] [DecidableEq α]
    (T : (α → ℤ) →ₗ[ℤ] (β → ℤ)) (U : Submodule ℚ (α → ℚ)) :
    (redFin p U).map (reduceZLinToZMod p T) ≤ redFin p (U.map (extendZLinToRat T)) :=
  redFin_map_matrix_le p (zLinMatrix T) U

/-- **Explicit Counterexample to Toy Prefix Reduction (`dyadicLexOrderHom`)**:
    On `α = Fin 2`, `U = span_ℚ {![0, 1]}` (`e₂`), and `t = diag(1, 0)`, `U.map t = ⊥`, whereas any
    rank-collapsing prefix map sending `U` to `span_{ZMod p} {![1, 0]}` (`e₁`) maps under `t` to
    `span_{ZMod p} {![1, 0]} ≠ ⊥`, violating `(lex U).map t_p ≤ lex (U.map t_ℚ)`! Meanwhile
    `redFin p` satisfies `(redFin p U).map t_p = ⊥ = redFin p (U.map t_ℚ)`. -/
theorem toy_lex_prefix_fails_map_functoriality (p : ℕ) [Fact p.Prime] :
    let e₁_Fp : Fin 2 → ZMod p := ![1, 0]
    let e₂_Q : Fin 2 → ℚ := ![0, 1]
    let t_diag : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 0]
    let U : Submodule ℚ (Fin 2 → ℚ) := Submodule.span ℚ {e₂_Q}
    let lex_U : Submodule (ZMod p) (Fin 2 → ZMod p) := Submodule.span (ZMod p) {e₁_Fp}
    U.map (finMatLin ℚ t_diag) = ⊥ ∧
    ¬ (lex_U.map (finMatLin (ZMod p) t_diag) ≤ ⊥) ∧
    (redFin p U).map (finMatLin (ZMod p) t_diag) ≤ redFin p (U.map (finMatLin ℚ t_diag)) := by
  intro e₁_Fp e₂_Q t_diag U lex_U
  have hkill_Q : finMatLin ℚ t_diag e₂_Q = 0 := by
    ext j
    fin_cases j <;> simp [finMatLin, Fin.sum_univ_two, t_diag, e₂_Q]
  have hU_map : U.map (finMatLin ℚ t_diag) = ⊥ := by
    dsimp [U]
    rw [Submodule.map_span, Set.image_singleton, hkill_Q, Submodule.span_zero_singleton]
  have hfix_Fp : finMatLin (ZMod p) t_diag e₁_Fp = e₁_Fp := by
    ext j
    fin_cases j <;> simp [finMatLin, Fin.sum_univ_two, t_diag, e₁_Fp]
  have hnot_le : ¬ (lex_U.map (finMatLin (ZMod p) t_diag) ≤ ⊥) := by
    intro hle
    have hmem : e₁_Fp ∈ lex_U.map (finMatLin (ZMod p) t_diag) :=
      ⟨e₁_Fp, Submodule.subset_span rfl, hfix_Fp⟩
    have h0 : e₁_Fp = 0 := (Submodule.mem_bot (ZMod p)).1 (hle hmem)
    exact one_ne_zero (congrFun h0 0)
  exact ⟨hU_map, hnot_le, redFin_map_matrix_le p t_diag U⟩

/-- **Pillar 3 (`redFin_sumDirectSum` & `redFin_prod`: Direct-Sum Preservation)**. -/
def sumFunEquivProd (R : Type) [Semiring R] (α β : Type) :
    (α ⊕ β → R) ≃ₗ[R] (α → R) × (β → R) where
  toFun z := (fun a => z (Sum.inl a), fun b => z (Sum.inr b))
  invFun uv x := Sum.elim uv.1 uv.2 x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := by ext (a | b) <;> rfl
  right_inv _ := rfl

def sumDirectSum (R : Type) [Semiring R] {α β : Type}
    (U : Submodule R (α → R)) (V : Submodule R (β → R)) :
    Submodule R (α ⊕ β → R) :=
  (U.prod V).comap (sumFunEquivProd R α β).toLinearMap

theorem redFin_sumDirectSum (p : ℕ) {α β : Type}
    (U : Submodule ℚ (α → ℚ)) (V : Submodule ℚ (β → ℚ)) :
    redFin p (sumDirectSum ℚ U V) = sumDirectSum (ZMod p) (redFin p U) (redFin p V) := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    rcases hv with ⟨hvU, hvV⟩
    exact ⟨⟨fun a => v (Sum.inl a), hvU, rfl⟩, ⟨fun b => v (Sum.inr b), hvV, rfl⟩⟩
  · rintro ⟨⟨v₁, hv₁, hw₁⟩, ⟨v₂, hv₂, hw₂⟩⟩
    refine ⟨Sum.elim v₁ v₂, ⟨hv₁, hv₂⟩, ?_⟩
    ext (a | b)
    · exact congrFun hw₁ a
    · exact congrFun hw₂ b

theorem redFin_prod (p : ℕ) {α β : Type}
    (U : Submodule ℚ (α → ℚ)) (V : Submodule ℚ (β → ℚ)) :
    (redFin p ((U.prod V).comap (sumFunEquivProd ℚ α β).toLinearMap)).map
        (sumFunEquivProd (ZMod p) α β).toLinearMap =
      (redFin p U).prod (redFin p V) := by
  change (redFin p (sumDirectSum ℚ U V)).map (sumFunEquivProd (ZMod p) α β).toLinearMap = _
  rw [redFin_sumDirectSum]
  unfold sumDirectSum
  ext ⟨w₁, w₂⟩
  simp only [Submodule.mem_map, Submodule.mem_comap]
  constructor
  · rintro ⟨z, hz, heq⟩
    rw [← heq]
    exact hz
  · intro hw
    exact ⟨(sumFunEquivProd (ZMod p) α β).symm (w₁, w₂), by simpa using hw,
      (sumFunEquivProd (ZMod p) α β).apply_symm_apply (w₁, w₂)⟩

/-- Helper: clear denominators of any finite family of rationals `q : β → ℚ`. -/
lemma exists_pos_nat_clear_denoms {β : Type*} [Fintype β] (q : β → ℚ) :
    ∃ D : ℕ, D ≠ 0 ∧ ∀ b : β, ∃ z : ℤ, (D : ℚ) * q b = (z : ℚ) := by
  let D : ℕ := ∏ b : β, (q b).den
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun b _ => (q b).den_nz
  refine ⟨D, hD_ne, fun b => ?_⟩
  obtain ⟨m, hm⟩ : (q b).den ∣ D :=
    Finset.dvd_prod_of_mem (fun x => (q x).den) (Finset.mem_univ b)
  refine ⟨(m : ℤ) * (q b).num, ?_⟩
  have hden_ne : ((q b).den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (q b).den_nz
  have hq : ((q b).den : ℚ) * q b = ((q b).num : ℚ) := by
    have hdiv : ((q b).num : ℚ) / ((q b).den : ℚ) = q b := Rat.num_div_den (q b)
    exact (congrArg (((q b).den : ℚ) * ·) hdiv.symm).trans (mul_div_cancel₀ _ hden_ne)
  calc (D : ℚ) * q b = (((q b).den * m : ℕ) : ℚ) * q b := by rw [hm]
    _ = (m : ℚ) * (((q b).den : ℚ) * q b) := by push_cast; ring
    _ = (m : ℚ) * ((q b).num : ℚ) := by rw [hq]
    _ = (((m : ℤ) * (q b).num : ℤ) : ℚ) := by push_cast; ring

private lemma intSat_sum_smul_apply {α ι : Type} (s : Finset ι)
    (U : Submodule ℚ (α → ℚ)) (c : ι → ℤ) (g : ι → ↥(intSat U)) (i : α) :
    (∑ k ∈ s, c k • g k).1 i = ∑ k ∈ s, c k * (g k).1 i := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert k₀ t hk₀ ih =>
    rw [Finset.sum_insert hk₀, Finset.sum_insert hk₀]
    change c k₀ * (g k₀).1 i + (∑ k ∈ t, c k • g k).1 i = _
    rw [ih]

/-- **Pillar 4 (`finrank_redFin_eq`: Exact Unconditional Dimension Preservation `rk_red`)**:
    For **every** prime `p` and **every** `ℚ`-subspace `U ≤ (α → ℚ)` (with zero coordinate/basis
    restrictions!), `basisCount (ZMod p) ↥(redFin p U) = basisCount ℚ ↥U`. -/
theorem finrank_redFin_eq (p : ℕ) [Fact p.Prime] {α : Type} [Fintype α] [DecidableEq α]
    (U : Submodule ℚ (α → ℚ)) :
    basisCount (ZMod p) ↥(redFin p U) = basisCount ℚ ↥U := by
  have hp_prime : p.Prime := Fact.out
  obtain ⟨r, ⟨b⟩⟩ := exists_integral_basis (intSat U)
  -- Step 1: Map the Z-basis `b` of `intSat U` to a Q-basis `u` of `U`.
  let u : Fin r → ↥U := fun k => ⟨intToRatLin α (b k).1, (b k).2⟩
  have hu_indep : LinearIndependent ℚ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    obtain ⟨D, hD_ne, hz⟩ := exists_pos_nat_clear_denoms c
    choose z hz_eq using hz
    have hD_q : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hD_ne
    have hsum_z : ∑ k : Fin r, z k • b k = 0 := by
      apply Subtype.ext
      ext i
      have hci : ∑ k : Fin r, c k * ((b k).1 i : ℚ) = 0 := by
        have hval := congrFun (congrArg Subtype.val hc) i
        simpa [u, intToRatLin, Finset.sum_apply] using hval
      have hmul : (D : ℚ) * (∑ k : Fin r, c k * ((b k).1 i : ℚ)) = 0 := by
        rw [hci, mul_zero]
      rw [Finset.mul_sum] at hmul
      have hcast : (((∑ k : Fin r, z k * (b k).1 i : ℤ) : ℚ)) = 0 := by
        push_cast
        rw [← hmul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_assoc, hz_eq k]
      have hint : ∑ k : Fin r, z k * (b k).1 i = 0 := by exact_mod_cast hcast
      simpa [Finset.sum_apply] using hint
    have hz0 : ∀ k : Fin r, z k = 0 :=
      (Fintype.linearIndependent_iff.1 b.linearIndependent) z hsum_z
    intro k
    have hzk : (D : ℚ) * c k = 0 := by rw [hz_eq k, hz0 k, Int.cast_zero]
    exact (mul_eq_zero.1 hzk).resolve_left hD_q
  have hu_span : ⊤ ≤ Submodule.span ℚ (Set.range u) := by
    rintro ⟨x, hxU⟩ _
    obtain ⟨D, hD_ne, hv⟩ := exists_pos_nat_clear_denoms x
    choose v hv_eq using hv
    have hD_q : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hD_ne
    have hv_mem : v ∈ intSat U := by
      rw [mem_intSat_iff]
      have heq : intToRatLin α v = (D : ℚ) • x := by
        ext i
        dsimp [intToRatLin]
        exact (hv_eq i).symm
      rw [heq]
      exact U.smul_mem (D : ℚ) hxU
    let v_sub : ↥(intSat U) := ⟨v, hv_mem⟩
    have hx_eq : (⟨x, hxU⟩ : ↥U) =
        ∑ k : Fin r, (((b.repr v_sub k : ℤ) : ℚ) / (D : ℚ)) • u k := by
      apply Subtype.ext
      ext i
      have hvi : (∑ k : Fin r, b.repr v_sub k * (b k).1 i) = v i :=
        (intSat_sum_smul_apply Finset.univ U (fun k => b.repr v_sub k) b i).symm.trans
          (by rw [b.sum_repr])
      have hvi_q : (v i : ℚ) = ∑ k : Fin r, ((b.repr v_sub k : ℤ) : ℚ) * ((b k).1 i : ℚ) := by
        rw [← hvi]
        push_cast
        rfl
      calc x i = ((D : ℚ) * x i) / (D : ℚ) := (mul_div_cancel_left₀ (x i) hD_q).symm
        _ = (v i : ℚ) / (D : ℚ) := by rw [hv_eq i]
        _ = ∑ k : Fin r, (((b.repr v_sub k : ℤ) : ℚ) / (D : ℚ)) * ((b k).1 i : ℚ) := by
            rw [hvi_q, Finset.sum_div]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = (∑ k : Fin r, (((b.repr v_sub k : ℤ) : ℚ) / (D : ℚ)) • u k).1 i := by
            simp [u, intToRatLin, Finset.sum_apply]
    rw [hx_eq]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  let basisQ : Basis (Fin r) ℚ ↥U := Basis.mk hu_indep hu_span
  have hfin_Q : basisCount ℚ ↥U = r := by
    rw [basisCount_of_basis basisQ, Fintype.card_fin]
  -- Step 2: Map the exact same Z-basis `b` of `intSat U` to a `ZMod p`-basis `w` of `redFin p U`.
  let w : Fin r → ↥(redFin p U) :=
    fun k => ⟨intToZModLin p α (b k).1, ⟨(b k).1, (b k).2, rfl⟩⟩
  have hw_indep : LinearIndependent (ZMod p) w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    choose m hm using fun k => ZMod.intCast_surjective (c k)
    let v_sub : ↥(intSat U) := ∑ k : Fin r, m k • b k
    have hv_mod0 : ∀ i : α, (p : ℤ) ∣ v_sub.1 i := by
      intro i
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hval := congrFun (congrArg Subtype.val hc) i
      have hvi : v_sub.1 i = ∑ k : Fin r, m k * (b k).1 i := by
        simp [v_sub, Finset.sum_apply]
      rw [hvi]
      push_cast
      simp_rw [hm]
      simpa [w, intToZModLin, Finset.sum_apply] using hval
    choose v' hv' using hv_mod0
    have hv_eq : v_sub.1 = (p : ℤ) • v' := by
      ext i
      exact hv' i
    have hv'_mem : v' ∈ intSat U :=
      (intSat_smul_iff hp_prime.ne_zero U v').1 (hv_eq ▸ v_sub.2)
    let v'_sub : ↥(intSat U) := ⟨v', hv'_mem⟩
    have hrepr' : ∑ k : Fin r, (b.repr v'_sub k) • b k = v'_sub := b.sum_repr v'_sub
    have hdiff_zero : ∑ k : Fin r, (m k - (p : ℤ) * b.repr v'_sub k) • b k = 0 := by
      have hpv' : (p : ℤ) • v'_sub = v_sub := Subtype.ext hv_eq.symm
      calc ∑ k : Fin r, (m k - (p : ℤ) * b.repr v'_sub k) • b k
          = (∑ k : Fin r, m k • b k) -
              (p : ℤ) • (∑ k : Fin r, (b.repr v'_sub k) • b k) := by
              rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [sub_smul, mul_smul]
        _ = v_sub - (p : ℤ) • v'_sub := by rw [hrepr']
        _ = 0 := by rw [hpv', sub_self]
    have hm_dvd : ∀ k : Fin r, m k - (p : ℤ) * b.repr v'_sub k = 0 :=
      (Fintype.linearIndependent_iff.1 b.linearIndependent) _ hdiff_zero
    intro k
    have hmk : m k = (p : ℤ) * b.repr v'_sub k := sub_eq_zero.1 (hm_dvd k)
    rw [← hm k, hmk]
    simp
  have hw_span : ⊤ ≤ Submodule.span (ZMod p) (Set.range w) := by
    rintro ⟨y, ⟨v, hv, rfl⟩⟩ _
    let v_sub : ↥(intSat U) := ⟨v, hv⟩
    have hy_eq : (⟨intToZModLin p α v, ⟨v, hv, rfl⟩⟩ : ↥(redFin p U)) =
        ∑ k : Fin r, ((b.repr v_sub k : ℤ) : ZMod p) • w k := by
      apply Subtype.ext
      ext i
      have hvi : v i = ∑ k : Fin r, b.repr v_sub k * (b k).1 i :=
        (show v i = (∑ k : Fin r, (b.repr v_sub k) • b k).1 i by rw [b.sum_repr]).trans
          (intSat_sum_smul_apply Finset.univ U (fun k => b.repr v_sub k) b i)
      dsimp [intToZModLin]
      rw [hvi]
      push_cast
      simp [w, intToZModLin, Finset.sum_apply]
    rw [hy_eq]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  let basisFp : Basis (Fin r) (ZMod p) ↥(redFin p U) := Basis.mk hw_indep hw_span
  have hfin_Fp : basisCount (ZMod p) ↥(redFin p U) = r := by
    rw [basisCount_of_basis basisFp, Fintype.card_fin]
  rw [hfin_Fp, hfin_Q]

/-- **Pillar 5a: Exact On-the-Nose Commutation with Dyadic Block Refinement**
    (both `doubleLevelSub : U ↦ U × U` and diagonal pullback `v ↦ v ∘ Prod.fst`). -/
theorem redFin_doubleLevelSub (p : ℕ) {m : ℕ} {ι : Type}
    (U : Submodule ℚ (LevelVec ℚ m ι)) :
    redFin p (doubleLevelSub U) = doubleLevelSub (redFin p U) := by
  ext w
  simp only [doubleLevelSub, Submodule.mem_inf, Submodule.mem_comap]
  constructor
  · rintro ⟨v, ⟨hvf, hvt⟩, rfl⟩
    exact ⟨⟨fun x => v (x.1, snocBit x.2 false), hvf, rfl⟩,
           ⟨fun x => v (x.1, snocBit x.2 true), hvt, rfl⟩⟩
  · rintro ⟨⟨v₀, hv₀, hw₀⟩, ⟨v₁, hv₁, hw₁⟩⟩
    let v : LevelVec ℤ (m + 1) ι :=
      fun q => if lastBit q.2 then v₁ (q.1, initBits q.2) else v₀ (q.1, initBits q.2)
    have hv_mem : v ∈ intSat (U.comap (branchLin ℚ m ι false) ⊓ U.comap (branchLin ℚ m ι true)) := by
      refine ⟨?_, ?_⟩
      · have heq : branchLin ℚ m ι false (intToRatLin _ v) = intToRatLin _ v₀ := by
          ext ⟨i, r⟩
          simp [branchLin, intToRatLin, v, lastBit_snocBit, initBits_snocBit]
        change branchLin ℚ m ι false (intToRatLin _ v) ∈ U
        rw [heq]
        exact hv₀
      · have heq : branchLin ℚ m ι true (intToRatLin _ v) = intToRatLin _ v₁ := by
          ext ⟨i, r⟩
          simp [branchLin, intToRatLin, v, lastBit_snocBit, initBits_snocBit]
        change branchLin ℚ m ι true (intToRatLin _ v) ∈ U
        rw [heq]
        exact hv₁
    refine ⟨v, hv_mem, ?_⟩
    ext ⟨i, q⟩
    dsimp [intToZModLin, v]
    cases h : lastBit q
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h0 := congrFun hw₀ (i, initBits q)
      dsimp [intToZModLin, branchLin] at h0
      rw [h0, ← h, snocBit_initBits_lastBit]
    · simp only [↓reduceIte]
      have h1 := congrFun hw₁ (i, initBits q)
      dsimp [intToZModLin, branchLin] at h1
      rw [h1, ← h, snocBit_initBits_lastBit]

/-- Diagonal refinement linear map `v ↦ v ∘ Prod.fst` from `(α → R)` to `(α × Fin 2 → R)`. -/
def pullbackFstLin (R : Type) [Semiring R] (α : Type) :
    (α → R) →ₗ[R] (α × Fin 2 → R) where
  toFun u x := u x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem redFin_pullbackFstLin_comm (p : ℕ) {α : Type} (U : Submodule ℚ (α → ℚ)) :
    redFin p (U.map (pullbackFstLin ℚ α)) =
      (redFin p U).map (pullbackFstLin (ZMod p) α) := by
  apply le_antisymm
  · rintro _ ⟨z, hz, rfl⟩
    rcases hz with ⟨u, hu, hzu⟩
    let v : α → ℤ := fun i => z (i, 0)
    have hv_rat : intToRatLin α v = u := by
      ext i
      have h0 := congrFun hzu (i, 0)
      simpa [pullbackFstLin, intToRatLin, v] using h0.symm
    have hv_mem : v ∈ intSat U := by
      rw [mem_intSat_iff, hv_rat]
      exact hu
    have hz_eq : z = fun x => v x.1 := by
      ext ⟨i, b⟩
      have hb := congrFun hzu (i, b)
      have h0 := congrFun hzu (i, 0)
      dsimp [pullbackFstLin, intToRatLin] at hb h0
      have hq : (z (i, b) : ℚ) = (z (i, 0) : ℚ) := hb.symm.trans h0
      exact_mod_cast hq
    refine ⟨intToZModLin p α v, ⟨v, hv_mem, rfl⟩, ?_⟩
    ext ⟨i, b⟩
    change (v i : ZMod p) = (z (i, b) : ZMod p)
    rw [hz_eq]
  · exact redFin_map_intertwine p (pullbackFstLin ℤ α) (pullbackFstLin ℚ α)
      (pullbackFstLin (ZMod p) α) (fun _ => rfl) (fun _ => rfl) U

lemma redFin_iterDoubleSub (p : ℕ) {m : ℕ} {ι : Type} (d : ℕ)
    (U : Submodule ℚ (LevelVec ℚ m ι)) :
    redFin p (iterDoubleSub d U) = iterDoubleSub d (redFin p U) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change redFin p (doubleLevelSub (iterDoubleSub d U)) =
      doubleLevelSub (iterDoubleSub d (redFin p U))
    rw [redFin_doubleLevelSub, ih]

private lemma cylSub_redFin_mono_of_le (p : ℕ) [Fact p.Prime] {ι : Type}
    {m₁ m₂ : ℕ} (U₁ : Submodule ℚ (LevelVec ℚ m₁ ι)) (U₂ : Submodule ℚ (LevelVec ℚ m₂ ι))
    (hle : cylSub m₁ U₁ ≤ cylSub m₂ U₂) :
    cylSub m₁ (redFin p U₁) ≤ cylSub m₂ (redFin p U₂) := by
  rcases le_total m₁ m₂ with hm | hm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hU_le : iterDoubleSub d U₁ ≤ U₂ := by
      apply (cylSub_le_iff _ _).1
      rwa [cylSub_iterDoubleSub]
    rw [← cylSub_iterDoubleSub d (redFin p U₁), ← redFin_iterDoubleSub]
    exact (cylSub_le_iff _ _).2 (redFin_mono p hU_le)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hU_le : U₁ ≤ iterDoubleSub d U₂ := by
      apply (cylSub_le_iff _ _).1
      rwa [cylSub_iterDoubleSub]
    rw [← cylSub_iterDoubleSub d (redFin p U₂), ← redFin_iterDoubleSub]
    exact (cylSub_le_iff _ _).2 (redFin_mono p hU_le)

private lemma cylSub_redFin_eq_of_eq (p : ℕ) [Fact p.Prime] {ι : Type}
    {m₁ m₂ : ℕ} (U₁ : Submodule ℚ (LevelVec ℚ m₁ ι)) (U₂ : Submodule ℚ (LevelVec ℚ m₂ ι))
    (heq : cylSub m₁ U₁ = cylSub m₂ U₂) :
    cylSub m₁ (redFin p U₁) = cylSub m₂ (redFin p U₂) :=
  le_antisymm (cylSub_redFin_mono_of_le p U₁ U₂ heq.le)
    (cylSub_redFin_mono_of_le p U₂ U₁ heq.ge)

/-- **Pillar 5b: True Multi-Fiber Dyadic Residue Reduction Functor `redDyadic p`**
    (`DyadicSub ℚ ι →o DyadicSub (ZMod p) ι`, `P/M48605.v760493`). -/
noncomputable def redDyadic (p : ℕ) [Fact p.Prime] {ι : Type} :
    DyadicSub ℚ ι →o DyadicSub (ZMod p) ι where
  toFun S :=
    let m := S.2.choose
    let U := S.2.choose_spec.choose
    ⟨cylSub m (redFin p U), m, redFin p U, rfl⟩
  monotone' S T hST := by
    have hle : cylSub S.2.choose S.2.choose_spec.choose ≤
        cylSub T.2.choose T.2.choose_spec.choose := by
      rw [← S.2.choose_spec.choose_spec, ← T.2.choose_spec.choose_spec]
      exact hST
    exact cylSub_redFin_mono_of_le p _ _ hle

/-- Level-independence of `redDyadic p`: agrees with `cylSub m (redFin p U)` at **every**
    representing level `(m, U)`. -/
theorem redDyadic_cylSub (p : ℕ) [Fact p.Prime] {ι : Type}
    (S : DyadicSub ℚ ι) {m : ℕ} (U : Submodule ℚ (LevelVec ℚ m ι))
    (hSU : S.1 = cylSub m U) :
    (redDyadic p S).1 = cylSub m (redFin p U) :=
  cylSub_redFin_eq_of_eq p S.2.choose_spec.choose U
    (S.2.choose_spec.choose_spec.symm.trans hSU)

@[simp]
theorem redDyadic_bot (p : ℕ) [Fact p.Prime] (ι : Type) :
    redDyadic p (⊥ : DyadicSub ℚ ι) = ⊥ := by
  apply Subtype.ext
  rw [redDyadic_cylSub p (⊥ : DyadicSub ℚ ι)
    (⊥ : Submodule ℚ (LevelVec ℚ 0 ι)) (cylSub_bot 0 ι).symm]
  change cylSub 0 (redFin p ⊥) = (⊥ : Submodule (ZMod p) (CantorVec (ZMod p) ι))
  simp

@[simp]
theorem redDyadic_top (p : ℕ) [Fact p.Prime] (ι : Type) :
    redDyadic p (⊤ : DyadicSub ℚ ι) = ⊤ := by
  apply Subtype.ext
  rw [redDyadic_cylSub p (⊤ : DyadicSub ℚ ι)
    (⊤ : Submodule ℚ (LevelVec ℚ 0 ι)) (cylSub_top 0 ι).symm]
  change cylSub 0 (redFin p ⊤) = (⊤ : Submodule (ZMod p) (CantorVec (ZMod p) ι))
  simp

/-- **Normalized Continuous Rank Preservation of `redDyadic p`** (`P/M48605.w884336`). -/
theorem rk_redDyadic (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι]
    (S : DyadicSub ℚ ι) :
    dyadicRank (redDyadic p S) = dyadicRank S := by
  let _ : DecidableEq ι := Classical.decEq ι
  rcases S.2 with ⟨m, U, hU⟩
  rw [dyadicRank_eq_levelRank (redDyadic p S) (redFin p U) (redDyadic_cylSub p S U hU),
      dyadicRank_eq_levelRank S U hU]
  unfold levelRank
  rw [finrank_redFin_eq p U]

/-- `{0, 1}` coordinate subspace on any index set `α` supported on `A : Set α`. -/
def coordSub (K : Type) [Semiring K] {α : Type} (A : Set α) : Submodule K (α → K) where
  carrier := { f : α → K | ∀ i, i ∉ A → f i = 0 }
  add_mem' {_ _} hf hg i hi := by simp [hf i hi, hg i hi]
  zero_mem' _ _ := rfl
  smul_mem' c _ hf i hi := by simp [hf i hi]

theorem coordSub_sup (K : Type) [Semiring K] {α : Type} (A B : Set α) :
    coordSub K A ⊔ coordSub K B = coordSub K (A ∪ B) := by
  apply le_antisymm
  · exact sup_le (fun _ hf i hi => hf i fun hA => hi (Or.inl hA))
      (fun _ hg i hi => hg i fun hB => hi (Or.inr hB))
  · intro f hf
    let f₁ : α → K := fun i => if i ∈ A then f i else 0
    let f₂ : α → K := fun i => if i ∈ A then 0 else f i
    refine Submodule.mem_sup.2 ⟨f₁, fun i hi => by simp [f₁, hi],
      f₂, fun i hiB => ?_, ?_⟩
    · dsimp [f₂]
      split_ifs with hiA
      · rfl
      · exact hf i (by simp [hiA, hiB])
    · ext i
      dsimp [f₁, f₂]
      split_ifs <;> simp

theorem redFin_coordSub (p : ℕ) {α : Type} (A : Set α) :
    redFin p (coordSub ℚ A) = coordSub (ZMod p) A := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩ i hi
    have hv0 : (v i : ℚ) = 0 := hv i hi
    have hvi : v i = 0 := by exact_mod_cast hv0
    simp [intToZModLin, hvi]
  · intro hw
    choose z hz using fun i => ZMod.intCast_surjective (w i)
    let v : α → ℤ := fun i => if i ∈ A then z i else 0
    refine ⟨v, fun i hi => by simp [intToRatLin, v, hi], ?_⟩
    ext i
    dsimp [intToZModLin, v]
    split_ifs with hiA
    · exact hz i
    · simpa using (hw i hiA).symm

/-- **Exact Join Preservation on `{0, 1}` Coordinate Step Subspaces (`red_step_sup`)**. -/
theorem redFin_coordSub_sup (p : ℕ) {α : Type} (A B : Set α) :
    redFin p (coordSub ℚ A ⊔ coordSub ℚ B) =
      redFin p (coordSub ℚ A) ⊔ redFin p (coordSub ℚ B) := by
  rw [coordSub_sup ℚ A B, redFin_coordSub p (A ∪ B), redFin_coordSub p A,
      redFin_coordSub p B, coordSub_sup (ZMod p) A B]

lemma msbUnitLevelSub_eq_coordSub (K : Type) [Field K] (m k : ℕ) :
    msbUnitLevelSub K m k =
      coordSub K { x : Unit × BitPrefix m | bitPrefixLexVal x.2 < k } := by
  ext g
  constructor
  · intro hg ⟨⟨⟩, r⟩ hnot
    exact hg r (not_lt.1 hnot)
  · intro hg r hge
    exact hg ((), r) (not_lt.2 hge)

@[simp]
theorem redDyadic_msbDyadicStepSub (p : ℕ) [Fact p.Prime] (m k : ℕ) :
    redDyadic p (msbDyadicStepSub ℚ m k) = msbDyadicStepSub (ZMod p) m k := by
  apply Subtype.ext
  rw [redDyadic_cylSub p (msbDyadicStepSub ℚ m k)
    (msbUnitLevelSub ℚ m (min k (2 ^ m))) rfl]
  change cylSub m (redFin p (msbUnitLevelSub ℚ m (min k (2 ^ m)))) =
    cylSub m (msbUnitLevelSub (ZMod p) m (min k (2 ^ m)))
  rw [msbUnitLevelSub_eq_coordSub ℚ, msbUnitLevelSub_eq_coordSub (ZMod p), redFin_coordSub]

theorem redDyadic_msbStep_sup (p : ℕ) [Fact p.Prime] (m₁ k₁ m₂ k₂ : ℕ) :
    redDyadic p (msbDyadicStepSub ℚ m₁ k₁ ⊔ msbDyadicStepSub ℚ m₂ k₂) =
      redDyadic p (msbDyadicStepSub ℚ m₁ k₁) ⊔ redDyadic p (msbDyadicStepSub ℚ m₂ k₂) := by
  rcases msbDyadicStepSub_le_total ℚ m₁ k₁ m₂ k₂ with hle | hle
  · rw [sup_eq_right.2 hle, sup_eq_right.2 ((redDyadic p).monotone hle)]
  · rw [sup_eq_left.2 hle, sup_eq_left.2 ((redDyadic p).monotone hle)]

/-- **Strict Arithmetic Join Defect on `p`-Sheared Pairs (`span{(1, 0)}` vs `span{(1, p)}`)**:
    Even though `redFin p` preserves the rank of **every** individual subspace — including the
    `p`-sheared line `U₂ = span_ℚ {(1, p)}` (`finrank (redFin p U₂) = 1`)! — the mod-`p` join
    `redFin p U₁ ⊔ redFin p U₂` collapses to `span_{ZMod p} {(1, 0)}` of dimension `1`, producing
    an exact arithmetic join defect `2 - 1 = 1 > 0` at every prime `p`. -/
theorem redFin_p_sheared_strict_defect (p : ℕ) [Fact p.Prime] :
    let u₁ : Fin 2 → ℚ := ![1, 0]
    let u₂ : Fin 2 → ℚ := ![1, (p : ℚ)]
    let U₁ : Submodule ℚ (Fin 2 → ℚ) := Submodule.span ℚ {u₁}
    let U₂ : Submodule ℚ (Fin 2 → ℚ) := Submodule.span ℚ {u₂}
    basisCount (ZMod p) ↥(redFin p U₁) = 1 ∧
    basisCount (ZMod p) ↥(redFin p U₂) = 1 ∧
    basisCount (ZMod p) ↥(redFin p (U₁ ⊔ U₂)) = 2 ∧
    basisCount (ZMod p) ↥(redFin p U₁ ⊔ redFin p U₂) = 1 := by
  intro u₁ u₂ U₁ U₂
  have hp_prime : p.Prime := Fact.out
  have hp_ne_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp_prime.ne_zero
  have hu₁_ne : u₁ ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hu₂_ne : u₂ ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hfin1 : basisCount (ZMod p) ↥(redFin p U₁) = 1 :=
    (finrank_redFin_eq p U₁).trans (finrank_span_singleton_pi hu₁_ne)
  have hfin2 : basisCount (ZMod p) ↥(redFin p U₂) = 1 :=
    (finrank_redFin_eq p U₂).trans (finrank_span_singleton_pi hu₂_ne)
  have hjoin_top : U₁ ⊔ U₂ = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    have hdecomp : x = ((x 0 - x 1 / (p : ℚ)) • u₁) + ((x 1 / (p : ℚ)) • u₂) := by
      ext i
      fin_cases i
      · dsimp [u₁, u₂]; ring
      · dsimp [u₁, u₂]; simp [div_mul_cancel₀ _ hp_ne_q]
    rw [hdecomp]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  have hfin_join : basisCount (ZMod p) ↥(redFin p (U₁ ⊔ U₂)) = 2 := by
    rw [hjoin_top, redFin_top, basisCount_top, finrank_pi_fintype_fun, Fintype.card_fin]
  let e₁_Fp : Fin 2 → ZMod p := ![1, 0]
  have he₁_ne : e₁_Fp ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hred1_le : redFin p U₁ ≤ Submodule.span (ZMod p) {e₁_Fp} := by
    rintro w ⟨v, hv, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hv
    have hv1_q : (v 1 : ℚ) = 0 := by
      have h1 := congrFun hc 1
      simpa [u₁, intToRatLin] using h1.symm
    have hv1 : v 1 = 0 := by exact_mod_cast hv1_q
    have hw_eq : intToZModLin p (Fin 2) v = (v 0 : ZMod p) • e₁_Fp := by
      ext i
      fin_cases i <;> simp [intToZModLin, e₁_Fp, hv1]
    rw [hw_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hred2_le : redFin p U₂ ≤ Submodule.span (ZMod p) {e₁_Fp} := by
    rintro w ⟨v, hv, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hv
    have hc0 : c = (v 0 : ℚ) := by
      have h0 := congrFun hc 0
      simpa [u₂, intToRatLin] using h0
    have hv1_q : (v 1 : ℚ) = (((v 0 * (p : ℤ) : ℤ) : ℚ)) := by
      have h1 := congrFun hc 1
      dsimp [u₂, intToRatLin] at h1
      rw [← h1, hc0]
      push_cast
      rfl
    have hv1 : v 1 = v 0 * (p : ℤ) := by exact_mod_cast hv1_q
    have hw_eq : intToZModLin p (Fin 2) v = (v 0 : ZMod p) • e₁_Fp := by
      ext i
      fin_cases i
      · simp [intToZModLin, e₁_Fp]
      · simp [intToZModLin, e₁_Fp, hv1]
    rw [hw_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have he₁_mem : e₁_Fp ∈ redFin p U₁ := by
    refine ⟨![1, 0], ?_, ?_⟩
    · rw [mem_intSat_iff]
      have heq : intToRatLin (Fin 2) ![1, 0] = u₁ := by
        ext i; fin_cases i <;> simp [intToRatLin, u₁]
      rw [heq]
      exact Submodule.subset_span rfl
    · ext i; fin_cases i <;> simp [intToZModLin, e₁_Fp]
  have hsup_eq : redFin p U₁ ⊔ redFin p U₂ = Submodule.span (ZMod p) {e₁_Fp} :=
    le_antisymm (sup_le hred1_le hred2_le)
      ((Submodule.span_singleton_le_iff_mem _ _).2
        ((le_sup_left : redFin p U₁ ≤ redFin p U₁ ⊔ redFin p U₂) he₁_mem))
  have hfin_sup : basisCount (ZMod p) ↥(redFin p U₁ ⊔ redFin p U₂) = 1 := by
    rw [hsup_eq, finrank_span_singleton_pi he₁_ne]
  exact ⟨hfin1, hfin2, hfin_join, hfin_sup⟩

/-!
### Arbitrary Characteristic-`p` Field Extension of Residue Reduction (`[PATCH-2B]`, `CG2`)

Both `ShtarkiWaist.lean:128` and MIT's `P/M32461.lean:55` allow residue modules over arbitrary
characteristic-`p` fields `E` (covering both `ZMod p` and `AlgebraicClosure (ZMod p)`). Using a
Zorn-free Gaussian coordinate-pivot induction (`linearIndependent_comp_ringHom_of_field`), we lift
any field homomorphism `φ : K →+* E` (and in particular `ZMod.castHom (dvd_refl p) E : ZMod p →+* E`)
to finite-level and dyadic continuous subspaces while preserving exact `finrank`, `dyadicRank`,
direct sums, matrix pushforwards, and `{0, 1}` coordinate step joins with **zero Zorn**.
-/

/-- **Zorn-Free Coordinate-Pivot Linear Independence Transfer (`[PATCH-2B]`):**
    For any ring homomorphism `φ : K →+* E` between fields and any finite vector family
    `v : Fin r → (α → K)`, `LinearIndependent K v` implies `LinearIndependent E (fun k i => φ (v k i))`
    by eliminating one nonzero pivot coordinate `i₀` at each step. -/
theorem linearIndependent_comp_ringHom_of_field {K E : Type*} [Field K] [Field E]
    (φ : K →+* E) {α : Type*} :
    ∀ {r : ℕ} (v : Fin r → (α → K)),
      LinearIndependent K v →
      LinearIndependent E (fun k i => φ (v k i))
  | 0, _, _ => Fintype.linearIndependent_iff.2 fun _ _ k => Fin.elim0 k
  | r + 1, v, hv => by
    have hv0_ne : v 0 ≠ 0 := hv.ne_zero 0
    have hex_i : ∃ i₀ : α, v 0 i₀ ≠ 0 := by
      by_contra! hall
      exact hv0_ne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex_i
    let μ : Fin r → K := fun k => v k.succ i₀ * (v 0 i₀)⁻¹
    let v' : Fin r → (α → K) := fun k i => v k.succ i - μ k * v 0 i
    have hv'_indep : LinearIndependent K v' := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let d : Fin (r + 1) → K := Fin.cons (- ∑ k : Fin r, c k * μ k) c
      have hd_zero : ∑ j : Fin (r + 1), d j • v j = 0 := by
        ext i
        have hci : (∑ k : Fin r, c k • v' k) i = 0 := congrFun hc i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v'] at hci
        have hsum_lhs : (∑ j : Fin (r + 1), d j • v j) i =
            (- ∑ k : Fin r, c k * μ k) * v 0 i + ∑ k : Fin r, c k * v k.succ i := by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Fin.sum_univ_succ]
          simp [d]
        rw [hsum_lhs]
        have hident : (- ∑ k : Fin r, c k * μ k) * v 0 i + ∑ k : Fin r, c k * v k.succ i =
            ∑ k : Fin r, c k * (v k.succ i - μ k * v 0 i) := by
          have h1 : (- ∑ k : Fin r, c k * μ k) * v 0 i =
              ∑ k : Fin r, (- (c k * μ k * v 0 i)) := by
            rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          rw [h1, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hident, hci]
        rfl
      have hd_all := (Fintype.linearIndependent_iff.1 hv) d hd_zero
      intro k
      simpa [d] using hd_all k.succ
    have ih := linearIndependent_comp_ringHom_of_field φ v' hv'_indep
    have hφ0 : φ (v 0 i₀) ≠ 0 := fun h0 => hi₀ (φ.injective (h0.trans (map_zero φ).symm))
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hrow : ∀ i : α, c 0 * φ (v 0 i) + ∑ k : Fin r, c k.succ * φ (v k.succ i) = 0 := by
      intro i
      have hi : (∑ j : Fin (r + 1), c j • (fun i' => φ (v j i'))) i = 0 := congrFun hc i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
      rwa [Fin.sum_univ_succ] at hi
    have hsum_succ : ∀ i : α, ∑ k : Fin r, c k.succ * φ (v k.succ i) = - (c 0 * φ (v 0 i)) := by
      intro i
      calc ∑ k : Fin r, c k.succ * φ (v k.succ i)
          = (c 0 * φ (v 0 i) + ∑ k : Fin r, c k.succ * φ (v k.succ i)) - c 0 * φ (v 0 i) := by
              ring
        _ = 0 - c 0 * φ (v 0 i) := by rw [hrow i]
        _ = - (c 0 * φ (v 0 i)) := zero_sub _
    have hsum_v' : ∑ k : Fin r, c k.succ • (fun i => φ (v' k i)) = 0 := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v', μ,
        map_sub, map_mul, map_inv₀]
      have hsplit : ∑ k : Fin r, c k.succ * (φ (v k.succ i) -
            (φ (v k.succ i₀) * (φ (v 0 i₀))⁻¹) * φ (v 0 i)) =
          (∑ k : Fin r, c k.succ * φ (v k.succ i)) -
            ((∑ k : Fin r, c k.succ * φ (v k.succ i₀)) * (φ (v 0 i₀))⁻¹) * φ (v 0 i) := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsplit, hsum_succ i, hsum_succ i₀]
      have hcancel : - (c 0 * φ (v 0 i₀)) * (φ (v 0 i₀))⁻¹ = - c 0 := by
        rw [neg_mul, mul_inv_cancel_right₀ hφ0]
      rw [hcancel, neg_mul, sub_neg_eq_add, neg_add_cancel]
      rfl
    have hc_succ : ∀ k : Fin r, c k.succ = 0 :=
      (Fintype.linearIndependent_iff.1 ih) (fun k => c k.succ) hsum_v'
    have hc0 : c 0 = 0 := by
      have h0 := hrow i₀
      have hsum0 : ∑ k : Fin r, c k.succ * φ (v k.succ i₀) = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hc_succ k, zero_mul]
      rw [hsum0, add_zero] at h0
      exact (mul_eq_zero.1 h0).resolve_right hφ0
    intro j
    exact Fin.cases hc0 hc_succ j

def fieldHomVecMap {K E : Type*} [Field K] [Field E] (φ : K →+* E) {α : Type*}
    (w : α → K) : α → E :=
  fun i => φ (w i)

/-- Scalar extension `Submodule K (α → K) → Submodule E (α → E)` along `φ : K →+* E`. -/
def extendFieldSub {K E : Type} [Field K] [Field E] (φ : K →+* E) {α : Type}
    (W : Submodule K (α → K)) : Submodule E (α → E) :=
  Submodule.span E (fieldHomVecMap φ '' (W : Set (α → K)))

lemma extendFieldSub_mono {K E : Type} [Field K] [Field E] (φ : K →+* E) {α : Type} :
    Monotone (extendFieldSub φ : Submodule K (α → K) → Submodule E (α → E)) :=
  fun _ _ h => Submodule.span_mono (Set.image_mono h)

@[simp]
lemma extendFieldSub_bot {K E : Type} [Field K] [Field E] (φ : K →+* E) (α : Type) :
    extendFieldSub φ (⊥ : Submodule K (α → K)) = ⊥ := by
  unfold extendFieldSub
  have himg : fieldHomVecMap φ '' ((⊥ : Submodule K (α → K)) : Set (α → K)) = {0} := by
    rw [Submodule.bot_coe, Set.image_singleton]
    congr 1
    ext i
    simp [fieldHomVecMap]
  rw [himg, Submodule.span_zero_singleton]

@[simp]
lemma extendFieldSub_top {K E : Type} [Field K] [Field E] (φ : K →+* E)
    (α : Type) [Fintype α] :
    extendFieldSub φ (⊤ : Submodule K (α → K)) = ⊤ := by
  classical
  rw [Submodule.eq_top_iff']
  intro g
  have hg : g = ∑ i : α, g i • fieldHomVecMap φ (Pi.single i (1 : K)) := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, fieldHomVecMap, Pi.single_apply,
      apply_ite φ, map_one, map_zero, mul_ite, mul_one, mul_zero]
    simp
  rw [hg]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, Submodule.mem_top, rfl⟩)

/-- Zorn-free dimension invariance of `extendFieldSub φ` on finite coordinate spaces. -/
theorem finrank_extendFieldSub_eq {K E : Type} [Field K] [Field E] (φ : K →+* E)
    {α : Type} [Fintype α] (W : Submodule K (α → K)) :
    basisCount E ↥(extendFieldSub φ W) = basisCount K ↥W := by
  obtain ⟨r, ⟨b⟩⟩ := exists_fin_basis_pi W
  have hfin_K : basisCount K ↥W = r := by
    rw [basisCount_of_basis b, Fintype.card_fin]
  let bE_fn : Fin r → ↥(extendFieldSub φ W) :=
    fun k => ⟨fieldHomVecMap φ (b k).1, Submodule.subset_span ⟨(b k).1, (b k).2, rfl⟩⟩
  have hb_amb : LinearIndependent K (fun k : Fin r => (b k).1) :=
    b.linearIndependent.map' W.subtype W.ker_subtype
  have hbE_amb : LinearIndependent E (fun k : Fin r => fieldHomVecMap φ (b k).1) :=
    linearIndependent_comp_ringHom_of_field φ (fun k => (b k).1) hb_amb
  have hbE_indep : LinearIndependent E bE_fn := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval : ∑ k : Fin r, c k • fieldHomVecMap φ (b k).1 = 0 := by
      have h0 := congrArg Subtype.val hc
      rwa [AddSubmonoidClass.coe_finsetSum] at h0
    exact (Fintype.linearIndependent_iff.1 hbE_amb) c hval
  have hgen_le : extendFieldSub φ W ≤
      (Submodule.span E (Set.range bE_fn)).map (extendFieldSub φ W).subtype := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    let w_sub : ↥W := ⟨w, hw⟩
    have hw_eq : w = ∑ k : Fin r, (b.repr w_sub k) • (b k).1 := by
      have h := congrArg Subtype.val (b.sum_repr w_sub).symm
      rwa [AddSubmonoidClass.coe_finsetSum] at h
    have hφw : fieldHomVecMap φ w =
        ∑ k : Fin r, φ (b.repr w_sub k) • fieldHomVecMap φ (b k).1 := by
      ext i
      dsimp [fieldHomVecMap]
      have hwi : w i = ∑ k : Fin r, b.repr w_sub k * (b k).1 i := by
        have h := congrFun hw_eq i
        simpa [Finset.sum_apply] using h
      rw [hwi, map_sum]
      simp [Finset.sum_apply, map_mul, fieldHomVecMap]
    refine ⟨∑ k : Fin r, φ (b.repr w_sub k) • bE_fn k,
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩), ?_⟩
    rw [Submodule.coe_subtype, AddSubmonoidClass.coe_finsetSum]
    exact hφw.symm
  have hbE_span : ⊤ ≤ Submodule.span E (Set.range bE_fn) := by
    intro y _
    obtain ⟨z, hz, hzy⟩ := hgen_le y.2
    have hyz : z = y := Subtype.ext hzy
    rwa [← hyz]
  let bE : Module.Basis (Fin r) E ↥(extendFieldSub φ W) := Module.Basis.mk hbE_indep hbE_span
  rw [basisCount_of_basis bE, Fintype.card_fin, hfin_K]

lemma extendFieldSub_doubleLevelSub {K E : Type} [Field K] [Field E] (φ : K →+* E)
    {m : ℕ} {ι : Type} (W : Submodule K (LevelVec K m ι)) :
    extendFieldSub φ (doubleLevelSub W) = doubleLevelSub (extendFieldSub φ W) := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨g, ⟨hgf, hgt⟩, rfl⟩
    exact ⟨Submodule.subset_span ⟨branchLin K m ι false g, hgf, rfl⟩,
           Submodule.subset_span ⟨branchLin K m ι true g, hgt, rfl⟩⟩
  · intro h ⟨hf, ht⟩
    let extBranch (R : Type) [Semiring R] (b : Bool) :
        LevelVec R m ι →ₗ[R] LevelVec R (m + 1) ι :=
      { toFun := fun u q => if lastBit q.2 == b then u (q.1, initBits q.2) else 0
        map_add' := fun u v => by
          ext q; dsimp
          cases lastBit q.2 == b <;> simp
        map_smul' := fun c u => by
          ext q; dsimp
          cases lastBit q.2 == b <;> simp }
    have hmap_le : ∀ b : Bool,
        (extendFieldSub φ W).map (extBranch E b) ≤ extendFieldSub φ (doubleLevelSub W) := by
      intro b
      rw [extendFieldSub, Submodule.map_span]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have heq : extBranch E b (fieldHomVecMap φ u) = fieldHomVecMap φ (extBranch K b u) := by
        ext q
        dsimp [extBranch, fieldHomVecMap]
        cases lastBit q.2 == b <;> simp
      rw [heq]
      refine Submodule.subset_span ⟨extBranch K b u, ⟨?_, ?_⟩, rfl⟩
      · cases b
        · change (fun x : ι × BitPrefix m =>
              if (lastBit (snocBit x.2 false) == false) = true
              then u (x.1, initBits (snocBit x.2 false)) else 0) ∈ W
          simp only [lastBit_snocBit, initBits_snocBit]
          exact hu
        · change (fun x : ι × BitPrefix m =>
              if (lastBit (snocBit x.2 false) == true) = true
              then u (x.1, initBits (snocBit x.2 false)) else 0) ∈ W
          have hz : (fun x : ι × BitPrefix m =>
              if (lastBit (snocBit x.2 false) == true) = true
              then u (x.1, initBits (snocBit x.2 false)) else 0) = 0 := by
            ext x
            simp [lastBit_snocBit]
          rw [hz]
          exact W.zero_mem
      · cases b
        · change (fun x : ι × BitPrefix m =>
              if (lastBit (snocBit x.2 true) == false) = true
              then u (x.1, initBits (snocBit x.2 true)) else 0) ∈ W
          have hz : (fun x : ι × BitPrefix m =>
              if (lastBit (snocBit x.2 true) == false) = true
              then u (x.1, initBits (snocBit x.2 true)) else 0) = 0 := by
            ext x
            simp [lastBit_snocBit]
          rw [hz]
          exact W.zero_mem
        · change (fun x : ι × BitPrefix m =>
              if (lastBit (snocBit x.2 true) == true) = true
              then u (x.1, initBits (snocBit x.2 true)) else 0) ∈ W
          simp only [lastBit_snocBit, initBits_snocBit]
          exact hu
    have hdecomp : h = extBranch E false (branchLin E m ι false h) +
        extBranch E true (branchLin E m ι true h) := by
      ext ⟨i, q⟩
      dsimp [extBranch, branchLin]
      cases hq : lastBit q
      · dsimp
        rw [add_zero, ← hq, snocBit_initBits_lastBit]
      · dsimp
        rw [zero_add, ← hq, snocBit_initBits_lastBit]
    rw [hdecomp]
    exact (extendFieldSub φ (doubleLevelSub W)).add_mem
      (hmap_le false (Submodule.mem_map_of_mem hf))
      (hmap_le true (Submodule.mem_map_of_mem ht))

lemma extendFieldSub_iterDoubleSub {K E : Type} [Field K] [Field E] (φ : K →+* E)
    {m : ℕ} {ι : Type} (d : ℕ) (W : Submodule K (LevelVec K m ι)) :
    extendFieldSub φ (iterDoubleSub d W) = iterDoubleSub d (extendFieldSub φ W) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change extendFieldSub φ (doubleLevelSub (iterDoubleSub d W)) =
      doubleLevelSub (iterDoubleSub d (extendFieldSub φ W))
    rw [extendFieldSub_doubleLevelSub, ih]

lemma extendFieldSub_coordSub {K E : Type} [Field K] [Field E] (φ : K →+* E)
    {α : Type} [Fintype α] (A : Set α) :
    extendFieldSub φ (coordSub K A) = coordSub E A := by
  classical
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨w, hw, rfl⟩ i hi
    dsimp [fieldHomVecMap]
    rw [hw i hi, map_zero]
  · intro g hg
    have hg_eq : g = ∑ i : α, (if i ∈ A then g i else 0) •
        fieldHomVecMap φ (if i ∈ A then Pi.single i (1 : K) else (0 : α → K)) := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, fieldHomVecMap]
      have hterm : ∀ i : α,
          (if i ∈ A then g i else 0) *
            φ ((if i ∈ A then Pi.single i (1 : K) else (0 : α → K)) j) =
          if i = j then g j else 0 := by
        intro i
        by_cases hiA : i ∈ A
        · by_cases hij : i = j
          · subst hij; simp [hiA]
          · simp [hiA, hij]
        · by_cases hij : i = j
          · subst hij
            simp [hiA, hg i hiA]
          · simp [hiA, hij]
      simp_rw [hterm]
      simp
    rw [hg_eq]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    refine Submodule.subset_span ⟨if i ∈ A then Pi.single i (1 : K) else (0 : α → K), ?_, rfl⟩
    intro j hj
    by_cases hiA : i ∈ A
    · have hne : j ≠ i := fun hji => hj (hji ▸ hiA)
      simp [hiA, Pi.single_eq_of_ne hne]
    · simp [hiA]

private lemma cylSub_extendFieldSub_mono_of_le {K E : Type} [Field K] [Field E] (φ : K →+* E)
    {ι : Type} {m₁ m₂ : ℕ}
    (W₁ : Submodule K (LevelVec K m₁ ι)) (W₂ : Submodule K (LevelVec K m₂ ι))
    (hle : cylSub m₁ W₁ ≤ cylSub m₂ W₂) :
    cylSub m₁ (extendFieldSub φ W₁) ≤ cylSub m₂ (extendFieldSub φ W₂) := by
  rcases le_total m₁ m₂ with hm | hm
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hW_le : iterDoubleSub d W₁ ≤ W₂ := by
      apply (cylSub_le_iff _ _).1
      rwa [cylSub_iterDoubleSub]
    rw [← cylSub_iterDoubleSub d (extendFieldSub φ W₁), ← extendFieldSub_iterDoubleSub]
    exact (cylSub_le_iff _ _).2 (extendFieldSub_mono φ hW_le)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hW_le : W₁ ≤ iterDoubleSub d W₂ := by
      apply (cylSub_le_iff _ _).1
      rwa [cylSub_iterDoubleSub]
    rw [← cylSub_iterDoubleSub d (extendFieldSub φ W₂), ← extendFieldSub_iterDoubleSub]
    exact (cylSub_le_iff _ _).2 (extendFieldSub_mono φ hW_le)

/-- Dyadic base-change `OrderHom` `DyadicSub K ι →o DyadicSub E ι` along any `φ : K →+* E`. -/
noncomputable def extendDyadicSub {K E : Type} [Field K] [Field E] (φ : K →+* E) {ι : Type} :
    DyadicSub K ι →o DyadicSub E ι where
  toFun S :=
    let m := S.2.choose
    let W := S.2.choose_spec.choose
    ⟨cylSub m (extendFieldSub φ W), m, extendFieldSub φ W, rfl⟩
  monotone' S T hST := by
    have hle : cylSub S.2.choose S.2.choose_spec.choose ≤
        cylSub T.2.choose T.2.choose_spec.choose := by
      rw [← S.2.choose_spec.choose_spec, ← T.2.choose_spec.choose_spec]
      exact hST
    exact cylSub_extendFieldSub_mono_of_le φ _ _ hle

theorem extendDyadicSub_cylSub {K E : Type} [Field K] [Field E] (φ : K →+* E) {ι : Type}
    (S : DyadicSub K ι) {m : ℕ} (W : Submodule K (LevelVec K m ι)) (hSW : S.1 = cylSub m W) :
    (extendDyadicSub φ S).1 = cylSub m (extendFieldSub φ W) :=
  le_antisymm
    (cylSub_extendFieldSub_mono_of_le φ _ _ (S.2.choose_spec.choose_spec.symm.trans hSW).le)
    (cylSub_extendFieldSub_mono_of_le φ _ _ (S.2.choose_spec.choose_spec.symm.trans hSW).ge)

@[simp]
theorem extendDyadicSub_bot {K E : Type} [Field K] [Field E] (φ : K →+* E) (ι : Type) :
    extendDyadicSub φ (⊥ : DyadicSub K ι) = ⊥ := by
  apply Subtype.ext
  rw [extendDyadicSub_cylSub φ (⊥ : DyadicSub K ι)
    (⊥ : Submodule K (LevelVec K 0 ι)) (cylSub_bot 0 ι).symm]
  change cylSub 0 (extendFieldSub φ ⊥) = (⊥ : Submodule E (CantorVec E ι))
  simp

@[simp]
theorem extendDyadicSub_top {K E : Type} [Field K] [Field E] (φ : K →+* E)
    (ι : Type) [Fintype ι] :
    extendDyadicSub φ (⊤ : DyadicSub K ι) = ⊤ := by
  apply Subtype.ext
  rw [extendDyadicSub_cylSub φ (⊤ : DyadicSub K ι)
    (⊤ : Submodule K (LevelVec K 0 ι)) (cylSub_top 0 ι).symm]
  change cylSub 0 (extendFieldSub φ ⊤) = (⊤ : Submodule E (CantorVec E ι))
  simp

theorem rk_extendDyadicSub {K E : Type} [Field K] [Field E] (φ : K →+* E)
    {ι : Type} [Fintype ι] (S : DyadicSub K ι) :
    dyadicRank (extendDyadicSub φ S) = dyadicRank S := by
  rcases S.2 with ⟨m, W, hW⟩
  rw [dyadicRank_eq_levelRank (extendDyadicSub φ S) (extendFieldSub φ W)
        (extendDyadicSub_cylSub φ S W hW),
      dyadicRank_eq_levelRank S W hW]
  unfold levelRank
  rw [finrank_extendFieldSub_eq φ W]

@[simp]
theorem extendDyadicSub_msbDyadicStepSub {K E : Type} [Field K] [Field E] (φ : K →+* E)
    (m k : ℕ) :
    extendDyadicSub φ (msbDyadicStepSub K m k) = msbDyadicStepSub E m k := by
  apply Subtype.ext
  rw [extendDyadicSub_cylSub φ (msbDyadicStepSub K m k)
    (msbUnitLevelSub K m (min k (2 ^ m))) rfl]
  change cylSub m (extendFieldSub φ (msbUnitLevelSub K m (min k (2 ^ m)))) =
    cylSub m (msbUnitLevelSub E m (min k (2 ^ m)))
  rw [msbUnitLevelSub_eq_coordSub K, msbUnitLevelSub_eq_coordSub E, extendFieldSub_coordSub]

/-- **Characteristic-`p` Finite-Level Residue Reduction (`[PATCH-2B]`):**
    Lifts `redFin p U` along `ZMod.castHom (dvd_refl p) E : ZMod p →+* E` into any field `E` of
    characteristic `p` (covering both `ZMod p` and `AlgebraicClosure (ZMod p)`). -/
def redFinField (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p] {α : Type}
    (U : Submodule ℚ (α → ℚ)) : Submodule E (α → E) :=
  extendFieldSub (ZMod.castHom (dvd_refl p) E) (redFin p U)

/-- `redFinField p E U` coincides identically with the `E`-span of `intSat U = U ∩ ℤ^α` cast to `E^α`. -/
theorem redFinField_eq_span_intSat (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p]
    {α : Type} (U : Submodule ℚ (α → ℚ)) :
    redFinField p E U =
      Submodule.span E ((fun (v : α → ℤ) (i : α) => (v i : E)) '' (intSat U : Set (α → ℤ))) := by
  unfold redFinField extendFieldSub
  congr 1
  ext g
  constructor
  · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨v, hv, ?_⟩
    ext i
    simp [fieldHomVecMap, intToZModLin]
  · rintro ⟨v, hv, rfl⟩
    refine ⟨intToZModLin p α v, ⟨v, hv, rfl⟩, ?_⟩
    ext i
    simp [fieldHomVecMap, intToZModLin]

theorem redFinField_mono (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p] {α : Type} :
    Monotone (redFinField p E : Submodule ℚ (α → ℚ) → Submodule E (α → E)) :=
  fun _ _ h => extendFieldSub_mono _ (redFin_mono p h)

@[simp]
theorem redFinField_bot (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p] (α : Type) :
    redFinField p E (⊥ : Submodule ℚ (α → ℚ)) = ⊥ := by
  simp [redFinField]

@[simp]
theorem redFinField_top (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p]
    (α : Type) [Fintype α] :
    redFinField p E (⊤ : Submodule ℚ (α → ℚ)) = ⊤ := by
  simp [redFinField]

theorem redFinField_map_matrix_le (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p]
    {α β : Type} [Fintype α] (t : Matrix β α ℤ) (U : Submodule ℚ (α → ℚ)) :
    (redFinField p E U).map (finMatLin E t) ≤ redFinField p E (U.map (finMatLin ℚ t)) := by
  rw [redFinField_eq_span_intSat, redFinField_eq_span_intSat, Submodule.map_span]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  have heq : finMatLin E t (fun i => (v i : E)) = fun j => ((finMatLin ℤ t v j : ℤ) : E) := by
    ext j
    simp [finMatLin]
  rw [heq]
  refine Submodule.subset_span ⟨finMatLin ℤ t v, ?_, rfl⟩
  change intToRatLin β (finMatLin ℤ t v) ∈ U.map (finMatLin ℚ t)
  have hrat : intToRatLin β (finMatLin ℤ t v) = finMatLin ℚ t (intToRatLin α v) := by
    ext j
    simp [intToRatLin, finMatLin]
  rw [hrat]
  exact Submodule.mem_map_of_mem hv

/-- **Zorn-Free Arbitrary Characteristic-`p` Rank Preservation (`[PATCH-2B]`):**
    `basisCount E ↥(redFinField p E U) = basisCount ℚ ↥U` for **every** `[Field E] [CharP E p]`
    and **every** `U : Submodule ℚ (α → ℚ)`. -/
theorem finrank_redFinField_eq (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p]
    {α : Type} [Fintype α] (U : Submodule ℚ (α → ℚ)) :
    basisCount E ↥(redFinField p E U) = basisCount ℚ ↥U := by
  classical
  exact (finrank_extendFieldSub_eq (ZMod.castHom (dvd_refl p) E) (redFin p U)).trans
    (finrank_redFin_eq p U)

theorem redFinField_doubleLevelSub (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p]
    {m : ℕ} {ι : Type} (U : Submodule ℚ (LevelVec ℚ m ι)) :
    redFinField p E (doubleLevelSub U) = doubleLevelSub (redFinField p E U) := by
  unfold redFinField
  rw [redFin_doubleLevelSub, extendFieldSub_doubleLevelSub]

theorem redFinField_coordSub (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p]
    {α : Type} [Fintype α] (A : Set α) :
    redFinField p E (coordSub ℚ A) = coordSub E A := by
  unfold redFinField
  rw [redFin_coordSub, extendFieldSub_coordSub]

theorem redFinField_coordSub_sup (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p]
    {α : Type} [Fintype α] (A B : Set α) :
    redFinField p E (coordSub ℚ A ⊔ coordSub ℚ B) =
      redFinField p E (coordSub ℚ A) ⊔ redFinField p E (coordSub ℚ B) := by
  rw [coordSub_sup ℚ A B, redFinField_coordSub p E (A ∪ B),
      redFinField_coordSub p E A, redFinField_coordSub p E B, coordSub_sup E A B]

/-- **Characteristic-`p` Dyadic Residue Reduction Functor `redDyadicField p E`**
    (`DyadicSub ℚ ι →o DyadicSub E ι`, `[PATCH-2B]`). -/
noncomputable def redDyadicField (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p]
    {ι : Type} :
    DyadicSub ℚ ι →o DyadicSub E ι :=
  (extendDyadicSub (ZMod.castHom (dvd_refl p) E)).comp (redDyadic p)

lemma redDyadicField_apply (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p]
    {ι : Type} (S : DyadicSub ℚ ι) :
    redDyadicField p E S = extendDyadicSub (ZMod.castHom (dvd_refl p) E) (redDyadic p S) :=
  rfl

theorem redDyadicField_cylSub (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p]
    {ι : Type} (S : DyadicSub ℚ ι) {m : ℕ} (U : Submodule ℚ (LevelVec ℚ m ι))
    (hSU : S.1 = cylSub m U) :
    (redDyadicField p E S).1 = cylSub m (redFinField p E U) :=
  extendDyadicSub_cylSub (ZMod.castHom (dvd_refl p) E) (redDyadic p S) (redFin p U)
    (redDyadic_cylSub p S U hSU)

@[simp]
theorem redDyadicField_bot (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p] (ι : Type) :
    redDyadicField p E (⊥ : DyadicSub ℚ ι) = ⊥ := by
  simp [redDyadicField]

@[simp]
theorem redDyadicField_top (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p]
    (ι : Type) [Fintype ι] :
    redDyadicField p E (⊤ : DyadicSub ℚ ι) = ⊤ := by
  simp [redDyadicField]

theorem rk_redDyadicField (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p]
    {ι : Type} [Fintype ι] (S : DyadicSub ℚ ι) :
    dyadicRank (redDyadicField p E S) = dyadicRank S :=
  (rk_extendDyadicSub (ZMod.castHom (dvd_refl p) E) (redDyadic p S)).trans (rk_redDyadic p S)

@[simp]
theorem redDyadicField_msbDyadicStepSub (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p]
    (m k : ℕ) :
    redDyadicField p E (msbDyadicStepSub ℚ m k) = msbDyadicStepSub E m k := by
  simp [redDyadicField]

end IntegralSaturationResidueBridge

/-!
## Section 3 (`CG3`): Unified `CompletedShtarkiGeometry` (`P/M50916` & `P/M32461` Assembly)
-/

section UnifiedCompletedShtarkiGeometry

def cantorMatLin {K : Type} [CommRing K] {ι κ : Type} [Fintype ι]
    (t : Matrix κ ι K) : CantorVec K ι →ₗ[K] CantorVec K κ where
  toFun f x := ∑ i, t x.1 i * f (i, x.2)
  map_add' f g := by ext x; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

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
  left_inv z := by apply Subtype.ext; ext ⟨i | k, p⟩ <;> rfl
  right_inv _ := by apply Prod.ext <;> apply Subtype.ext <;> rfl

def dyadicDirectSum {K : Type} [Field K] {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : DyadicSub K ι) (T : DyadicSub K κ) : DyadicSub K (ι ⊕ κ) :=
  ⟨cantorDirectSum S.1 T.1, by
    rcases S.2 with ⟨m, U, hU⟩
    rcases T.2 with ⟨n, V, hV⟩
    obtain ⟨N, U', V', hU', _, hV', _⟩ := align_cylSub_levels U V
    exact ⟨N, levelDirectSum U' V', by rw [hU, hV, ← hU', ← hV', cantorDirectSum_cylSub]⟩⟩

def dyadicMap {K : Type} [Field K] {ι κ : Type} [Fintype ι]
    (t : Matrix κ ι K) (S : DyadicSub K ι) : DyadicSub K κ :=
  ⟨S.1.map (cantorMatLin t), by
    rcases S.2 with ⟨m, U, hU⟩
    exact ⟨m, U.map (levelMatLin m t), by rw [hU, cylSub_map_cantorMatLin]⟩⟩

def dyadicComap {K : Type} [Field K] {ι κ : Type} [Fintype ι]
    (t : Matrix κ ι K) (T : DyadicSub K κ) : DyadicSub K ι :=
  ⟨T.1.comap (cantorMatLin t), by
    rcases T.2 with ⟨m, V, hV⟩
    exact ⟨m, V.comap (levelMatLin m t), by rw [hV, cylSub_comap_cantorMatLin]⟩⟩

def dyadicKer {K : Type} [Field K] {ι κ : Type} [Fintype ι]
    (t : Matrix κ ι K) (S : DyadicSub K ι) : DyadicSub K ι :=
  S ⊓ dyadicComap t ⊥

lemma rk_dyadicDirectSum {K : Type} [Field K] {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : DyadicSub K ι) (T : DyadicSub K κ) :
    dyadicRank (dyadicDirectSum S T) = dyadicRank S + dyadicRank T := by
  rcases S.2 with ⟨m, U, hU⟩
  rcases T.2 with ⟨n, V, hV⟩
  obtain ⟨N, U', V', hU', _, hV', _⟩ := align_cylSub_levels U V
  have hSU' : S.1 = cylSub N U' := hU.trans hU'.symm
  have hTV' : T.1 = cylSub N V' := hV.trans hV'.symm
  have hds : (dyadicDirectSum S T).1 = cylSub N (levelDirectSum U' V') := by
    show cantorDirectSum S.1 T.1 = _
    rw [hSU', hTV', cantorDirectSum_cylSub]
  rw [dyadicRank_eq_levelRank (dyadicDirectSum S T) (levelDirectSum U' V') hds,
      dyadicRank_eq_levelRank S U' hSU',
      dyadicRank_eq_levelRank T V' hTV']
  unfold levelRank
  have hfin : basisCount K ↥(levelDirectSum U' V') =
      basisCount K ↥U' + basisCount K ↥V' := by
    rw [basisCount_map (levelDirectSumEquiv U' V'), finrank_prod_pi U' V']
  rw [hfin, Nat.cast_add, add_div]

lemma rkDist_dyadicDirectSum {K : Type} [Field K] {ι κ : Type} [Fintype ι] [Fintype κ]
    (S₁ T₁ : DyadicSub K ι) (S₂ T₂ : DyadicSub K κ) :
    rkDist (dyadicDirectSum S₁ S₂) (dyadicDirectSum T₁ T₂) =
      rkDist S₁ T₁ + rkDist S₂ T₂ := by
  have hinf : dyadicDirectSum S₁ S₂ ⊓ dyadicDirectSum T₁ T₂ =
      dyadicDirectSum (S₁ ⊓ T₁) (S₂ ⊓ T₂) := by
    apply Subtype.ext
    change (S₁.1.comap (cantorInlLin K ι κ) ⊓ S₂.1.comap (cantorInrLin K ι κ)) ⊓
        (T₁.1.comap (cantorInlLin K ι κ) ⊓ T₂.1.comap (cantorInrLin K ι κ)) =
      (S₁.1 ⊓ T₁.1).comap (cantorInlLin K ι κ) ⊓ (S₂.1 ⊓ T₂.1).comap (cantorInrLin K ι κ)
    ext z
    simp only [Submodule.mem_inf, Submodule.mem_comap]
    tauto
  have hsup : dyadicDirectSum S₁ S₂ ⊔ dyadicDirectSum T₁ T₂ =
      dyadicDirectSum (S₁ ⊔ T₁) (S₂ ⊔ T₂) := by
    apply Subtype.ext
    change cantorDirectSum S₁.1 S₂.1 ⊔ cantorDirectSum T₁.1 T₂.1 =
      cantorDirectSum (S₁.1 ⊔ T₁.1) (S₂.1 ⊔ T₂.1)
    apply le_antisymm
    · exact sup_le
        (fun z ⟨hz1, hz2⟩ =>
          ⟨(le_sup_left : S₁.1 ≤ S₁.1 ⊔ T₁.1) hz1, (le_sup_left : S₂.1 ≤ S₂.1 ⊔ T₂.1) hz2⟩)
        (fun z ⟨hz1, hz2⟩ =>
          ⟨(le_sup_right : T₁.1 ≤ S₁.1 ⊔ T₁.1) hz1, (le_sup_right : T₂.1 ≤ S₂.1 ⊔ T₂.1) hz2⟩)
    · rintro z ⟨hz1, hz2⟩
      obtain ⟨u₁, hu₁, v₁, hv₁, huv₁⟩ := Submodule.mem_sup.1 hz1
      obtain ⟨u₂, hu₂, v₂, hv₂, huv₂⟩ := Submodule.mem_sup.1 hz2
      let zU : CantorVec K (ι ⊕ κ) := fun x =>
        match x.1 with
        | Sum.inl i => u₁ (i, x.2)
        | Sum.inr k => u₂ (k, x.2)
      let zV : CantorVec K (ι ⊕ κ) := fun x =>
        match x.1 with
        | Sum.inl i => v₁ (i, x.2)
        | Sum.inr k => v₂ (k, x.2)
      refine Submodule.mem_sup.2 ⟨zU, ⟨hu₁, hu₂⟩, zV, ⟨hv₁, hv₂⟩, ?_⟩
      ext ⟨i | k, ω⟩
      · exact congrFun huv₁ (i, ω)
      · exact congrFun huv₂ (k, ω)
  unfold rkDist
  change dyadicRank (dyadicDirectSum S₁ S₂ ⊔ dyadicDirectSum T₁ T₂) -
      dyadicRank (dyadicDirectSum S₁ S₂ ⊓ dyadicDirectSum T₁ T₂) =
    (dyadicRank (S₁ ⊔ T₁) - dyadicRank (S₁ ⊓ T₁)) +
    (dyadicRank (S₂ ⊔ T₂) - dyadicRank (S₂ ⊓ T₂))
  rw [hsup, hinf, rk_dyadicDirectSum, rk_dyadicDirectSum]
  ring

/-- Zorn-free finite-coordinate adjoint relative-dimension identity:
    `finrank A - finrank (A ⊓ B.comap f) = finrank (A.map f) - finrank (A.map f ⊓ B)`. -/
lemma finrank_sub_inf_comap_eq {K : Type} [Field K] {α β : Type}
    [Fintype α] [Fintype β]
    (f : (α → K) →ₗ[K] (β → K)) (A : Submodule K (α → K)) (B : Submodule K (β → K)) :
    (basisCount K ↥A : ℝ) - (basisCount K ↥(A ⊓ B.comap f) : ℝ) =
      (basisCount K ↥(A.map f) : ℝ) - (basisCount K ↥(A.map f ⊓ B) : ℝ) := by
  let h : ↥A →ₗ[K] ((β → K) ⧸ B) := B.mkQ.comp (f.comp A.subtype)
  let h' : ↥(A.map f) →ₗ[K] ((β → K) ⧸ B) := B.mkQ.comp (A.map f).subtype
  have hrange : LinearMap.range h = LinearMap.range h' := by
    ext q
    simp only [h, h', LinearMap.mem_range, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, Subtype.exists, Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  let eKer : ↥(LinearMap.ker h) ≃ₗ[K] ↥(A ⊓ B.comap f) :=
    { toFun := fun x =>
        ⟨x.1.1, Submodule.mem_inf.2 ⟨x.1.2,
          Submodule.mem_comap.2 ((Submodule.Quotient.mk_eq_zero B).1 (LinearMap.mem_ker.1 x.2))⟩⟩
      invFun := fun y =>
        ⟨⟨y.1, (Submodule.mem_inf.1 y.2).1⟩,
          LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero B).2
            (Submodule.mem_comap.1 (Submodule.mem_inf.1 y.2).2))⟩
      map_add' := fun _ _ => by apply Subtype.ext; rfl
      map_smul' := fun _ _ => by apply Subtype.ext; rfl
      left_inv := fun _ => by apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := fun _ => by apply Subtype.ext; rfl }
  let eKer' : ↥(LinearMap.ker h') ≃ₗ[K] ↥(A.map f ⊓ B) :=
    { toFun := fun x =>
        ⟨x.1.1, Submodule.mem_inf.2 ⟨x.1.2,
          (Submodule.Quotient.mk_eq_zero B).1 (LinearMap.mem_ker.1 x.2)⟩⟩
      invFun := fun y =>
        ⟨⟨y.1, (Submodule.mem_inf.1 y.2).1⟩,
          LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero B).2 (Submodule.mem_inf.1 y.2).2)⟩
      map_add' := fun _ _ => by apply Subtype.ext; rfl
      map_smul' := fun _ _ => by apply Subtype.ext; rfl
      left_inv := fun _ => by apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := fun _ => by apply Subtype.ext; rfl }
  have hrn1 : (basisCount K ↥(LinearMap.range h) : ℝ) +
      (basisCount K ↥(A ⊓ B.comap f) : ℝ) = (basisCount K ↥A : ℝ) := by
    have hc := basisCount_map eKer
    rw [← hc]
    exact_mod_cast finrank_range_add_finrank_ker_pi A h
  have hrn2 : (basisCount K ↥(LinearMap.range h') : ℝ) +
      (basisCount K ↥(A.map f ⊓ B) : ℝ) = (basisCount K ↥(A.map f) : ℝ) := by
    have hc := basisCount_map eKer'
    rw [← hc]
    exact_mod_cast finrank_range_add_finrank_ker_pi (A.map f) h'
  rw [hrange] at hrn1
  linarith

/-- **Adjoint Relative-Rank Identity (`P/M51352.v817723`):**
    `rkRel (dyadicMap t A) B = rkRel A (dyadicComap t B)`. -/
theorem rkRel_dyadicMap_eq_rkRel_dyadicComap {K : Type} [Field K] {ι κ : Type}
    [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (A : DyadicSub K ι) (B : DyadicSub K κ) :
    rkRel (dyadicMap t A) B = rkRel A (dyadicComap t B) := by
  rcases A.2 with ⟨m, U, hU⟩
  rcases B.2 with ⟨n, V, hV⟩
  obtain ⟨N, U', V', hU', _, hV', _⟩ := align_cylSub_levels U V
  have hAU : A.1 = cylSub N U' := hU.trans hU'.symm
  have hBV : B.1 = cylSub N V' := hV.trans hV'.symm
  let f := levelMatLin N t
  have hmap : (dyadicMap t A).1 = cylSub N (U'.map f) := by
    show A.1.map (cantorMatLin t) = _
    rw [hAU, cylSub_map_cantorMatLin]
  have hcomap_inf : (A ⊓ dyadicComap t B).1 = cylSub N (U' ⊓ V'.comap f) := by
    show A.1 ⊓ B.1.comap (cantorMatLin t) = _
    rw [hAU, hBV, cylSub_comap_cantorMatLin, cylSub_inf]
  have hmap_inf : (dyadicMap t A ⊓ B).1 = cylSub N (U'.map f ⊓ V') := by
    show A.1.map (cantorMatLin t) ⊓ B.1 = _
    rw [hAU, hBV, cylSub_map_cantorMatLin, cylSub_inf]
  unfold rkRel
  change dyadicRank (dyadicMap t A) - dyadicRank (dyadicMap t A ⊓ B) =
    dyadicRank A - dyadicRank (A ⊓ dyadicComap t B)
  rw [dyadicRank_eq_levelRank (dyadicMap t A) (U'.map f) hmap,
      dyadicRank_eq_levelRank (dyadicMap t A ⊓ B) (U'.map f ⊓ V') hmap_inf,
      dyadicRank_eq_levelRank A U' hAU,
      dyadicRank_eq_levelRank (A ⊓ dyadicComap t B) (U' ⊓ V'.comap f) hcomap_inf]
  unfold levelRank
  rw [← sub_div, ← sub_div, finrank_sub_inf_comap_eq f U' V']

lemma rk_dyadicMap_add_ker {K : Type} [Field K] {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (A : DyadicSub K ι) :
    dyadicRank (dyadicMap t A) + dyadicRank (dyadicKer t A) = dyadicRank A := by
  have h := rkRel_dyadicMap_eq_rkRel_dyadicComap t A ⊥
  unfold rkRel at h
  change dyadicRank (dyadicMap t A) - dyadicRank (dyadicMap t A ⊓ ⊥) =
    dyadicRank A - dyadicRank (dyadicKer t A) at h
  rw [inf_bot_eq, dyadicRank_bot, sub_zero] at h
  linarith

theorem rkDist_dyadicMap_le {K : Type} [Field K] {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (A₁ A₂ : DyadicSub K ι) :
    rkDist (dyadicMap t A₁) (dyadicMap t A₂) ≤ rkDist A₁ A₂ := by
  have hrel : ∀ X Y : DyadicSub K ι, rkRel (dyadicMap t X) (dyadicMap t Y) ≤ rkRel X Y := by
    intro X Y
    rw [rkRel_dyadicMap_eq_rkRel_dyadicComap]
    have hle : Y ≤ dyadicComap t (dyadicMap t Y) := Submodule.le_comap_map _ _
    exact rkRel_anti_right X hle
  rw [rkDist_eq_rkRel_add, rkDist_eq_rkRel_add]
  linarith [hrel A₁ A₂, hrel A₂ A₁]

theorem rkDist_dyadicComap_le {K : Type} [Field K] {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (B₁ B₂ : DyadicSub K κ) :
    rkDist (dyadicComap t B₁) (dyadicComap t B₂) ≤ rkDist B₁ B₂ := by
  have hrel : ∀ X Y : DyadicSub K κ, rkRel (dyadicComap t X) (dyadicComap t Y) ≤ rkRel X Y := by
    intro X Y
    rw [← rkRel_dyadicMap_eq_rkRel_dyadicComap]
    have hle : dyadicMap t (dyadicComap t X) ≤ X := Submodule.map_comap_le _ _
    exact rkRel_mono_left hle Y
  rw [rkDist_eq_rkRel_add, rkDist_eq_rkRel_add]
  linarith [hrel B₁ B₂, hrel B₂ B₁]

/-- Functoriality of `redDyadic p` under `dyadicDirectSum` (`P/M48605.w099784`). -/
theorem redDyadic_directSum (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : DyadicSub ℚ ι) (T : DyadicSub ℚ κ) :
    redDyadic p (dyadicDirectSum S T) =
      dyadicDirectSum (redDyadic p S) (redDyadic p T) := by
  rcases S.2 with ⟨m, U, hU⟩
  rcases T.2 with ⟨n, V, hV⟩
  obtain ⟨N, U', V', hU', _, hV', _⟩ := align_cylSub_levels U V
  have hSU' : S.1 = cylSub N U' := hU.trans hU'.symm
  have hTV' : T.1 = cylSub N V' := hV.trans hV'.symm
  have hds : (dyadicDirectSum S T).1 = cylSub N (levelDirectSum U' V') := by
    show cantorDirectSum S.1 T.1 = _
    rw [hSU', hTV', cantorDirectSum_cylSub]
  apply Subtype.ext
  rw [redDyadic_cylSub p (dyadicDirectSum S T) (levelDirectSum U' V') hds]
  change cylSub N (redFin p (levelDirectSum U' V')) =
    cantorDirectSum (redDyadic p S).1 (redDyadic p T).1
  rw [redDyadic_cylSub p S U' hSU', redDyadic_cylSub p T V' hTV', cantorDirectSum_cylSub]
  congr 1
  ext w
  constructor
  · rintro ⟨v, ⟨hvU, hvV⟩, rfl⟩
    exact ⟨⟨fun x => v (Sum.inl x.1, x.2), hvU, rfl⟩,
           ⟨fun x => v (Sum.inr x.1, x.2), hvV, rfl⟩⟩
  · rintro ⟨⟨v₁, hv₁, hw₁⟩, ⟨v₂, hv₂, hw₂⟩⟩
    let v : LevelVec ℤ N (ι ⊕ κ) := fun x =>
      match x.1 with
      | Sum.inl i => v₁ (i, x.2)
      | Sum.inr k => v₂ (k, x.2)
    refine ⟨v, ⟨hv₁, hv₂⟩, ?_⟩
    ext ⟨i | k, r⟩
    · exact congrFun hw₁ (i, r)
    · exact congrFun hw₂ (k, r)

/-- Functoriality of `redDyadic p` under integral matrix pushforward (`P/M48605.w738573`). -/
theorem redDyadic_map_le (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι]
    (t : Matrix κ ι ℤ) (S : DyadicSub ℚ ι) :
    dyadicMap (t.map Int.cast) (redDyadic p S) ≤
      redDyadic p (dyadicMap (t.map Int.cast) S) := by
  rcases S.2 with ⟨m, U, hU⟩
  have hmap_Q : (dyadicMap (t.map Int.cast) S).1 =
      cylSub m (U.map (levelMatLin m (t.map (Int.cast : ℤ → ℚ)))) := by
    show S.1.map _ = _
    rw [hU, cylSub_map_cantorMatLin]
  change (redDyadic p S).1.map (cantorMatLin (t.map (Int.cast : ℤ → ZMod p))) ≤
    (redDyadic p (dyadicMap (t.map Int.cast) S)).1
  rw [redDyadic_cylSub p S U hU, cylSub_map_cantorMatLin,
      redDyadic_cylSub p (dyadicMap (t.map Int.cast) S) _ hmap_Q]
  refine (cylSub_le_iff _ _).2 ?_
  exact redFin_map_intertwine p
    (levelMatLin m t)
    (levelMatLin m (t.map (Int.cast : ℤ → ℚ)))
    (levelMatLin m (t.map (Int.cast : ℤ → ZMod p)))
    (fun v => by ext x; simp [intToRatLin, levelMatLin])
    (fun v => by ext x; simp [intToZModLin, levelMatLin])
    U

/-!
### 1-Lipschitz Cauchy Lifts, `completedContinuousModule K`, `redCompleted p`, & `CompletedShtarkiGeometry`
-/

section CauchyLipschitzLifts

lemma isRkCauchy_comp_nonexpansive {L₁ L₂ : Type*}
    [ModularRankedLattice L₁] [ModularRankedLattice L₂]
    (f : L₁ → L₂) (hf : ∀ a b : L₁, rkDist (f a) (f b) ≤ rkDist a b)
    {A : ℕ → L₁} (hA : IsRkCauchy A) :
    IsRkCauchy (fun n => f (A n)) := by
  intro ε hε
  obtain ⟨N, hN⟩ := hA ε hε
  exact ⟨N, fun m hm n hn => (hf (A m) (A n)).trans_lt (hN m hm n hn)⟩

def rkCauchyMap1 {L₁ L₂ : Type*}
    [ModularRankedLattice L₁] [ModularRankedLattice L₂]
    (f : L₁ → L₂) (hf : ∀ a b : L₁, rkDist (f a) (f b) ≤ rkDist a b)
    (A : RkCauchySeq L₁) : RkCauchySeq L₂ :=
  ⟨fun n => f (A.1 n), isRkCauchy_comp_nonexpansive f hf A.2⟩

/-- Lift any 1-Lipschitz map `f : L₁ → L₂` between modular ranked lattices to their rank-metric
    Cauchy completions `CompletedRankLattice L₁ → CompletedRankLattice L₂`. -/
def liftNonexpansive1 {L₁ L₂ : Type*}
    [ModularRankedLattice L₁] [ModularRankedLattice L₂]
    (f : L₁ → L₂) (hf : ∀ a b : L₁, rkDist (f a) (f b) ≤ rkDist a b) :
    CompletedRankLattice L₁ → CompletedRankLattice L₂ :=
  Quotient.lift (fun A => mkCompleted (rkCauchyMap1 f hf A)) fun A B hAB =>
    completed_sound <|
      squeeze_zero (fun _ => rkDist_nonneg _ _) (fun n => hf (A.1 n) (B.1 n)) hAB

@[simp]
lemma liftNonexpansive1_embed {L₁ L₂ : Type*}
    [ModularRankedLattice L₁] [ModularRankedLattice L₂]
    (f : L₁ → L₂) (hf : ∀ a b : L₁, rkDist (f a) (f b) ≤ rkDist a b) (a : L₁) :
    liftNonexpansive1 f hf (embedCompleted a) = embedCompleted (f a) :=
  rfl

lemma liftNonexpansive1_mono {L₁ L₂ : Type*}
    [ModularRankedLattice L₁] [ModularRankedLattice L₂]
    (f : L₁ → L₂) (hf : ∀ a b : L₁, rkDist (f a) (f b) ≤ rkDist a b)
    (hmono : Monotone f) :
    Monotone (liftNonexpansive1 f hf) := by
  intro x y hxy
  let A := Quotient.out x
  let B := Quotient.out y
  have hAx : mkCompleted A = x := completed_out_eq x
  have hBy : mkCompleted B = y := completed_out_eq y
  let A' : RkCauchySeq L₁ := rkCauchyInf A B
  have hA'x : mkCompleted A' = x := by
    change mkCompleted A ⊓ mkCompleted B = x
    rw [hAx, hBy]
    exact hxy
  rw [← hA'x, ← hBy, completed_le_iff_inf_eq]
  change mkCompleted (rkCauchyInf (rkCauchyMap1 f hf A') (rkCauchyMap1 f hf B)) =
    mkCompleted (rkCauchyMap1 f hf A')
  apply completed_sound
  have heq : rkCauchyInf (rkCauchyMap1 f hf A') (rkCauchyMap1 f hf B) =
      rkCauchyMap1 f hf A' :=
    Subtype.ext (funext fun _ => inf_eq_left.2 (hmono inf_le_right))
  rw [heq]
  exact rkEquiv_refl _

lemma rkDist_liftNonexpansive1_le {L₁ L₂ : Type*}
    [ModularRankedLattice L₁] [ModularRankedLattice L₂]
    (f : L₁ → L₂) (hf : ∀ a b : L₁, rkDist (f a) (f b) ≤ rkDist a b)
    (x y : CompletedRankLattice L₁) :
    rkDist (liftNonexpansive1 f hf x) (liftNonexpansive1 f hf y) ≤ rkDist x y := by
  rcases exists_mkCompleted x with ⟨A, rfl⟩
  rcases exists_mkCompleted y with ⟨B, rfl⟩
  have ht1 : Tendsto (fun n => rkDist (f (A.1 n)) (f (B.1 n))) atTop
      (𝓝 (rkDist (liftNonexpansive1 f hf (mkCompleted A))
        (liftNonexpansive1 f hf (mkCompleted B)))) :=
    tendsto_rkDist_completed (rkCauchyMap1 f hf A) (rkCauchyMap1 f hf B)
  have ht2 : Tendsto (fun n => rkDist (A.1 n) (B.1 n)) atTop
      (𝓝 (rkDist (mkCompleted A) (mkCompleted B))) :=
    tendsto_rkDist_completed A B
  exact le_of_tendsto_of_tendsto' ht1 ht2 fun n => hf (A.1 n) (B.1 n)

lemma completed_le_iff_rkRel_eq_zero {L : Type*} [ModularRankedLattice L]
    (x y : CompletedRankLattice L) : x ≤ y ↔ rkRel x y = 0 := by
  constructor
  · intro h
    exact rkRel_of_le h
  · intro h0
    unfold rkRel at h0
    rw [rk_completed_eq, rk_completed_eq] at h0
    have hrk : rkHat x ≤ rkHat (x ⊓ y) := (sub_eq_zero.1 h0).le
    rw [completed_le_iff_inf_eq]
    exact completed_eq_of_le_of_rkHat_ge inf_le_left hrk

lemma tendsto_rkRel_completed {L : Type*} [ModularRankedLattice L] (A B : RkCauchySeq L) :
    Tendsto (fun n => rkRel (A.1 n) (B.1 n)) atTop
      (𝓝 (rkRel (mkCompleted A) (mkCompleted B))) := by
  change Tendsto (fun n => ModularRankedLattice.rk (A.1 n) -
    ModularRankedLattice.rk (A.1 n ⊓ B.1 n)) atTop
    (𝓝 (rkHat (mkCompleted A) - rkHat (mkCompleted A ⊓ mkCompleted B)))
  exact (tendsto_rk_rkHat A).sub (tendsto_rk_rkHat (rkCauchyInf A B))

end CauchyLipschitzLifts

/-- Completed subspace lattice `CompletedSub K ι := CompletedRankLattice (DyadicSub K ι)`. -/
abbrev CompletedSub (K : Type) [Field K] (ι : Type) [Fintype ι] : Type :=
  CompletedRankLattice (DyadicSub K ι)

def rkCauchyDirectSum {K : Type} [Field K] {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : RkCauchySeq (DyadicSub K ι)) (B : RkCauchySeq (DyadicSub K κ)) :
    RkCauchySeq (DyadicSub K (ι ⊕ κ)) :=
  ⟨fun n => dyadicDirectSum (A.1 n) (B.1 n), by
    intro ε hε
    obtain ⟨NA, hNA⟩ := A.2 (ε / 2) (half_pos hε)
    obtain ⟨NB, hNB⟩ := B.2 (ε / 2) (half_pos hε)
    refine ⟨max NA NB, fun m hm n hn => ?_⟩
    rw [rkDist_dyadicDirectSum]
    have h1 := hNA m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
    have h2 := hNB m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
    linarith⟩

/-- Completed direct sum `CompletedSub K ι → CompletedSub K κ → CompletedSub K (ι ⊕ κ)`. -/
noncomputable def completedDirectSum {K : Type} [Field K] {ι κ : Type} [Fintype ι] [Fintype κ] :
    CompletedSub K ι → CompletedSub K κ → CompletedSub K (ι ⊕ κ) :=
  Quotient.lift₂ (fun A B => mkCompleted (rkCauchyDirectSum A B)) fun A B A' B' hA hB =>
    completed_sound <| by
      have hsum : Tendsto (fun n => rkDist (A.1 n) (A'.1 n) + rkDist (B.1 n) (B'.1 n))
          atTop (𝓝 0) := by
        simpa using hA.add hB
      refine squeeze_zero (fun _ => rkDist_nonneg _ _) (fun n => ?_) hsum
      exact (rkDist_dyadicDirectSum (A.1 n) (A'.1 n) (B.1 n) (B'.1 n)).le

/-- Completed matrix pushforward `completedMap t : CompletedSub K ι → CompletedSub K κ`. -/
noncomputable def completedMap {K : Type} [Field K] {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) : CompletedSub K ι → CompletedSub K κ :=
  liftNonexpansive1 (dyadicMap t) (rkDist_dyadicMap_le t)

/-- Completed matrix pullback `completedComap t : CompletedSub K κ → CompletedSub K ι`. -/
noncomputable def completedComap {K : Type} [Field K] {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) : CompletedSub K κ → CompletedSub K ι :=
  liftNonexpansive1 (dyadicComap t) (rkDist_dyadicComap_le t)

/-- Completed kernel intersection `completedKer t X := X ⊓ completedComap t ⊥`. -/
noncomputable def completedKer {K : Type} [Field K] {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι K) (X : CompletedSub K ι) : CompletedSub K ι :=
  X ⊓ completedComap t ⊥

theorem rkHat_completedDirectSum {K : Type} [Field K] {ι κ : Type} [Fintype ι] [Fintype κ]
    (X : CompletedSub K ι) (Y : CompletedSub K κ) :
    rkHat (completedDirectSum X Y) = rkHat X + rkHat Y := by
  rcases exists_mkCompleted X with ⟨A, rfl⟩
  rcases exists_mkCompleted Y with ⟨B, rfl⟩
  have h1 := tendsto_rk_rkHat (rkCauchyDirectSum A B)
  have h2 := (tendsto_rk_rkHat A).add (tendsto_rk_rkHat B)
  change Tendsto (fun n => dyadicRank (dyadicDirectSum (A.1 n) (B.1 n))) atTop _ at h1
  change Tendsto (fun n => dyadicRank (A.1 n) + dyadicRank (B.1 n)) atTop _ at h2
  have heq : (fun n => dyadicRank (dyadicDirectSum (A.1 n) (B.1 n))) =
      (fun n => dyadicRank (A.1 n) + dyadicRank (B.1 n)) :=
    funext fun n => rk_dyadicDirectSum (A.1 n) (B.1 n)
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- **Completed Adjoint Relative-Rank Identity**:
    `rkRel (completedMap t X) Y = rkRel X (completedComap t Y)`. -/
theorem rkRel_completedMap_eq_rkRel_completedComap {K : Type} [Field K] {ι κ : Type}
    [Fintype ι] [Fintype κ] (t : Matrix κ ι K)
    (X : CompletedSub K ι) (Y : CompletedSub K κ) :
    rkRel (completedMap t X) Y = rkRel X (completedComap t Y) := by
  rcases exists_mkCompleted X with ⟨A, rfl⟩
  rcases exists_mkCompleted Y with ⟨B, rfl⟩
  have h1 := tendsto_rkRel_completed (rkCauchyMap1 (dyadicMap t) (rkDist_dyadicMap_le t) A) B
  have h2 := tendsto_rkRel_completed A (rkCauchyMap1 (dyadicComap t) (rkDist_dyadicComap_le t) B)
  change Tendsto (fun n => rkRel (dyadicMap t (A.1 n)) (B.1 n)) atTop _ at h1
  change Tendsto (fun n => rkRel (A.1 n) (dyadicComap t (B.1 n))) atTop _ at h2
  have heq : (fun n => rkRel (dyadicMap t (A.1 n)) (B.1 n)) =
      (fun n => rkRel (A.1 n) (dyadicComap t (B.1 n))) :=
    funext fun n => rkRel_dyadicMap_eq_rkRel_dyadicComap t (A.1 n) (B.1 n)
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- **Completed Galois Adjunction**: `completedMap t X ≤ Y ↔ X ≤ completedComap t Y`. -/
theorem completedMap_le_iff_le_completedComap {K : Type} [Field K] {ι κ : Type}
    [Fintype ι] [Fintype κ] (t : Matrix κ ι K)
    (X : CompletedSub K ι) (Y : CompletedSub K κ) :
    completedMap t X ≤ Y ↔ X ≤ completedComap t Y := by
  rw [completed_le_iff_rkRel_eq_zero, completed_le_iff_rkRel_eq_zero,
      rkRel_completedMap_eq_rkRel_completedComap]

/-- **Completed Continuous Rank-Nullity Theorem** (`P/M96269.w361357`):
    `rkHat (completedMap t X) + rkHat (completedKer t X) = rkHat X`. -/
theorem rkHat_completed_rank_nullity {K : Type} [Field K] {ι κ : Type}
    [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (X : CompletedSub K ι) :
    rkHat (completedMap t X) + rkHat (completedKer t X) = rkHat X := by
  have h := rkRel_completedMap_eq_rkRel_completedComap t X ⊥
  unfold rkRel at h
  rw [rk_completed_eq, rk_completed_eq, rk_completed_eq, rk_completed_eq] at h
  have hbot : rkHat (completedMap t X ⊓ (⊥ : CompletedSub K κ)) = 0 :=
    (congrArg rkHat (inf_bot_eq (completedMap t X))).trans rkHat_bot
  have h' : rkHat (completedMap t X) - 0 = rkHat X - rkHat (completedKer t X) := hbot ▸ h
  linarith

/-- **Full Rank-Metric Completed Continuous-Dimension Module** (`P/M96269.w322504 K`):
    Upgrades `dyadicContinuousModule K` over every `Field K` so that in addition to all 16
    continuous-module axioms, `rk` is **`StrictMono`**, every fiber is a **`CompleteSpace`
    `MetricSpace`** and **`IsModularLattice`** with monotone/antitone LUB/GLB completeness,
    and `Unit` realizes the **entire closed interval `[0, 1]`**! -/
structure CompletedContinuousModule (K : Type) [Field K] where
  Sub : ∀ (ι : Type) [Fintype ι], Type
  [instLattice : ∀ (ι : Type) [Fintype ι], Lattice (Sub ι)]
  [instBoundedOrder : ∀ (ι : Type) [Fintype ι], BoundedOrder (Sub ι)]
  [instModular : ∀ (ι : Type) [Fintype ι], IsModularLattice (Sub ι)]
  [instMetric : ∀ (ι : Type) [Fintype ι], MetricSpace (Sub ι)]
  [instComplete : ∀ (ι : Type) [Fintype ι], CompleteSpace (Sub ι)]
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
  rk_strictMono : ∀ {ι : Type} [Fintype ι], StrictMono (rk (ι := ι))
  rk_modular : ∀ {ι : Type} [Fintype ι] (S T : Sub ι),
    rk (S ⊔ T) + rk (S ⊓ T) = rk S + rk T
  rk_directSum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : Sub ι) (T : Sub κ),
    rk (directSum S T) = rk S + rk T
  rk_rank_nullity : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (S : Sub ι),
    rk (map t S) + rk (ker t S) = rk S
  dist_eq_rk : ∀ {ι : Type} [Fintype ι] (S T : Sub ι),
    dist S T = rk (S ⊔ T) - rk (S ⊓ T)
  monotone_lub : ∀ {ι : Type} [Fintype ι] (x : ℕ → Sub ι), Monotone x →
    ∃ b : Sub ι, IsLUB (Set.range x) b ∧ Tendsto (fun n => rk (x n)) atTop (𝓝 (rk b))
  antitone_glb : ∀ {ι : Type} [Fintype ι] (x : ℕ → Sub ι), Antitone x →
    ∃ b : Sub ι, IsGLB (Set.range x) b ∧ Tendsto (fun n => rk (x n)) atTop (𝓝 (rk b))
  unit_spectrum_eq_Icc : Set.range (rk (ι := Unit)) = Set.Icc 0 1

attribute [instance] CompletedContinuousModule.instLattice
  CompletedContinuousModule.instBoundedOrder
  CompletedContinuousModule.instModular
  CompletedContinuousModule.instMetric
  CompletedContinuousModule.instComplete

/-- Constructive ultrafilter-free habitation of `CompletedContinuousModule K` over **every**
    `Field K` (`ℚ`, `ZMod p`, `AlgebraicClosure (ZMod p)`). -/
noncomputable def completedContinuousModule (K : Type) [Field K] :
    CompletedContinuousModule K where
  Sub ι _ := CompletedSub K ι
  directSum := completedDirectSum
  map := completedMap
  comap := completedComap
  ker := completedKer
  map_le_iff_le_comap := completedMap_le_iff_le_completedComap
  ker_eq _ _ := rfl
  rk := rkHat
  rk_nonneg S := rk_nonneg S
  rk_bot := rkHat_bot
  rk_unit_top := by
    rw [rkHat_top, rk_dyadic_eq]
    simpa using dyadicRank_top (K := K) Unit
  rk_strictMono {_ _} := rkHat_strictMono
  rk_modular := rkHat_modular
  rk_directSum := rkHat_completedDirectSum
  rk_rank_nullity := rkHat_completed_rank_nullity
  dist_eq_rk _ _ := rfl
  monotone_lub x hx := by
    obtain ⟨b, hlub, _, hrk, _⟩ := completed_monotone_tendsto_lub x hx
    exact ⟨b, hlub, hrk⟩
  antitone_glb x hx := by
    obtain ⟨b, hglb, _, hrk, _⟩ := completed_antitone_tendsto_glb x hx
    exact ⟨b, hglb, hrk⟩
  unit_spectrum_eq_Icc := completedDyadicUnit_spectrum_eq_Icc K

/-!
#### Narrow-Waist `16/16`-Field `ShtarkiContinuousModule K` Adapter (`[PATCH-2A]`)

`CompletedContinuousModule K` indexes `Sub` over `∀ (ι : Type) [Fintype ι], Type`, whereas
`ShtarkiContinuousModule K` (matching `ShtarkiWaist.lean`) takes `Sub : Type → Type`. Because
`Fintype ι` is a `Subsingleton`, wrapping `Sub ι := (inst : Fintype ι) → @M.Sub ι inst` equips
every `ι : Type` with `Pi.instLattice` and `Pi.instBoundedOrder` while transporting all `16/16`
fields of `ShtarkiContinuousModule K` and full `[0, 1]` unit rank spectrum surjectivity with zero
loss of precision!
-/

/-- Canonical `16/16`-field `ShtarkiContinuousModule K` adapter (`[PATCH-2A]`). -/
noncomputable def CompletedContinuousModule.toShtarkiContinuousModule {K : Type} [Field K]
    (M : CompletedContinuousModule K) : ShtarkiContinuousModule K where
  Sub ι := (inst : Fintype ι) → @M.Sub ι inst
  instLattice _ := Pi.instLattice
  instBoundedOrder _ := Pi.instBoundedOrder
  directSum {ι κ} [instι : Fintype ι] [instκ : Fintype κ] S T :=
    fun instSum =>
      cast (congrArg (@M.Sub (ι ⊕ κ))
        (Subsingleton.elim (@instFintypeSum ι κ instι instκ) instSum))
        (@M.directSum ι κ instι instκ (S instι) (T instκ))
  map {ι κ} [instι : Fintype ι] [_instκ : Fintype κ] t S :=
    fun instκ' => @M.map ι κ instι instκ' t (S instι)
  comap {ι κ} [_instι : Fintype ι] [instκ : Fintype κ] t T :=
    fun instι' => @M.comap ι κ instι' instκ t (T instκ)
  ker {ι κ} [_instι : Fintype ι] [instκ : Fintype κ] t S :=
    fun instι' =>
      S instι' ⊓ @M.comap ι κ instι' instκ t (⊥ : M.Sub κ)
  map_le_iff_le_comap {ι κ} [instι : Fintype ι] [instκ : Fintype κ] t S T := by
    constructor
    · intro h instι'
      have h0 : S instι ≤ @M.comap ι κ instι instκ t (T instκ) :=
        (@M.map_le_iff_le_comap ι κ instι instκ t (S instι) (T instκ)).1 (h instκ)
      cases Subsingleton.elim instι instι'
      exact h0
    · intro h instκ'
      have h0 : @M.map ι κ instι instκ t (S instι) ≤ T instκ :=
        (@M.map_le_iff_le_comap ι κ instι instκ t (S instι) (T instκ)).2 (h instι)
      cases Subsingleton.elim instκ instκ'
      exact h0
  ker_eq _ _ := rfl
  rk {ι} [instι : Fintype ι] S := @M.rk ι instι (S instι)
  rk_nonneg {ι} [instι : Fintype ι] S := @M.rk_nonneg ι instι (S instι)
  rk_bot {ι} [instι : Fintype ι] := @M.rk_bot ι instι
  rk_unit_top := by
    have htop : ∀ (inst₀ inst₁ : Fintype Unit),
        inst₀ = inst₁ →
        (letI : Fintype Unit := inst₁; M.rk (⊤ : M.Sub Unit)) =
        (letI : Fintype Unit := inst₀; M.rk (⊤ : M.Sub Unit)) := by
      rintro _ _ rfl
      rfl
    exact (htop PUnit.fintype _ (Subsingleton.elim _ _)).trans M.rk_unit_top
  rk_mono {ι} [instι : Fintype ι] {_ _} hST :=
    (@M.rk_strictMono ι instι).monotone (hST instι)
  rk_modular {ι} [instι : Fintype ι] S T := @M.rk_modular ι instι (S instι) (T instι)
  rk_directSum {ι κ} [instι : Fintype ι] [instκ : Fintype κ] S T := by
    dsimp only
    have hcast : ∀ (inst₀ instSum : Fintype (ι ⊕ κ))
        (h : inst₀ = instSum)
        (Z : @M.Sub (ι ⊕ κ) inst₀),
        @M.rk (ι ⊕ κ) instSum (cast (congrArg (@M.Sub (ι ⊕ κ)) h) Z) =
          @M.rk (ι ⊕ κ) inst₀ Z := by
      rintro _ _ rfl _
      rfl
    exact (hcast _ _ (Subsingleton.elim _ _) _).trans
      (@M.rk_directSum ι κ instι instκ (S instι) (T instκ))
  rk_rank_nullity {ι κ} [instι : Fintype ι] [instκ : Fintype κ] t S := by
    dsimp only
    have hker : S instι ⊓ @M.comap ι κ instι instκ t (⊥ : M.Sub κ) =
        @M.ker ι κ instι instκ t (S instι) :=
      (@M.ker_eq ι κ instι instκ t (S instι)).symm
    rw [hker]
    exact @M.rk_rank_nullity ι κ instι instκ t (S instι)

/-- Direct Narrow-Waist habitation of `ShtarkiContinuousModule K` (`16/16` fields) by the
    ultrafilter-free, Zorn-free rank-metric completed continuous module over **every** `Field K`! -/
noncomputable def shtarkiCompletedContinuousModule (K : Type) [Field K] :
    ShtarkiContinuousModule K :=
  (completedContinuousModule K).toShtarkiContinuousModule

/-- Continuous real-rank step element in `(shtarkiCompletedContinuousModule K).Sub Unit` for every
    `α ∈ Set.Icc (0 : ℝ) 1`. -/
noncomputable def shtarkiCompletedStep (K : Type) [Field K] (α : ℝ)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (shtarkiCompletedContinuousModule K).Sub Unit :=
  show (instU : Fintype Unit) → @CompletedSub K _ Unit instU from fun instU =>
    cast (congrArg (fun i : Fintype Unit => @CompletedSub K _ Unit i)
      (Subsingleton.elim (PUnit.fintype : Fintype Unit) instU))
      (@completedStep K _ α hα)

@[simp]
theorem rk_shtarkiCompletedStep (K : Type) [Field K] (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (shtarkiCompletedContinuousModule K).rk (shtarkiCompletedStep K α hα) = α := by
  dsimp [shtarkiCompletedContinuousModule, CompletedContinuousModule.toShtarkiContinuousModule,
    completedContinuousModule, shtarkiCompletedStep]
  have hcast : ∀ (inst₀ instU : Fintype Unit)
      (h : inst₀ = instU)
      (Z : @CompletedSub K _ Unit inst₀),
      @rkHat (@DyadicSub K _ Unit) (@instModularRankedLatticeDyadicSub K _ Unit instU)
        (cast (congrArg (fun i : Fintype Unit => @CompletedSub K _ Unit i) h) Z) =
      @rkHat (@DyadicSub K _ Unit) (@instModularRankedLatticeDyadicSub K _ Unit inst₀) Z := by
    rintro _ _ rfl _
    rfl
  exact (hcast PUnit.fintype _ (Subsingleton.elim _ _) _).trans (rkHat_completedStep K α hα)

theorem shtarkiCompletedStep_mono (K : Type) [Field K] {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hαβ : α ≤ β) :
    shtarkiCompletedStep K α hα ≤ shtarkiCompletedStep K β hβ := by
  change ∀ instU : Fintype Unit,
    (shtarkiCompletedStep K α hα : (i : Fintype Unit) → @CompletedSub K _ Unit i) instU ≤
    (shtarkiCompletedStep K β hβ : (i : Fintype Unit) → @CompletedSub K _ Unit i) instU
  intro instU
  dsimp [shtarkiCompletedStep]
  have hcast : ∀ (inst₀ instU' : Fintype Unit)
      (h : inst₀ = instU')
      (Z₁ Z₂ : @CompletedSub K _ Unit inst₀),
      Z₁ ≤ Z₂ →
      cast (congrArg (fun i : Fintype Unit => @CompletedSub K _ Unit i) h) Z₁ ≤
      cast (congrArg (fun i : Fintype Unit => @CompletedSub K _ Unit i) h) Z₂ := by
    rintro _ _ rfl _ _ hle
    exact hle
  exact hcast PUnit.fintype instU (Subsingleton.elim _ _) _ _ (completedStep_mono K hα hβ hαβ)

/-- Full `[0, 1]` unit rank spectrum surjectivity on `shtarkiCompletedContinuousModule K`. -/
theorem shtarkiCompletedContinuousModule_unit_spectrum_eq_Icc (K : Type) [Field K] :
    Set.range ((shtarkiCompletedContinuousModule K).rk (ι := Unit)) = Set.Icc 0 1 := by
  ext α
  constructor
  · rintro ⟨S, rfl⟩
    refine ⟨(shtarkiCompletedContinuousModule K).rk_nonneg S, ?_⟩
    have hle := (shtarkiCompletedContinuousModule K).rk_mono
      (le_top : S ≤ (⊤ : (shtarkiCompletedContinuousModule K).Sub Unit))
    rwa [(shtarkiCompletedContinuousModule K).rk_unit_top] at hle
  · intro hα
    exact ⟨shtarkiCompletedStep K α hα, rk_shtarkiCompletedStep K α hα⟩

lemma rkDist_redDyadic_le (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι]
    (A B : DyadicSub ℚ ι) :
    rkDist (redDyadic p A) (redDyadic p B) ≤ rkDist A B :=
  rkDist_map_le_of_mono_rk (redDyadic p).monotone (rk_redDyadic p) A B

/-- **Completed Multi-Fiber Functorial Residue Bridge `redCompleted p`**
    (`CompletedSub ℚ ι →o CompletedSub (ZMod p) ι`, `P/M48605.v760493` & `P/M50916.w683437`). -/
noncomputable def redCompleted (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] :
    CompletedSub ℚ ι →o CompletedSub (ZMod p) ι where
  toFun := liftNonexpansive1 (redDyadic p) (rkDist_redDyadic_le p)
  monotone' := liftNonexpansive1_mono (redDyadic p) (rkDist_redDyadic_le p) (redDyadic p).monotone

@[simp]
theorem redCompleted_bot (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] :
    redCompleted p (⊥ : CompletedSub ℚ ι) = ⊥ := by
  change embedCompleted (redDyadic p ⊥) = embedCompleted ⊥
  rw [redDyadic_bot]

@[simp]
theorem redCompleted_top (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] :
    redCompleted p (⊤ : CompletedSub ℚ ι) = ⊤ := by
  change embedCompleted (redDyadic p ⊤) = embedCompleted ⊤
  rw [redDyadic_top]

/-- **Completed Rank Preservation (`rk_red`)**: `rkHat (redCompleted p X) = rkHat X` for **every**
    completed subspace `X ∈ CompletedSub ℚ ι` (including irrational ranks!). -/
theorem rkHat_redCompleted (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι]
    (X : CompletedSub ℚ ι) :
    rkHat (redCompleted p X) = rkHat X := by
  rcases exists_mkCompleted X with ⟨A, rfl⟩
  have h1 := tendsto_rk_rkHat (rkCauchyMap1 (redDyadic p) (rkDist_redDyadic_le p) A)
  have h2 := tendsto_rk_rkHat A
  change Tendsto (fun n => dyadicRank (redDyadic p (A.1 n))) atTop _ at h1
  change Tendsto (fun n => dyadicRank (A.1 n)) atTop _ at h2
  have heq : (fun n => dyadicRank (redDyadic p (A.1 n))) =
      (fun n => dyadicRank (A.1 n)) :=
    funext fun n => rk_redDyadic p (A.1 n)
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- **Completed Direct-Sum Preservation (`red_directSum`)**. -/
theorem redCompleted_directSum (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι] [Fintype κ]
    (X : CompletedSub ℚ ι) (Y : CompletedSub ℚ κ) :
    redCompleted p (completedDirectSum X Y) =
      completedDirectSum (redCompleted p X) (redCompleted p Y) := by
  rcases exists_mkCompleted X with ⟨A, rfl⟩
  rcases exists_mkCompleted Y with ⟨B, rfl⟩
  apply completed_sound
  have heq : rkCauchyMap1 (redDyadic p) (rkDist_redDyadic_le p) (rkCauchyDirectSum A B) =
      rkCauchyDirectSum (rkCauchyMap1 (redDyadic p) (rkDist_redDyadic_le p) A)
        (rkCauchyMap1 (redDyadic p) (rkDist_redDyadic_le p) B) :=
    Subtype.ext (funext fun n => redDyadic_directSum p (A.1 n) (B.1 n))
  rw [heq]
  exact rkEquiv_refl _

/-- **Completed Integral-Matrix Morphism Functoriality (`(red X).map T_p ≤ red (X.map T_ℚ)`)**. -/
theorem redCompleted_map_le (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι ℤ) (X : CompletedSub ℚ ι) :
    completedMap (t.map Int.cast) (redCompleted p X) ≤
      redCompleted p (completedMap (t.map Int.cast) X) := by
  rcases exists_mkCompleted X with ⟨A, rfl⟩
  apply completed_sound
  have heq : ∀ n : ℕ,
      dyadicMap (t.map Int.cast) (redDyadic p (A.1 n)) ⊓
        redDyadic p (dyadicMap (t.map Int.cast) (A.1 n)) =
      dyadicMap (t.map Int.cast) (redDyadic p (A.1 n)) :=
    fun n => inf_eq_left.2 (redDyadic_map_le p t (A.1 n))
  unfold RkEquiv
  simp [rkCauchyInf, rkCauchyMap1, heq, rkDist_self]

/-- **Exact Completed Continuous Step-Subspace Preservation (`red (step_ℚ α) = step_p α`)**
    across **all** real ranks `α ∈ [0, 1]` (including irrational Gaussian tail ranks and
    `1 - 3 log 3 / (8 log 2)`). -/
@[simp]
theorem redCompleted_completedStep (p : ℕ) [Fact p.Prime]
    (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    redCompleted p (completedStep ℚ α hα) = completedStep (ZMod p) α hα := by
  apply completed_sound
  have heq : ∀ m : ℕ,
      redDyadic p (dyadicFloorStepSeq ℚ α m) = dyadicFloorStepSeq (ZMod p) α m :=
    fun m => redDyadic_msbDyadicStepSub p m ⌊(2 : ℝ) ^ m * α⌋₊
  unfold RkEquiv
  simp [rkCauchyMap1, heq, rkDist_self]

theorem redCompleted_completedStep_sup (p : ℕ) [Fact p.Prime]
    {α β : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    redCompleted p (completedStep ℚ α hα ⊔ completedStep ℚ β hβ) =
      redCompleted p (completedStep ℚ α hα) ⊔ redCompleted p (completedStep ℚ β hβ) := by
  rcases le_total α β with hle | hle
  · have h1 : redCompleted p (completedStep ℚ α hα ⊔ completedStep ℚ β hβ) =
        completedStep (ZMod p) β hβ :=
      (congrArg (redCompleted p) (sup_eq_right.2 (completedStep_mono ℚ hα hβ hle))).trans
        (redCompleted_completedStep p β hβ)
    have h2 : redCompleted p (completedStep ℚ α hα) ⊔ redCompleted p (completedStep ℚ β hβ) =
        completedStep (ZMod p) β hβ :=
      (congrArg₂ (· ⊔ ·) (redCompleted_completedStep p α hα)
        (redCompleted_completedStep p β hβ)).trans
        (sup_eq_right.2 (completedStep_mono (ZMod p) hα hβ hle))
    exact h1.trans h2.symm
  · have h1 : redCompleted p (completedStep ℚ α hα ⊔ completedStep ℚ β hβ) =
        completedStep (ZMod p) α hα :=
      (congrArg (redCompleted p) (sup_eq_left.2 (completedStep_mono ℚ hβ hα hle))).trans
        (redCompleted_completedStep p α hα)
    have h2 : redCompleted p (completedStep ℚ α hα) ⊔ redCompleted p (completedStep ℚ β hβ) =
        completedStep (ZMod p) α hα :=
      (congrArg₂ (· ⊔ ·) (redCompleted_completedStep p α hα)
        (redCompleted_completedStep p β hβ)).trans
        (sup_eq_left.2 (completedStep_mono (ZMod p) hβ hα hle))
    exact h1.trans h2.symm

/-- **Clean-Room `CompletedShtarkiGeometry` (`P/M50916` & `P/M32461.v746865` Unified Bundle)**:
    Simultaneously packages:
    1. The completed Archimedean `[0, 1]` continuous-dimension module `M_Q` over `ℚ` with
       `StrictMono rk`, `CompleteSpace` rank metric, `IsModularLattice`, monotone/antitone order
       completeness, and continuous real step family `step_Q : Set.Icc 0 1 → M_Q.Sub Unit`;
    2. For every prime `p`, the completed `[0, 1]` residue continuous-dimension module `M_Fp p`
       over `ZMod p` and step family `step_Fp p : Set.Icc 0 1 → (M_Fp p).Sub Unit`;
    3. The true multi-fiber integral-saturation functorial residue bridge
       `red p : M_Q.Sub ι →o (M_Fp p).Sub ι` satisfying `rk_red`, `red_step`, `red_step_sup`,
       `red_directSum`, and `(red p S).map T_p ≤ red p (S.map T_ℚ)` for every integral matrix `T`! -/
structure CompletedShtarkiGeometry where
  M_Q : CompletedContinuousModule ℚ
  M_Fp : ∀ (p : ℕ) [Fact p.Prime], CompletedContinuousModule (ZMod p)
  step_Q : Set.Icc (0 : ℝ) 1 → M_Q.Sub Unit
  step_Fp : ∀ (p : ℕ) [Fact p.Prime], Set.Icc (0 : ℝ) 1 → (M_Fp p).Sub Unit
  rk_step_Q : ∀ α : Set.Icc (0 : ℝ) 1, M_Q.rk (step_Q α) = α.1
  rk_step_Fp : ∀ (p : ℕ) [Fact p.Prime] (α : Set.Icc (0 : ℝ) 1),
    (M_Fp p).rk (step_Fp p α) = α.1
  red : ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι], M_Q.Sub ι →o (M_Fp p).Sub ι
  rk_red : ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] (X : M_Q.Sub ι),
    (M_Fp p).rk (red p X) = M_Q.rk X
  red_step : ∀ (p : ℕ) [Fact p.Prime] (α : Set.Icc (0 : ℝ) 1),
    red p (step_Q α) = step_Fp p α
  red_step_sup : ∀ (p : ℕ) [Fact p.Prime] (α β : Set.Icc (0 : ℝ) 1),
    red p (step_Q α ⊔ step_Q β) = red p (step_Q α) ⊔ red p (step_Q β)
  red_directSum : ∀ (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι] [Fintype κ]
    (X : M_Q.Sub ι) (Y : M_Q.Sub κ),
    red p (M_Q.directSum X Y) = (M_Fp p).directSum (red p X) (red p Y)
  red_map_le : ∀ (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι ℤ) (X : M_Q.Sub ι),
    (M_Fp p).map (t.map Int.cast) (red p X) ≤
      red p (M_Q.map (t.map Int.cast) X)

/-- Constructive ultrafilter-free, Zorn-free habitation of `CompletedShtarkiGeometry`. -/
noncomputable def canonicalCompletedShtarkiGeometry : CompletedShtarkiGeometry where
  M_Q := completedContinuousModule ℚ
  M_Fp p _ := completedContinuousModule (ZMod p)
  step_Q α := completedStep ℚ α.1 α.2
  step_Fp p _ α := completedStep (ZMod p) α.1 α.2
  rk_step_Q α := rkHat_completedStep ℚ α.1 α.2
  rk_step_Fp p _ α := rkHat_completedStep (ZMod p) α.1 α.2
  red p _ := redCompleted p
  rk_red p _ := rkHat_redCompleted p
  red_step p _ α := redCompleted_completedStep p α.1 α.2
  red_step_sup p _ α β := redCompleted_completedStep_sup p α.2 β.2
  red_directSum p _ := redCompleted_directSum p
  red_map_le p _ := redCompleted_map_le p

theorem completedShtarkiGeometry_nonempty : Nonempty CompletedShtarkiGeometry :=
  ⟨canonicalCompletedShtarkiGeometry⟩

/-!
### Arbitrary Characteristic-`p` Completed Residue Bridge `redCompletedField` & Narrow-Waist Bundles (`[PATCH-2B]`)

We now complete `[PATCH-2B]` at the Cauchy-completed `CG3` level:
1. Lift `redDyadicField p E` to `redCompletedField p E : CompletedSub ℚ ι →o CompletedSub E ι`
   and `shtarkiRedCompletedField p E : (shtarkiCompletedContinuousModule ℚ).Sub ι →o
   (shtarkiCompletedContinuousModule E).Sub ι` for **every** `[Field E] [CharP E p]`, proving exact
   rank preservation (`rkHat_redCompletedField`), direct-sum preservation, integral-matrix pushforward
   functoriality, and real step-join preservation (`redCompletedField_completedStep_sup`) with
   **zero Zorn**!
2. Provide **both**:
   - **`CompletedShtarkiGeometryCharP E`**: the `100%` transitively `Basis.ofVectorSpace`-free and
     `Ultrafilter`-free parametric unified geometry bundle over arbitrary characteristic-`p` fields
     `E p`, instantiated at `E p = ZMod p` (`canonicalCompletedShtarkiGeometryZMod`) with zero
     `Ultrafilter` and zero vector-space/maximal-ideal Zorn (`Basis.ofVectorSpace` /
     `zorn_subset_nonempty`; dimension uses finite indices); and
   - **`CompletedShtarkiGeometryAlgClosure`**: the `E p = AlgebraicClosure (ZMod p)` specialization
     matching `ShtarkiWaist.lean:128` & `P/M32461.lean:55` line-for-line (note: the functor
     `redCompletedField` / `shtarkiRedCompletedField` itself is 100% Zorn-free, while Mathlib's
     `AlgebraicClosure` type constructor uses `Ideal.exists_le_maximal` when specialized to `𝔽̄_p`).
-/

lemma extendFieldSub_levelDirectSum {K E : Type} [Field K] [Field E] (φ : K →+* E)
    {m : ℕ} {ι κ : Type}
    (U : Submodule K (LevelVec K m ι)) (V : Submodule K (LevelVec K m κ)) :
    extendFieldSub φ (levelDirectSum U V) =
      levelDirectSum (extendFieldSub φ U) (extendFieldSub φ V) := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨z, ⟨hzU, hzV⟩, rfl⟩
    exact ⟨Submodule.subset_span ⟨levelInlLin K m ι κ z, hzU, rfl⟩,
           Submodule.subset_span ⟨levelInrLin K m ι κ z, hzV, rfl⟩⟩
  · intro h ⟨hU, hV⟩
    let inlExt (R : Type) [Semiring R] : LevelVec R m ι →ₗ[R] LevelVec R m (ι ⊕ κ) :=
      { toFun := fun u x => match x.1 with | Sum.inl i => u (i, x.2) | Sum.inr _ => 0
        map_add' := fun u v => by ext ⟨i | k, p⟩ <;> simp
        map_smul' := fun c u => by ext ⟨i | k, p⟩ <;> simp }
    let inrExt (R : Type) [Semiring R] : LevelVec R m κ →ₗ[R] LevelVec R m (ι ⊕ κ) :=
      { toFun := fun v x => match x.1 with | Sum.inl _ => 0 | Sum.inr k => v (k, x.2)
        map_add' := fun u v => by ext ⟨i | k, p⟩ <;> simp
        map_smul' := fun c u => by ext ⟨i | k, p⟩ <;> simp }
    have hmapL : (extendFieldSub φ U).map (inlExt E) ≤ extendFieldSub φ (levelDirectSum U V) := by
      rw [extendFieldSub, Submodule.map_span]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have heq : inlExt E (fieldHomVecMap φ u) = fieldHomVecMap φ (inlExt K u) := by
        ext ⟨i | k, p⟩ <;> simp [inlExt, fieldHomVecMap]
      rw [heq]
      exact Submodule.subset_span ⟨inlExt K u, ⟨hu, V.zero_mem⟩, rfl⟩
    have hmapR : (extendFieldSub φ V).map (inrExt E) ≤ extendFieldSub φ (levelDirectSum U V) := by
      rw [extendFieldSub, Submodule.map_span]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      have heq : inrExt E (fieldHomVecMap φ v) = fieldHomVecMap φ (inrExt K v) := by
        ext ⟨i | k, p⟩ <;> simp [inrExt, fieldHomVecMap]
      rw [heq]
      exact Submodule.subset_span ⟨inrExt K v, ⟨U.zero_mem, hv⟩, rfl⟩
    have hdecomp : h = inlExt E (levelInlLin E m ι κ h) + inrExt E (levelInrLin E m ι κ h) := by
      ext ⟨i | k, p⟩ <;> simp [inlExt, inrExt, levelInlLin, levelInrLin]
    rw [hdecomp]
    exact (extendFieldSub φ (levelDirectSum U V)).add_mem
      (hmapL (Submodule.mem_map_of_mem hU))
      (hmapR (Submodule.mem_map_of_mem hV))

theorem extendDyadicSub_directSum {K E : Type} [Field K] [Field E] (φ : K →+* E)
    {ι κ : Type} [Fintype ι] [Fintype κ] (S : DyadicSub K ι) (T : DyadicSub K κ) :
    extendDyadicSub φ (dyadicDirectSum S T) =
      dyadicDirectSum (extendDyadicSub φ S) (extendDyadicSub φ T) := by
  rcases S.2 with ⟨m, U, hU⟩
  rcases T.2 with ⟨n, V, hV⟩
  obtain ⟨N, U', V', hU', _, hV', _⟩ := align_cylSub_levels U V
  have hSU' : S.1 = cylSub N U' := hU.trans hU'.symm
  have hTV' : T.1 = cylSub N V' := hV.trans hV'.symm
  have hds : (dyadicDirectSum S T).1 = cylSub N (levelDirectSum U' V') := by
    show cantorDirectSum S.1 T.1 = _
    rw [hSU', hTV', cantorDirectSum_cylSub]
  apply Subtype.ext
  rw [extendDyadicSub_cylSub φ (dyadicDirectSum S T) (levelDirectSum U' V') hds]
  change cylSub N (extendFieldSub φ (levelDirectSum U' V')) =
    cantorDirectSum (extendDyadicSub φ S).1 (extendDyadicSub φ T).1
  rw [extendDyadicSub_cylSub φ S U' hSU', extendDyadicSub_cylSub φ T V' hTV',
      cantorDirectSum_cylSub, extendFieldSub_levelDirectSum]

lemma extendFieldSub_levelMatLin_int {K E : Type} [Field K] [Field E] (φ : K →+* E)
    {m : ℕ} {ι κ : Type} [Fintype ι] (t : Matrix κ ι ℤ)
    (W : Submodule K (LevelVec K m ι)) :
    (extendFieldSub φ W).map (levelMatLin m (t.map (Int.cast : ℤ → E))) =
      extendFieldSub φ (W.map (levelMatLin m (t.map (Int.cast : ℤ → K)))) := by
  unfold extendFieldSub
  rw [Submodule.map_span]
  congr 1
  ext g
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨levelMatLin m (t.map (Int.cast : ℤ → K)) w, ⟨w, hw, rfl⟩, ?_⟩
    ext x
    simp [fieldHomVecMap, levelMatLin]
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨fieldHomVecMap φ w, ⟨w, hw, rfl⟩, ?_⟩
    ext x
    simp [fieldHomVecMap, levelMatLin]

theorem extendDyadicSub_map_intMatrix {K E : Type} [Field K] [Field E] (φ : K →+* E)
    {ι κ : Type} [Fintype ι] (t : Matrix κ ι ℤ) (S : DyadicSub K ι) :
    dyadicMap (t.map Int.cast) (extendDyadicSub φ S) =
      extendDyadicSub φ (dyadicMap (t.map Int.cast) S) := by
  rcases S.2 with ⟨m, W, hW⟩
  have hmap_K : (dyadicMap (t.map Int.cast) S).1 =
      cylSub m (W.map (levelMatLin m (t.map (Int.cast : ℤ → K)))) := by
    show S.1.map _ = _
    rw [hW, cylSub_map_cantorMatLin]
  apply Subtype.ext
  change (extendDyadicSub φ S).1.map (cantorMatLin (t.map (Int.cast : ℤ → E))) =
    (extendDyadicSub φ (dyadicMap (t.map Int.cast) S)).1
  rw [extendDyadicSub_cylSub φ S W hW, cylSub_map_cantorMatLin,
      extendDyadicSub_cylSub φ (dyadicMap (t.map Int.cast) S) _ hmap_K,
      extendFieldSub_levelMatLin_int]

theorem redDyadicField_directSum (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p]
    {ι κ : Type} [Fintype ι] [Fintype κ] (S : DyadicSub ℚ ι) (T : DyadicSub ℚ κ) :
    redDyadicField p E (dyadicDirectSum S T) =
      dyadicDirectSum (redDyadicField p E S) (redDyadicField p E T) := by
  rw [redDyadicField_apply, redDyadic_directSum, extendDyadicSub_directSum]
  rfl

theorem redDyadicField_map_le (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p]
    {ι κ : Type} [Fintype ι] (t : Matrix κ ι ℤ) (S : DyadicSub ℚ ι) :
    dyadicMap (t.map Int.cast) (redDyadicField p E S) ≤
      redDyadicField p E (dyadicMap (t.map Int.cast) S) := by
  rw [redDyadicField_apply, extendDyadicSub_map_intMatrix]
  exact (extendDyadicSub (ZMod.castHom (dvd_refl p) E)).monotone (redDyadic_map_le p t S)

lemma rkDist_redDyadicField_le (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p]
    {ι : Type} [Fintype ι] (A B : DyadicSub ℚ ι) :
    rkDist (redDyadicField p E A) (redDyadicField p E B) ≤ rkDist A B :=
  rkDist_map_le_of_mono_rk (redDyadicField p E).monotone (rk_redDyadicField p E) A B

/-- **Completed Characteristic-`p` Multi-Fiber Functorial Residue Bridge `redCompletedField p E`**
    (`CompletedSub ℚ ι →o CompletedSub E ι`, `[PATCH-2B]`, covering both `ZMod p` and
    `AlgebraicClosure (ZMod p)` with zero Zorn!). -/
noncomputable def redCompletedField (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p]
    {ι : Type} [Fintype ι] :
    CompletedSub ℚ ι →o CompletedSub E ι where
  toFun := liftNonexpansive1 (redDyadicField p E) (rkDist_redDyadicField_le p E)
  monotone' :=
    liftNonexpansive1_mono (redDyadicField p E) (rkDist_redDyadicField_le p E)
      (redDyadicField p E).monotone

@[simp]
theorem redCompletedField_bot (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p]
    (ι : Type) [Fintype ι] :
    redCompletedField p E (⊥ : CompletedSub ℚ ι) = ⊥ := by
  change embedCompleted (redDyadicField p E ⊥) = embedCompleted ⊥
  rw [redDyadicField_bot]

@[simp]
theorem redCompletedField_top (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p]
    (ι : Type) [Fintype ι] :
    redCompletedField p E (⊤ : CompletedSub ℚ ι) = ⊤ := by
  change embedCompleted (redDyadicField p E ⊤) = embedCompleted ⊤
  rw [redDyadicField_top]

theorem rkHat_redCompletedField (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p]
    {ι : Type} [Fintype ι] (X : CompletedSub ℚ ι) :
    rkHat (redCompletedField p E X) = rkHat X := by
  rcases exists_mkCompleted X with ⟨A, rfl⟩
  have h1 := tendsto_rk_rkHat (rkCauchyMap1 (redDyadicField p E) (rkDist_redDyadicField_le p E) A)
  have h2 := tendsto_rk_rkHat A
  change Tendsto (fun n => dyadicRank (redDyadicField p E (A.1 n))) atTop _ at h1
  change Tendsto (fun n => dyadicRank (A.1 n)) atTop _ at h2
  have heq : (fun n => dyadicRank (redDyadicField p E (A.1 n))) =
      (fun n => dyadicRank (A.1 n)) :=
    funext fun n => rk_redDyadicField p E (A.1 n)
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

theorem redCompletedField_directSum (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p]
    {ι κ : Type} [Fintype ι] [Fintype κ]
    (X : CompletedSub ℚ ι) (Y : CompletedSub ℚ κ) :
    redCompletedField p E (completedDirectSum X Y) =
      completedDirectSum (redCompletedField p E X) (redCompletedField p E Y) := by
  rcases exists_mkCompleted X with ⟨A, rfl⟩
  rcases exists_mkCompleted Y with ⟨B, rfl⟩
  apply completed_sound
  have heq :
      rkCauchyMap1 (redDyadicField p E) (rkDist_redDyadicField_le p E) (rkCauchyDirectSum A B) =
      rkCauchyDirectSum
        (rkCauchyMap1 (redDyadicField p E) (rkDist_redDyadicField_le p E) A)
        (rkCauchyMap1 (redDyadicField p E) (rkDist_redDyadicField_le p E) B) :=
    Subtype.ext (funext fun n => redDyadicField_directSum p E (A.1 n) (B.1 n))
  rw [heq]
  exact rkEquiv_refl _

theorem redCompletedField_map_le (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p]
    {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι ℤ) (X : CompletedSub ℚ ι) :
    completedMap (t.map Int.cast) (redCompletedField p E X) ≤
      redCompletedField p E (completedMap (t.map Int.cast) X) := by
  rcases exists_mkCompleted X with ⟨A, rfl⟩
  apply completed_sound
  have heq : ∀ n : ℕ,
      dyadicMap (t.map Int.cast) (redDyadicField p E (A.1 n)) ⊓
        redDyadicField p E (dyadicMap (t.map Int.cast) (A.1 n)) =
      dyadicMap (t.map Int.cast) (redDyadicField p E (A.1 n)) :=
    fun n => inf_eq_left.2 (redDyadicField_map_le p E t (A.1 n))
  unfold RkEquiv
  simp [rkCauchyInf, rkCauchyMap1, heq, rkDist_self]

@[simp]
theorem redCompletedField_completedStep (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p]
    (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    redCompletedField p E (completedStep ℚ α hα) = completedStep E α hα := by
  apply completed_sound
  have heq : ∀ m : ℕ,
      redDyadicField p E (dyadicFloorStepSeq ℚ α m) = dyadicFloorStepSeq E α m :=
    fun m => redDyadicField_msbDyadicStepSub p E m ⌊(2 : ℝ) ^ m * α⌋₊
  unfold RkEquiv
  simp [rkCauchyMap1, heq, rkDist_self]

theorem redCompletedField_completedStep_sup (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p]
    {α β : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    redCompletedField p E (completedStep ℚ α hα ⊔ completedStep ℚ β hβ) =
      redCompletedField p E (completedStep ℚ α hα) ⊔
        redCompletedField p E (completedStep ℚ β hβ) := by
  rcases le_total α β with hle | hle
  · have h1 : redCompletedField p E (completedStep ℚ α hα ⊔ completedStep ℚ β hβ) =
        completedStep E β hβ :=
      (congrArg (redCompletedField p E) (sup_eq_right.2 (completedStep_mono ℚ hα hβ hle))).trans
        (redCompletedField_completedStep p E β hβ)
    have h2 : redCompletedField p E (completedStep ℚ α hα) ⊔
          redCompletedField p E (completedStep ℚ β hβ) =
        completedStep E β hβ :=
      (congrArg₂ (· ⊔ ·) (redCompletedField_completedStep p E α hα)
        (redCompletedField_completedStep p E β hβ)).trans
        (sup_eq_right.2 (completedStep_mono E hα hβ hle))
    exact h1.trans h2.symm
  · have h1 : redCompletedField p E (completedStep ℚ α hα ⊔ completedStep ℚ β hβ) =
        completedStep E α hα :=
      (congrArg (redCompletedField p E) (sup_eq_left.2 (completedStep_mono ℚ hβ hα hle))).trans
        (redCompletedField_completedStep p E α hα)
    have h2 : redCompletedField p E (completedStep ℚ α hα) ⊔
          redCompletedField p E (completedStep ℚ β hβ) =
        completedStep E α hα :=
      (congrArg₂ (· ⊔ ·) (redCompletedField_completedStep p E α hα)
        (redCompletedField_completedStep p E β hβ)).trans
        (sup_eq_left.2 (completedStep_mono E hβ hα hle))
    exact h1.trans h2.symm

/-- **Narrow-Waist `ShtarkiContinuousModule` Residue Bridge `shtarkiRedCompletedField`**
    (`(shtarkiCompletedContinuousModule ℚ).Sub ι →o (shtarkiCompletedContinuousModule E).Sub ι`,
    plugging `[PATCH-2A]` + `[PATCH-2B]` directly into `ShtarkiWaist.lean`!). -/
noncomputable def shtarkiRedCompletedField (p : ℕ) (E : Type)
    [Fact p.Prime] [Field E] [CharP E p] {ι : Type} :
    (shtarkiCompletedContinuousModule ℚ).Sub ι →o
      (shtarkiCompletedContinuousModule E).Sub ι where
  toFun S :=
    show (instι : Fintype ι) → @CompletedSub E _ ι instι from fun instι =>
      @redCompletedField p E _ _ _ ι instι
        ((S : (i : Fintype ι) → @CompletedSub ℚ _ ι i) instι)
  monotone' S T hST := by
    change ∀ instι : Fintype ι,
      @redCompletedField p E _ _ _ ι instι
        ((S : (i : Fintype ι) → @CompletedSub ℚ _ ι i) instι) ≤
      @redCompletedField p E _ _ _ ι instι
        ((T : (i : Fintype ι) → @CompletedSub ℚ _ ι i) instι)
    intro instι
    have hST_i : (S : (i : Fintype ι) → @CompletedSub ℚ _ ι i) instι ≤
        (T : (i : Fintype ι) → @CompletedSub ℚ _ ι i) instι := hST instι
    exact (@redCompletedField p E _ _ _ ι instι).monotone hST_i

theorem rk_shtarkiRedCompletedField (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p]
    {ι : Type} [instι : Fintype ι] (S : (shtarkiCompletedContinuousModule ℚ).Sub ι) :
    (shtarkiCompletedContinuousModule E).rk (shtarkiRedCompletedField p E S) =
      (shtarkiCompletedContinuousModule ℚ).rk S := by
  dsimp only [shtarkiCompletedContinuousModule, CompletedContinuousModule.toShtarkiContinuousModule,
    completedContinuousModule, shtarkiRedCompletedField, OrderHom.coe_mk]
  exact @rkHat_redCompletedField p E _ _ _ ι instι
    ((S : (i : Fintype ι) → @CompletedSub ℚ _ ι i) instι)

theorem shtarkiRedCompletedField_directSum (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p]
    {ι κ : Type} [instι : Fintype ι] [instκ : Fintype κ]
    (S : (shtarkiCompletedContinuousModule ℚ).Sub ι)
    (T : (shtarkiCompletedContinuousModule ℚ).Sub κ) :
    shtarkiRedCompletedField p E ((shtarkiCompletedContinuousModule ℚ).directSum S T) =
      (shtarkiCompletedContinuousModule E).directSum
        (shtarkiRedCompletedField p E S) (shtarkiRedCompletedField p E T) := by
  dsimp [shtarkiCompletedContinuousModule, CompletedContinuousModule.toShtarkiContinuousModule,
    completedContinuousModule, shtarkiRedCompletedField]
  apply funext
  intro instSum
  have hcast : ∀ (inst₀ inst₁ : Fintype (ι ⊕ κ)) (h : inst₀ = inst₁)
      (X : @CompletedSub ℚ _ ι instι) (Y : @CompletedSub ℚ _ κ instκ),
      @redCompletedField p E _ _ _ (ι ⊕ κ) inst₁
        (cast (congrArg (fun i : Fintype (ι ⊕ κ) => @CompletedSub ℚ _ (ι ⊕ κ) i) h)
          (@completedDirectSum ℚ _ ι κ instι instκ X Y)) =
      cast (congrArg (fun i : Fintype (ι ⊕ κ) => @CompletedSub E _ (ι ⊕ κ) i) h)
        (@completedDirectSum E _ ι κ instι instκ
          (@redCompletedField p E _ _ _ ι instι X)
          (@redCompletedField p E _ _ _ κ instκ Y)) := by
    rintro _ _ rfl X Y
    exact @redCompletedField_directSum p E _ _ _ ι κ instι instκ X Y
  exact hcast (@instFintypeSum ι κ instι instκ) instSum (Subsingleton.elim _ _) _ _

theorem shtarkiRedCompletedField_map_le (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p]
    {ι κ : Type} [instι : Fintype ι] [Fintype κ]
    (t : Matrix κ ι ℤ) (S : (shtarkiCompletedContinuousModule ℚ).Sub ι) :
    (shtarkiCompletedContinuousModule E).map (t.map Int.cast) (shtarkiRedCompletedField p E S) ≤
      shtarkiRedCompletedField p E
        ((shtarkiCompletedContinuousModule ℚ).map (t.map Int.cast) S) := by
  change ∀ instκ' : Fintype κ,
    @completedMap E _ ι κ instι instκ' (t.map Int.cast)
      (@redCompletedField p E _ _ _ ι instι
        ((S : (i : Fintype ι) → @CompletedSub ℚ _ ι i) instι)) ≤
    @redCompletedField p E _ _ _ κ instκ'
      (@completedMap ℚ _ ι κ instι instκ' (t.map Int.cast)
        ((S : (i : Fintype ι) → @CompletedSub ℚ _ ι i) instι))
  intro instκ'
  exact @redCompletedField_map_le p E _ _ _ ι κ instι instκ' t
    ((S : (i : Fintype ι) → @CompletedSub ℚ _ ι i) instι)

@[simp]
theorem shtarkiRedCompletedField_step (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p]
    (α : ℝ) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    shtarkiRedCompletedField p E (shtarkiCompletedStep ℚ α hα) =
      shtarkiCompletedStep E α hα := by
  dsimp [shtarkiRedCompletedField, shtarkiCompletedStep]
  apply funext
  intro instU
  have hcast : ∀ (inst₀ instU' : Fintype Unit)
      (h : inst₀ = instU'),
      @redCompletedField p E _ _ _ Unit instU'
        (cast (congrArg (fun i : Fintype Unit => @CompletedSub ℚ _ Unit i) h)
          (@completedStep ℚ _ α hα)) =
      cast (congrArg (fun i : Fintype Unit => @CompletedSub E _ Unit i) h)
        (@completedStep E _ α hα) := by
    rintro _ _ rfl
    exact redCompletedField_completedStep p E α hα
  exact hcast PUnit.fintype instU (Subsingleton.elim _ _)

theorem shtarkiRedCompletedField_step_sup (p : ℕ) (E : Type) [Fact p.Prime] [Field E] [CharP E p]
    {α β : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    shtarkiRedCompletedField p E
        (shtarkiCompletedStep ℚ α hα ⊔ shtarkiCompletedStep ℚ β hβ) =
      shtarkiRedCompletedField p E (shtarkiCompletedStep ℚ α hα) ⊔
        shtarkiRedCompletedField p E (shtarkiCompletedStep ℚ β hβ) := by
  rcases le_total α β with hle | hle
  · have h1 : shtarkiRedCompletedField p E
          (shtarkiCompletedStep ℚ α hα ⊔ shtarkiCompletedStep ℚ β hβ) =
        shtarkiCompletedStep E β hβ :=
      (congrArg (shtarkiRedCompletedField p E)
        (sup_eq_right.2 (shtarkiCompletedStep_mono ℚ hα hβ hle))).trans
        (shtarkiRedCompletedField_step p E β hβ)
    have h2 : shtarkiRedCompletedField p E (shtarkiCompletedStep ℚ α hα) ⊔
          shtarkiRedCompletedField p E (shtarkiCompletedStep ℚ β hβ) =
        shtarkiCompletedStep E β hβ :=
      (congrArg₂ (· ⊔ ·) (shtarkiRedCompletedField_step p E α hα)
        (shtarkiRedCompletedField_step p E β hβ)).trans
        (sup_eq_right.2 (shtarkiCompletedStep_mono E hα hβ hle))
    exact h1.trans h2.symm
  · have h1 : shtarkiRedCompletedField p E
          (shtarkiCompletedStep ℚ α hα ⊔ shtarkiCompletedStep ℚ β hβ) =
        shtarkiCompletedStep E α hα :=
      (congrArg (shtarkiRedCompletedField p E)
        (sup_eq_left.2 (shtarkiCompletedStep_mono ℚ hβ hα hle))).trans
        (shtarkiRedCompletedField_step p E α hα)
    have h2 : shtarkiRedCompletedField p E (shtarkiCompletedStep ℚ α hα) ⊔
          shtarkiRedCompletedField p E (shtarkiCompletedStep ℚ β hβ) =
        shtarkiCompletedStep E α hα :=
      (congrArg₂ (· ⊔ ·) (shtarkiRedCompletedField_step p E α hα)
        (shtarkiRedCompletedField_step p E β hβ)).trans
        (sup_eq_left.2 (shtarkiCompletedStep_mono E hβ hα hle))
    exact h1.trans h2.symm

/-- **1. Parametric Characteristic-`p` Unified Bundle `CompletedShtarkiGeometryCharP`**
    (`100%` transitively `Basis.ofVectorSpace`-free and `Ultrafilter`-free over arbitrary
    characteristic-`p` fields `E : ∀ (p : ℕ) [Fact p.Prime], Type` with
    `[Field (E p)] [CharP (E p) p]`, bundling both the rich `CompletedContinuousModule` metrics
    and the exact `16/16`-field `ShtarkiContinuousModule` Narrow-Waist interface!). -/
structure CompletedShtarkiGeometryCharP
    (E : ∀ (p : ℕ) [Fact p.Prime], Type)
    [instFieldE : ∀ (p : ℕ) [Fact p.Prime], Field (E p)]
    [instCharPE : ∀ (p : ℕ) [Fact p.Prime], CharP (E p) p] where
  M_Q_completed : CompletedContinuousModule ℚ
  M_E_completed : ∀ (p : ℕ) [Fact p.Prime], CompletedContinuousModule (E p)
  M : ShtarkiContinuousModule ℚ
  res : ∀ (p : ℕ) [Fact p.Prime], ShtarkiContinuousModule (E p)
  unit_spectrum_M : Set.range (M.rk (ι := Unit)) = Set.Icc 0 1
  unit_spectrum_res : ∀ (p : ℕ) [Fact p.Prime], Set.range ((res p).rk (ι := Unit)) = Set.Icc 0 1
  step_Q : Set.Icc (0 : ℝ) 1 → M.Sub Unit
  step_E : ∀ (p : ℕ) [Fact p.Prime], Set.Icc (0 : ℝ) 1 → (res p).Sub Unit
  rk_step_Q : ∀ α : Set.Icc (0 : ℝ) 1, M.rk (step_Q α) = α.1
  rk_step_E : ∀ (p : ℕ) [Fact p.Prime] (α : Set.Icc (0 : ℝ) 1), (res p).rk (step_E p α) = α.1
  red : ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι], M.Sub ι →o (res p).Sub ι
  rk_red : ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] (S : M.Sub ι),
    (res p).rk (red p S) = M.rk S
  red_step : ∀ (p : ℕ) [Fact p.Prime] (α : Set.Icc (0 : ℝ) 1),
    red p (step_Q α) = step_E p α
  red_step_sup : ∀ (p : ℕ) [Fact p.Prime] (α β : Set.Icc (0 : ℝ) 1),
    red p (step_Q α ⊔ step_Q β) = red p (step_Q α) ⊔ red p (step_Q β)
  red_directSum : ∀ (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : M.Sub ι) (T : M.Sub κ),
    red p (M.directSum S T) = (res p).directSum (red p S) (red p T)
  red_map_le : ∀ (p : ℕ) [Fact p.Prime] {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (res p).map (t.map Int.cast) (red p S) ≤
      red p (M.map (t.map Int.cast) S)

/-- Constructive, `100%` transitively `Basis.ofVectorSpace`-free and `Ultrafilter`-free habitation of
    `CompletedShtarkiGeometryCharP E` for **every** characteristic-`p` field family `E`. -/
noncomputable def canonicalCompletedShtarkiGeometryCharP
    (E : ∀ (p : ℕ) [Fact p.Prime], Type)
    [∀ (p : ℕ) [Fact p.Prime], Field (E p)]
    [∀ (p : ℕ) [Fact p.Prime], CharP (E p) p] :
    CompletedShtarkiGeometryCharP E where
  M_Q_completed := completedContinuousModule ℚ
  M_E_completed p _ := completedContinuousModule (E p)
  M := shtarkiCompletedContinuousModule ℚ
  res p _ := shtarkiCompletedContinuousModule (E p)
  unit_spectrum_M := shtarkiCompletedContinuousModule_unit_spectrum_eq_Icc ℚ
  unit_spectrum_res p _ := shtarkiCompletedContinuousModule_unit_spectrum_eq_Icc (E p)
  step_Q α := shtarkiCompletedStep ℚ α.1 α.2
  step_E p _ α := shtarkiCompletedStep (E p) α.1 α.2
  rk_step_Q α := rk_shtarkiCompletedStep ℚ α.1 α.2
  rk_step_E p _ α := rk_shtarkiCompletedStep (E p) α.1 α.2
  red p _ := shtarkiRedCompletedField p (E p)
  rk_red p _ := rk_shtarkiRedCompletedField p (E p)
  red_step p _ α := shtarkiRedCompletedField_step p (E p) α.1 α.2
  red_step_sup p _ α β := shtarkiRedCompletedField_step_sup p (E p) α.2 β.2
  red_directSum p _ := shtarkiRedCompletedField_directSum p (E p)
  red_map_le p _ := shtarkiRedCompletedField_map_le p (E p)

/-- Prime residue field family `p ↦ ZMod p` (`[Fact p.Prime]`). -/
abbrev PrimeResidueZMod (p : ℕ) [Fact p.Prime] : Type := ZMod p

/-- **`100%` Transitively `Basis.ofVectorSpace`-Free & Ultrafilter-Free Prime-Field Instantiation
    (`E p = ZMod p`)**:
    Verified by the kernel DAG audit below to reference **zero** `Basis.ofVectorSpace`,
    `exists_linearIndepOn_extension`, `Module.Free.of_divisionRing`, `DivisionRing.hasRankNullity`,
    `zorn_subset_nonempty`, or `Ultrafilter` constants anywhere in its transitive Lean + Mathlib
    proof tree. -/
noncomputable def canonicalCompletedShtarkiGeometryZMod :
    @CompletedShtarkiGeometryCharP PrimeResidueZMod
      (fun _ _ => inferInstance) (fun p _ => ZMod.charP p) :=
  @canonicalCompletedShtarkiGeometryCharP PrimeResidueZMod
    (fun _ _ => inferInstance) (fun p _ => ZMod.charP p)

theorem completedShtarkiGeometryZMod_nonempty :
    Nonempty (@CompletedShtarkiGeometryCharP PrimeResidueZMod
      (fun _ _ => inferInstance) (fun p _ => ZMod.charP p)) :=
  ⟨canonicalCompletedShtarkiGeometryZMod⟩

/-- **2. `AlgebraicClosure (ZMod p)` Specialization Matching `ShtarkiWaist.lean` & `P/M32461.lean`:**
    Instantiates `CompletedShtarkiGeometryCharP` at `E p = AlgebraicClosure (ZMod p)` so Task 4
    (`ShtarkiMaster.lean`) can plug `M`, `res`, `red`, `rk_red`, `red_directSum`, `red_map_le`, and
    `step_Q` directly into `ShtarkiWaist.ShtarkiGeometry` with zero adapter friction.

    *Scope / Foundation Note:* The residue reduction functor `redCompletedField` /
    `shtarkiRedCompletedField` and the continuous completion `shtarkiCompletedContinuousModule` are
    100% `Ultrafilter`-free and `Basis.ofVectorSpace`-free (using finite basis counts), whereas Mathlib's
    `AlgebraicClosure` type constructor itself invokes `Ideal.exists_le_maximal` when forming `𝔽̄_p`. -/
abbrev CompletedShtarkiGeometryAlgClosure : Type _ :=
  CompletedShtarkiGeometryCharP (fun (p : ℕ) [Fact p.Prime] => AlgebraicClosure (ZMod p))

noncomputable def canonicalCompletedShtarkiGeometryAlgClosure :
    CompletedShtarkiGeometryAlgClosure :=
  canonicalCompletedShtarkiGeometryCharP
    (fun (p : ℕ) [Fact p.Prime] => AlgebraicClosure (ZMod p))

theorem completedShtarkiGeometryAlgClosure_nonempty :
    Nonempty CompletedShtarkiGeometryAlgClosure :=
  ⟨canonicalCompletedShtarkiGeometryAlgClosure⟩

end UnifiedCompletedShtarkiGeometry

end ShtarkiCompletedGeometry

/-!
## Kernel Axiom Audit (`#print axioms` on Main Theorems `CG1`–`CG3`)
-/

#print axioms ShtarkiCompletedGeometry.rkDist_triangle
#print axioms ShtarkiCompletedGeometry.abs_rk_sub_le_rkDist
#print axioms ShtarkiCompletedGeometry.rkDist_sup_le
#print axioms ShtarkiCompletedGeometry.rkDist_inf_le
#print axioms ShtarkiCompletedGeometry.rkHat_modular
#print axioms ShtarkiCompletedGeometry.rkHat_strictMono
#print axioms ShtarkiCompletedGeometry.completed_modular_law
#print axioms ShtarkiCompletedGeometry.completed_cauchy_converges
#print axioms ShtarkiCompletedGeometry.completed_monotone_tendsto_lub
#print axioms ShtarkiCompletedGeometry.completed_antitone_tendsto_glb
#print axioms ShtarkiCompletedGeometry.completedDyadicUnit_spectrum_eq_Icc
#print axioms ShtarkiCompletedGeometry.rkHat_completedShtarkiAlpha
#print axioms ShtarkiCompletedGeometry.redFin_mono
#print axioms ShtarkiCompletedGeometry.redFin_map_matrix_le
#print axioms ShtarkiCompletedGeometry.redFin_map_zlin_le
#print axioms ShtarkiCompletedGeometry.toy_lex_prefix_fails_map_functoriality
#print axioms ShtarkiCompletedGeometry.redFin_sumDirectSum
#print axioms ShtarkiCompletedGeometry.redFin_prod
#print axioms ShtarkiCompletedGeometry.finrank_redFin_eq
#print axioms ShtarkiCompletedGeometry.redFin_doubleLevelSub
#print axioms ShtarkiCompletedGeometry.redFin_pullbackFstLin_comm
#print axioms ShtarkiCompletedGeometry.rk_redDyadic
#print axioms ShtarkiCompletedGeometry.redFin_coordSub_sup
#print axioms ShtarkiCompletedGeometry.redFin_p_sheared_strict_defect
#print axioms ShtarkiCompletedGeometry.rkRel_dyadicMap_eq_rkRel_dyadicComap
#print axioms ShtarkiCompletedGeometry.completedContinuousModule
#print axioms ShtarkiCompletedGeometry.rkHat_redCompleted
#print axioms ShtarkiCompletedGeometry.redCompleted_directSum
#print axioms ShtarkiCompletedGeometry.redCompleted_map_le
#print axioms ShtarkiCompletedGeometry.redCompleted_completedStep_sup
#print axioms ShtarkiCompletedGeometry.canonicalCompletedShtarkiGeometry
#print axioms ShtarkiCompletedGeometry.completedShtarkiGeometry_nonempty
#print axioms ShtarkiCompletedGeometry.exists_fin_basis_pi
#print axioms ShtarkiCompletedGeometry.finrank_prod_pi
#print axioms ShtarkiCompletedGeometry.finrank_range_add_finrank_ker_pi
#print axioms ShtarkiCompletedGeometry.finrank_sup_add_finrank_inf_pi
#print axioms ShtarkiCompletedGeometry.shtarkiCompletedContinuousModule
#print axioms ShtarkiCompletedGeometry.shtarkiCompletedContinuousModule_unit_spectrum_eq_Icc
#print axioms ShtarkiCompletedGeometry.linearIndependent_comp_ringHom_of_field
#print axioms ShtarkiCompletedGeometry.finrank_redFinField_eq
#print axioms ShtarkiCompletedGeometry.rkHat_redCompletedField
#print axioms ShtarkiCompletedGeometry.redCompletedField_directSum
#print axioms ShtarkiCompletedGeometry.redCompletedField_map_le
#print axioms ShtarkiCompletedGeometry.redCompletedField_completedStep_sup
#print axioms ShtarkiCompletedGeometry.rk_shtarkiRedCompletedField
#print axioms ShtarkiCompletedGeometry.shtarkiRedCompletedField_directSum
#print axioms ShtarkiCompletedGeometry.shtarkiRedCompletedField_map_le
#print axioms ShtarkiCompletedGeometry.canonicalCompletedShtarkiGeometryCharP
#print axioms ShtarkiCompletedGeometry.canonicalCompletedShtarkiGeometryZMod
#print axioms ShtarkiCompletedGeometry.completedShtarkiGeometryZMod_nonempty
#print axioms ShtarkiCompletedGeometry.canonicalCompletedShtarkiGeometryAlgClosure
#print axioms ShtarkiCompletedGeometry.completedShtarkiGeometryAlgClosure_nonempty

/-!
## Compile-Time Transitive Kernel Proof-DAG Audit (Zero `ofVectorSpace` / `zorn_subset_nonempty` / `Ultrafilter`)
-/

section TransitiveKernelDAGAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let roots : List Name := [
    `ShtarkiCompletedGeometry.rkDist_triangle,
    `ShtarkiCompletedGeometry.completed_monotone_tendsto_lub,
    `ShtarkiCompletedGeometry.completedDyadicUnit_spectrum_eq_Icc,
    `ShtarkiCompletedGeometry.exists_fin_basis_pi,
    `ShtarkiCompletedGeometry.finrank_prod_pi,
    `ShtarkiCompletedGeometry.finrank_range_add_finrank_ker_pi,
    `ShtarkiCompletedGeometry.finrank_sup_add_finrank_inf_pi,
    `ShtarkiCompletedGeometry.finrank_redFin_eq,
    `ShtarkiCompletedGeometry.rkRel_dyadicMap_eq_rkRel_dyadicComap,
    `ShtarkiCompletedGeometry.completedContinuousModule,
    `ShtarkiCompletedGeometry.shtarkiCompletedContinuousModule,
    `ShtarkiCompletedGeometry.shtarkiCompletedContinuousModule_unit_spectrum_eq_Icc,
    `ShtarkiCompletedGeometry.linearIndependent_comp_ringHom_of_field,
    `ShtarkiCompletedGeometry.finrank_redFinField_eq,
    `ShtarkiCompletedGeometry.rkHat_redCompletedField,
    `ShtarkiCompletedGeometry.redCompletedField_directSum,
    `ShtarkiCompletedGeometry.redCompletedField_map_le,
    `ShtarkiCompletedGeometry.redCompletedField_completedStep_sup,
    `ShtarkiCompletedGeometry.canonicalCompletedShtarkiGeometry,
    `ShtarkiCompletedGeometry.canonicalCompletedShtarkiGeometryCharP,
    `ShtarkiCompletedGeometry.canonicalCompletedShtarkiGeometryZMod
  ]
  let mut visited : NameSet := {}
  let mut queue : Array Name := roots.toArray
  let mut bad : Array Name := #[]
  while h : queue.size > 0 do
    let curr := queue[queue.size - 1]'(Nat.sub_lt h Nat.zero_lt_one)
    queue := queue.pop
    if !visited.contains curr then
      visited := visited.insert curr
      let s := curr.toString.toLower
      if (s.splitOn "ultrafilter").length > 1 ||
         (s.splitOn "ofvectorspace").length > 1 ||
         (s.splitOn "exists_linearindepon_extension").length > 1 ||
         (s.splitOn "of_divisionring").length > 1 ||
         (s.splitOn "hasranknullity").length > 1 ||
         (s.splitOn "zorn_subset_nonempty").length > 1 then
        bad := bad.push curr
      if let some info := env.find? curr then
        let valConsts := match info with
          | .thmInfo t => t.value.getUsedConstants
          | .defnInfo d => d.value.getUsedConstants
          | .opaqueInfo o => o.value.getUsedConstants
          | _ => #[]
        for u in info.type.getUsedConstants ++ valConsts do
          if !visited.contains u then
            queue := queue.push u
  if !bad.isEmpty then
    throwError m!"TRANSITIVE ZORN / ULTRAFILTER / OFVECTORSPACE CONSTANT DETECTED: {bad.toList}"

end TransitiveKernelDAGAudit

