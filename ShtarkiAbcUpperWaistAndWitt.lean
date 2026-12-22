import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Wilson
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.RingTheory.WittVector.Frobenius
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# ShtarkiAbcUpperWaistAndWitt.lean — Clean-Room Stage-IV Witt Calculus & Upper Diophantine Waist

Standalone, zero-`sorry`, zero-axiom, zero-`AlgebraicClosure`, zero-Zorn, zero-Ultrafilter
Lean 4.34.1 formalization of the Stage-IV Witt-coordinate polynomial calculus, the `ZMod p`
Upper Diophantine Waist, the 2-stage radical-bucketing counterexample witness, and the official
`tower 3 (12 * n + 90)` effective + triple-log quantitative rational `abc` theorems:

- **Section 1:** Euler–Mascheroni harmonic Witt depth (`4.7282 ≤ harmonic 63`,
  `log m + 0.5693 ≤ harmonic m`, `y = exp(-log 2 / 4)` bounds) & the `q = 3` frame harmonic Siegel
  dimension-excess inequality (clean-room `P/M82031` + `P/M12122`).
- **Section 2:** Truncated Witt-coordinate polynomial calculus (`WittCoordVar ι dep := Σ l, Fin (dep l)`),
  `p`-power weighted degree `wittDegWeight`, carry penalty `wittCarryWeight` (`j * p ^ j`, `P/M53904`),
  Frobenius ground embedding `frobGroundEmbed` & Witt evaluation (`P/M58801`, `P/M03901:10-22`),
  base-case ground extraction (`dep ≡ 1`, `P/M58801.w708363`), and Zorn-free Artin–Schreier–Witt
  Wronskian positive-Witt coordinate elimination over `[Field K] [CharP K p]` (`ZMod p`, `0` `[Infinite K]`)
  with degree growth `≤ (N₁ + 1) * N₁`.
- **Section 3:** Clean-room Upper Diophantine Waist (`CleanIntegerPrimeVanishingCriterion` over `ZMod p`,
  `0` `AlgebraicClosure`), `UniformVanishingBudget` (`P/M09223`), homogeneous bivariate Bézout/resultant
  splitting (`P/M42316`), rule-system polynomial height bounds (`P/M94397`), prime-multiplicity radical
  bucketing (`P/M63695`), complete 2-stage counterexample witness (`P/M53227`), parameter schedule
  (`P/M59357`, `P/M58480`), Stage-1/2 `wittNullIdeal` closure (`P/M41697`, `P/M10113`, `P/M34862`),
  and threshold rational `abc` (`P/M03901`, `P/M38351`).
- **Section 4:** Official front-page `naturalRadical`, `tower`, `NaturalInequalityAt`, and `AbcInequality`
  (`Statements/AbcInequalityRationals.lean`), concrete master tower-budget closure (`P/M06157`, `P/M74499`)
  for both `w257939` and `Q^9`-tightened `w257939_q9`, **`shtarki_effective_rational_abc_tower3`**
  (`P/M86911`, `P/M12451`), and **`shtarki_quantitative_triple_log_abc`** (`P/M77181`, `P/M12451`).
- **Section 5:** `#print axioms` audit & compile-time `TransitiveDAGAudit` verifying `0` `"ultrafilter"`,
  `0` `"algebraicclosure"`, and `0` `"zorn"` across the transitive kernel proof DAG.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Polynomial

noncomputable section

namespace ShtarkiAbcUpperWaistAndWitt

/-!
## Section 1 — Euler–Mascheroni Harmonic Witt Depth & `q = 3` Frame Siegel Dimension-Excess Engine
-/

section Section1HarmonicSiegel

/-- Partition carry weight `∑_{j < m} (j + 1) * p^(j + 1) * α_j` (`P/M82031.v739766`). -/
def wittPartitionCarry (p : ℕ) {m : ℕ} (α : Fin m → ℕ) : ℕ :=
  ∑ j : Fin m, ((j : ℕ) + 1) * p ^ ((j : ℕ) + 1) * α j

/-- Partition `p`-adic degree weight `∑_{j < m} p^(j + 1) * α_j` (`P/M82031.v645221`). -/
def wittPartitionDeg (p : ℕ) {m : ℕ} (α : Fin m → ℕ) : ℕ :=
  ∑ j : Fin m, p ^ ((j : ℕ) + 1) * α j

/-- Exponential tail penalty `m * exp(-D / T) * (-T * log(1 - exp(-i / T)) + T / i)`
    in the harmonic Witt-depth Siegel counting bound (`P/M82031.w562433`). -/
def siegelTailPenalty (m D i : ℕ) (T : ℝ) : ℝ :=
  (m : ℝ) * Real.exp (-(D : ℝ) / T) * (-T * Real.log (1 - Real.exp (-(i : ℝ) / T)) + T / (i : ℝ))

/-- Exact `q`-frame harmonic Witt-depth Siegel dimension-excess predicate (`P/M82031.w111917`):
    `q * (D + i) + q * siegelTailPenalty m D i T ≤ N + (q - 2) * (T * H_m - 2)`. -/
def SiegelHarmonicExcess (q m D i N : ℕ) (T : ℝ) : Prop :=
  (q : ℝ) * ((D : ℝ) + (i : ℝ)) + (q : ℝ) * siegelTailPenalty m D i T ≤
    (N : ℝ) + ((q : ℝ) - 2) * (T * (harmonic m : ℝ) - 2)

/-- Exact rational evaluation lower bound `4.7282 ≤ H_63` (`P/M12122.w270746`). -/
theorem harmonic_63_ge : (4.7282 : ℝ) ≤ (harmonic 63 : ℝ) := by
  have h : (47282 / 10000 : ℚ) ≤ harmonic 63 := by
    simp only [harmonic, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
  have h' : ((47282 / 10000 : ℚ) : ℝ) ≤ (harmonic 63 : ℝ) := Rat.cast_le.mpr h
  push_cast at h'
  linarith

/-- Ultrafilter-free, Zorn-free 10-digit rational Taylor bounds on `Real.log 2` via `Real.exp_bound`
    (avoiding Mathlib's `Real.log_two_lt_d9` / `Real.log_two_gt_d9`, whose `NormedSpace.exp_analytic`
    proof pulls `ContinuousMultilinearMap.instCompleteSpace` → `Ultrafilter.toFilter`). -/
theorem clean_log_two_bounds :
    (0.6931471803 : ℝ) < Real.log 2 ∧ Real.log 2 < (0.6931471808 : ℝ) := by
  have hb1 := Real.exp_bound (x := (0.6931471803 : ℝ)) (by norm_num) (n := 14) (by norm_num)
  have hb2 := Real.exp_bound (x := (0.6931471808 : ℝ)) (by norm_num) (n := 14) (by norm_num)
  have he1 : Real.exp (0.6931471803 : ℝ) < 2 := by
    have hsum := (abs_sub_le_iff.1 hb1).1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  have he2 : (2 : ℝ) < Real.exp (0.6931471808 : ℝ) := by
    have hsum := (abs_sub_le_iff.1 hb2).2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    norm_num at hsum
    linarith
  exact ⟨(Real.lt_log_iff_exp_lt (by norm_num)).2 he1,
    (Real.log_lt_iff_lt_exp (by norm_num)).2 he2⟩

/-- Uniform Euler–Mascheroni lower bound `log m + 0.5693 ≤ H_m` for all `1 ≤ m`
    (`P/M12122.w522682`). -/
theorem log_add_05693_le_harmonic (m : ℕ) (hm : 1 ≤ m) :
    Real.log (m : ℝ) + 0.5693 ≤ (harmonic m : ℝ) := by
  have h1 := Real.eulerMascheroniSeq_lt_eulerMascheroniSeq' 63 m
  have h2 : Real.eulerMascheroniSeq' m = (harmonic m : ℝ) - Real.log (m : ℝ) := by
    simp [Real.eulerMascheroniSeq', show m ≠ 0 by omega]
  have h3 : Real.eulerMascheroniSeq 63 = (harmonic 63 : ℝ) - 6 * Real.log 2 := by
    rw [Real.eulerMascheroniSeq]
    have h64 : ((63 : ℕ) : ℝ) + 1 = 2 ^ 6 := by norm_num
    rw [h64, Real.log_pow]
    norm_num
  have h4 := harmonic_63_ge
  have h5 := clean_log_two_bounds.2
  linarith

/-- Exact power identity and upper bound for `y = exp(-log 2 / 4) = 2^(-1/4)` (`P/M12122.w175589`). -/
theorem fourth_root_half_bounds :
    0 < Real.exp (-Real.log 2 / 4) ∧
    Real.exp (-Real.log 2 / 4) ^ 4 = 1 / 2 ∧
    Real.exp (-Real.log 2 / 4) ≤ 0.841 := by
  set y := Real.exp (-Real.log 2 / 4) with hy
  have hpos : 0 < y := Real.exp_pos _
  have h4 : y ^ 4 = 1 / 2 := by
    rw [hy, ← Real.exp_nat_mul]
    have he : ((4 : ℕ) : ℝ) * (-Real.log 2 / 4) = -Real.log 2 := by push_cast; ring
    rw [he, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  refine ⟨hpos, h4, ?_⟩
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hpow : (0.841 : ℝ) ^ 4 < y ^ 4 := by gcongr
  rw [h4] at hpow
  norm_num at hpow

/-- Logarithmic pole bound `-log(1 - 2^(-1/4)) ≤ (8 / 3) * log 2` (`P/M12122.w006603`). -/
theorem neg_log_one_sub_fourth_root_half_le :
    -Real.log (1 - Real.exp (-Real.log 2 / 4)) ≤ 8 / 3 * Real.log 2 := by
  obtain ⟨_, -, hle⟩ := fourth_root_half_bounds
  set y := Real.exp (-Real.log 2 / 4)
  have hb : (0.159 : ℝ) ≤ 1 - y := by linarith
  have hlog1 : Real.log 0.159 ≤ Real.log (1 - y) := Real.log_le_log (by norm_num) hb
  have hc : (1 / 256 : ℝ) ≤ (0.159 : ℝ) ^ 3 := by norm_num
  have hl : Real.log (1 / 256) ≤ Real.log ((0.159 : ℝ) ^ 3) := Real.log_le_log (by norm_num) hc
  rw [Real.log_pow, one_div, Real.log_inv, show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow] at hl
  push_cast at hl
  linarith

/-- **`q = 3` Frame Harmonic Witt-Depth Siegel Dimension-Excess Theorem (`P/M12122.w950292`):**
    At `q = 3` frames (`a`, `b`, `a + b`), dyadic Witt depth `m = 2 ^ h`, vanishing threshold
    `D = 10 * t * (2 * h + 5)`, step `i = 5 * t`, total degree `N = 2 * D + 77 * t`, and
    temperature `T = 20 * t / log 2`, the `log m + γ` harmonic Witt-depth gain strictly dominates
    the `3`-frame constraints for every `h : ℕ` and `1000 ≤ t`. -/
theorem q3_frame_harmonic_siegel_excess (h t : ℕ) (ht : 1000 ≤ t) :
    SiegelHarmonicExcess 3 (2 ^ h) (10 * t * (2 * h + 5)) (5 * t)
      (2 * (10 * t * (2 * h + 5)) + 77 * t) (20 * (t : ℝ) / Real.log 2) := by
  obtain ⟨_, hy4, hyle⟩ := fourth_root_half_bounds
  have hX := neg_log_one_sub_fourth_root_half_le
  set y := Real.exp (-Real.log 2 / 4) with hy
  set L := Real.log 2 with hL
  have hL_lo : 0.6931471803 < L := clean_log_two_bounds.1
  have hL_hi : L < 0.6931471808 := clean_log_two_bounds.2
  have htR : (1000 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  set T : ℝ := 20 * (t : ℝ) / L with hT
  have hTL : T * L = 20 * (t : ℝ) := by rw [hT]; field_simp
  have hT_pos : 0 < T := by positivity
  have hH : (h : ℝ) * L + 0.5693 ≤ (harmonic (2 ^ h) : ℝ) := by
    have hm := log_add_05693_le_harmonic (2 ^ h) Nat.one_le_two_pow
    push_cast at hm
    rwa [Real.log_pow] at hm
  have hi : Real.exp (-((5 * t : ℕ) : ℝ) / T) = y := by
    rw [hy]; congr 1; push_cast; rw [hT]; field_simp; ring
  have hD : ((2 ^ h : ℕ) : ℝ) * Real.exp (-((10 * t * (2 * h + 5) : ℕ) : ℝ) / T) = y ^ 10 := by
    have e1 : -((10 * t * (2 * h + 5) : ℕ) : ℝ) / T = ((4 * h + 10 : ℕ) : ℝ) * (-L / 4) := by
      push_cast; rw [hT]; field_simp; ring
    rw [e1, Real.exp_nat_mul, ← hy, pow_add, pow_mul, hy4]
    push_cast
    rw [← mul_assoc, ← mul_pow]
    norm_num
  have hTi : T / ((5 * t : ℕ) : ℝ) = 4 / L := by
    push_cast; rw [hT]; field_simp; ring
  unfold SiegelHarmonicExcess siegelTailPenalty
  rw [← mul_assoc, hD, hi, hTi]
  set negLogY := -Real.log (1 - y)
  set H := (harmonic (2 ^ h) : ℝ)
  have hTX : -T * Real.log (1 - y) ≤ 160 * (t : ℝ) / 3 := by
    have h1 : T * negLogY ≤ T * (8 / 3 * L) := mul_le_mul_of_nonneg_left hX hT_pos.le
    have e : -T * Real.log (1 - y) = T * negLogY := by ring
    rw [e]; nlinarith
  have hTH : 20 * (t : ℝ) * (h : ℝ) + 20 * (t : ℝ) * 0.5693 / L ≤ T * H := by
    have h1 : T * ((h : ℝ) * L + 0.5693) ≤ T * H := mul_le_mul_of_nonneg_left hH hT_pos.le
    have e : T * ((h : ℝ) * L + 0.5693) = 20 * (t : ℝ) * (h : ℝ) + 20 * (t : ℝ) * 0.5693 / L := by
      rw [hT]; field_simp
    linarith
  have hy10_le : y ^ 10 ≤ 0.17683 := by
    have e : y ^ 10 = y ^ 2 / 4 := by
      have e' : y ^ 10 = (y ^ 4) ^ 2 * y ^ 2 := by ring
      rw [e', hy4]; ring
    rw [e]
    have hy2 : y ^ 2 ≤ 0.841 ^ 2 := by gcongr
    linarith
  have hy10_nn : 0 ≤ y ^ 10 := by positivity
  have hu : 4 / L ≤ 5.78 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hcu : 16.42 * (t : ℝ) ≤ 20 * (t : ℝ) * 0.5693 / L := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  have htail : y ^ 10 * (-T * Real.log (1 - y) + 4 / L) ≤ 0.17683 * (160 * (t : ℝ) / 3 + 5.78) := by
    refine mul_le_mul hy10_le (by linarith) ?_ (by norm_num)
    have hX_nn : 0 ≤ negLogY := by
      have hl : Real.log (1 - y) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      dsimp only [negLogY]; linarith
    have h4L : 0 < 4 / L := by positivity
    nlinarith
  push_cast
  nlinarith

end Section1HarmonicSiegel

/-!
## Section 2 — Truncated Witt-Coordinate Polynomial Calculus, Carry Penalty `j * p^j`, & Elementary Positive-Witt Elimination Over `ZMod p`
-/

section Section2WittCalculus

open MvPolynomial

/-- Truncated Witt-coordinate variable indexing `(l, j)` with `j < dep l` (`P/M36453.v973332`). -/
abbrev WittCoordVar (ι : Type) (dep : ι → ℕ) : Type := Σ l : ι, Fin (dep l)

/-- Normalized `p`-power weighted degree `p^(j + 1) / p^(dep l)` of Witt coordinate `(l, j)`
    (`P/M36453.w269440`). -/
def wittDegWeight (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : WittCoordVar ι dep) : ℝ :=
  (p : ℝ) ^ ((v.2 : ℕ) + 1) / (p : ℝ) ^ dep v.1

/-- `ω`-weighted `p`-adic degree of a Witt monomial `a : WittCoordVar ι dep →₀ ℕ`
    (`P/M36453.v957260`). -/
def wittPolyWeight (p : ℕ) {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ)
    (a : WittCoordVar ι dep →₀ ℕ) : ℝ :=
  Finsupp.weight (fun v => ω v.1 * wittDegWeight p v) a

/-- Characteristic-`p` Witt carry penalty `∑ v ∈ a.support, a v * (j * p ^ j)`
    (`P/M53904.w287677`). -/
def wittCarryWeight (p : ℕ) {ι : Type} {dep : ι → ℕ}
    (a : WittCoordVar ι dep →₀ ℕ) : ℕ :=
  ∑ v ∈ a.support, a v * ((v.2 : ℕ) * p ^ (v.2 : ℕ))

lemma wittPolyWeight_eq_sum (p : ℕ) {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ)
    (a : WittCoordVar ι dep →₀ ℕ) :
    wittPolyWeight p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1 * wittDegWeight p v) := by
  simp only [wittPolyWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

@[simp]
lemma wittPolyWeight_zero (p : ℕ) {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) :
    wittPolyWeight p ω (0 : WittCoordVar ι dep →₀ ℕ) = 0 :=
  map_zero _

lemma wittPolyWeight_add (p : ℕ) {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ)
    (a b : WittCoordVar ι dep →₀ ℕ) :
    wittPolyWeight p ω (a + b) = wittPolyWeight p ω a + wittPolyWeight p ω b :=
  map_add _ _ _

lemma wittPolyWeight_single (p : ℕ) {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ)
    (v : WittCoordVar ι dep) (k : ℕ) :
    wittPolyWeight p ω (Finsupp.single v k) = (k : ℝ) * (ω v.1 * wittDegWeight p v) := by
  rw [wittPolyWeight, Finsupp.weight_single, nsmul_eq_mul]

lemma wittDegWeight_pos {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}
    (v : WittCoordVar ι dep) : 0 < wittDegWeight p v := by
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  exact div_pos (pow_pos hp _) (pow_pos hp _)

lemma wittDegWeight_le_one {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}
    (v : WittCoordVar ι dep) : wittDegWeight p v ≤ 1 := by
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.2 (Fact.out : p.Prime).one_le
  rw [wittDegWeight, div_le_one (pow_pos hp _)]
  exact pow_le_pow_right₀ hp1 v.2.2

lemma wittPolyWeight_nonneg {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}
    {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l) (a : WittCoordVar ι dep →₀ ℕ) :
    0 ≤ wittPolyWeight p ω a := by
  rw [wittPolyWeight_eq_sum]
  exact Finset.sum_nonneg fun v _ =>
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hω v.1) (wittDegWeight_pos v).le)

lemma wittPolyWeight_mono {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}
    {ω ω' : ι → ℝ} (hω : ∀ l, ω l ≤ ω' l) (a : WittCoordVar ι dep →₀ ℕ) :
    wittPolyWeight p ω a ≤ wittPolyWeight p ω' a := by
  rw [wittPolyWeight_eq_sum, wittPolyWeight_eq_sum]
  exact Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hω v.1) (wittDegWeight_pos v).le)
      (Nat.cast_nonneg _)

lemma wittPolyWeight_const_mul (p : ℕ) {ι : Type} {dep : ι → ℕ} (c : ℝ)
    (a : WittCoordVar ι dep →₀ ℕ) :
    wittPolyWeight p (fun _ => c) a = c * wittPolyWeight p 1 a := by
  rw [wittPolyWeight_eq_sum, wittPolyWeight_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [Pi.one_apply, one_mul]
  ring

lemma wittCarryWeight_eq_weight (p : ℕ) {ι : Type} {dep : ι → ℕ}
    (a : WittCoordVar ι dep →₀ ℕ) :
    wittCarryWeight p a =
      Finsupp.weight (fun v : WittCoordVar ι dep => (v.2 : ℕ) * p ^ (v.2 : ℕ)) a := by
  simp only [wittCarryWeight, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]

@[simp]
lemma wittCarryWeight_zero (p : ℕ) {ι : Type} {dep : ι → ℕ} :
    wittCarryWeight p (0 : WittCoordVar ι dep →₀ ℕ) = 0 := by
  rw [wittCarryWeight_eq_weight, map_zero]

lemma wittCarryWeight_add (p : ℕ) {ι : Type} {dep : ι → ℕ}
    (a b : WittCoordVar ι dep →₀ ℕ) :
    wittCarryWeight p (a + b) = wittCarryWeight p a + wittCarryWeight p b := by
  rw [wittCarryWeight_eq_weight, wittCarryWeight_eq_weight, wittCarryWeight_eq_weight, map_add]

lemma wittCarryWeight_single (p : ℕ) {ι : Type} {dep : ι → ℕ}
    (v : WittCoordVar ι dep) (k : ℕ) :
    wittCarryWeight p (Finsupp.single v k) = k * ((v.2 : ℕ) * p ^ (v.2 : ℕ)) := by
  rw [wittCarryWeight_eq_weight, Finsupp.weight_single, smul_eq_mul]

/-- Ground (`j = 0`) Witt coordinates incur zero carry penalty (`0 * p^0 = 0`). -/
lemma wittCarryWeight_eq_zero_of_ground (p : ℕ) {ι : Type} {dep : ι → ℕ}
    {a : WittCoordVar ι dep →₀ ℕ} (h0 : ∀ v ∈ a.support, (v.2 : ℕ) = 0) :
    wittCarryWeight p a = 0 := by
  unfold wittCarryWeight
  refine Finset.sum_eq_zero fun v hv => ?_
  rw [h0 v hv, zero_mul, mul_zero]

/-- Any positive Witt coordinate (`j ≥ 1`, `a v ≥ 1`) incurs carry penalty at least `p`. -/
lemma p_le_wittCarryWeight_of_pos_coord {p : ℕ} (hp : 0 < p) {ι : Type} {dep : ι → ℕ}
    {a : WittCoordVar ι dep →₀ ℕ} {v : WittCoordVar ι dep}
    (hav : 0 < a v) (hv : 0 < (v.2 : ℕ)) :
    p ≤ wittCarryWeight p a := by
  classical
  have hmem : v ∈ a.support := Finsupp.mem_support_iff.2 hav.ne'
  have hterm : p ≤ a v * ((v.2 : ℕ) * p ^ (v.2 : ℕ)) := by
    have hp_pow : p ≤ p ^ (v.2 : ℕ) := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (v.2 : ℕ) := Nat.pow_le_pow_right hp hv
    have hj_mul : p ≤ (v.2 : ℕ) * p ^ (v.2 : ℕ) :=
      hp_pow.trans (Nat.le_mul_of_pos_left _ hv)
    exact hj_mul.trans (Nat.le_mul_of_pos_left _ hav)
  unfold wittCarryWeight
  exact hterm.trans
    (Finset.single_le_sum (f := fun u => a u * ((u.2 : ℕ) * p ^ (u.2 : ℕ)))
      (fun _ _ => Nat.zero_le _) hmem)

private def supportPredSubmodule {σ : Type} (K : Type) [CommRing K]
    (P : (σ →₀ ℕ) → Prop) : Submodule K (MvPolynomial σ K) where
  carrier := {Q | ∀ a ∈ Q.support, P a}
  zero_mem' := by
    intro a ha
    simp at ha
  add_mem' := by
    intro Q R hQ hR a ha
    rw [MvPolynomial.mem_support_iff] at ha
    by_cases hQa : Q.coeff a = 0
    · refine hR a (MvPolynomial.mem_support_iff.2 fun hRa => ha ?_)
      have hadd := DFunLike.congr_fun (AddMonoidAlgebra.coeff_add Q R) a
      rw [Finsupp.add_apply] at hadd
      rw [hadd, hQa, hRa, add_zero]
    · exact hQ a (MvPolynomial.mem_support_iff.2 hQa)
  smul_mem' := by
    intro c Q hQ a ha
    rw [MvPolynomial.mem_support_iff, MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul] at ha
    exact hQ a (MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul ha))

/-- Bounded-weight Witt polynomial submodule `{Q | ∀ a ∈ Q.support, wittPolyWeight p ω a ≤ γ}`
    (`P/M36453.w271546`). -/
def wittDegLe (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K]
    (ω : ι → ℝ) (γ : ℝ) : Submodule K (MvPolynomial (WittCoordVar ι dep) K) :=
  supportPredSubmodule K (fun a => wittPolyWeight p ω a ≤ γ)

/-- Lower-weight Witt polynomial submodule `{Q | ∀ a ∈ Q.support, γ ≤ wittPolyWeight p ω a}`
    (`P/M36453.w360719`). -/
def wittDegGe (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K]
    (ω : ι → ℝ) (γ : ℝ) : Submodule K (MvPolynomial (WittCoordVar ι dep) K) :=
  supportPredSubmodule K (fun a => γ ≤ wittPolyWeight p ω a)

/-- Homogeneous Witt polynomial submodule `{Q | ∀ a ∈ Q.support, wittPolyWeight p ω a = γ}`
    (`P/M36453.w548977`). -/
def wittHomog (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K]
    (ω : ι → ℝ) (γ : ℝ) : Submodule K (MvPolynomial (WittCoordVar ι dep) K) :=
  supportPredSubmodule K (fun a => wittPolyWeight p ω a = γ)

lemma mem_wittDegLe_iff {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} {γ : ℝ} {Q : MvPolynomial (WittCoordVar ι dep) K} :
    Q ∈ wittDegLe p dep K ω γ ↔ ∀ a ∈ Q.support, wittPolyWeight p ω a ≤ γ :=
  Iff.rfl

lemma mem_wittDegGe_iff {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} {γ : ℝ} {Q : MvPolynomial (WittCoordVar ι dep) K} :
    Q ∈ wittDegGe p dep K ω γ ↔ ∀ a ∈ Q.support, γ ≤ wittPolyWeight p ω a :=
  Iff.rfl

lemma mem_wittHomog_iff {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} {γ : ℝ} {Q : MvPolynomial (WittCoordVar ι dep) K} :
    Q ∈ wittHomog p dep K ω γ ↔ ∀ a ∈ Q.support, wittPolyWeight p ω a = γ :=
  Iff.rfl

lemma wittHomog_le_wittDegLe {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} {γ : ℝ} {Q : MvPolynomial (WittCoordVar ι dep) K}
    (hQ : Q ∈ wittHomog p dep K ω γ) : Q ∈ wittDegLe p dep K ω γ :=
  fun a ha => (hQ a ha).le

lemma wittDegLe_mono {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω ω' : ι → ℝ} {γ γ' : ℝ} (hω : ∀ l, ω l ≤ ω' l) (hγ : γ ≤ γ')
    {Q : MvPolynomial (WittCoordVar ι dep) K} (hQ : Q ∈ wittDegLe p dep K ω' γ) :
    Q ∈ wittDegLe p dep K ω γ' :=
  fun a ha => (wittPolyWeight_mono hω a).trans ((hQ a ha).trans hγ)

private lemma support_mul_decomp {σ K : Type*} [CommRing K]
    {Q R : MvPolynomial σ K} {a : σ →₀ ℕ} (ha : a ∈ (Q * R).support) :
    ∃ b ∈ Q.support, ∃ c ∈ R.support, a = b + c := by
  classical
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul Q R ha)
  exact ⟨b, hb, c, hc, rfl⟩

private lemma support_one_weight_zero (p : ℕ) {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    (ω : ι → ℝ) {a : WittCoordVar ι dep →₀ ℕ}
    (ha : a ∈ (1 : MvPolynomial (WittCoordVar ι dep) K).support) :
    wittPolyWeight p ω a = 0 := by
  classical
  rw [← MvPolynomial.C_1, ← MvPolynomial.monomial_zero'] at ha
  have ha0 : a = 0 := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset ha)
  rw [ha0, wittPolyWeight_zero]

lemma wittDegLe_mul {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} {γ γ' : ℝ} {Q R : MvPolynomial (WittCoordVar ι dep) K}
    (hQ : Q ∈ wittDegLe p dep K ω γ) (hR : R ∈ wittDegLe p dep K ω γ') :
    Q * R ∈ wittDegLe p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := support_mul_decomp ha
  rw [wittPolyWeight_add]
  exact add_le_add (hQ b hb) (hR c hc)

lemma wittHomog_mul {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} {γ γ' : ℝ} {Q R : MvPolynomial (WittCoordVar ι dep) K}
    (hQ : Q ∈ wittHomog p dep K ω γ) (hR : R ∈ wittHomog p dep K ω γ') :
    Q * R ∈ wittHomog p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := support_mul_decomp ha
  rw [wittPolyWeight_add, hQ b hb, hR c hc]

lemma wittHomog_pow {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} {γ : ℝ} {Q : MvPolynomial (WittCoordVar ι dep) K}
    (hQ : Q ∈ wittHomog p dep K ω γ) (k : ℕ) :
    Q ^ k ∈ wittHomog p dep K ω ((k : ℝ) * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact fun a ha => support_one_weight_zero p ω ha
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact wittHomog_mul ih hQ

lemma wittHomog_monomial (p : ℕ) {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    (ω : ι → ℝ) (a : WittCoordVar ι dep →₀ ℕ) (c : K) {γ : ℝ}
    (hγ : wittPolyWeight p ω a = γ) :
    MvPolynomial.monomial a c ∈ wittHomog p dep K ω γ := by
  classical
  intro b hb
  rwa [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hb)]

/-- Universal truncated Witt vector of polynomial variables `(l, j)` (`P/M36453.w317477`). -/
def univWittPoly (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (l : ι) :
    WittVector p (MvPolynomial (WittCoordVar ι dep) K) :=
  WittVector.mk p fun j => if h : j < dep l then MvPolynomial.X ⟨l, ⟨j, h⟩⟩ else 0

/-- Frobenius ground-coordinate embedding `X l ↦ X ⟨l, 0⟩ ^ p^(dep l - 1)`
    (`P/M58801.w199037`). -/
def frobGroundEmbed (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] :
    MvPolynomial ι K →ₐ[K] MvPolynomial (WittCoordVar ι dep) K :=
  MvPolynomial.aeval fun l => (univWittPoly p dep K l).coeff 0 ^ (p ^ (dep l - 1))

lemma frobGroundEmbed_X (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K]
    {l : ι} (hl : 0 < dep l) :
    frobGroundEmbed p dep K (MvPolynomial.X l) =
      MvPolynomial.X (⟨l, ⟨0, hl⟩⟩ : WittCoordVar ι dep) ^ (p ^ (dep l - 1)) := by
  simp [frobGroundEmbed, univWittPoly, hl]

/-- Exponent-lifting `AddMonoidHom` `a ↦ ∑ l, (p^(dep l - 1) * a l) • single ⟨l, 0⟩`
    underlying `frobGroundEmbed` (`P/M21827.up`). -/
private def groundFinsuppLift (p : ℕ) {ι : Type} {dep : ι → ℕ} (h0 : ∀ l, 0 < dep l) :
    (ι →₀ ℕ) →+ (WittCoordVar ι dep →₀ ℕ) :=
  Finsupp.liftAddHom fun l =>
    (Finsupp.singleAddHom (⟨l, ⟨0, h0 l⟩⟩ : WittCoordVar ι dep)).comp
      (AddMonoidHom.mulLeft (p ^ (dep l - 1)))

private lemma groundFinsuppLift_single (p : ℕ) {ι : Type} {dep : ι → ℕ}
    (h0 : ∀ l, 0 < dep l) (l : ι) (k : ℕ) :
    groundFinsuppLift p h0 (Finsupp.single l k) =
      Finsupp.single ⟨l, ⟨0, h0 l⟩⟩ (p ^ (dep l - 1) * k) := by
  simp [groundFinsuppLift]

private lemma frobGroundEmbed_monomial (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K]
    (h0 : ∀ l, 0 < dep l) (a : ι →₀ ℕ) (c : K) :
    frobGroundEmbed p dep K (MvPolynomial.monomial a c) =
      MvPolynomial.monomial (groundFinsuppLift p h0 a) c := by
  have h1 : frobGroundEmbed p dep K (MvPolynomial.monomial a 1) =
      MvPolynomial.monomial (groundFinsuppLift p h0 a) 1 := by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a₁ a₂ ih₁ ih₂ =>
      rw [map_add, ← mul_one (1 : K), ← MvPolynomial.monomial_mul_monomial, map_mul, ih₁, ih₂,
        MvPolynomial.monomial_mul_monomial, mul_one]
    | single l k =>
      rw [groundFinsuppLift_single, ← MvPolynomial.X_pow_eq_monomial,
        ← MvPolynomial.X_pow_eq_monomial, map_pow, frobGroundEmbed_X p dep K (h0 l), pow_mul]
  have hc : (MvPolynomial.monomial a c : MvPolynomial ι K) = c • MvPolynomial.monomial a 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have hc' : (MvPolynomial.monomial (groundFinsuppLift p h0 a) c :
      MvPolynomial (WittCoordVar ι dep) K) =
      c • MvPolynomial.monomial (groundFinsuppLift p h0 a) 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hc, hc', map_smul, h1]

private lemma wittPolyWeight_groundFinsuppLift {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}
    (h0 : ∀ l, 0 < dep l) (a : ι →₀ ℕ) :
    wittPolyWeight p 1 (groundFinsuppLift p h0 a) = (a.degree : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a₁ a₂ ih₁ ih₂ =>
    have hdeg : (a₁ + a₂).degree = a₁.degree + a₂.degree := by
      simp only [Finsupp.degree_eq_weight_one, map_add]
    rw [map_add, wittPolyWeight_add, hdeg, Nat.cast_add, ih₁, ih₂]
  | single l k =>
    rw [groundFinsuppLift_single, wittPolyWeight_single, Finsupp.degree_single, Pi.one_apply,
      one_mul, wittDegWeight]
    have hd : (p : ℝ) ^ dep l = (p : ℝ) ^ (dep l - 1) * (p : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel (h0 l)]
    simp only [Nat.cast_mul, Nat.cast_pow, zero_add, pow_one]
    rw [hd]
    field_simp

/-- Any homogeneous polynomial `f` of degree `δ` maps under `frobGroundEmbed` into
    `wittHomog p dep K 1 δ` (`P/M58801.w952297`). -/
theorem frobGroundEmbed_isHomogeneous {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}
    {K : Type} [CommRing K] (h0 : ∀ l, 1 ≤ dep l) {f : MvPolynomial ι K} {δ : ℕ}
    (hf : f.IsHomogeneous δ) :
    frobGroundEmbed p dep K f ∈ wittHomog p dep K 1 (δ : ℝ) := by
  classical
  have hpos : ∀ l, 0 < dep l := fun l => h0 l
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [frobGroundEmbed_monomial p dep K hpos]
  refine wittHomog_monomial p 1 _ _ ?_
  rw [wittPolyWeight_groundFinsuppLift hpos]
  have hdeg : a.degree = δ := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (MvPolynomial.mem_support_iff.1 ha)
  exact congrArg Nat.cast hdeg

/-- Evaluation of a truncated Witt-coordinate polynomial at a family of Witt vectors `w`
    (`P/M36453.ev`). -/
def wittEval (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K]
    {S : Type} [CommRing S] [Algebra K S] (w : ι → WittVector p S) :
    MvPolynomial (WittCoordVar ι dep) K →ₐ[K] S :=
  MvPolynomial.aeval fun v => (w v.1).coeff (v.2 : ℕ)

/-- Canonical integer Witt-vector lift `z l ↦ (z l : WittVector p K)` (`P/M36453.w664217`). -/
def intWittLift (p : ℕ) [Fact p.Prime] {ι : Type} (K : Type) [CommRing K] (z : ι → ℤ) :
    ι → WittVector p K :=
  fun l => (z l : WittVector p K)

lemma intWittLift_coeff_zero (p : ℕ) [Fact p.Prime] {ι : Type} (K : Type) [CommRing K]
    (z : ι → ℤ) (l : ι) :
    (intWittLift p K z l).coeff 0 = (z l : K) :=
  map_intCast (WittVector.constantCoeff (p := p) (R := K)) (z l)

/-- **`P/M03901.w636162` (General Lift Form):**
    Evaluating `frobGroundEmbed p (fun _ => m + 1) (ZMod p) f` at **ANY** Witt lift
    `w : ι → WittVector p (ZMod p)` whose `0`-th Witt component is `(z l : ZMod p)` (with
    arbitrary higher Witt components!) equals `MvPolynomial.aeval (fun l => (z l : ZMod p) ^ p^m) f`. -/
theorem wittEval_frobGroundEmbed_any_lift {ι : Type} (p : ℕ) [Fact p.Prime] (m : ℕ)
    (z : ι → ℤ) (w : ι → WittVector p (ZMod p)) (hw : ∀ l, (w l).coeff 0 = (z l : ZMod p))
    (f : MvPolynomial ι (ZMod p)) :
    wittEval p (fun _ : ι => m + 1) (ZMod p) w
      (frobGroundEmbed p (fun _ : ι => m + 1) (ZMod p) f) =
    MvPolynomial.aeval (fun l => (z l : ZMod p) ^ (p ^ m)) f := by
  have hcomp :
      (wittEval p (fun _ : ι => m + 1) (ZMod p) w).comp
        (frobGroundEmbed p (fun _ : ι => m + 1) (ZMod p)) =
      MvPolynomial.aeval (fun l => (z l : ZMod p) ^ (p ^ m)) := by
    refine MvPolynomial.algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, frobGroundEmbed_X p (fun _ : ι => m + 1) (ZMod p) (l := l) (Nat.succ_pos m),
      map_pow, Nat.add_sub_cancel, MvPolynomial.aeval_X]
    congr 1
    rw [wittEval, MvPolynomial.aeval_X]
    exact hw l
  exact DFunLike.congr_fun hcomp f

/-- **`P/M03901.w636162` (Canonical Integer Witt Lift Over `ZMod p`):**
    Evaluating `frobGroundEmbed` at `intWittLift p (ZMod p) z` collapses to `p^m`-th power
    evaluation in `ZMod p`. -/
theorem wittEval_intWittLift_frobGroundEmbed {ι : Type} (p : ℕ) [Fact p.Prime] (m : ℕ)
    (z : ι → ℤ) (f : MvPolynomial ι (ZMod p)) :
    wittEval p (fun _ : ι => m + 1) (ZMod p) (intWittLift p (ZMod p) z)
      (frobGroundEmbed p (fun _ : ι => m + 1) (ZMod p) f) =
    MvPolynomial.aeval (fun l => (z l : ZMod p) ^ (p ^ m)) f :=
  wittEval_frobGroundEmbed_any_lift p m z (intWittLift p (ZMod p) z)
    (intWittLift_coeff_zero p (ZMod p) z) f

/-- Single-step positive-Witt elimination degree-squaring map `N₁ ↦ (N₁ + 1) * N₁`. -/
def elimDegreeStep (N₁ : ℕ) : ℕ := (N₁ + 1) * N₁

/-- Iterated positive-Witt coordinate elimination degree operator (`P/M58801.w245915`). -/
def elimDegreeIter : ℕ → ℕ → ℕ
  | 0, N₁ => N₁
  | S + 1, N₁ => elimDegreeIter S ((N₁ + 1) * N₁)

lemma le_elimDegreeIter (S : ℕ) : ∀ N₁ : ℕ, N₁ ≤ elimDegreeIter S N₁ := by
  induction S with
  | zero => intro N₁; exact le_rfl
  | succ S ih =>
    intro N₁
    have hstep : N₁ ≤ (N₁ + 1) * N₁ := Nat.le_mul_of_pos_left N₁ (Nat.succ_pos N₁)
    exact hstep.trans (ih ((N₁ + 1) * N₁))

@[simp]
lemma elimDegreeIter_max_eq (S N₁ : ℕ) :
    max N₁ (elimDegreeIter S ((N₁ + 1) * N₁)) = elimDegreeIter (S + 1) N₁ :=
  max_eq_right (le_elimDegreeIter (S + 1) N₁)

/-- **Constructive Base-Case Ground Extraction (`dep ≡ 1`, `P/M58801.w708363`):**
    Over any field `K`, any nonzero `p`-homogeneous polynomial `Q` of weight `γ` on depth-`1`
    Witt coordinates (`∀ l, dep l = 1`) is `frobGroundEmbed p dep K h` for an explicit nonzero
    homogeneous polynomial `h : MvPolynomial ι K` of degree `δ` with `(δ : ℝ) = γ`. -/
theorem ground_extract_of_dep_one {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}
    {K : Type} [Field K] (h1 : ∀ l : ι, dep l = 1)
    {Q : MvPolynomial (WittCoordVar ι dep) K} {γ : ℝ}
    (hQ : Q ≠ 0) (hγ : Q ∈ wittHomog p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ),
      h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧ frobGroundEmbed p dep K h = Q := by
  classical
  have hpos : ∀ l, 0 < dep l := fun l => by rw [h1 l]; exact Nat.zero_lt_one
  let e : WittCoordVar ι dep ≃ ι :=
    { toFun := fun v => v.1
      invFun := fun l => ⟨l, ⟨0, hpos l⟩⟩
      left_inv := fun ⟨l, ⟨j, hj⟩⟩ => by
        have hj0 : j = 0 := by rw [h1 l] at hj; omega
        subst hj0
        rfl
      right_inv := fun _ => rfl }
  let h : MvPolynomial ι K := MvPolynomial.rename e Q
  have h_emb : frobGroundEmbed p dep K h = Q := by
    have hcomp : (frobGroundEmbed p dep K).comp (MvPolynomial.rename e) = AlgHom.id K _ := by
      refine MvPolynomial.algHom_ext fun v => ?_
      rw [AlgHom.comp_apply, MvPolynomial.rename_X, frobGroundEmbed_X p dep K (hpos (e v)),
        AlgHom.id_apply]
      have hd0 : dep (e v) - 1 = 0 := by rw [h1 (e v)]
      rw [hd0, pow_zero, pow_one]
      exact congrArg MvPolynomial.X (e.left_inv v)
    exact DFunLike.congr_fun hcomp Q
  have hh0 : h ≠ 0 := by
    intro hz
    apply hQ
    rw [← h_emb, hz, map_zero]
  have hwt_one : ∀ v : WittCoordVar ι dep, wittDegWeight p v = 1 := by
    intro v
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have hj0 : (v.2 : ℕ) = 0 := Nat.lt_one_iff.1 (v.2.2.trans_eq (h1 v.1))
    rw [wittDegWeight, hj0, h1 v.1, zero_add, div_self (pow_ne_zero 1 hp)]
  have hQ_deg : ∀ b ∈ Q.support, (b.degree : ℝ) = γ := by
    intro b hb
    have hw : wittPolyWeight p 1 b = γ := hγ b hb
    rw [wittPolyWeight_eq_sum] at hw
    have hsum : (∑ v ∈ b.support, (b v : ℝ) * ((1 : ι → ℝ) v.1 * wittDegWeight p v)) =
        (b.degree : ℝ) := by
      have hdeg_def : b.degree = ∑ v ∈ b.support, b v := rfl
      rw [hdeg_def, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Pi.one_apply, hwt_one v, mul_one, mul_one]
    rwa [hsum] at hw
  have hh_deg : ∀ a ∈ h.support, (a.degree : ℝ) = γ := by
    intro a ha
    have ha' : a ∈ Finset.image (Finsupp.mapDomain e) Q.support := by
      rwa [← MvPolynomial.support_rename_of_injective e.injective]
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha'
    have hmap_deg : (Finsupp.mapDomain e b).degree = b.degree := by
      change (Finsupp.mapDomain e b).sum (fun _ n => n) = b.sum (fun _ n => n)
      exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
    rw [hmap_deg]
    exact hQ_deg b hb
  obtain ⟨a₀, ha₀⟩ := MvPolynomial.support_nonempty.2 hh0
  refine ⟨h, a₀.degree, hh0, fun a ha => ?_, hh_deg a₀ ha₀, h_emb⟩
  have hw1 : (Finsupp.weight (1 : ι → ℕ)) a = a.degree := by
    simp only [Finsupp.weight_apply, Pi.one_apply, nsmul_eq_mul, mul_one]
    rfl
  rw [hw1]
  exact Nat.cast_injective ((hh_deg a (MvPolynomial.mem_support_iff.2 ha)).trans (hh_deg a₀ ha₀).symm)

/-!
### Zorn-Free Domain Kernel, Determinant Injectivity, & Artin–Schreier–Witt Wronskian Elimination
-/

/-- Denominator-free Gaussian elimination over any integral domain `A` (`0` `FractionRing`, `0` Zorn):
    every `m × n` matrix with `m < n` admits a nonzero right-kernel vector in `A^n`. -/
theorem exists_domain_ker_vec_of_lt {A : Type*} [CommRing A] [IsDomain A] :
    ∀ {m n : ℕ} (_hlt : m < n) (B : Fin m → Fin n → A),
      ∃ φ : Fin n → A, (∃ j : Fin n, φ j ≠ 0) ∧ ∀ r : Fin m, ∑ c : Fin n, B r c * φ c = 0
  | 0, n, hlt, _ => by
      classical
      let j₀ : Fin n := ⟨0, hlt⟩
      refine ⟨fun c => if c = j₀ then 1 else 0, ⟨j₀, by simp⟩, fun r => Fin.elim0 r⟩
  | m + 1, n, hlt, B => by
      classical
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 :=
        ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
      have hmk : m < k := by omega
      by_cases hpiv : ∃ c₀ : Fin (k + 1), B 0 c₀ ≠ 0
      · obtain ⟨c₀, hc₀⟩ := hpiv
        let σ : Fin (k + 1) ≃ Fin (k + 1) := Equiv.swap c₀ (Fin.last k)
        let p₀ : A := B 0 (σ (Fin.last k))
        have hp₀ : p₀ ≠ 0 := by simpa [p₀, σ, Equiv.swap_apply_right] using hc₀
        let B' : Fin m → Fin k → A := fun r c =>
          p₀ * B r.succ (σ c.castSucc) - B r.succ (σ (Fin.last k)) * B 0 (σ c.castSucc)
        obtain ⟨ψ, ⟨j₀, hj₀⟩, hψ⟩ := exists_domain_ker_vec_of_lt hmk B'
        let z : A := -(∑ c : Fin k, B 0 (σ c.castSucc) * ψ c)
        let φ' : Fin (k + 1) → A := Fin.snoc (fun c => p₀ * ψ c) z
        let φ : Fin (k + 1) → A := fun c => φ' (σ.symm c)
        have hreidx : ∀ r : Fin (m + 1),
            (∑ c : Fin (k + 1), B r c * φ c) =
              (∑ c : Fin k, B r (σ c.castSucc) * (p₀ * ψ c)) + B r (σ (Fin.last k)) * z := by
          intro r
          rw [← Equiv.sum_comp σ (fun c => B r c * φ c)]
          have hφσ : ∀ c : Fin (k + 1), φ (σ c) = φ' c := fun c => by simp [φ]
          simp_rw [hφσ]
          rw [Fin.sum_univ_castSucc]
          simp [φ']
        refine ⟨φ, ⟨σ j₀.castSucc, by simp [φ, φ', mul_ne_zero hp₀ hj₀]⟩, fun r => ?_⟩
        rw [hreidx r]
        refine Fin.cases ?_ (fun r' => ?_) r
        · dsimp only [p₀, z]
          have hcomm : (∑ c : Fin k, B 0 (σ c.castSucc) * (B 0 (σ (Fin.last k)) * ψ c)) =
              (∑ c : Fin k, B 0 (σ c.castSucc) * ψ c) * B 0 (σ (Fin.last k)) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun c _ => by ring
          rw [hcomm]
          ring
        · have hB' : (∑ c : Fin k, B r'.succ (σ c.castSucc) * (p₀ * ψ c)) +
              B r'.succ (σ (Fin.last k)) * z =
              ∑ c : Fin k, B' r' c * ψ c := by
            dsimp only [B', z]
            rw [mul_neg, Finset.mul_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun c _ => by ring
          rw [hB']
          exact hψ r'
      · have hall0 : ∀ c₀ : Fin (k + 1), B 0 c₀ = 0 := fun c₀ =>
          Classical.not_not.1 fun hne => hpiv ⟨c₀, hne⟩
        obtain ⟨ψ, ⟨j₀, hj₀⟩, hψ⟩ :=
          exists_domain_ker_vec_of_lt hmk (fun r c => B r.succ c.castSucc)
        let φ : Fin (k + 1) → A := Fin.snoc ψ 0
        refine ⟨φ, ⟨j₀.castSucc, by simpa [φ] using hj₀⟩, fun r => ?_⟩
        refine Fin.cases ?_ (fun r' => ?_) r
        · simp [hall0]
        · rw [Fin.sum_univ_castSucc]
          simp only [φ, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
          exact hψ r'

/-- Zorn-free Schur-complement determinant theorem over any integral domain `A`:
    if `M : Matrix (Fin n) (Fin n) A` has trivial left kernel (`M.vecMul g = 0 → g = 0`),
    then `M.det ≠ 0`. -/
theorem det_ne_zero_of_vecMul_eq_zero {A : Type*} [CommRing A] [IsDomain A] :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) A),
      (∀ g : Fin n → A, M.vecMul g = 0 → g = 0) → M.det ≠ 0
  | 0, M, _ => by simp
  | n + 1, M, hinj => by
      classical
      have hex : ∃ k₀ : Fin (n + 1), M 0 k₀ ≠ 0 := by
        by_contra hall
        have hall0 : ∀ k : Fin (n + 1), M 0 k = 0 := fun k =>
          Classical.not_not.1 fun hne => hall ⟨k, hne⟩
        let g₀ : Fin (n + 1) → A := Fin.cons 1 0
        have hvec : M.vecMul g₀ = 0 := by
          funext k
          simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, g₀, Fin.cons_zero,
            Fin.cons_succ, one_mul, hall0 k, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
            add_zero]
        have hg0 := congrFun (hinj g₀ hvec) 0
        simp [g₀] at hg0
      obtain ⟨k₀, hk₀⟩ := hex
      let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k₀
      let N : Matrix (Fin (n + 1)) (Fin (n + 1)) A := M.submatrix id σ
      let p₀ : A := N 0 0
      have hp₀ : p₀ ≠ 0 := by simpa [p₀, N, σ] using hk₀
      have hN_inj : ∀ g : Fin (n + 1) → A, N.vecMul g = 0 → g = 0 := by
        intro g hg
        apply hinj g
        funext k
        have hk := congrFun hg (σ.symm k)
        simpa [N, Matrix.vecMul, dotProduct] using hk
      let S : Matrix (Fin n) (Fin n) A :=
        Matrix.of fun i j => p₀ * N i.succ j.succ - N i.succ 0 * N 0 j.succ
      have hS_inj : ∀ ψ : Fin n → A, S.vecMul ψ = 0 → ψ = 0 := by
        intro ψ hψ
        let g : Fin (n + 1) → A :=
          Fin.cons (-(∑ i : Fin n, ψ i * N i.succ 0)) (fun i => p₀ * ψ i)
        have hNg : N.vecMul g = 0 := by
          funext c
          refine Fin.cases ?_ (fun j => ?_) c
          · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, g, Fin.cons_zero,
              Fin.cons_succ]
            change -(∑ i : Fin n, ψ i * N i.succ 0) * p₀ +
              ∑ i : Fin n, (p₀ * ψ i) * N i.succ 0 = 0
            have hsum : (∑ i : Fin n, (p₀ * ψ i) * N i.succ 0) =
                (∑ i : Fin n, ψ i * N i.succ 0) * p₀ := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => by ring
            rw [hsum]
            ring
          · have hj := congrFun hψ j
            simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_succ, g, Fin.cons_zero,
              Fin.cons_succ, Pi.zero_apply] at hj ⊢
            rw [← hj]
            dsimp only [S, Matrix.of_apply]
            rw [neg_mul, Finset.sum_mul, ← sub_eq_neg_add]
            have h1 : (∑ i : Fin n, (p₀ * ψ i) * N i.succ j.succ) -
                (∑ i : Fin n, ψ i * N i.succ 0 * N 0 j.succ) =
                ∑ i : Fin n, ψ i * (p₀ * N i.succ j.succ - N i.succ 0 * N 0 j.succ) := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun i _ => by ring
            exact h1
        have hg0 := hN_inj g hNg
        funext i
        have hi := congrFun hg0 i.succ
        simp only [g, Fin.cons_succ, Pi.zero_apply] at hi
        exact (mul_eq_zero.1 hi).resolve_left hp₀
      have hS_det : S.det ≠ 0 := det_ne_zero_of_vecMul_eq_zero S hS_inj
      let L : Matrix (Fin (n + 1)) (Fin (n + 1)) A :=
        Matrix.of fun r c =>
          Fin.cases (Fin.cases 1 (fun _ => 0) c)
            (fun i => Fin.cases (-N i.succ 0) (fun j => if i = j then p₀ else 0) c) r
      have hL_det : L.det = p₀ ^ n := by
        rw [Matrix.det_succ_row_zero L, Fin.sum_univ_succ]
        have hsub : L.submatrix Fin.succ (0 : Fin (n + 1)).succAbove =
            Matrix.diagonal (fun _ : Fin n => p₀) := by
          ext i j
          simp [L, Matrix.diagonal]
        have hrest : (∑ j : Fin n, (-1 : A) ^ (j.succ : ℕ) * L 0 j.succ *
            (L.submatrix Fin.succ j.succ.succAbove).det) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have h0 : L 0 j.succ = 0 := rfl
          rw [h0, mul_zero, zero_mul]
        rw [hrest, add_zero, Fin.val_zero, pow_zero, one_mul, show L 0 0 = 1 from rfl, one_mul,
          hsub, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hLN_det : (L * N).det = p₀ * S.det := by
        rw [Matrix.det_succ_column_zero (L * N), Fin.sum_univ_succ]
        have h00 : (L * N) 0 0 = p₀ := by
          simp [L, Matrix.mul_apply, Fin.sum_univ_succ, p₀]
        have hcol0 : ∀ i : Fin n, (L * N) i.succ 0 = 0 := by
          intro i
          simp only [Matrix.mul_apply, Fin.sum_univ_succ, L, Matrix.of_apply, Fin.cases_zero,
            Fin.cases_succ]
          rw [Finset.sum_eq_single i]
          · simp [p₀]; ring
          · intro j _ hji; simp [Ne.symm hji]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        have hsubS : (L * N).submatrix (0 : Fin (n + 1)).succAbove Fin.succ = S := by
          ext i j
          simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.mul_apply,
            Fin.sum_univ_succ, L, S, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
          rw [Finset.sum_eq_single i]
          · simp; ring
          · intro k _ hki; simp [Ne.symm hki]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        have hrest : (∑ i : Fin n, (-1 : A) ^ (i.succ : ℕ) * (L * N) i.succ 0 *
            ((L * N).submatrix i.succ.succAbove Fin.succ).det) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [hcol0 i, mul_zero, zero_mul]
        rw [hrest, add_zero, Fin.val_zero, pow_zero, one_mul, h00, hsubS]
      have hN_det : N.det ≠ 0 := by
        intro hN0
        have heq : L.det * N.det = p₀ * S.det := by rw [← Matrix.det_mul, hLN_det]
        rw [hN0, mul_zero] at heq
        exact mul_ne_zero hp₀ hS_det heq.symm
      have hperm : N.det = Equiv.Perm.sign σ * M.det := Matrix.det_permute' σ M
      intro hM0
      rw [hM0, mul_zero] at hperm
      exact hN_det hperm

/-- Zorn-free finite linear independence over an integral domain `A`. -/
def DomainLinIndep (A : Type*) {M ι : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [Fintype ι] (v : ι → M) : Prop :=
  ∀ g : ι → A, ∑ i : ι, g i • v i = 0 → ∀ i : ι, g i = 0

/-- Torsion saturation `{x : M | ∃ a ≠ 0, a • x ∈ W}` over an integral domain (`P/M19226.v609327`). -/
def domainSat {A M : Type*} [CommRing A] [IsDomain A] [AddCommGroup M] [Module A M]
    (W : Submodule A M) : Submodule A M where
  carrier := {x | ∃ a : A, a ≠ 0 ∧ a • x ∈ W}
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    have he : (a * b) • (x + y) = b • (a • x) + a • (b • y) := by
      rw [smul_add, smul_smul, smul_smul, mul_comm b a]
    rw [he]
    exact W.add_mem (W.smul_mem _ hx) (W.smul_mem _ hy)
  smul_mem' := by
    rintro c x ⟨a, ha, hx⟩
    exact ⟨a, ha, by rw [smul_comm]; exact W.smul_mem _ hx⟩

private lemma le_domainSat {A M : Type*} [CommRing A] [IsDomain A] [AddCommGroup M] [Module A M]
    (W : Submodule A M) : W ≤ domainSat W :=
  fun x hx => ⟨1, one_ne_zero, by simpa using hx⟩

private lemma mem_domainSat_of_smul {A M : Type*} [CommRing A] [IsDomain A]
    [AddCommGroup M] [Module A M] {W : Submodule A M} {a : A} {x : M}
    (ha : a ≠ 0) (h : a • x ∈ domainSat W) : x ∈ domainSat W := by
  obtain ⟨b, hb, hx⟩ := h
  exact ⟨b * a, mul_ne_zero hb ha, by rwa [mul_smul]⟩

private lemma exists_prefix_mem_domainSat_of_not_linIndep {A M : Type*} [CommRing A] [IsDomain A]
    [AddCommGroup M] [Module A M] :
    ∀ {n : ℕ} (v : ℕ → M), ¬ DomainLinIndep A (fun i : Fin n => v i) →
      ∃ m < n, v m ∈ domainSat (Submodule.span A (Set.range fun i : Fin m => v i))
  | 0, _, h => absurd (fun _ _ i => Fin.elim0 i) h
  | n + 1, v, h => by
      by_cases hn : DomainLinIndep A (fun i : Fin n => v i)
      · refine ⟨n, Nat.lt_succ_self n, ?_⟩
        by_contra hnot
        apply h
        intro g hg
        have hsplit : (∑ i : Fin (n + 1), g i • v i) =
            (∑ i : Fin n, g i.castSucc • v i) + g (Fin.last n) • v n :=
          Fin.sum_univ_castSucc _
        rw [hsplit] at hg
        by_cases hlast : g (Fin.last n) = 0
        · rw [hlast, zero_smul, add_zero] at hg
          intro i
          refine Fin.lastCases hlast (fun j => hn (fun k => g k.castSucc) hg j) i
        · exfalso
          apply hnot
          refine ⟨g (Fin.last n), hlast, ?_⟩
          have hmem : -(∑ i : Fin n, g i.castSucc • v i) ∈
              Submodule.span A (Set.range fun i : Fin n => v i) :=
            Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
          have heq : g (Fin.last n) • v n = -(∑ i : Fin n, g i.castSucc • v i) :=
            eq_neg_of_add_eq_zero_right hg
          rwa [heq]
      · obtain ⟨m, hm, hmem⟩ := exists_prefix_mem_domainSat_of_not_linIndep v hn
        exact ⟨m, hm.trans (Nat.lt_succ_self n), hmem⟩

private lemma iterate_mem_domainSat {A M : Type*} [CommRing A] [IsDomain A]
    [AddCommGroup M] [Module A M] (T : M →+ M)
    (hT : ∀ a : A, ∃ b : A, ∀ x : M, T (a • x) = a • T x + b • x) {x : M} {m : ℕ}
    (hm : T^[m] x ∈ domainSat (Submodule.span A (Set.range fun i : Fin m => T^[i] x)))
    (k : ℕ) :
    T^[k] x ∈ domainSat (Submodule.span A (Set.range fun i : Fin m => T^[i] x)) := by
  set W := Submodule.span A (Set.range fun i : Fin m => T^[i] x)
  have hle : ∀ i ≤ m, T^[i] x ∈ domainSat W := fun i hi => by
    rcases hi.lt_or_eq with hi' | rfl
    · exact le_domainSat W (Submodule.subset_span ⟨⟨i, hi'⟩, rfl⟩)
    · exact hm
  have hW : ∀ z ∈ W, T z ∈ domainSat W := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      have hi1 := hle ((i : ℕ) + 1) i.2
      rwa [Function.iterate_succ_apply'] at hi1
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact (domainSat W).add_mem hy hz
    | smul a z hz' hz =>
      obtain ⟨b, hb⟩ := hT a
      rw [hb]
      exact (domainSat W).add_mem ((domainSat W).smul_mem _ hz)
        ((domainSat W).smul_mem _ (le_domainSat W hz'))
  have hSat : ∀ z ∈ domainSat W, T z ∈ domainSat W := fun z hz => by
    have ⟨a, ha, haz⟩ := hz
    obtain ⟨b, hb⟩ := hT a
    have h1 := hW _ haz
    rw [hb] at h1
    exact mem_domainSat_of_smul ha ((Submodule.add_mem_iff_left _ ((domainSat W).smul_mem b hz)).1 h1)
  induction k with
  | zero => exact hle 0 (Nat.zero_le m)
  | succ k ih => rw [Function.iterate_succ_apply']; exact hSat _ ih

private lemma mem_span_range_fin_coords {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {m : ℕ} {v : Fin m → M} {x : M} (hx : x ∈ Submodule.span A (Set.range v)) :
    ∃ c : Fin m → A, x = ∑ j : Fin m, c j • v j := by
  classical
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j₀, rfl⟩ := hy
    refine ⟨fun j => if j = j₀ then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj; simp [hj]
    · intro hj₀; exact (hj₀ (Finset.mem_univ j₀)).elim
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ ihy ihz =>
    obtain ⟨cy, rfl⟩ := ihy
    obtain ⟨cz, rfl⟩ := ihz
    refine ⟨fun j => cy j + cz j, ?_⟩
    simp only [add_smul, Finset.sum_add_distrib]
  | smul a y _ ihy =>
    obtain ⟨cy, rfl⟩ := ihy
    refine ⟨fun j => a * cy j, ?_⟩
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => (mul_smul a (cy j) (v j)).symm

/-- Zorn-free dimension comparison over an integral domain `A` (`P/M19226.w569194`):
    if `w : Fin n → M` is `A`-linearly independent and lies in `domainSat (span (range v))`
    for `v : Fin m → M`, then `n ≤ m`. -/
private lemma card_le_of_domainLinIndep_mem_sat {A M : Type*} [CommRing A] [IsDomain A]
    [AddCommGroup M] [Module A M] {m n : ℕ} {v : Fin m → M} {w : Fin n → M}
    (hw : DomainLinIndep A w)
    (hmem : ∀ i : Fin n, w i ∈ domainSat (Submodule.span A (Set.range v))) :
    n ≤ m := by
  by_contra hlt
  replace hlt := not_le.1 hlt
  choose a ha haw using hmem
  choose B hB using fun i : Fin n => mem_span_range_fin_coords (haw i)
  obtain ⟨φ, ⟨i₀, hi₀⟩, hker⟩ := exists_domain_ker_vec_of_lt hlt (fun j i => B i j)
  have hrel : ∑ i : Fin n, (φ i * a i) • w i = 0 := by
    calc ∑ i : Fin n, (φ i * a i) • w i
        = ∑ i : Fin n, φ i • (a i • w i) :=
          Finset.sum_congr rfl fun i _ => mul_smul (φ i) (a i) (w i)
      _ = ∑ i : Fin n, φ i • (∑ j : Fin m, B i j • v j) :=
          Finset.sum_congr rfl fun i _ => by rw [← hB i]
      _ = ∑ j : Fin m, (∑ i : Fin n, B i j * φ i) • v j := by
          simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
            rw [mul_comm (φ i) (B i j)]
      _ = 0 := by simp [hker]
  exact mul_ne_zero hi₀ (ha i₀) (hw (fun i => φ i * a i) hrel i₀)

/-- Additive derivation `T : A[X] →+ A[X]` sending `C a` and `X` to constants (`P/M19226.w279396`). -/
structure PolyConstVarDerivation {A : Type*} [CommRing A] (T : A[X] →+ A[X]) : Prop where
  mul : ∀ f g : A[X], T (f * g) = f * T g + g * T f
  const : ∀ a : A, ∃ b : A, T (Polynomial.C a) = Polynomial.C b
  var : ∃ c : A, T Polynomial.X = Polynomial.C c

private lemma PolyConstVarDerivation.smul {A : Type*} [CommRing A] {T : A[X] →+ A[X]}
    (h : PolyConstVarDerivation T) (a : A) :
    ∃ b : A, ∀ f : A[X], T (a • f) = a • T f + b • f := by
  obtain ⟨b, hb⟩ := h.const a
  refine ⟨b, fun f => ?_⟩
  rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, h.mul, hb,
    mul_comm f]

private lemma PolyConstVarDerivation.natDegree_X_pow_le {A : Type*} [CommRing A]
    {T : A[X] →+ A[X]} (h : PolyConstVarDerivation T) (k : ℕ) :
    (T (Polynomial.X ^ k)).natDegree ≤ k := by
  induction k with
  | zero =>
    obtain ⟨b, hb⟩ := h.const 1
    rw [pow_zero, ← Polynomial.C_1, hb, Polynomial.natDegree_C]
  | succ k ih =>
    obtain ⟨c, hc⟩ := h.var
    rw [pow_succ, h.mul, hc]
    refine Polynomial.natDegree_add_le_of_degree_le ?_ ?_
    · exact (Polynomial.natDegree_mul_C_le _ _).trans
        ((Polynomial.natDegree_X_pow_le k).trans (Nat.le_succ k))
    · refine Polynomial.natDegree_mul_le.trans ?_
      have hx := Polynomial.natDegree_X_le (R := A)
      omega

private lemma PolyConstVarDerivation.natDegree_le {A : Type*} [CommRing A]
    {T : A[X] →+ A[X]} (h : PolyConstVarDerivation T) (f : A[X]) :
    (T f).natDegree ≤ f.natDegree := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hk' : k ≤ f.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  obtain ⟨b, hb⟩ := h.smul (f.coeff k)
  rw [← Polynomial.smul_eq_C_mul, hb]
  refine Polynomial.natDegree_add_le_of_degree_le ?_ ?_
  · exact (Polynomial.natDegree_smul_le _ _).trans ((h.natDegree_X_pow_le k).trans hk')
  · exact (Polynomial.natDegree_smul_le _ _).trans ((Polynomial.natDegree_X_pow_le k).trans hk')

private lemma PolyConstVarDerivation.iterate_natDegree_le {A : Type*} [CommRing A]
    {T : A[X] →+ A[X]} (h : PolyConstVarDerivation T) (f : A[X]) (i : ℕ) :
    (T^[i] f).natDegree ≤ f.natDegree := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact (h.natDegree_le _).trans ih

private lemma sum_smul_eq_vecMul_monomials {A : Type*} [CommRing A] {d : ℕ}
    {v : Fin (d + 1) → A[X]} (hv : ∀ i, (v i).natDegree ≤ d) (g : Fin (d + 1) → A) :
    ∑ i : Fin (d + 1), g i • v i =
      ∑ k : Fin (d + 1),
        Polynomial.monomial k (Matrix.vecMul g (Matrix.of fun i k : Fin (d + 1) => (v i).coeff k) k) := by
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs =>
    rw [(v i).as_sum_range' (d + 1) (Nat.lt_succ_of_le (hv i)), Finset.sum_range, Finset.smul_sum]
  simp [Polynomial.smul_monomial]

private lemma wronskian_det_linear_comb {A : Type*} [CommRing A] {d : ℕ}
    {v : Fin (d + 1) → A[X]} (hv : ∀ i, (v i).natDegree ≤ d) :
    ∃ g : Fin (d + 1) → A,
      Polynomial.C (Matrix.of fun i k : Fin (d + 1) => (v i).coeff k).det =
        ∑ i : Fin (d + 1), g i • v i := by
  set M : Matrix (Fin (d + 1)) (Fin (d + 1)) A :=
    Matrix.of fun i k : Fin (d + 1) => (v i).coeff k with hM
  refine ⟨M.adjugate 0, ?_⟩
  rw [sum_smul_eq_vecMul_monomials hv, ← hM]
  have hrow : ∀ k : Fin (d + 1), Matrix.vecMul (M.adjugate 0) M k = if 0 = k then M.det else 0 := by
    intro k
    have h1 := congrFun (congrFun (Matrix.adjugate_mul M) 0) k
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h1
    exact h1
  simp only [hrow]
  rw [Fin.sum_univ_succ]
  simp [(Fin.succ_ne_zero _).symm]

private lemma domainLinIndep_iterate_derivative {A : Type*} [CommRing A] [IsDomain A]
    {p : ℕ} [Fact p.Prime] [CharP A p] {f : A[X]} (hf : f ≠ 0) (hp : f.natDegree < p) :
    DomainLinIndep A (fun i : Fin (f.natDegree + 1) => Polynomial.derivative^[i] f) := by
  intro g hg i
  induction i using Fin.strong_induction_on with
  | _ i ih =>
    have hi : (i : ℕ) ≤ f.natDegree := Nat.lt_succ_iff.1 i.2
    have h := congrArg (fun q : A[X] => q.coeff (f.natDegree - (i : ℕ))) hg
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_smul, Polynomial.coeff_zero,
      Polynomial.coeff_iterate_derivative] at h
    rw [Finset.sum_eq_single i] at h
    · rw [Nat.sub_add_cancel hi, smul_eq_mul, nsmul_eq_mul, mul_eq_zero, mul_eq_zero] at h
      rcases h with h | h | h
      · exact h
      · rw [CharP.cast_eq_zero_iff A p] at h
        have hd := h.trans (Dvd.intro_left _ (Nat.factorial_mul_descFactorial hi))
        exact absurd (((Fact.out : p.Prime).dvd_factorial).1 hd) (not_le.2 hp)
      · exact absurd h (mt Polynomial.leadingCoeff_eq_zero.1 hf)
    · intro j _ hj
      rcases lt_or_gt_of_ne hj with hjlt | hjgt
      · rw [ih j hjlt, zero_smul]
      · have hj' : (i : ℕ) < (j : ℕ) := hjgt
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), smul_zero, smul_zero]
    · simp

private lemma wronskian_det_ne_zero {A : Type*} [CommRing A] [IsDomain A]
    {p : ℕ} [Fact p.Prime] [CharP A p] {T : A[X] →+ A[X]}
    (h : PolyConstVarDerivation T) (hT : ∀ f : A[X], T^[p] f = Polynomial.derivative f)
    {f : A[X]} (hf : f ≠ 0) (hp : f.natDegree < p) :
    (Matrix.of fun i k : Fin (f.natDegree + 1) => (T^[i] f).coeff k).det ≠ 0 := by
  have hli : DomainLinIndep A (fun i : Fin (f.natDegree + 1) => T^[i] f) := by
    by_contra hnot
    obtain ⟨m, hm, hmem⟩ := exists_prefix_mem_domainSat_of_not_linIndep (fun i => T^[i] f) hnot
    have hd : (T^[p] : A[X] → A[X]) = Polynomial.derivative := funext hT
    refine absurd
      (card_le_of_domainLinIndep_mem_sat (v := fun i : Fin m => T^[i] f)
        (domainLinIndep_iterate_derivative hf hp) fun i => ?_)
      (not_le.2 hm)
    rw [← hd, ← Function.iterate_mul]
    exact iterate_mem_domainSat T h.smul hmem _
  refine det_ne_zero_of_vecMul_eq_zero _ fun g hg => ?_
  funext i
  refine hli g ?_ i
  rw [sum_smul_eq_vecMul_monomials (fun j => h.iterate_natDegree_le f j), hg]
  simp

/-- Artin–Schreier–Witt sub-top derivation `E_y = ∂_x - X_x^(p - 1) * ∂_y` on
    `MvPolynomial (WittCoordVar ι dep) K`, where `y = (l, j)` (`j ≥ 1`) and `x = (l, j - 1)`. -/
def wittSubTopCoord {ι : Type} {dep : ι → ℕ} (y : WittCoordVar ι dep)
    (_hy0 : (y.2 : ℕ) ≠ 0) : WittCoordVar ι dep :=
  ⟨y.1, ⟨(y.2 : ℕ) - 1, by have := y.2.2; omega⟩⟩

lemma wittSubTopCoord_ne {ι : Type} {dep : ι → ℕ} (y : WittCoordVar ι dep)
    (hy0 : (y.2 : ℕ) ≠ 0) : wittSubTopCoord y hy0 ≠ y := by
  intro h
  have h2 : ((wittSubTopCoord y hy0).2 : ℕ) = (y.2 : ℕ) := by
    have := congrArg (fun v : WittCoordVar ι dep => (v.2 : ℕ)) h
    exact this
  dsimp [wittSubTopCoord] at h2
  omega

def wittSubTopDeriv (p : ℕ) {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    (y : WittCoordVar ι dep) (hy0 : (y.2 : ℕ) ≠ 0) :
    Derivation K (MvPolynomial (WittCoordVar ι dep) K) (MvPolynomial (WittCoordVar ι dep) K) :=
  MvPolynomial.pderiv (wittSubTopCoord y hy0) -
    ((MvPolynomial.X (wittSubTopCoord y hy0) : MvPolynomial (WittCoordVar ι dep) K) ^ (p - 1)) •
      MvPolynomial.pderiv y

lemma wittSubTopDeriv_apply (p : ℕ) {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    (y : WittCoordVar ι dep) (hy0 : (y.2 : ℕ) ≠ 0)
    (Q : MvPolynomial (WittCoordVar ι dep) K) :
    wittSubTopDeriv p y hy0 Q =
      MvPolynomial.pderiv (wittSubTopCoord y hy0) Q -
        MvPolynomial.X (wittSubTopCoord y hy0) ^ (p - 1) * MvPolynomial.pderiv y Q := by
  simp [wittSubTopDeriv]

private lemma derivation_iterate_mul {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (D : Derivation K R R) :
    ∀ (n : ℕ) (a b : R),
      (D : R → R)^[n] (a * b) =
        ∑ i ∈ Finset.range (n + 1),
          (Nat.choose n i : R) * ((D : R → R)^[i] a * (D : R → R)^[n - i] b)
  | 0, a, b => by simp
  | n + 1, a, b => by
      rw [Function.iterate_succ_apply', derivation_iterate_mul D n a b, map_sum]
      have hterm : ∀ i : ℕ,
          D ((Nat.choose n i : R) * ((D : R → R)^[i] a * (D : R → R)^[n - i] b)) =
            (Nat.choose n i : R) *
              ((D : R → R)^[i + 1] a * (D : R → R)^[n - i] b +
               (D : R → R)^[i] a * (D : R → R)^[n - i + 1] b) := by
        intro i
        have hc : (Nat.choose n i : R) * ((D : R → R)^[i] a * (D : R → R)^[n - i] b) =
            (Nat.choose n i : ℕ) • ((D : R → R)^[i] a * (D : R → R)^[n - i] b) := by
          rw [nsmul_eq_mul]
        rw [hc, map_nsmul, Derivation.leibniz, nsmul_eq_mul, smul_eq_mul, smul_eq_mul,
          Function.iterate_succ_apply', Function.iterate_succ_apply']
        ring
      simp_rw [hterm, mul_add, Finset.sum_add_distrib]
      have h1 : (∑ i ∈ Finset.range (n + 1),
          (Nat.choose n i : R) * ((D : R → R)^[i + 1] a * (D : R → R)^[n - i] b)) =
          ∑ i ∈ Finset.range (n + 1),
            (Nat.choose n i : R) * ((D : R → R)^[i + 1] a * (D : R → R)^[n + 1 - (i + 1)] b) :=
        Finset.sum_congr rfl fun i _ => by rw [Nat.succ_sub_succ_eq_sub]
      have h2 : (∑ i ∈ Finset.range (n + 1),
          (Nat.choose n i : R) * ((D : R → R)^[i] a * (D : R → R)^[n - i + 1] b)) =
          (D : R → R)^[0] a * (D : R → R)^[n + 1] b +
            ∑ i ∈ Finset.range n,
              (Nat.choose n (i + 1) : R) *
                ((D : R → R)^[i + 1] a * (D : R → R)^[n + 1 - (i + 1)] b) := by
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
        rw [add_comm]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have hlt : i < n := Finset.mem_range.1 hi
        have hsub : n - (i + 1) + 1 = n + 1 - (i + 1) := by omega
        rw [hsub]
      rw [h1, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, h2]
      rw [Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ _ n]
      simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
        Nat.sub_self]
      have hmid : (∑ i ∈ Finset.range n,
            (Nat.choose n i : R) * ((D : R → R)^[i + 1] a * (D : R → R)^[n + 1 - (i + 1)] b)) +
          (∑ i ∈ Finset.range n,
            (Nat.choose n (i + 1) : R) *
              ((D : R → R)^[i + 1] a * (D : R → R)^[n + 1 - (i + 1)] b)) =
          ∑ i ∈ Finset.range n,
            (Nat.choose (n + 1) (i + 1) : R) *
              ((D : R → R)^[i + 1] a * (D : R → R)^[n + 1 - (i + 1)] b) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.choose_succ_succ, Nat.cast_add, add_mul]
      linear_combination hmid

private lemma derivation_iterate_prime_leibniz {p : ℕ} [Fact p.Prime] {K R : Type*}
    [CommRing K] [CommRing R] [Algebra K R] [CharP R p] (D : Derivation K R R) (a b : R) :
    (D : R → R)^[p] (a * b) = a * (D : R → R)^[p] b + (D : R → R)^[p] a * b := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_le).symm⟩
  rw [derivation_iterate_mul D (m + 1) a b, Finset.sum_range_succ' _ (m + 1),
    Finset.sum_range_succ _ m]
  have hmid : (∑ i ∈ Finset.range m,
      (Nat.choose (m + 1) (i + 1) : R) *
        ((D : R → R)^[i + 1] a * (D : R → R)^[m + 1 - (i + 1)] b)) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hilt : i + 1 < m + 1 := Nat.succ_lt_succ (Finset.mem_range.1 hi)
    have hdvd : (m + 1) ∣ Nat.choose (m + 1) (i + 1) :=
      hp.dvd_choose_self (Nat.succ_ne_zero i) hilt
    have hz : (Nat.choose (m + 1) (i + 1) : R) = 0 :=
      (CharP.cast_eq_zero_iff R (m + 1) _).2 hdvd
    rw [hz, zero_mul]
  rw [hmid, zero_add]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
    Nat.sub_self, Function.iterate_zero_apply]
  ring

private lemma pderiv_self_pow {σ K : Type*} [CommRing K] (x : σ) :
    ∀ k : ℕ, MvPolynomial.pderiv x ((MvPolynomial.X x : MvPolynomial σ K) ^ k) =
      (k : MvPolynomial σ K) * MvPolynomial.X x ^ (k - 1)
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ, MvPolynomial.pderiv_mul, pderiv_self_pow x k, MvPolynomial.pderiv_X_self]
      rcases k with _ | k
      · simp
      · push_cast
        rw [pow_succ]
        ring

/-- **Wilson's Theorem Characteristic-`p` Identity `(E_y)^[p] = pderiv y`:**
    Over **ANY** characteristic-`p` field `K` (including finite `K = ZMod p`, with `0` `[Infinite K]`),
    the `p`-th iterate of `wittSubTopDeriv p y hy0` equals `MvPolynomial.pderiv y`. -/
theorem wittSubTopDeriv_iterate_prime {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}
    {K : Type} [Field K] [CharP K p] (y : WittCoordVar ι dep) (hy0 : (y.2 : ℕ) ≠ 0)
    (Q : MvPolynomial (WittCoordVar ι dep) K) :
    (wittSubTopDeriv p y hy0 :
        MvPolynomial (WittCoordVar ι dep) K → MvPolynomial (WittCoordVar ι dep) K)^[p] Q =
      MvPolynomial.pderiv y Q := by
  have hp : p.Prime := Fact.out
  set E : Derivation K (MvPolynomial (WittCoordVar ι dep) K)
      (MvPolynomial (WittCoordVar ι dep) K) := wittSubTopDeriv p y hy0
  set x := wittSubTopCoord y hy0
  have hxy : x ≠ y := wittSubTopCoord_ne y hy0
  have hE_zero_iter : ∀ m : ℕ, (E : _ → _)^[m] 0 = 0 := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]
  have hE_add_iter : ∀ (m : ℕ) (P R : MvPolynomial (WittCoordVar ι dep) K),
      (E : _ → _)^[m] (P + R) = (E : _ → _)^[m] P + (E : _ → _)^[m] R := fun m P R => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, map_add,
        Function.iterate_succ_apply', Function.iterate_succ_apply']
  have hpderiv_x_pow : ∀ m : ℕ,
      MvPolynomial.pderiv y ((MvPolynomial.X x : MvPolynomial (WittCoordVar ι dep) K) ^ m) = 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, MvPolynomial.pderiv_mul, ih, MvPolynomial.pderiv_X_of_ne hxy,
        mul_zero, zero_mul, add_zero]
  have hE_C : ∀ c : K, (E : _ → _)^[p] (MvPolynomial.C c) = 0 := by
    intro c
    obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_le).symm⟩
    have hEC0 : E (MvPolynomial.C c) = 0 := by
      rw [← MvPolynomial.algebraMap_eq]
      exact E.map_algebraMap c
    rw [hm, Function.iterate_succ_apply, hEC0, hE_zero_iter m]
  have hE_X : ∀ u : WittCoordVar ι dep,
      (E : _ → _)^[p] (MvPolynomial.X u) = MvPolynomial.pderiv y (MvPolynomial.X u) := by
    intro u
    by_cases huy : u = y
    · subst u
      rw [MvPolynomial.pderiv_X_self]
      have hstep1 : E (MvPolynomial.X y) = -(MvPolynomial.X x ^ (p - 1)) := by
        rw [wittSubTopDeriv_apply, MvPolynomial.pderiv_X_of_ne hxy.symm, MvPolynomial.pderiv_X_self,
          mul_one, zero_sub]
      have hiter : ∀ k : ℕ, k ≤ p - 1 →
          (E : _ → _)^[k + 1] (MvPolynomial.X y) =
            -((Nat.descFactorial (p - 1) k : K) • (MvPolynomial.X x ^ (p - 1 - k))) := by
        intro k hk
        induction k with
        | zero =>
          simp only [zero_add, Function.iterate_one, Nat.descFactorial_zero, Nat.cast_one,
            one_smul, Nat.sub_zero]
          exact hstep1
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih (by omega), map_neg, E.map_smul,
            wittSubTopDeriv_apply, pderiv_self_pow, hpderiv_x_pow,
            mul_zero, sub_zero, Nat.descFactorial_succ, Nat.cast_mul,
            MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul,
            map_mul, map_natCast, map_natCast,
            show p - 1 - k - 1 = p - 1 - (k + 1) by omega]
          ring
      have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
      conv_lhs => rw [hp1]
      rw [hiter (p - 1) le_rfl, Nat.sub_self, pow_zero, Nat.descFactorial_self]
      have hwilson_zmod : (((p - 1).factorial : ℕ) : ZMod p) = -1 := ZMod.wilsons_lemma p
      have hcast := congrArg (ZMod.castHom dvd_rfl K) hwilson_zmod
      simp only [map_natCast, map_neg, map_one] at hcast
      rw [hcast, neg_one_smul, neg_neg]
    · rw [MvPolynomial.pderiv_X_of_ne huy]
      by_cases hux : u = x
      · subst u
        have h1 : E (MvPolynomial.X x) = 1 := by
          rw [wittSubTopDeriv_apply, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne hxy,
            mul_zero, sub_zero]
        have h2 : E (1 : MvPolynomial (WittCoordVar ι dep) K) = 0 := E.map_one_eq_zero
        obtain ⟨m, hm⟩ : ∃ m, p = m + 2 := ⟨p - 2, (Nat.sub_add_cancel hp.two_le).symm⟩
        rw [hm, Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, hE_zero_iter m]
      · have h0 : E (MvPolynomial.X u) = 0 := by
          rw [wittSubTopDeriv_apply, MvPolynomial.pderiv_X_of_ne hux,
            MvPolynomial.pderiv_X_of_ne huy, mul_zero, sub_zero]
        obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_le).symm⟩
        rw [hm, Function.iterate_succ_apply, h0, hE_zero_iter m]
  induction Q using MvPolynomial.induction_on with
  | C c => rw [hE_C c, MvPolynomial.pderiv_C]
  | add P R ihP ihR =>
    rw [hE_add_iter p P R, ihP, ihR, map_add]
  | mul_X P u ihP =>
    rw [derivation_iterate_prime_leibniz E P (MvPolynomial.X u), MvPolynomial.pderiv_mul, ihP,
      hE_X u, add_comm]

private lemma pderiv_mem_wittHomog {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    (u : WittCoordVar ι dep) {Q : MvPolynomial (WittCoordVar ι dep) K} {γ : ℝ}
    (hQ : Q ∈ wittHomog p dep K 1 γ) :
    MvPolynomial.pderiv u Q ∈ wittHomog p dep K 1 (γ - wittDegWeight p u) := by
  classical
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [MvPolynomial.pderiv_monomial]
  by_cases hau : a u = 0
  · simp [hau]
  · refine wittHomog_monomial p 1 _ _ ?_
    have hle : Finsupp.single u 1 ≤ a := Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero hau)
    have hadd : a - Finsupp.single u 1 + Finsupp.single u 1 = a := tsub_add_cancel_of_le hle
    have hw := wittPolyWeight_add p 1 (a - Finsupp.single u 1) (Finsupp.single u 1)
    rw [hadd, hQ a ha, wittPolyWeight_single, Pi.one_apply, one_mul, Nat.cast_one, one_mul] at hw
    linarith

private lemma wittSubTopDeriv_mem_wittHomog {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}
    {K : Type} [CommRing K] {y : WittCoordVar ι dep}
    (hy_top : (y.2 : ℕ) + 1 = dep y.1) (hy0 : (y.2 : ℕ) ≠ 0)
    {Q : MvPolynomial (WittCoordVar ι dep) K} {γ : ℝ}
    (hQ : Q ∈ wittHomog p dep K 1 γ) :
    wittSubTopDeriv p y hy0 Q ∈ wittHomog p dep K 1 (γ - 1 / (p : ℝ)) := by
  have hp : p.Prime := Fact.out
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  set x := wittSubTopCoord y hy0
  have hwy : wittDegWeight p y = 1 := by
    rw [wittDegWeight, hy_top, div_self (pow_ne_zero _ hpR)]
  have hwx : wittDegWeight p x = 1 / (p : ℝ) := by
    have hx2 : (x.2 : ℕ) + 1 = (y.2 : ℕ) := by dsimp [x, wittSubTopCoord]; omega
    have hdep : dep x.1 = (y.2 : ℕ) + 1 := hy_top.symm
    rw [wittDegWeight, hx2, hdep, pow_succ]
    field_simp
  rw [wittSubTopDeriv_apply]
  refine Submodule.sub_mem _ ?_ ?_
  · rw [← hwx]
    exact pderiv_mem_wittHomog x hQ
  · have hXx : (MvPolynomial.X x : MvPolynomial (WittCoordVar ι dep) K) ∈
        wittHomog p dep K 1 (1 / (p : ℝ)) := by
      rw [MvPolynomial.X]
      refine wittHomog_monomial p 1 _ _ ?_
      rw [wittPolyWeight_single, Pi.one_apply, one_mul, Nat.cast_one, one_mul, hwx]
    have hpow := wittHomog_pow hXx (p - 1)
    have hpy := pderiv_mem_wittHomog y hQ
    rw [hwy] at hpy
    have hmul := wittHomog_mul hpow hpy
    have hexp : ((p - 1 : ℕ) : ℝ) * (1 / (p : ℝ)) + (γ - 1) = γ - 1 / (p : ℝ) := by
      rw [Nat.cast_sub hp.one_le, Nat.cast_one]
      field_simp
      ring
    rwa [hexp] at hmul

private lemma wittSubTopDeriv_iterate_mem_wittHomog {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}
    {K : Type} [CommRing K] {y : WittCoordVar ι dep}
    (hy_top : (y.2 : ℕ) + 1 = dep y.1) (hy0 : (y.2 : ℕ) ≠ 0)
    {Q : MvPolynomial (WittCoordVar ι dep) K} {γ : ℝ}
    (hQ : Q ∈ wittHomog p dep K 1 γ) (i : ℕ) :
    (wittSubTopDeriv p y hy0 : _ → _)^[i] Q ∈ wittHomog p dep K 1 (γ - (i : ℝ) / (p : ℝ)) := by
  induction i with
  | zero => simpa using hQ
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have hstep := wittSubTopDeriv_mem_wittHomog hy_top hy0 ih
    have heq : γ - (i : ℝ) / (p : ℝ) - 1 / (p : ℝ) = γ - ((i + 1 : ℕ) : ℝ) / (p : ℝ) := by
      push_cast; ring
    rwa [heq] at hstep

/-- Subalgebra of Witt polynomials independent of variable `y` (`P/M64897.w932892`). -/
abbrev wittNonYSubalg {ι : Type} {dep : ι → ℕ} (K : Type) [CommRing K]
    (y : WittCoordVar ι dep) : Subalgebra K (MvPolynomial (WittCoordVar ι dep) K) :=
  MvPolynomial.supported K {u : WittCoordVar ι dep | u ≠ y}

/-- Univariate polynomial projection `MvPolynomial (WittCoordVar ι dep) K →ₐ[K] (wittNonYSubalg K y)[X]`
    treating `X y` as `Polynomial.X` (`P/M64897.θ`). -/
def toUnivarInWittVar {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (K : Type) [CommRing K]
    (y : WittCoordVar ι dep) :
    MvPolynomial (WittCoordVar ι dep) K →ₐ[K] (wittNonYSubalg K y)[X] :=
  MvPolynomial.aeval fun u =>
    if h : u = y then Polynomial.X
    else Polynomial.C ⟨MvPolynomial.X u, Algebra.subset_adjoin ⟨u, h, rfl⟩⟩

/-- Inverse evaluation `(wittNonYSubalg K y)[X] →ₐ[...] MvPolynomial (WittCoordVar ι dep) K`
    at `X y` (`P/M64897.ε`). -/
abbrev fromUnivarInWittVar {ι : Type} {dep : ι → ℕ} (K : Type) [CommRing K]
    (y : WittCoordVar ι dep) :
    (wittNonYSubalg K y)[X] →ₐ[wittNonYSubalg K y] MvPolynomial (WittCoordVar ι dep) K :=
  Polynomial.aeval (MvPolynomial.X y)

private lemma toUnivarInWittVar_subalg {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
    {K : Type} [CommRing K] {y : WittCoordVar ι dep} (a : wittNonYSubalg K y) :
    toUnivarInWittVar K y a.1 = Polynomial.C a := by
  rcases a with ⟨a, ha⟩
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨u, hu, rfl⟩ := ha
    have huy : u ≠ y := hu
    simp [toUnivarInWittVar, huy]
  | algebraMap c =>
    rw [AlgHom.commutes]
    rfl
  | add a₁ a₂ _ _ ih₁ ih₂ =>
    rw [map_add, ih₁, ih₂, ← map_add]
    rfl
  | mul a₁ a₂ _ _ ih₁ ih₂ =>
    rw [map_mul, ih₁, ih₂, ← map_mul]
    rfl

private lemma fromUnivar_toUnivar {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
    {K : Type} [CommRing K] (y : WittCoordVar ι dep)
    (Q : MvPolynomial (WittCoordVar ι dep) K) :
    fromUnivarInWittVar K y (toUnivarInWittVar K y Q) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have hc := toUnivarInWittVar_subalg (y := y) (algebraMap K (wittNonYSubalg K y) c)
    exact (congrArg (fromUnivarInWittVar K y) hc).trans (Polynomial.aeval_C _ _)
  | add P R ihP ihR => rw [map_add, map_add, ihP, ihR]
  | mul_X P u ihP =>
    rw [map_mul, map_mul, ihP]
    by_cases h : u = y
    · subst h
      simp [toUnivarInWittVar, fromUnivarInWittVar]
    · simp [toUnivarInWittVar, fromUnivarInWittVar, h]

private lemma toUnivar_fromUnivar {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
    {K : Type} [CommRing K] (y : WittCoordVar ι dep)
    (f : (wittNonYSubalg K y)[X]) :
    toUnivarInWittVar K y (fromUnivarInWittVar K y f) = f := by
  induction f using Polynomial.induction_on' with
  | add f g ihf ihg => rw [map_add, map_add, ihf, ihg]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow]
    have hC : fromUnivarInWittVar K y (Polynomial.C a) = a.1 := Polynomial.aeval_C _ a
    have hX : fromUnivarInWittVar K y Polynomial.X = MvPolynomial.X y := Polynomial.aeval_X _
    rw [hC, hX, toUnivarInWittVar_subalg]
    simp [toUnivarInWittVar]

private lemma toUnivar_pderiv_eq_derivative {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
    {K : Type} [CommRing K] (y : WittCoordVar ι dep)
    (Q : MvPolynomial (WittCoordVar ι dep) K) :
    toUnivarInWittVar K y (MvPolynomial.pderiv y Q) =
      Polynomial.derivative (toUnivarInWittVar K y Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have hc : toUnivarInWittVar K y (MvPolynomial.C c) =
        Polynomial.C (algebraMap K (wittNonYSubalg K y) c) :=
      toUnivarInWittVar_subalg (algebraMap K (wittNonYSubalg K y) c)
    rw [MvPolynomial.pderiv_C, map_zero, hc, Polynomial.derivative_C]
  | add P R ihP ihR => rw [map_add, map_add, ihP, ihR, map_add, Polynomial.derivative_add]
  | mul_X P u ihP =>
    rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, map_mul, ihP,
      Polynomial.derivative_mul]
    by_cases h : u = y
    · subst h
      simp only [toUnivarInWittVar, MvPolynomial.aeval_X, ↓reduceDIte, MvPolynomial.pderiv_X_self,
        map_one, mul_one, Polynomial.derivative_X]
    · simp only [toUnivarInWittVar, MvPolynomial.aeval_X, h, ↓reduceDIte,
        MvPolynomial.pderiv_X_of_ne h, map_zero, mul_zero, Polynomial.derivative_C,
        add_zero]

private lemma erase_monomial_mem_nonY {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
    {K : Type} [CommRing K] (y : WittCoordVar ι dep)
    (a : WittCoordVar ι dep →₀ ℕ) (c : K) :
    MvPolynomial.monomial (a.erase y) c ∈ wittNonYSubalg K y := by
  rw [MvPolynomial.monomial_eq]
  refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c)
    (Subalgebra.prod_mem _ fun u hu => Subalgebra.pow_mem _ ?_ _)
  have huy : u ∈ {v : WittCoordVar ι dep | v ≠ y} := by
    rw [Finsupp.support_erase] at hu
    exact (Finset.mem_erase.1 hu).1
  exact Algebra.subset_adjoin
    (s := MvPolynomial.X '' {v : WittCoordVar ι dep | v ≠ y}) ⟨u, huy, rfl⟩

private lemma toUnivar_monomial {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
    {K : Type} [CommRing K] (y : WittCoordVar ι dep)
    (a : WittCoordVar ι dep →₀ ℕ) (c : K) :
    toUnivarInWittVar K y (MvPolynomial.monomial a c) =
      Polynomial.monomial (a y) ⟨MvPolynomial.monomial (a.erase y) c, erase_monomial_mem_nonY y a c⟩ := by
  have hsplit : MvPolynomial.monomial a c =
      MvPolynomial.monomial (a.erase y) c * MvPolynomial.X y ^ a y := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
      Finsupp.erase_add_single]
  rw [hsplit, map_mul, map_pow, ← Polynomial.C_mul_X_pow_eq_monomial]
  have hyX : toUnivarInWittVar K y (MvPolynomial.X y) = Polynomial.X := by
    simp [toUnivarInWittVar]
  rw [hyX]
  congr 1
  exact toUnivarInWittVar_subalg ⟨_, erase_monomial_mem_nonY y a c⟩

private lemma toUnivar_coeff_mem_wittHomog {p : ℕ} {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
    {K : Type} [CommRing K] {y : WittCoordVar ι dep}
    {Q : MvPolynomial (WittCoordVar ι dep) K} {γ : ℝ}
    (hQ : Q ∈ wittHomog p dep K 1 γ) (k : ℕ) :
    ((toUnivarInWittVar K y Q).coeff k : MvPolynomial (WittCoordVar ι dep) K) ∈
      wittHomog p dep K 1 (γ - (k : ℝ) * wittDegWeight p y) := by
  classical
  rw [Q.as_sum, map_sum, Polynomial.finsetSum_coeff, AddSubmonoidClass.coe_finsetSum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [toUnivar_monomial, Polynomial.coeff_monomial]
  by_cases hk : a y = k
  · simp only [hk, ↓reduceIte]
    refine wittHomog_monomial p 1 _ _ ?_
    have hsum := wittPolyWeight_add p 1 (a.erase y) (Finsupp.single y (a y))
    rw [Finsupp.erase_add_single, hQ a ha, wittPolyWeight_single, Pi.one_apply, one_mul, hk] at hsum
    linarith
  · simp only [hk, ↓reduceIte, ZeroMemClass.coe_zero]
    exact Submodule.zero_mem _

private lemma det_mem_wittHomog {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {n : ℕ} {M : Matrix (Fin n) (Fin n) (MvPolynomial (WittCoordVar ι dep) K)}
    {r c : Fin n → ℝ}
    (hM : ∀ i k, M i k ∈ wittHomog p dep K 1 (r i - c k)) :
    M.det ∈ wittHomog p dep K 1 (∑ i : Fin n, (r i - c i)) := by
  have hprod : ∀ (s : Finset (Fin n)) (f : Fin n → MvPolynomial (WittCoordVar ι dep) K)
      (g : Fin n → ℝ), (∀ i ∈ s, f i ∈ wittHomog p dep K 1 (g i)) →
        ∏ i ∈ s, f i ∈ wittHomog p dep K 1 (∑ i ∈ s, g i) := by
    intro s f g hg
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Finset.sum_empty]
      exact fun a ha => support_one_weight_zero p 1 ha
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact wittHomog_mul (hg i (Finset.mem_insert_self i s))
        (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun σ _ => ?_
  have hσ : ∑ i : Fin n, (r i - c i) = ∑ i : Fin n, (r (σ i) - c i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Equiv.sum_comp σ r]
  rw [hσ, Units.smul_def]
  exact zsmul_mem (hprod Finset.univ _ _ fun i _ => hM (σ i) i) _

/-- **Constructive Univariate Positive-Witt Coordinate Elimination Over `[Field K] [CharP K p]`
    (`P/M28689.w542307`, `0` `[Infinite K]`, `0` `AlgebraicClosure`, `0` Zorn):**
    Given any top positive Witt coordinate `y = (l, j)` (`j + 1 = dep l`, `j ≠ 0`) and any nonzero
    `p`-homogeneous polynomial `Q` of weight `γ ≤ N₁ < p` over `[Field K] [CharP K p]` (in particular
    `K = ZMod p`), the `(d + 1) × (d + 1)` Artin–Schreier–Witt Wronskian determinant eliminates `y`,
    producing a nonzero `p`-homogeneous polynomial `Q₁ ∈ supported K {u | u ≠ y}` of weight
    `γ₁ ≤ (N₁ + 1) * N₁` inside the `< p`-order sub-top Witt differential ideal of `Q`. -/
theorem positive_witt_coord_wronskian_elimination
    {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
    {K : Type} [Field K] [CharP K p] {y : WittCoordVar ι dep}
    (hy_top : (y.2 : ℕ) + 1 = dep y.1) (hy0 : (y.2 : ℕ) ≠ 0)
    {Q : MvPolynomial (WittCoordVar ι dep) K} {γ : ℝ} {N₁ : ℕ}
    (hQ : Q ≠ 0) (hγ : Q ∈ wittHomog p dep K 1 γ) (hN : γ ≤ (N₁ : ℝ)) (hp : N₁ < p) :
    ∃ (Q₁ : MvPolynomial (WittCoordVar ι dep) K) (γ₁ : ℝ),
      Q₁ ≠ 0 ∧
      Q₁ ∈ wittHomog p dep K 1 γ₁ ∧
      γ₁ ≤ (((N₁ + 1) * N₁ : ℕ) : ℝ) ∧
      Q₁ ∈ MvPolynomial.supported K {u : WittCoordVar ι dep | u ≠ y} ∧
      Q₁ ∈ Ideal.span (Set.range fun i : Fin p => (wittSubTopDeriv p y hy0 : _ → _)^[(i : ℕ)] Q) := by
  have hp_prime : p.Prime := Fact.out
  have hpR_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp_prime.ne_zero
  have hpR_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 hp_prime.pos
  have hwy : wittDegWeight p y = 1 := by
    rw [wittDegWeight, hy_top, div_self (pow_ne_zero _ hpR_ne)]
  set E : Derivation K (MvPolynomial (WittCoordVar ι dep) K)
      (MvPolynomial (WittCoordVar ι dep) K) := wittSubTopDeriv p y hy0
  set x := wittSubTopCoord y hy0
  have hxy : x ≠ y := wittSubTopCoord_ne y hy0
  set f := toUnivarInWittVar K y Q with hf
  have hf0 : f ≠ 0 := by
    intro hfz
    apply hQ
    rw [← fromUnivar_toUnivar y Q, ← hf, hfz, map_zero]
  have hd_le_γ : (f.natDegree : ℝ) ≤ γ := by
    have hlc : (f.coeff f.natDegree : MvPolynomial (WittCoordVar ι dep) K) ≠ 0 := by
      intro hz
      exact hf0 (Polynomial.leadingCoeff_eq_zero.1 (Subtype.ext hz))
    obtain ⟨a, ha⟩ := MvPolynomial.support_nonempty.2 hlc
    have h1 : wittPolyWeight p 1 a = γ - (f.natDegree : ℝ) * wittDegWeight p y :=
      toUnivar_coeff_mem_wittHomog hγ f.natDegree a ha
    have h2 := wittPolyWeight_nonneg (p := p) (ω := (1 : ι → ℝ)) (fun _ => zero_le_one) a
    rw [h1, hwy, mul_one] at h2
    linarith
  have hd_lt_p : f.natDegree < p := by
    have hlt : (f.natDegree : ℝ) < (p : ℝ) :=
      hd_le_γ.trans_lt (hN.trans_lt (Nat.cast_lt.2 hp))
    exact_mod_cast hlt
  have hcharA : CharP (wittNonYSubalg K y) p :=
    charP_of_injective_algebraMap (algebraMap K (wittNonYSubalg K y)).injective p
  let T : (wittNonYSubalg K y)[X] →+ (wittNonYSubalg K y)[X] :=
    AddMonoidHom.mk' (fun g => toUnivarInWittVar K y (E (fromUnivarInWittVar K y g)))
      (fun g₁ g₂ => by rw [map_add, map_add, map_add])
  have hT_iter : ∀ (i : ℕ) (R : MvPolynomial (WittCoordVar ι dep) K),
      T^[i] (toUnivarInWittVar K y R) = toUnivarInWittVar K y ((E : _ → _)^[i] R) := by
    intro i R
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      change toUnivarInWittVar K y (E (fromUnivarInWittVar K y (toUnivarInWittVar K y _))) = _
      rw [fromUnivar_toUnivar]
  have hE_nonY : ∀ a : wittNonYSubalg K y, E a.1 ∈ wittNonYSubalg K y := by
    rintro ⟨a, ha⟩
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨u, hu, rfl⟩ := ha
      rw [wittSubTopDeriv_apply, MvPolynomial.pderiv_X_of_ne hu, mul_zero, sub_zero]
      by_cases hux : u = x
      · subst hux; rw [MvPolynomial.pderiv_X_self]; exact Subalgebra.one_mem _
      · rw [MvPolynomial.pderiv_X_of_ne hux]; exact Subalgebra.zero_mem _
    | algebraMap c =>
      rw [Derivation.map_algebraMap]
      exact Subalgebra.zero_mem _
    | add a₁ a₂ _ _ ih₁ ih₂ =>
      rw [map_add]; exact Subalgebra.add_mem _ ih₁ ih₂
    | mul a₁ a₂ ha₁ ha₂ ih₁ ih₂ =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ ha₁ ih₂) (Subalgebra.mul_mem _ ha₂ ih₁)
  have hT_der : PolyConstVarDerivation T := by
    refine ⟨fun g₁ g₂ => ?_, fun a => ?_, ?_⟩
    · change toUnivarInWittVar K y (E (fromUnivarInWittVar K y (g₁ * g₂))) = _
      rw [map_mul, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
        toUnivar_fromUnivar, toUnivar_fromUnivar]
      rfl
    · refine ⟨⟨E a.1, hE_nonY a⟩, ?_⟩
      change toUnivarInWittVar K y (E (fromUnivarInWittVar K y (Polynomial.C a))) = _
      rw [Polynomial.aeval_C]
      exact toUnivarInWittVar_subalg ⟨E a.1, hE_nonY a⟩
    · have hXx_mem : MvPolynomial.X x ^ (p - 1) ∈ wittNonYSubalg K y :=
        Subalgebra.pow_mem _
          (Algebra.subset_adjoin
            (s := MvPolynomial.X '' {v : WittCoordVar ι dep | v ≠ y}) ⟨x, hxy, rfl⟩) _
      refine ⟨⟨-(MvPolynomial.X x ^ (p - 1)), Subalgebra.neg_mem _ hXx_mem⟩, ?_⟩
      change toUnivarInWittVar K y (E (fromUnivarInWittVar K y Polynomial.X)) = _
      rw [Polynomial.aeval_X, wittSubTopDeriv_apply, MvPolynomial.pderiv_X_of_ne hxy.symm,
        MvPolynomial.pderiv_X_self, mul_one, zero_sub]
      exact toUnivarInWittVar_subalg ⟨-(MvPolynomial.X x ^ (p - 1)), Subalgebra.neg_mem _ hXx_mem⟩
  have hTp : ∀ g : (wittNonYSubalg K y)[X], T^[p] g = Polynomial.derivative g := by
    intro g
    rw [← toUnivar_fromUnivar y g, hT_iter p, wittSubTopDeriv_iterate_prime y hy0,
      toUnivar_pderiv_eq_derivative]
  set M : Matrix (Fin (f.natDegree + 1)) (Fin (f.natDegree + 1)) (wittNonYSubalg K y) :=
    Matrix.of fun i k => (T^[i] f).coeff k with hM
  have hdet_ne : M.det ≠ 0 := wronskian_det_ne_zero hT_der hTp hf0 hd_lt_p
  refine ⟨(M.det : MvPolynomial (WittCoordVar ι dep) K),
    ∑ i : Fin (f.natDegree + 1), (γ - (i : ℝ) / (p : ℝ) - (i : ℝ)),
    ?_, ?_, ?_, M.det.2, ?_⟩
  · intro hz
    exact hdet_ne (Subtype.ext hz)
  · have hmap_det : ((M.det : MvPolynomial (WittCoordVar ι dep) K)) =
        ((wittNonYSubalg K y).val.mapMatrix M).det :=
      AlgHom.map_det (wittNonYSubalg K y).val M
    rw [hmap_det]
    refine det_mem_wittHomog (c := fun k : Fin (f.natDegree + 1) => ((k : ℕ) : ℝ)) fun i k => ?_
    have hcoeff := toUnivar_coeff_mem_wittHomog (y := y)
      (wittSubTopDeriv_iterate_mem_wittHomog hy_top hy0 hγ i) k
    rw [hwy, mul_one, ← hT_iter i Q] at hcoeff
    exact hcoeff
  · have hγ_nn : 0 ≤ γ := (Nat.cast_nonneg f.natDegree).trans hd_le_γ
    calc ∑ i : Fin (f.natDegree + 1), (γ - ((i : ℕ) : ℝ) / (p : ℝ) - ((i : ℕ) : ℝ))
        ≤ ∑ _i : Fin (f.natDegree + 1), γ := Finset.sum_le_sum fun i _ => by
            have hi_nn : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
            have hdiv_nn : (0 : ℝ) ≤ ((i : ℕ) : ℝ) / (p : ℝ) := div_nonneg hi_nn hpR_pos.le
            linarith
      _ = ((f.natDegree : ℝ) + 1) * γ := by simp
      _ ≤ ((N₁ : ℝ) + 1) * (N₁ : ℝ) := by
          have hd_le_N : (f.natDegree : ℝ) ≤ (N₁ : ℝ) := hd_le_γ.trans hN
          nlinarith
      _ = (((N₁ + 1) * N₁ : ℕ) : ℝ) := by push_cast; ring
  · obtain ⟨g, hg⟩ := wronskian_det_linear_comb fun i : Fin (f.natDegree + 1) =>
      hT_der.iterate_natDegree_le f i
    have heval := congrArg (fromUnivarInWittVar K y) hg
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Subalgebra.smul_def, smul_eq_mul,
      mul_one, map_sum] at heval
    change (M.det : MvPolynomial (WittCoordVar ι dep) K) = _ at heval
    rw [heval]
    refine Ideal.sum_mem _ fun i _ => ?_
    have hsmul : fromUnivarInWittVar K y (g i • T^[i] f) =
        (g i).1 * (E : _ → _)^[(i : ℕ)] Q := by
      rw [Polynomial.smul_eq_C_mul, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
        Subalgebra.smul_def, smul_eq_mul, mul_one, hT_iter i Q, fromUnivar_toUnivar]
    rw [hsmul]
    have hi_lt : (i : ℕ) < p := (Nat.lt_succ_iff.1 i.2).trans_lt hd_lt_p
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨(i : ℕ), hi_lt⟩, rfl⟩)

/-- Direct `ZMod p` specialization of `positive_witt_coord_wronskian_elimination`. -/
theorem positive_witt_coord_wronskian_elimination_zmod
    {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
    {y : WittCoordVar ι dep}
    (hy_top : (y.2 : ℕ) + 1 = dep y.1) (hy0 : (y.2 : ℕ) ≠ 0)
    {Q : MvPolynomial (WittCoordVar ι dep) (ZMod p)} {γ : ℝ} {N₁ : ℕ}
    (hQ : Q ≠ 0) (hγ : Q ∈ wittHomog p dep (ZMod p) 1 γ) (hN : γ ≤ (N₁ : ℝ)) (hp : N₁ < p) :
    ∃ (Q₁ : MvPolynomial (WittCoordVar ι dep) (ZMod p)) (γ₁ : ℝ),
      Q₁ ≠ 0 ∧
      Q₁ ∈ wittHomog p dep (ZMod p) 1 γ₁ ∧
      γ₁ ≤ (((N₁ + 1) * N₁ : ℕ) : ℝ) ∧
      Q₁ ∈ MvPolynomial.supported (ZMod p) {u : WittCoordVar ι dep | u ≠ y} ∧
      Q₁ ∈ Ideal.span (Set.range fun i : Fin p => (wittSubTopDeriv p y hy0 : _ → _)^[(i : ℕ)] Q) :=
  positive_witt_coord_wronskian_elimination hy_top hy0 hQ hγ hN hp

end Section2WittCalculus

/-!
## Section 3 — Clean-Room Upper Diophantine Waist (`CleanIntegerPrimeVanishingCriterion` Over `ZMod p`), 2-Stage Witt `null` Ideal Closure, & Radical-Bucketing Counterexample Reduction
-/

section Section3UpperWaistAndWitness

open MvPolynomial

/-- Official natural radical `∏ p ∈ m.primeFactors, p`
    (matching `Statements/AbcInequalityRationals.lean` token-for-token). -/
def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

/-- Logarithmic radical `log (naturalRadical m)`. -/
def logRad (m : ℕ) : ℝ := Real.log (naturalRadical m : ℝ)

lemma naturalRadical_pos (x : ℕ) : 0 < naturalRadical x :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma naturalRadical_coprime_mul {x y : ℕ} (h : x.Coprime y) :
    naturalRadical (x * y) = naturalRadical x * naturalRadical y := by
  unfold naturalRadical
  rw [h.primeFactors_mul, Finset.prod_union h.disjoint_primeFactors]

/-- Integer logarithmic height `log (max 1 |x|)` (`P/M56484.v023688`). -/
def intLogHeight (x : ℤ) : ℝ := Real.log (max 1 |(x : ℝ)|)

lemma intLogHeight_nonneg (x : ℤ) : 0 ≤ intLogHeight x :=
  Real.log_nonneg (le_max_left 1 |(x : ℝ)|)

lemma intLogHeight_natCast {x : ℕ} (hx : 0 < x) : intLogHeight (x : ℤ) = Real.log (x : ℝ) := by
  have h1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  simp [intLogHeight, max_eq_right h1]

/-- Polynomial degree and `Q`-scaled coefficient logarithmic height bound (`P/M56484.v665907`). -/
def BoundedPolyHeight {ι : Type} (k Q : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) : Prop :=
  F.totalDegree ≤ k ∧ ∀ a, (Q : ℝ) * intLogHeight (F.coeff a) ≤ J

lemma BoundedPolyHeight.mono {ι : Type} {k Q Q' : ℕ} {J : ℝ} {F : MvPolynomial ι ℤ}
    (h : BoundedPolyHeight k Q' J F) (hQ : Q ≤ Q') :
    BoundedPolyHeight k Q J F := by
  refine ⟨h.1, fun a => ?_⟩
  have hQ_cast : (Q : ℝ) ≤ (Q' : ℝ) := by exact_mod_cast hQ
  exact (mul_le_mul_of_nonneg_right hQ_cast (intLogHeight_nonneg _)).trans (h.2 a)

/-- Relation-generated Witt polynomial submodule (`P/M56484.w783971`). -/
def relWittSubmodule (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ : Type} (n k : ℕ)
    (r : κ → WittVector p (MvPolynomial (WittCoordVar ι (fun _ => n)) K)) :
    Submodule K (MvPolynomial (WittCoordVar ι (fun _ => n)) K) :=
  (wittDegGe p (fun _ : κ => n) K 1 1 ⊓ wittDegLe p (fun _ : κ => n) K 1 (k : ℝ)).map
    (wittEval p (fun _ : κ => n) K r).toLinearMap

/-- Multi-stage Witt `null` elimination ideal/submodule hierarchy (`P/M56484.null`). -/
def wittNullIdeal (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n k : ℕ)
    (r : κ → WittVector p (MvPolynomial (WittCoordVar ι (fun _ => n)) K))
    (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → MvPolynomial (WittCoordVar ι (fun _ => n)) K) :
    ℕ → Submodule K (MvPolynomial (WittCoordVar ι (fun _ => n)) K)
  | 0 => ⊥
  | j + 1 =>
      wittNullIdeal p K n k r τ γ U j ⊔
        (wittDegLe p (fun _ : ι => n) K 1 (k : ℝ) ⊓
         wittDegLe p (fun _ : ι => n) K τ (γ j) ⊓
         ⨅ f : φ,
           (Submodule.span K {U j f} ⊔ relWittSubmodule p K n k r ⊔
             wittNullIdeal p K n k r τ γ U j) *
             wittDegLe p (fun _ : ι => n) K 1 (k : ℝ))

/-- **Clean-Room Upper Diophantine Waist Over `ZMod p` (`P/M56484.v285448`, `0` `AlgebraicClosure`):**
    Under height scale `J ≥ J₀`, coordinate height ratios `τ l ≤ 1 / 4`, integer polynomial
    relations `ρ i(z) = 0`, `s` stages of pairwise-coprime integer factor families `u j f(z) > 0`
    with slope dominance `γ j + 1 / k ≤ ∑ f, g j f * (ht(u j f(z)) / J)`, and bad-prime product
    `M ≠ 0` (`ht M ≤ k * J`), there exists a good prime `p > k` (`p ∤ M`) such that every Witt
    polynomial `F` in the `s`-stage `wittNullIdeal` over `ZMod p` vanishes at `intWittLift p (ZMod p) z`. -/
def CleanIntegerPrimeVanishingCriterion
    (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    (J₀ : ℝ) ≤ J →
    (∀ l, intLogHeight (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ i, BoundedPolyHeight k Q J (ρ i) ∧ MvPolynomial.eval z (ρ i) = 0) →
    (∀ j < s,
      (∀ f, BoundedPolyHeight k Q J (u j f) ∧ g j f ≤ k ∧ 0 < MvPolynomial.eval z (u j f) ∧
        intLogHeight (MvPolynomial.eval z (u j f)) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (MvPolynomial.eval z (u j f)) (MvPolynomial.eval z (u j f'))) ∧
      0 ≤ γ j ∧
      γ j + 1 / (k : ℝ) ≤ ∑ f, (g j f : ℝ) * (intLogHeight (MvPolynomial.eval z (u j f)) / J)) →
    M ≠ 0 →
    intLogHeight M ≤ (k : ℝ) * J →
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      ∀ F ∈ wittNullIdeal p (ZMod p) n k
        (fun i => MvPolynomial.aeval (univWittPoly p (fun _ : ι => n) (ZMod p)) (ρ i)) τ γ
        (fun j f => frobGroundEmbed p (fun _ : ι => n) (ZMod p)
          (MvPolynomial.map (Int.castRingHom (ZMod p)) (u j f)) ^ g j f) s,
        wittEval p (fun _ : ι => n) (ZMod p) (intWittLift p (ZMod p) z) F = 0

theorem CleanIntegerPrimeVanishingCriterion.mono
    {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k J₀ J₀' Q Q' : ℕ}
    (h : CleanIntegerPrimeVanishingCriterion ι κ φ n s k J₀ Q)
    (hJ : J₀ ≤ J₀') (hQ : Q ≤ Q') :
    CleanIntegerPrimeVanishingCriterion ι κ φ n s k J₀' Q' := by
  intro J z ρ u g τ γ M hJ' hτ hρ hu hM hMJ
  have hJ₀ : (J₀ : ℝ) ≤ J := (show (J₀ : ℝ) ≤ (J₀' : ℝ) by exact_mod_cast hJ).trans hJ'
  refine h J z ρ u g τ γ M hJ₀ hτ
    (fun i => ⟨(hρ i).1.mono hQ, (hρ i).2⟩)
    (fun j hj => ?_) hM hMJ
  obtain ⟨hf, hcop, hγ0, hγsum⟩ := hu j hj
  exact ⟨fun f => ⟨(hf f).1.mono hQ, (hf f).2.1, (hf f).2.2.1, (hf f).2.2.2⟩, hcop, hγ0, hγsum⟩

/-- Uniform budget wrapper over finite variable/relation/factor cardinalities (`P/M09223.w877623`). -/
def UniformVanishingBudget
    (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ),
    Fintype.card ι ≤ a → Fintype.card κ ≤ a → Fintype.card φ ≤ a →
    0 < a → a ≤ k → 0 < n → n ≤ k → s ≤ k →
    C ι κ φ n s k (F a s n k) (F a s n k)

/-!
### Homogeneous Bivariate Bézout / Resultant Power Splitting (`P/M42316`)
-/

private lemma homog_fin2_decomp {K : Type} [Field K] {n : ℕ}
    {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous n) :
    ∃ (c : K) (r : MvPolynomial (Fin 2) K),
      r.IsHomogeneous (n - 1) ∧ (n = 0 → r = 0) ∧
      F = MvPolynomial.C c * MvPolynomial.X 0 ^ n + MvPolynomial.X 1 * r := by
  have key : ∀ s : Finset (Fin 2 →₀ ℕ), (∀ d ∈ s, d.degree = n) →
      ∃ (c : K) (r : MvPolynomial (Fin 2) K),
        r.IsHomogeneous (n - 1) ∧ (n = 0 → r = 0) ∧
        ∑ d ∈ s, MvPolynomial.monomial d (F.coeff d) =
          MvPolynomial.C c * MvPolynomial.X 0 ^ n + MvPolynomial.X 1 * r := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨0, 0, MvPolynomial.isHomogeneous_zero _ _ _, fun _ => rfl, by simp⟩
    | insert d s hd ih =>
      intro hs
      obtain ⟨c, r, hr, hr0, e⟩ := ih fun d' hd' => hs d' (Finset.mem_insert_of_mem hd')
      have hdn : d 0 + d 1 = n := by
        have h1 := hs d (Finset.mem_insert_self _ _)
        rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h1
      have hm : ∀ a : K, MvPolynomial.monomial d a =
          MvPolynomial.C a * MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1 := fun a => by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two,
          mul_assoc]
      rw [Finset.sum_insert hd, e, hm]
      rcases Nat.eq_zero_or_eq_succ_pred (d 1) with h1 | h1
      · refine ⟨F.coeff d + c, r, hr, hr0, ?_⟩
        rw [h1, add_zero] at hdn
        rw [h1, hdn, map_add]; ring
      · obtain ⟨k, hk⟩ : ∃ k, d 1 = k + 1 := ⟨_, h1⟩
        refine ⟨c, MvPolynomial.C (F.coeff d) * MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ k + r,
          MvPolynomial.IsHomogeneous.add ?_ hr, fun h => by omega, ?_⟩
        · have hh := ((MvPolynomial.isHomogeneous_C (Fin 2) (F.coeff d)).mul
            (MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) (d 0))).mul
              (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) k)
          convert hh using 1
          omega
        · rw [hk]; ring
  obtain ⟨c, r, hr, hr0, e⟩ := key F.support fun d hd => by
    rw [Finsupp.degree_eq_weight_one]
    exact hF (MvPolynomial.mem_support_iff.1 hd)
  exact ⟨c, r, hr, hr0, by rw [← e]; exact F.as_sum⟩

private lemma homog_fin2_div_mod_X1_pow {K : Type} [Field K] {d N : ℕ} {a : K} (ha : a ≠ 0)
    {s F : MvPolynomial (Fin 2) K} (hs : s.IsHomogeneous (d - 1)) (hs0 : d = 0 → s = 0)
    (hF : F.IsHomogeneous N) (k : ℕ) (hk : d + k ≤ N) :
    ∃ q₁ q₂ : MvPolynomial (Fin 2) K,
      q₁.IsHomogeneous (N - d) ∧ q₂.IsHomogeneous (N - k) ∧
      F = (MvPolynomial.C a * MvPolynomial.X 0 ^ d + MvPolynomial.X 1 * s) * q₁ +
        MvPolynomial.X 1 ^ k * q₂ := by
  induction k with
  | zero => exact ⟨0, F, MvPolynomial.isHomogeneous_zero _ _ _, hF, by simp⟩
  | succ k ih =>
    obtain ⟨q₁, q₂, h₁, h₂, e⟩ := ih (by omega)
    obtain ⟨c, r, hr, -, e₂⟩ := homog_fin2_decomp h₂
    obtain ⟨t, ht⟩ : ∃ t, N - k = t + d := ⟨N - k - d, by omega⟩
    have hX : (MvPolynomial.C (c / a) * MvPolynomial.X 0 ^ t :
        MvPolynomial (Fin 2) K).IsHomogeneous t := by
      simpa using (MvPolynomial.isHomogeneous_C (Fin 2) (c / a)).mul
        (MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) t)
    refine ⟨q₁ + MvPolynomial.X 1 ^ k * (MvPolynomial.C (c / a) * MvPolynomial.X 0 ^ t),
      r - MvPolynomial.C (c / a) * MvPolynomial.X 0 ^ t * s,
      h₁.add ?_, MvPolynomial.IsHomogeneous.sub hr ?_, ?_⟩
    · convert (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) k).mul hX using 1
      omega
    · rcases Nat.eq_zero_or_pos d with hd | hd
      · rw [hs0 hd, mul_zero]; exact MvPolynomial.isHomogeneous_zero _ _ _
      · convert hX.mul hs using 1
        omega
    · have hc : (MvPolynomial.C c : MvPolynomial (Fin 2) K) =
          MvPolynomial.C a * MvPolynomial.C (c / a) := by
        rw [← map_mul, mul_div_cancel₀ _ ha]
      rw [e, e₂, hc, ht]; ring

private lemma homog_fin2_mul_X1_pow_split {K : Type} [Field K] {δ M : ℕ}
    {h F : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hF : F.IsHomogeneous M) {G : ℕ} (hG : G ≤ M) :
    ∃ q₁ q₂ : MvPolynomial (Fin 2) K,
      q₁.IsHomogeneous M ∧ q₂.IsHomogeneous (M + δ - G) ∧
      MvPolynomial.X 1 ^ δ * F = h * q₁ + MvPolynomial.X 1 ^ G * q₂ := by
  induction δ generalizing h G with
  | zero =>
    obtain ⟨c, r, hr, hr0, e⟩ := homog_fin2_decomp hh
    have hc : c ≠ 0 := by
      rintro rfl
      exact h0 (by rw [e, hr0 rfl]; simp)
    obtain ⟨q₁, q₂, h₁, h₂, e'⟩ := homog_fin2_div_mod_X1_pow hc hr hr0 hF G (by omega)
    exact ⟨q₁, q₂, h₁, h₂, by rw [pow_zero, one_mul, e, ← e']⟩
  | succ δ ih =>
    have hXF := (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) (δ + 1)).mul hF
    obtain ⟨c, r, hr, hr0, e⟩ := homog_fin2_decomp hh
    by_cases hc : c = 0
    · have h_eq : h = MvPolynomial.X 1 * r := by rw [e, hc]; simp
      have hr' : r ≠ 0 := by
        rintro rfl
        exact h0 (by rw [h_eq, mul_zero])
      rcases G with _ | G
      · exact ⟨0, MvPolynomial.X 1 ^ (δ + 1) * F, MvPolynomial.isHomogeneous_zero _ _ _,
          by simpa [add_comm] using hXF, by simp⟩
      · obtain ⟨q₁, q₂, h₁, h₂, e'⟩ := ih hr' hr (G := G) (by omega)
        refine ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, ?_⟩
        rw [h_eq]
        linear_combination MvPolynomial.X 1 * e'
    · obtain ⟨q₁, q₂, h₁, h₂, e'⟩ := homog_fin2_div_mod_X1_pow hc hr hr0 hXF G (by omega)
      exact ⟨q₁, q₂, by convert h₁ using 1; omega, by convert h₂ using 1; omega, by rw [e', ← e]⟩

/-- Homogeneous bivariate resultant/Bézout splitting against `X₁^G` (`P/M42316.w088942`). -/
theorem homog_fin2_bezout_X1 {K : Type} [Field K] {h : MvPolynomial (Fin 2) K}
    {δ G G' : ℕ} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (h1 : δ ≤ G') (h2 : δ + G ≤ 2 * G') :
    ∃ q₁ q₂ : MvPolynomial (Fin 2) K,
      q₁.IsHomogeneous (2 * G' - δ) ∧ q₂.IsHomogeneous (2 * G' - G) ∧
      (MvPolynomial.X 1 * (MvPolynomial.X 0 + MvPolynomial.X 1)) ^ G' =
        h * q₁ + MvPolynomial.X 1 ^ G * q₂ := by
  have hl : (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) K).IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_X K 0).add (MvPolynomial.isHomogeneous_X K 1)
  have hF := (MvPolynomial.isHomogeneous_X_pow (R := K) (1 : Fin 2) (G' - δ)).mul (hl.pow G')
  obtain ⟨q₁, q₂, h₁, h₂, e⟩ := homog_fin2_mul_X1_pow_split h0 hh hF (G := G) (by omega)
  refine ⟨q₁, q₂, by convert h₁ using 1; omega, by convert h₂ using 1; omega, ?_⟩
  rw [← e, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' h1, mul_pow]

private def shearFin2 (K : Type) [Field K] : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  MvPolynomial.aeval ![-MvPolynomial.X 0, MvPolynomial.X 0 + MvPolynomial.X 1]

private lemma shearFin2_involutive {K : Type} [Field K] (f : MvPolynomial (Fin 2) K) :
    shearFin2 K (shearFin2 K f) = f := by
  have hid : (shearFin2 K).comp (shearFin2 K) = AlgHom.id K _ :=
    MvPolynomial.algHom_ext fun i => by fin_cases i <;> simp [shearFin2]
  exact DFunLike.congr_fun hid f

private lemma shearFin2_isHomogeneous {K : Type} [Field K] {f : MvPolynomial (Fin 2) K} {n : ℕ}
    (hf : f.IsHomogeneous n) : (shearFin2 K f).IsHomogeneous n := by
  have ha := hf.aeval
    (![-MvPolynomial.X 0, MvPolynomial.X 0 + MvPolynomial.X 1] : Fin 2 → MvPolynomial (Fin 2) K)
    (n := 1) fun i => by
      fin_cases i
      · exact (MvPolynomial.isHomogeneous_X K 0).neg
      · exact (MvPolynomial.isHomogeneous_X K 0).add (MvPolynomial.isHomogeneous_X K 1)
  simpa [shearFin2] using ha

/-- Homogeneous bivariate resultant/Bézout splitting against `(X₀ + X₁)^G` (`P/M42316.w542028`). -/
theorem homog_fin2_bezout_sum {K : Type} [Field K] {h : MvPolynomial (Fin 2) K}
    {δ G G' : ℕ} (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (h1 : δ ≤ G') (h2 : δ + G ≤ 2 * G') :
    ∃ q₁ q₂ : MvPolynomial (Fin 2) K,
      q₁.IsHomogeneous (2 * G' - δ) ∧ q₂.IsHomogeneous (2 * G' - G) ∧
      (MvPolynomial.X 1 * (MvPolynomial.X 0 + MvPolynomial.X 1)) ^ G' =
        h * q₁ + (MvPolynomial.X 0 + MvPolynomial.X 1) ^ G * q₂ := by
  have hsh0 : shearFin2 K h ≠ 0 := fun e => h0 (by rw [← shearFin2_involutive h, e, map_zero])
  obtain ⟨q₁, q₂, h₁, h₂, e⟩ := homog_fin2_bezout_X1 hsh0 (shearFin2_isHomogeneous hh) h1 h2
  refine ⟨shearFin2 K q₁, shearFin2 K q₂, shearFin2_isHomogeneous h₁,
    shearFin2_isHomogeneous h₂, ?_⟩
  have hb : shearFin2 K (MvPolynomial.X 1) = MvPolynomial.X 0 + MvPolynomial.X 1 := by
    simp [shearFin2]
  have hc : shearFin2 K (MvPolynomial.X 0 + MvPolynomial.X 1) = MvPolynomial.X 1 := by
    simp [shearFin2]
  have he' := congrArg (shearFin2 K) e
  rw [map_pow, map_mul, hc, hb, map_add, map_mul, map_mul, map_pow, hb, shearFin2_involutive] at he'
  rw [← he']
  ring

/-!
### `abc` Rule-System Polynomials & Height Bounds (`P/M41697` + `P/M94397`)
-/

/-- Variable index type `(a, b) ⊕ (w_a, w_b, w_c) ⊕ (u_{v, e})` (`P/M41697.w937576`). -/
abbrev AbcVar (r : ℕ) : Type := Fin 2 ⊕ Fin 3 ⊕ Fin 3 × Fin r

/-- Factor index type `(u_{v, e}) ⊕ (b, c)` (`P/M41697.w877358`). -/
abbrev AbcFactor (r : ℕ) : Type := Fin 3 × Fin r ⊕ Fin 2

/-- Triple linear forms `![a, b, a + b]` (`P/M41697.v489398`). -/
def abcLinear (r : ℕ) : Fin 3 → MvPolynomial (AbcVar r) ℤ :=
  ![MvPolynomial.X (.inl 0), MvPolynomial.X (.inl 1),
    MvPolynomial.X (.inl 0) + MvPolynomial.X (.inl 1)]

/-- Radical-bucketing polynomial relations `x_v - w_v * ∏_{e < r} u_{v, e}^(e + 1) = 0`
    (`P/M41697.v748800`). -/
def abcRelPoly (r : ℕ) (v : Fin 3) : MvPolynomial (AbcVar r) ℤ :=
  abcLinear r v -
    MvPolynomial.X (.inr (.inl v)) *
      ∏ e : Fin r, MvPolynomial.X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1)

/-- Two-stage factor polynomials: Stage `0` tests `u_{v, e}`, Stage `1` tests `b` and `a + b`
    (`P/M41697.v485645`). -/
def abcFactorPoly (r : ℕ) : ℕ → AbcFactor r → MvPolynomial (AbcVar r) ℤ
  | 0, .inl x => MvPolynomial.X (.inr (.inr x))
  | _ + 1, .inr i => abcLinear r i.succ
  | _, _ => 1

/-- Multiplicity weights `e * D - 4 * (m + 1)^2 * (e + 1)` at Stage `0` and `3 * κ + 2` at Stage `1`
    (`P/M41697.v495401`). -/
def abcFactorMult (r m D κ : ℕ) : ℕ → AbcFactor r → ℕ
  | 0, .inl x => (x.2 : ℕ) * D - 4 * (m + 1) ^ 2 * ((x.2 : ℕ) + 1)
  | _ + 1, .inr _ => 3 * κ + 2
  | _, _ => 0

/-- Stage-0 and Stage-1 weighted degree thresholds (`P/M41697.w911179`). -/
def abcStageSlope {r : ℕ} (D N κ : ℕ) (τ : AbcVar r → ℝ) : ℕ → ℝ
  | 0 => (τ (.inl 0) + τ (.inl 1)) * (D : ℝ) + ((N : ℝ) - 2 * (D : ℝ)) / 4
  | _ + 1 => (2 * (κ : ℝ) + 1) / 2

/-- Combined degree/multiplicity size parameter `(r + 2)^3 * (N + 1) + 4 * κ + 2`
    (`P/M41697.w391297`). -/
def abcSystemSize (r N κ : ℕ) : ℕ := (r + 2) ^ 3 * (N + 1) + 4 * κ + 2

private lemma intLogHeight_le_two_of_abs_le_three {x : ℤ} (hx : |x| ≤ 3) : intLogHeight x ≤ 2 := by
  have h1 : (0 : ℝ) < max 1 |(x : ℝ)| := lt_max_of_lt_left one_pos
  have h2 : max 1 |(x : ℝ)| ≤ 3 := by
    refine max_le (by norm_num) ?_
    have hc : ((|x| : ℤ) : ℝ) ≤ 3 := by exact_mod_cast hx
    simpa [Int.cast_abs] using hc
  have h3 := Real.log_le_sub_one_of_pos h1
  unfold intLogHeight
  linarith

private lemma boundedPolyHeight_of_coeff_abs_le_three {ι : Type} {k Q : ℕ} {J : ℝ}
    {F : MvPolynomial ι ℤ} (hQ : 2 * (Q : ℝ) ≤ J) (hd : F.totalDegree ≤ k)
    (hc : ∀ a, |F.coeff a| ≤ 3) : BoundedPolyHeight k Q J F := by
  refine ⟨hd, fun a => ?_⟩
  have hm := mul_le_mul_of_nonneg_left (intLogHeight_le_two_of_abs_le_three (hc a))
    (Nat.cast_nonneg (α := ℝ) Q)
  linarith

private lemma coeff_X_abs_le_one {ι : Type} (i : ι) (a : ι →₀ ℕ) :
    |(MvPolynomial.X i : MvPolynomial ι ℤ).coeff a| ≤ 1 := by
  classical
  rw [MvPolynomial.coeff_X]
  split_ifs <;> simp

private lemma abcLinear_coeff_abs_le_two (r : ℕ) (v : Fin 3) (a : AbcVar r →₀ ℕ) :
    |(abcLinear r v).coeff a| ≤ 2 := by
  fin_cases v
  · exact (coeff_X_abs_le_one _ a).trans (by norm_num)
  · exact (coeff_X_abs_le_one _ a).trans (by norm_num)
  · show |(MvPolynomial.X (Sum.inl 0) + MvPolynomial.X (Sum.inl 1) :
        MvPolynomial (AbcVar r) ℤ).coeff a| ≤ 2
    have hadd := DFunLike.congr_fun
      (AddMonoidAlgebra.coeff_add
        (MvPolynomial.X (Sum.inl 0) : MvPolynomial (AbcVar r) ℤ)
        (MvPolynomial.X (Sum.inl 1))) a
    rw [Finsupp.add_apply] at hadd
    rw [hadd]
    exact (abs_add_le _ _).trans (by
      linarith [coeff_X_abs_le_one (Sum.inl 0 : AbcVar r) a,
        coeff_X_abs_le_one (Sum.inl 1 : AbcVar r) a])

private lemma abcLinear_totalDegree_le_one (r : ℕ) (v : Fin 3) :
    (abcLinear r v).totalDegree ≤ 1 := by
  fin_cases v
  · simp [abcLinear, MvPolynomial.totalDegree_X]
  · simp [abcLinear, MvPolynomial.totalDegree_X]
  · simp only [abcLinear, Fin.reduceFinMk, Matrix.cons_val]
    exact (MvPolynomial.totalDegree_add _ _).trans (by simp [MvPolynomial.totalDegree_X])

private lemma bucketProd_eq_monomial (r : ℕ) (v : Fin 3) :
    ∃ s : AbcVar r →₀ ℕ,
      (MvPolynomial.X (.inr (.inl v)) *
        ∏ e : Fin r, MvPolynomial.X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) :
          MvPolynomial (AbcVar r) ℤ) = MvPolynomial.monomial s 1 := by
  obtain ⟨s, hs⟩ : ∃ s,
      (∏ e : Fin r, MvPolynomial.X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) :
        MvPolynomial (AbcVar r) ℤ) = MvPolynomial.monomial s 1 := by
    refine Finset.prod_induction _ (fun F => ∃ s, F = MvPolynomial.monomial s 1) ?_ ?_ ?_
    · rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
      exact ⟨s + t, by rw [MvPolynomial.monomial_mul_monomial, one_mul]⟩
    · exact ⟨0, by simp⟩
    · intro e _
      exact ⟨_, MvPolynomial.X_pow_eq_monomial⟩
  exact ⟨Finsupp.single _ 1 + s,
    by rw [hs, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]⟩

private lemma bucketProd_totalDegree_le (r : ℕ) (v : Fin 3) :
    (MvPolynomial.X (.inr (.inl v)) *
      ∏ e : Fin r, MvPolynomial.X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) :
        MvPolynomial (AbcVar r) ℤ).totalDegree ≤ r ^ 2 + 1 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_X]
  have hp : (∏ e : Fin r, MvPolynomial.X (.inr (.inr (v, e))) ^ ((e : ℕ) + 1) :
      MvPolynomial (AbcVar r) ℤ).totalDegree ≤ r * r := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    simp only [MvPolynomial.totalDegree_X_pow]
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun e : Fin r => (e : ℕ) + 1) r
      (fun e _ => e.isLt)
  nlinarith

/-- **Full `abc` Rule-System Polynomial Degree & Height Bounds (`P/M94397.w814634`):**
    Whenever `r ^ 2 + 1 ≤ k` and `2 * Q ≤ J`, every relation `abcRelPoly r v` and every factor
    polynomial `abcFactorPoly r j f` satisfies `BoundedPolyHeight k Q J`. -/
theorem abc_rule_system_height_bounds (r k Q : ℕ) (J : ℝ)
    (hk : r ^ 2 + 1 ≤ k) (hQ : 2 * (Q : ℝ) ≤ J) :
    (∀ v : Fin 3, BoundedPolyHeight k Q J (abcRelPoly r v)) ∧
    (∀ (j : ℕ) (f : AbcFactor r), BoundedPolyHeight k Q J (abcFactorPoly r j f)) := by
  have hk1 : 1 ≤ k := le_of_add_le_right hk
  refine ⟨fun v => boundedPolyHeight_of_coeff_abs_le_three hQ ?_ fun a => ?_, fun j f => ?_⟩
  · refine (MvPolynomial.totalDegree_sub _ _).trans
      (max_le ((abcLinear_totalDegree_le_one r v).trans hk1) ?_)
    exact (bucketProd_totalDegree_le r v).trans hk
  · obtain ⟨s, hs⟩ := bucketProd_eq_monomial r v
    classical
    rw [abcRelPoly, MvPolynomial.coeff_sub, hs, MvPolynomial.coeff_monomial]
    refine (abs_sub _ _).trans ?_
    have hlin := abcLinear_coeff_abs_le_two r v a
    split_ifs <;> simp <;> linarith
  · rcases j with _ | j <;> rcases f with x | i
    · exact boundedPolyHeight_of_coeff_abs_le_three hQ
        (by simpa [abcFactorPoly, MvPolynomial.totalDegree_X] using hk1)
        fun a => (coeff_X_abs_le_one _ a).trans (by norm_num)
    · exact boundedPolyHeight_of_coeff_abs_le_three hQ (by simp [abcFactorPoly]) fun a => by
        classical
        simp only [abcFactorPoly, ← MvPolynomial.C_1, MvPolynomial.coeff_C]
        split_ifs <;> simp
    · exact boundedPolyHeight_of_coeff_abs_le_three hQ (by simp [abcFactorPoly]) fun a => by
        classical
        simp only [abcFactorPoly, ← MvPolynomial.C_1, MvPolynomial.coeff_C]
        split_ifs <;> simp
    · exact boundedPolyHeight_of_coeff_abs_le_three hQ
        ((abcLinear_totalDegree_le_one r _).trans hk1)
        fun a => (abcLinear_coeff_abs_le_two r _ a).trans (by norm_num)

/-!
### Prime-Multiplicity Radical-Bucketing Decomposition (`P/M63695.w533247`)
-/

private lemma radical_bucket_exponent_ineq (v r : ℕ) (hv : 0 < v) (hr : 0 < r) :
    1 ≤ v / ((v + r - 1) / r) ∧
    v / ((v + r - 1) / r) ≤ r ∧
    ((v + r - 1) / r) * (v / ((v + r - 1) / r)) ≤ v ∧
    (1 - 2 / (r : ℝ)) * (v : ℝ) - 1 ≤
      ((v / ((v + r - 1) / r) - 1 : ℕ) : ℝ) * (((v + r - 1) / r : ℕ) : ℝ) := by
  set q := (v + r - 1) / r with hq
  set k := v / q with hk
  have hq1 : 1 ≤ q := by
    rw [hq, Nat.le_div_iff_mul_le hr]; omega
  have hqv : q ≤ v := by
    have h1 : v - 1 ≤ r * (v - 1) := Nat.le_mul_of_pos_left _ hr
    have h2 : r * (v - 1) + r = r * v := by
      rw [← Nat.mul_succ]; congr 1; omega
    rw [hq]; apply Nat.div_le_of_le_mul; omega
  have hrq : r * q ≤ v + r - 1 := by
    rw [hq, mul_comm]; exact Nat.div_mul_le_self _ _
  have hvrq : v ≤ r * q := by
    have hlt' := Nat.lt_mul_div_succ (v + r - 1) hr
    rw [← hq, Nat.mul_succ] at hlt'
    omega
  have hk1 : 1 ≤ k := by
    rw [hk, Nat.le_div_iff_mul_le (by omega)]; omega
  have hkr : k ≤ r := by
    rw [hk]; apply Nat.div_le_of_le_mul; linarith
  have hqkv : q * k ≤ v := by
    rw [hk, mul_comm]; exact Nat.div_mul_le_self _ _
  have hlt : v < q * (k + 1) := Nat.lt_mul_div_succ v (by omega)
  refine ⟨hk1, hkr, hqkv, ?_⟩
  have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hltR : (v : ℝ) + 1 ≤ (q : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hlt
  have hrqR : (r : ℝ) * (q : ℝ) + 1 ≤ (v : ℝ) + (r : ℝ) := by
    have hi : r * q + 1 ≤ v + r := by omega
    exact_mod_cast hi
  rw [Nat.cast_sub hk1, Nat.cast_one]
  have e1 : (1 - 2 / (r : ℝ)) * (v : ℝ) - 1 = (((r : ℝ) - 2) * (v : ℝ) - (r : ℝ)) / (r : ℝ) := by
    field_simp
  rw [e1, div_le_iff₀ hrR]
  nlinarith [mul_le_mul_of_nonneg_left hltR hrR.le]

/-- **Prime-Multiplicity Radical-Bucketing Decomposition (`P/M63695.w533247`):**
    Every positive integer `x > 0` factors across `r > 0` pairwise-coprime buckets
    `x = w * ∏_{e < r} u_e^(e + 1)` satisfying
    `(1 - 2 / r) * log x - log (naturalRadical x) ≤ ∑_{e < r} e * log u_e`. -/
theorem prime_multiplicity_radical_bucketing (x r : ℕ) (hx : 0 < x) (hr : 0 < r) :
    ∃ (w : ℕ) (u : Fin r → ℕ),
      x = w * ∏ e : Fin r, u e ^ ((e : ℕ) + 1) ∧
      Pairwise (fun e e' => (u e).Coprime (u e')) ∧
      (1 - 2 / (r : ℝ)) * Real.log (x : ℝ) - Real.log (naturalRadical x : ℝ) ≤
        ∑ e : Fin r, ((e : ℕ) : ℝ) * Real.log (u e : ℝ) := by
  classical
  set S := x.primeFactors
  set v := x.factorization
  let q : ℕ → ℕ := fun p => (v p + r - 1) / r
  let k : ℕ → ℕ := fun p => v p / q p
  let c : ℕ → Fin r := fun p => ⟨min (k p - 1) (r - 1), by omega⟩
  let u : Fin r → ℕ := fun e => ∏ p ∈ S with c p = e, p ^ q p
  let w : ℕ := ∏ p ∈ S, p ^ (v p - q p * k p)
  have hpos : ∀ p ∈ S, 0 < v p := fun p hp =>
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hp))
  have hprime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hbuck : ∀ p ∈ S, 1 ≤ k p ∧ k p ≤ r ∧ q p * k p ≤ v p ∧
      (1 - 2 / (r : ℝ)) * (v p : ℝ) - 1 ≤ ((k p - 1 : ℕ) : ℝ) * (q p : ℝ) :=
    fun p hp => radical_bucket_exponent_ineq (v p) r (hpos p hp) hr
  have hcp : ∀ p ∈ S, ((c p : Fin r) : ℕ) = k p - 1 := by
    intro p hp
    obtain ⟨h1, h2, -, -⟩ := hbuck p hp
    dsimp only [c]
    omega
  refine ⟨w, u, ?_, ?_, ?_⟩
  · have hU : ∏ e : Fin r, u e ^ ((e : ℕ) + 1) = ∏ p ∈ S, p ^ (q p * k p) := by
      calc ∏ e : Fin r, u e ^ ((e : ℕ) + 1)
          = ∏ e : Fin r, ∏ p ∈ S with c p = e, p ^ (q p * (((c p : Fin r) : ℕ) + 1)) := by
              refine Finset.prod_congr rfl fun e _ => ?_
              dsimp only [u]
              rw [← Finset.prod_pow]
              refine Finset.prod_congr rfl fun p hp => ?_
              rw [(Finset.mem_filter.mp hp).2, pow_mul]
        _ = ∏ p ∈ S, p ^ (q p * (((c p : Fin r) : ℕ) + 1)) := Finset.prod_fiberwise S c _
        _ = ∏ p ∈ S, p ^ (q p * k p) := by
              refine Finset.prod_congr rfl fun p hp => ?_
              rw [hcp p hp, Nat.sub_add_cancel (hbuck p hp).1]
    rw [hU, ← Finset.prod_mul_distrib]
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hx.ne']
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [← pow_add, Nat.sub_add_cancel (hbuck p hp).2.2.1]
  · intro e e' hee'
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun p' hp' => ?_
    have hp1 := Finset.mem_filter.mp hp
    have hp2 := Finset.mem_filter.mp hp'
    refine Nat.Coprime.pow _ _ ((Nat.coprime_primes (hprime p hp1.1) (hprime p' hp2.1)).2 ?_)
    rintro rfl
    exact hee' (hp1.2.symm.trans hp2.2)
  · have hp_ne : ∀ p ∈ S, (p : ℝ) ≠ 0 := fun p hp => by
      exact_mod_cast (hprime p hp).ne_zero
    have hlogx : Real.log (x : ℝ) = ∑ p ∈ S, (v p : ℝ) * Real.log (p : ℝ) := by
      rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
    have hlograd : Real.log (naturalRadical x : ℝ) = ∑ p ∈ S, Real.log (p : ℝ) := by
      rw [naturalRadical, Nat.cast_prod, Real.log_prod hp_ne]
    have hlogu : ∀ e : Fin r,
        Real.log (u e : ℝ) = ∑ p ∈ S with c p = e, (q p : ℝ) * Real.log (p : ℝ) := by
      intro e
      dsimp only [u]
      rw [Nat.cast_prod, Real.log_prod]
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Nat.cast_pow, Real.log_pow]
      · intro p hp
        rw [Nat.cast_pow]
        exact pow_ne_zero _ (hp_ne p (Finset.mem_filter.mp hp).1)
    have hsum : ∑ e : Fin r, ((e : ℕ) : ℝ) * Real.log (u e : ℝ) =
        ∑ p ∈ S, ((k p - 1 : ℕ) : ℝ) * ((q p : ℝ) * Real.log (p : ℝ)) := by
      calc ∑ e : Fin r, ((e : ℕ) : ℝ) * Real.log (u e : ℝ)
          = ∑ e : Fin r, ∑ p ∈ S with c p = e,
              (((c p : Fin r) : ℕ) : ℝ) * ((q p : ℝ) * Real.log (p : ℝ)) := by
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [hlogu, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p hp => ?_
              rw [(Finset.mem_filter.mp hp).2]
        _ = ∑ p ∈ S, (((c p : Fin r) : ℕ) : ℝ) * ((q p : ℝ) * Real.log (p : ℝ)) :=
              Finset.sum_fiberwise S c _
        _ = ∑ p ∈ S, ((k p - 1 : ℕ) : ℝ) * ((q p : ℝ) * Real.log (p : ℝ)) := by
              refine Finset.sum_congr rfl fun p hp => ?_
              rw [hcp p hp]
    rw [hsum, hlogx, hlograd, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hl : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    have hm := mul_le_mul_of_nonneg_right (hbuck p hp).2.2.2 hl
    nlinarith

/-!
### Complete 2-Stage Counterexample Witness (`P/M53227.w970533`)
-/

/-- Stage-0 radical-bucketing slope dominance condition (`P/M41697.w551207`). -/
def AbcSlopeBudget (j r m D N : ℕ) : Prop :=
  (N + 12 * (m + 1) ^ 2 + 1) * (j * r) + 6 * j * D ≤ r * D + 2 * D * (j * r)

private lemma log_nonneg_and_le_of_pos_le {x c : ℕ} (hx : 0 < x) (hxc : x ≤ c) :
    0 ≤ Real.log (x : ℝ) ∧ Real.log (x : ℝ) ≤ Real.log (c : ℝ) := by
  have h1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  exact ⟨Real.log_nonneg h1, Real.log_le_log (by linarith) (by exact_mod_cast hxc)⟩

private lemma bucket_weighted_log_sum_le {r x w : ℕ} {u : Fin r → ℕ} (hx : 0 < x)
    (h : x = w * ∏ e : Fin r, u e ^ ((e : ℕ) + 1)) :
    ∑ e : Fin r, (((e : ℕ) : ℝ) + 1) * Real.log (u e : ℝ) ≤ Real.log (x : ℝ) := by
  have hw : 0 < w := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h; omega
  have hu : ∀ e, 0 < u e := fun e => Nat.pos_of_ne_zero fun h0 => by
    have hz : ∏ e' : Fin r, u e' ^ ((e' : ℕ) + 1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ e) (by simp [h0])
    rw [hz, mul_zero] at h; omega
  have hx' : (x : ℝ) = (w : ℝ) * ∏ e : Fin r, (u e : ℝ) ^ ((e : ℕ) + 1) := by exact_mod_cast h
  have hu' : ∀ e : Fin r, (u e : ℝ) ^ ((e : ℕ) + 1) ≠ 0 :=
    fun e => pow_ne_zero _ (by exact_mod_cast (hu e).ne')
  rw [hx', Real.log_mul (by exact_mod_cast hw.ne') (Finset.prod_ne_zero_iff.mpr fun e _ => hu' e),
    Real.log_prod fun e _ => hu' e]
  simp only [Real.log_pow]
  push_cast
  have hw_log : 0 ≤ Real.log (w : ℝ) := Real.log_nonneg (by exact_mod_cast hw)
  linarith

/-- **Complete 2-Stage Radical-Bucketing Counterexample Witness (`P/M53227.w970533`):**
    From any coprime counterexample triple `0 < a ≤ b`, `a + b = c`, `4 ≤ c` violating
    `(1 - 1 / j) * log c < log (naturalRadical (a * b * c))`, constructs the integer witness
    `z : AbcVar r → ℤ` and height-ratio profile `τ : AbcVar r → ℝ` (`0 ≤ τ l ≤ 1 / 4`) satisfying
    all 3 bucketing relations `abcRelPoly r v`, pairwise coprimality at both stages `s = 0` and
    `s = 1`, Stage-0 radical-bucket slope dominance, AND Stage-1 `c ≤ b^2` slope dominance! -/
theorem two_stage_abc_counterexample_witness
    (j r m D N κ k a b c : ℕ)
    (hj : 0 < j) (hr : 0 < r) (hDN : 2 * D ≤ N) (hSlope : AbcSlopeBudget j r m D N)
    (hk : abcSystemSize r N κ ≤ k)
    (ha : 0 < a) (hab : a ≤ b) (hcop : a.Coprime b) (habc : a + b = c) (hc : 4 ≤ c)
    (h_viol : Real.log (naturalRadical (a * b * c) : ℝ) ≤ (1 - 1 / (j : ℝ)) * Real.log (c : ℝ)) :
    ∃ (z : AbcVar r → ℤ) (τ : AbcVar r → ℝ),
      z (.inl 0) = (a : ℤ) ∧ z (.inl 1) = (b : ℤ) ∧
      (∀ l, 0 ≤ τ l ∧ intLogHeight (z l) ≤ τ l * (4 * Real.log (c : ℝ)) ∧ τ l ≤ 1 / 4) ∧
      (∀ v, MvPolynomial.eval z (abcRelPoly r v) = 0) ∧
      ∀ s < 2,
        (∀ f, abcFactorMult r m D κ s f ≤ k ∧
          0 < MvPolynomial.eval z (abcFactorPoly r s f) ∧
          intLogHeight (MvPolynomial.eval z (abcFactorPoly r s f)) ≤ Real.log (c : ℝ)) ∧
        Pairwise (fun f f' =>
          IsCoprime (MvPolynomial.eval z (abcFactorPoly r s f))
            (MvPolynomial.eval z (abcFactorPoly r s f'))) ∧
        0 ≤ abcStageSlope D N κ τ s ∧
        abcStageSlope D N κ τ s + 1 / (k : ℝ) ≤
          ∑ f : AbcFactor r,
            (abcFactorMult r m D κ s f : ℝ) *
              (intLogHeight (MvPolynomial.eval z (abcFactorPoly r s f)) /
                (4 * Real.log (c : ℝ))) := by
  let x : Fin 3 → ℕ := ![a, b, c]
  have hx0 : x 0 = a := rfl
  have hx1 : x 1 = b := rfl
  have hx2 : x 2 = c := rfl
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hxpos : ∀ v, 0 < x v := by intro v; fin_cases v <;> simp [x] <;> omega
  have hxc : ∀ v, x v ≤ c := by intro v; fin_cases v <;> simp [x] <;> omega
  have hac : a.Coprime c := by rw [← habc]; exact Nat.coprime_self_add_right.mpr hcop
  have hbc : b.Coprime c := by rw [← habc]; exact Nat.coprime_add_self_right.mpr hcop.symm
  have hx_cop : Pairwise fun v v' => (x v).Coprime (x v') := by
    intro v v' hvv'
    fin_cases v <;> fin_cases v' <;> simp [x] at hvv' ⊢ <;>
      first | exact hcop | exact hcop.symm | exact hac | exact hac.symm | exact hbc | exact hbc.symm
  choose W U hWU hU_cop hU_rad using
    fun v => prime_multiplicity_radical_bucketing (x v) r (hxpos v) hr
  have hU_dvd : ∀ v e, U v e ∣ x v := fun v e => by
    rw [hWU v]
    exact Dvd.dvd.mul_left ((dvd_pow_self (U v e) (Nat.succ_ne_zero _)).trans
      (Finset.dvd_prod_of_mem (fun e' : Fin r => U v e' ^ ((e' : ℕ) + 1)) (Finset.mem_univ e))) _
  have hW_dvd : ∀ v, W v ∣ x v := fun v => by rw [hWU v]; exact dvd_mul_right _ _
  let zNat : AbcVar r → ℕ := Sum.elim ![a, b] (Sum.elim W fun p => U p.1 p.2)
  have hz_bounds : ∀ l, 0 < zNat l ∧ zNat l ≤ c := by
    rintro (i | v | ⟨v, e⟩)
    · fin_cases i
      · exact ⟨ha, by dsimp [zNat]; omega⟩
      · exact ⟨hb, by dsimp [zNat]; omega⟩
    · exact ⟨Nat.pos_of_dvd_of_pos (hW_dvd v) (hxpos v),
        (Nat.le_of_dvd (hxpos v) (hW_dvd v)).trans (hxc v)⟩
    · exact ⟨Nat.pos_of_dvd_of_pos (hU_dvd v e) (hxpos v),
        (Nat.le_of_dvd (hxpos v) (hU_dvd v e)).trans (hxc v)⟩
  have hz_ht : ∀ l, intLogHeight (zNat l : ℤ) = Real.log (zNat l : ℝ) :=
    fun l => intLogHeight_natCast (hz_bounds l).1
  have hz_log : ∀ l, 0 ≤ Real.log (zNat l : ℝ) ∧ Real.log (zNat l : ℝ) ≤ Real.log (c : ℝ) :=
    fun l => log_nonneg_and_le_of_pos_le (hz_bounds l).1 (hz_bounds l).2
  have hU_pos : ∀ v e, 0 < U v e := fun v e => (hz_bounds (.inr (.inr (v, e)))).1
  have hU_log : ∀ v e, 0 ≤ Real.log (U v e : ℝ) ∧ Real.log (U v e : ℝ) ≤ Real.log (c : ℝ) :=
    fun v e => hz_log (.inr (.inr (v, e)))
  have hlogc_pos : 0 < Real.log (c : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < c by omega))
  have h4logc_pos : 0 < 4 * Real.log (c : ℝ) := by linarith
  have h8_le : 8 ≤ (r + 2) ^ 3 * (N + 1) :=
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (r + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (r + 2) ^ 3 * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by
    unfold abcSystemSize at hk
    exact_mod_cast (show 4 ≤ k by omega)
  let τ : AbcVar r → ℝ :=
    Sum.elim (fun i => Real.log (zNat (.inl i) : ℝ) / (4 * Real.log (c : ℝ))) (fun _ => 1 / 4)
  have hτ : ∀ l, 0 ≤ τ l ∧ intLogHeight (zNat l : ℤ) ≤ τ l * (4 * Real.log (c : ℝ)) ∧ τ l ≤ 1 / 4 := by
    intro l
    rw [hz_ht]
    rcases l with i | l
    · simp only [τ, Sum.elim_inl]
      refine ⟨div_nonneg (hz_log _).1 h4logc_pos.le, (div_mul_cancel₀ _ h4logc_pos.ne').ge, ?_⟩
      rw [div_le_iff₀ h4logc_pos]; linarith [(hz_log (.inl i)).2]
    · simp only [τ, Sum.elim_inr]
      exact ⟨by norm_num, by linarith [(hz_log (.inr l)).2], le_rfl⟩
  have hlin_eval : ∀ v, MvPolynomial.eval (fun l => (zNat l : ℤ)) (abcLinear r v) = (x v : ℤ) := by
    intro v; fin_cases v <;> simp [abcLinear, zNat, x, ← habc]
  refine ⟨fun l => (zNat l : ℤ), τ, rfl, rfl, hτ, ?_, ?_⟩
  · intro v
    rw [abcRelPoly, map_sub, hlin_eval v, hWU v]
    simp [zNat]
  intro s hs
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  · have hp0 : ∀ (v : Fin 3) (e : Fin r),
        MvPolynomial.eval (fun l => (zNat l : ℤ)) (abcFactorPoly r 0 (.inl (v, e))) =
          (U v e : ℤ) := by
      intro v e; simp [abcFactorPoly, zNat]
    have hp0_inr : ∀ i : Fin 2,
        MvPolynomial.eval (fun l => (zNat l : ℤ)) (abcFactorPoly r 0 (.inr i)) = 1 := by
      intro i; rw [show abcFactorPoly r 0 (.inr i) = 1 from rfl]; simp
    have hm0_inr : ∀ i : Fin 2, abcFactorMult r m D κ 0 (.inr i) = 0 := fun _ => rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (⟨v, e⟩ | i)
      · rw [hp0, intLogHeight_natCast (hU_pos v e)]
        refine ⟨?_, by exact_mod_cast hU_pos v e, (hU_log v e).2⟩
        show (e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) ≤ k
        have h1 : (e : ℕ) * D ≤ r * (N + 1) := Nat.mul_le_mul e.2.le (by omega)
        have h2 : r ≤ (r + 2) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
        have h3 := Nat.mul_le_mul_right (N + 1) h2
        unfold abcSystemSize at hk
        omega
      · rw [hp0_inr, hm0_inr]
        exact ⟨Nat.zero_le _, one_pos, by simpa [intLogHeight] using hlogc_pos.le⟩
    · rintro (⟨v, e⟩ | i) (⟨v', e'⟩ | i') hff'
      · rw [hp0, hp0, Nat.isCoprime_iff_coprime]
        by_cases hvv : v = v'
        · subst hvv
          exact hU_cop v fun he => hff' (by rw [he])
        · exact Nat.Coprime.coprime_dvd_right (hU_dvd v' e')
            (Nat.Coprime.coprime_dvd_left (hU_dvd v e) (hx_cop hvv))
      · rw [hp0_inr]; exact isCoprime_one_right
      · rw [hp0_inr]; exact isCoprime_one_left
      · rw [hp0_inr]; exact isCoprime_one_left
    · show 0 ≤ (τ (.inl 0) + τ (.inl 1)) * (D : ℝ) + ((N : ℝ) - 2 * (D : ℝ)) / 4
      have hDN_R : 2 * (D : ℝ) ≤ (N : ℝ) := by exact_mod_cast hDN
      exact add_nonneg (mul_nonneg (add_nonneg (hτ _).1 (hτ _).1) (Nat.cast_nonneg _))
        (div_nonneg (by linarith) (by norm_num))
    · show (Real.log (a : ℝ) / (4 * Real.log (c : ℝ)) +
            Real.log (b : ℝ) / (4 * Real.log (c : ℝ))) * (D : ℝ) +
          ((N : ℝ) - 2 * (D : ℝ)) / 4 + 1 / (k : ℝ) ≤ _
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [hm0_inr, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
      have hterm_le : ∀ (v : Fin 3) (e : Fin r),
          (((e : ℕ) : ℝ) * (D : ℝ) - 4 * ((m : ℝ) + 1) ^ 2 * (((e : ℕ) : ℝ) + 1)) *
              Real.log (U v e : ℝ) / (4 * Real.log (c : ℝ)) ≤
            (abcFactorMult r m D κ 0 (.inl (v, e)) : ℝ) *
              (intLogHeight (MvPolynomial.eval (fun l => (zNat l : ℤ))
                (abcFactorPoly r 0 (.inl (v, e)))) / (4 * Real.log (c : ℝ))) := by
        intro v e
        rw [hp0, intLogHeight_natCast (hU_pos v e)]
        have htsub : (e : ℕ) * D ≤
            ((e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1)) + 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) :=
          le_tsub_add
        have htsubR : ((e : ℕ) : ℝ) * (D : ℝ) ≤
            (((e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) : ℕ) : ℝ) +
              4 * ((m : ℝ) + 1) ^ 2 * (((e : ℕ) : ℝ) + 1) := by exact_mod_cast htsub
        have hE : ((e : ℕ) : ℝ) * (D : ℝ) - 4 * ((m : ℝ) + 1) ^ 2 * (((e : ℕ) : ℝ) + 1) ≤
            (abcFactorMult r m D κ 0 (.inl (v, e)) : ℝ) := by
          show _ ≤ (((e : ℕ) * D - 4 * (m + 1) ^ 2 * ((e : ℕ) + 1) : ℕ) : ℝ)
          linarith
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hE (div_nonneg (hU_log v e).1 h4logc_pos.le)
      refine le_trans ?_ (Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun e _ => hterm_le v e)
      have hident :
          ∑ v : Fin 3, ∑ e : Fin r,
            (((e : ℕ) : ℝ) * (D : ℝ) - 4 * ((m : ℝ) + 1) ^ 2 * (((e : ℕ) : ℝ) + 1)) *
              Real.log (U v e : ℝ) / (4 * Real.log (c : ℝ)) =
          ((D : ℝ) * ∑ v : Fin 3, ∑ e : Fin r, ((e : ℕ) : ℝ) * Real.log (U v e : ℝ) -
            4 * ((m : ℝ) + 1) ^ 2 *
              ∑ v : Fin 3, ∑ e : Fin r, (((e : ℕ) : ℝ) + 1) * Real.log (U v e : ℝ)) /
            (4 * Real.log (c : ℝ)) := by
        simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e _ => by ring
      rw [hident, le_div_iff₀ h4logc_pos]
      have hrad_split : Real.log (naturalRadical (a * b * c) : ℝ) =
          Real.log (naturalRadical a : ℝ) + Real.log (naturalRadical b : ℝ) +
            Real.log (naturalRadical c : ℝ) := by
        have hposR : ∀ y : ℕ, (0 : ℝ) < (naturalRadical y : ℝ) :=
          fun y => Nat.cast_pos.mpr (naturalRadical_pos y)
        rw [naturalRadical_coprime_mul (Nat.Coprime.mul_right hac.symm hbc.symm).symm,
          naturalRadical_coprime_mul hcop]
        push_cast
        rw [Real.log_mul (mul_pos (hposR a) (hposR b)).ne' (hposR c).ne',
          Real.log_mul (hposR a).ne' (hposR b).ne']
      have hS1 : (1 - 2 / (r : ℝ)) * (Real.log (a : ℝ) + Real.log (b : ℝ) + Real.log (c : ℝ)) -
          Real.log (naturalRadical (a * b * c) : ℝ) ≤
          ∑ v : Fin 3, ∑ e : Fin r, ((e : ℕ) : ℝ) * Real.log (U v e : ℝ) := by
        have hsum3 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hU_rad v
        rw [hrad_split]
        simp only [Fin.sum_univ_three, hx0, hx1, hx2] at hsum3 ⊢
        linarith
      have hS2 : ∑ v : Fin 3, ∑ e : Fin r, (((e : ℕ) : ℝ) + 1) * Real.log (U v e : ℝ) ≤
          Real.log (a : ℝ) + Real.log (b : ℝ) + Real.log (c : ℝ) := by
        have hsum3 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
          bucket_weighted_log_sum_le (hxpos v) (hWU v)
        simp only [Fin.sum_univ_three, hx0, hx1, hx2] at hsum3 ⊢
        linarith
      have hla := log_nonneg_and_le_of_pos_le ha (show a ≤ c by omega)
      have hlb := log_nonneg_and_le_of_pos_le hb (show b ≤ c by omega)
      have hj0 : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
      have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      have hSlopeR : ((N : ℝ) + 12 * ((m : ℝ) + 1) ^ 2 + 1) * ((j : ℝ) * (r : ℝ)) +
          6 * (j : ℝ) * (D : ℝ) ≤ (r : ℝ) * (D : ℝ) + 2 * (D : ℝ) * ((j : ℝ) * (r : ℝ)) := by
        exact_mod_cast hSlope
      have e1 : ((N : ℝ) + 12 * ((m : ℝ) + 1) ^ 2 + 1 + 6 * (D : ℝ) / (r : ℝ)) * ((j : ℝ) * (r : ℝ)) =
          ((N : ℝ) + 12 * ((m : ℝ) + 1) ^ 2 + 1) * ((j : ℝ) * (r : ℝ)) + 6 * (j : ℝ) * (D : ℝ) := by
        field_simp
      have e2 : ((D : ℝ) / (j : ℝ) + 2 * (D : ℝ)) * ((j : ℝ) * (r : ℝ)) =
          (r : ℝ) * (D : ℝ) + 2 * (D : ℝ) * ((j : ℝ) * (r : ℝ)) := by
        field_simp
      have hG : (N : ℝ) + 12 * ((m : ℝ) + 1) ^ 2 + 1 + 6 * (D : ℝ) / (r : ℝ) ≤
          (D : ℝ) / (j : ℝ) + 2 * (D : ℝ) :=
        le_of_mul_le_mul_right (by rw [e1, e2]; exact hSlopeR) (mul_pos hj0 hr0)
      have hD0 : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
      have hm_sq_nn : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by positivity
      have p1 := mul_le_mul_of_nonneg_left hS1 hD0
      have p2 := mul_le_mul_of_nonneg_left h_viol hD0
      have p3 := mul_le_mul_of_nonneg_left hS2 hm_sq_nn
      have p4 := mul_le_mul_of_nonneg_left (add_le_add hla.2 hlb.2) hm_sq_nn
      have p5 := mul_le_mul_of_nonneg_left (add_le_add hla.2 hlb.2) (div_nonneg hD0 hr0.le)
      have p6 := mul_le_mul_of_nonneg_left hG hlogc_pos.le
      have p7 : 4 * (Real.log (c : ℝ) * (k : ℝ)⁻¹) ≤ Real.log (c : ℝ) :=
        calc 4 * (Real.log (c : ℝ) * (k : ℝ)⁻¹)
            ≤ (k : ℝ) * (Real.log (c : ℝ) * (k : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_right hk4
                (mul_nonneg hlogc_pos.le (inv_nonneg.mpr (Nat.cast_nonneg k)))
          _ = Real.log (c : ℝ) := by field_simp
      have eL : ((Real.log (a : ℝ) / (4 * Real.log (c : ℝ)) +
            Real.log (b : ℝ) / (4 * Real.log (c : ℝ))) * (D : ℝ) +
          ((N : ℝ) - 2 * (D : ℝ)) / 4 + 1 / (k : ℝ)) * (4 * Real.log (c : ℝ)) =
          (Real.log (a : ℝ) + Real.log (b : ℝ)) * (D : ℝ) +
            ((N : ℝ) - 2 * (D : ℝ)) * Real.log (c : ℝ) +
            4 * (Real.log (c : ℝ) * (k : ℝ)⁻¹) := by
        field_simp
      rw [eL]
      simp only [div_eq_mul_inv] at p1 p2 p5 p6
      linarith [p1, p2, p3, p4, p5, p6, p7]
  · have hp1 : ∀ i : Fin 2,
        MvPolynomial.eval (fun l => (zNat l : ℤ)) (abcFactorPoly r 1 (.inr i)) =
          (x i.succ : ℤ) :=
      fun i => hlin_eval i.succ
    have hp1_inl : ∀ p : Fin 3 × Fin r,
        MvPolynomial.eval (fun l => (zNat l : ℤ)) (abcFactorPoly r 1 (.inl p)) = 1 := by
      intro p; rw [show abcFactorPoly r 1 (.inl p) = 1 from rfl]; simp
    have hm1_inl : ∀ p : Fin 3 × Fin r, abcFactorMult r m D κ 1 (.inl p) = 0 := fun _ => rfl
    have hm1_inr : ∀ i : Fin 2, abcFactorMult r m D κ 1 (.inr i) = 3 * κ + 2 := fun _ => rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro (p | i)
      · rw [hp1_inl, hm1_inl]
        exact ⟨Nat.zero_le _, one_pos, by simpa [intLogHeight] using hlogc_pos.le⟩
      · rw [hp1, hm1_inr, intLogHeight_natCast (hxpos i.succ)]
        refine ⟨?_, by exact_mod_cast hxpos i.succ,
          (log_nonneg_and_le_of_pos_le (hxpos i.succ) (hxc i.succ)).2⟩
        unfold abcSystemSize at hk; omega
    · rintro (p | i) (p' | i') hff'
      · rw [hp1_inl]; exact isCoprime_one_left
      · rw [hp1_inl]; exact isCoprime_one_left
      · rw [hp1_inl]; exact isCoprime_one_right
      · rw [hp1, hp1, Nat.isCoprime_iff_coprime]
        exact hx_cop fun h => hff' (by rw [Fin.succ_injective _ h])
    · show (0 : ℝ) ≤ (2 * (κ : ℝ) + 1) / 2
      positivity
    · show (2 * (κ : ℝ) + 1) / 2 + 1 / (k : ℝ) ≤ _
      rw [Fintype.sum_sum_type, Fin.sum_univ_two]
      simp only [hm1_inl, hm1_inr, hp1, Nat.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
      rw [intLogHeight_natCast (hxpos _), intLogHeight_natCast (hxpos _)]
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hx1, hx2]
      have hc_le_b2 : c ≤ b * b := by nlinarith
      have hlogc_le_2logb : Real.log (c : ℝ) ≤ 2 * Real.log (b : ℝ) := by
        have h1 : Real.log (c : ℝ) ≤ Real.log ((b : ℝ) * (b : ℝ)) :=
          Real.log_le_log (by exact_mod_cast (show 0 < c by omega)) (by exact_mod_cast hc_le_b2)
        rw [Real.log_mul (by exact_mod_cast hb.ne') (by exact_mod_cast hb.ne')] at h1
        linarith
      have hsum_rhs : ((3 * κ + 2 : ℕ) : ℝ) * (Real.log (b : ℝ) / (4 * Real.log (c : ℝ))) +
          ((3 * κ + 2 : ℕ) : ℝ) * (Real.log (c : ℝ) / (4 * Real.log (c : ℝ))) =
          (3 * (κ : ℝ) + 2) * (Real.log (b : ℝ) + Real.log (c : ℝ)) / (4 * Real.log (c : ℝ)) := by
        push_cast; ring
      rw [hsum_rhs, le_div_iff₀ h4logc_pos]
      have h_b2_margin : 0 ≤ (3 * (κ : ℝ) + 2) * (2 * Real.log (b : ℝ) - Real.log (c : ℝ)) :=
        mul_nonneg (by positivity) (by linarith)
      have hk_inv : Real.log (c : ℝ) * (1 / (k : ℝ)) ≤ Real.log (c : ℝ) * (1 / 4) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) hk4) hlogc_pos.le
      have hκ_logc : 0 ≤ (κ : ℝ) * Real.log (c : ℝ) := mul_nonneg (Nat.cast_nonneg κ) hlogc_pos.le
      nlinarith [h_b2_margin, hk_inv, hκ_logc]

/-!
### Stage-1/2 Homogeneous Resultant Ideal Membership & Threshold `abc` (`P/M65465`, `P/M10113`, `P/M34862`, `P/M03901`)
-/

/-- Embedding of bivariate `(a, b)` Witt polynomials into the full `AbcVar r` Witt polynomial ring
    (`P/M41697.w392405`). -/
def embedBivarWitt (p : ℕ) {K : Type} [CommRing K] (r m : ℕ) :
    MvPolynomial (WittCoordVar (Fin 2) (fun _ => m + 1)) K →ₐ[K]
      MvPolynomial (WittCoordVar (AbcVar r) (fun _ => m + 1)) K :=
  wittEval p (fun _ : Fin 2 => m + 1) K
    (fun i => univWittPoly p (fun _ : AbcVar r => m + 1) K (.inl i))

private def embedBivarCoord (r m : ℕ)
    (v : WittCoordVar (Fin 2) (fun _ => m + 1)) :
    WittCoordVar (AbcVar r) (fun _ => m + 1) :=
  ⟨.inl v.1, v.2⟩

private lemma embedBivarCoord_injective (r m : ℕ) :
    Function.Injective (embedBivarCoord r m) := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  dsimp [embedBivarCoord] at h
  injection h with hi hj
  cases Sum.inl.inj hi
  cases hj
  rfl

lemma embedBivarWitt_eq_rename (p : ℕ) {K : Type} [CommRing K] (r m : ℕ) :
    embedBivarWitt p (K := K) r m = MvPolynomial.rename (embedBivarCoord r m) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [embedBivarWitt, wittEval, MvPolynomial.aeval_X, MvPolynomial.rename_X]
  have hv : (v.2 : ℕ) < m + 1 := v.2.2
  simp only [univWittPoly, WittVector.coeff_mk, hv, ↓reduceDIte]
  rfl

/-- **`P/M65465.w439643`:** `embedBivarWitt` preserves `wittDegLe` and intertwines
    `frobGroundEmbed` with `MvPolynomial.rename Sum.inl`. -/
theorem embedBivarWitt_degLe_and_frobGround (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K]
    (r m : ℕ) :
    (∀ (τ : AbcVar r → ℝ) (γ : ℝ)
        (P : MvPolynomial (WittCoordVar (Fin 2) (fun _ => m + 1)) K),
        P ∈ wittDegLe p (fun _ : Fin 2 => m + 1) K (fun i => τ (.inl i)) γ →
        embedBivarWitt p r m P ∈ wittDegLe p (fun _ : AbcVar r => m + 1) K τ γ) ∧
    (∀ f : MvPolynomial (Fin 2) K,
        embedBivarWitt p r m (frobGroundEmbed p (fun _ : Fin 2 => m + 1) K f) =
          frobGroundEmbed p (fun _ : AbcVar r => m + 1) K (MvPolynomial.rename Sum.inl f)) := by
  classical
  refine ⟨fun τ γ P hP => ?_, fun f => ?_⟩
  · rw [embedBivarWitt_eq_rename]
    intro b hb
    rw [MvPolynomial.support_rename_of_injective (embedBivarCoord_injective r m)] at hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    have hwt : wittPolyWeight p τ (Finsupp.mapDomain (embedBivarCoord r m) a) =
        wittPolyWeight p (fun i => τ (.inl i)) a := by
      simp only [wittPolyWeight, Finsupp.weight_apply]
      exact Finsupp.sum_mapDomain_index
        (fun v => zero_nsmul (τ v.1 * wittDegWeight p v))
        (fun v c₁ c₂ => add_nsmul (τ v.1 * wittDegWeight p v) c₁ c₂)
    rw [hwt]
    exact hP a ha
  · have hcomp :
        (embedBivarWitt p (K := K) r m).comp (frobGroundEmbed p (fun _ : Fin 2 => m + 1) K) =
        (frobGroundEmbed p (fun _ : AbcVar r => m + 1) K).comp (MvPolynomial.rename Sum.inl) := by
      refine MvPolynomial.algHom_ext fun i => ?_
      rw [AlgHom.comp_apply, AlgHom.comp_apply, MvPolynomial.rename_X,
        frobGroundEmbed_X p (fun _ : Fin 2 => m + 1) K (l := i) (Nat.succ_pos m),
        frobGroundEmbed_X p (fun _ : AbcVar r => m + 1) K (l := Sum.inl i) (Nat.succ_pos m),
        map_pow, embedBivarWitt_eq_rename, MvPolynomial.rename_X]
      rfl
    exact DFunLike.congr_fun hcomp f

/-- **`P/M10113.w664156` (Stage-0 Bivariate Slope Convexity Inequality):**
    For `0 ≤ t₀, t₁ ≤ 1 / 4`, `x₀, x₁ ≤ N - D`, `x₀ + x₁ ≤ N`, and `2 * D ≤ N`,
    `t₀ * x₀ + t₁ * x₁ ≤ (t₀ + t₁) * D + (N - 2 * D) / 4`. -/
theorem stage0_bivariate_slope_bound {t₀ t₁ x₀ x₁ D N : ℝ}
    (ht₀ : 0 ≤ t₀) (ht₀_hi : t₀ ≤ 1 / 4) (ht₁ : 0 ≤ t₁) (ht₁_hi : t₁ ≤ 1 / 4)
    (hx₀ : x₀ ≤ N - D) (hx₁ : x₁ ≤ N - D) (hx : x₀ + x₁ ≤ N) (hDN : 2 * D ≤ N) :
    t₀ * x₀ + t₁ * x₁ ≤ (t₀ + t₁) * D + (N - 2 * D) / 4 := by
  have _ := hDN
  rcases le_total x₀ D with h₀ | h₀ <;> rcases le_total x₁ D with h₁ | h₁
  · nlinarith [mul_nonneg ht₀ (sub_nonneg.2 h₀), mul_nonneg ht₁ (sub_nonneg.2 h₁)]
  · nlinarith [mul_nonneg ht₀ (sub_nonneg.2 h₀), mul_nonneg (sub_nonneg.2 ht₁_hi) (sub_nonneg.2 hx₁)]
  · nlinarith [mul_nonneg ht₁ (sub_nonneg.2 h₁), mul_nonneg (sub_nonneg.2 ht₀_hi) (sub_nonneg.2 hx₀)]
  · nlinarith [mul_nonneg (sub_nonneg.2 ht₀_hi) (sub_nonneg.2 hx₀),
      mul_nonneg (sub_nonneg.2 ht₁_hi) (sub_nonneg.2 hx₁)]

/-- **`P/M10113.w194281` (Stage-0 Taylor-Order Margin Inequality).** -/
theorem stage0_exponent_margin_bound {e m D : ℕ} (hm : 1 ≤ m) (he : 1 ≤ e)
    (hG : 4 * (m + 1) ^ 2 * (e + 1) ≤ e * D) :
    ((e * D - 4 * (m + 1) ^ 2 * (e + 1) : ℕ) : ℝ) + ((e : ℝ) + (m : ℝ) + 2) ≤
      (((e + 1 : ℕ) : ℝ) - 1) * (D : ℝ) - (((e + 1 : ℕ) : ℝ) + (m : ℝ) + 1) * (4 * (m : ℝ) + 3) := by
  rw [Nat.cast_sub hG]
  push_cast
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have heR : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  nlinarith [mul_le_mul hmR heR zero_le_one (by linarith)]

/-- Witt relation vector for `abcRelPoly r` (`P/M41697.w601466`). -/
def abcRelWittVec (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (r m : ℕ) :
    Fin 3 → WittVector p (MvPolynomial (WittCoordVar (AbcVar r) (fun _ => m + 1)) K) :=
  fun v => MvPolynomial.aeval (univWittPoly p (fun _ : AbcVar r => m + 1) K) (abcRelPoly r v)

/-- `abc`-specialized multi-stage `wittNullIdeal` (`P/M41697.w174628`). -/
def abcWittNull (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m D N κ k : ℕ)
    (τ : AbcVar r → ℝ) :
    ℕ → Submodule K (MvPolynomial (WittCoordVar (AbcVar r) (fun _ => m + 1)) K) :=
  wittNullIdeal p K (m + 1) k (abcRelWittVec p K r m) τ (abcStageSlope D N κ τ)
    (fun j f => frobGroundEmbed p (fun _ : AbcVar r => m + 1) K
      (MvPolynomial.map (Int.castRingHom K) (abcFactorPoly r j f)) ^ abcFactorMult r m D κ j f)

/-- Closed-form positive-Witt coordinate elimination degree bound
    `(r * (m + 1) + 2) * N * (r * m)! * (N + 1)^(r * m)` (`P/M18430.w858573`). -/
def wittElimClosedBound (r m N : ℕ) : ℕ :=
  (r * (m + 1) + 2) * N * (r * m).factorial * (N + 1) ^ (r * m)

/-- Clean-room `ZMod p` Stage-1 eliminated-form certificate (`P/M41697.w838412` + `w996287`,
    working directly over `ZMod p` with `0` `AlgebraicClosure`):
    given `r < p`, `κ < p`, `1 ≤ m`, `2 * D ≤ N`, `abcSystemSize r N κ ≤ k`, and `0 ≤ τ l ≤ 1 / 4`,
    there exists a nonzero homogeneous bivariate form `h : MvPolynomial (Fin 2) (ZMod p)` of degree
    `δ ≤ κ` whose Frobenius ground lift lies in `abcWittNull p (ZMod p) r m D N κ k τ 1 * wittDegLe 1 δ`. -/
def Stage1BivarNullCert (r m D N κ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ) (τ : AbcVar r → ℝ),
    1 ≤ m → 2 * D ≤ N → abcSystemSize r N κ ≤ k → r < p → κ < p →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    ∃ (h : MvPolynomial (Fin 2) (ZMod p)) (δ : ℕ),
      h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧
      embedBivarWitt p r m (frobGroundEmbed p (fun _ : Fin 2 => m + 1) (ZMod p) h) ∈
        abcWittNull p (ZMod p) r m D N κ k τ 1 *
          wittDegLe p (fun _ : AbcVar r => m + 1) (ZMod p) 1 (δ : ℝ)

/-- Stage-IV Siegel-to-Stage-1 bridge hypothesis over `ZMod p` (`P/M41697.w834351` + `w996287`):
    from `SiegelHarmonicExcess 3 m D i N T`, produces `Stage1BivarNullCert r m D N (wittElimClosedBound 2 m N)`. -/
def Stage1SiegelEliminationCert : Prop :=
  ∀ (r m D i N : ℕ) (T : ℝ),
    0 < T → 1 ≤ m → 1 ≤ i → 1 ≤ N →
    SiegelHarmonicExcess 3 m D i N T →
    Stage1BivarNullCert r m D N (wittElimClosedBound 2 m N)

private lemma submodule_mul_wittDegLe_add {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]
    {S : Submodule K (MvPolynomial (WittCoordVar ι dep) K)} {γ γ' : ℝ}
    {x y : MvPolynomial (WittCoordVar ι dep) K}
    (hx : x ∈ S * wittDegLe p dep K 1 γ) (hy : y ∈ wittDegLe p dep K 1 γ') :
    x * y ∈ S * wittDegLe p dep K 1 (γ + γ') := by
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun x₁ x₂ h₁ h₂ => ?_)
  · rw [mul_assoc]
    exact Submodule.mul_mem_mul ha (wittDegLe_mul hb hy)
  · rw [add_mul]
    exact add_mem h₁ h₂

private lemma submodule_mul_mono {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    {M N P Q : Submodule K R} (h₁ : M ≤ P) (h₂ : N ≤ Q) : M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

/-- **Stage-2 Homogeneous Resultant `wittNullIdeal` Closure Over `ZMod p` (`P/M34862.w483675`):**
    Combines `Stage1BivarNullCert` with `homog_fin2_bezout_X1` and `homog_fin2_bezout_sum` to prove
    that `frobGroundEmbed ((X₁ * (X₀ + X₁))^(2 * κ + 1))` lies in Stage `2` of `abcWittNull`
    over `ZMod p` (`0` `AlgebraicClosure`)! -/
theorem stage2_null_ideal_membership (p : ℕ) [Fact p.Prime] (r m D N κ k : ℕ)
    (τ : AbcVar r → ℝ) (hCert : Stage1BivarNullCert r m D N κ)
    (hm : 1 ≤ m) (hDN : 2 * D ≤ N) (hk : abcSystemSize r N κ ≤ k) (hkp : k < p)
    (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) :
    frobGroundEmbed p (fun _ : AbcVar r => m + 1) (ZMod p)
      ((MvPolynomial.X (.inl 1) * (MvPolynomial.X (.inl 0) + MvPolynomial.X (.inl 1))) ^
        (2 * κ + 1)) ∈
      abcWittNull p (ZMod p) r m D N κ k τ 2 := by
  have hk' : r + 4 * κ + 2 ≤ k := by
    have h1 : r + 2 ≤ (r + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h2 : (r + 2) ^ 3 ≤ (r + 2) ^ 3 * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
    unfold abcSystemSize at hk
    omega
  obtain ⟨h, δ, h0, hh, hδ, hA⟩ := hCert p k τ hm hDN hk (by omega) (by omega) hτ
  have hdep1 : ∀ l : AbcVar r, 1 ≤ (fun _ : AbcVar r => m + 1) l := fun _ => Nat.le_add_left 1 m
  have hU := embedBivarWitt_degLe_and_frobGround p (K := ZMod p) r m
  set T : MvPolynomial (WittCoordVar (AbcVar r) (fun _ => m + 1)) (ZMod p) :=
    frobGroundEmbed p (fun _ : AbcVar r => m + 1) (ZMod p)
      ((MvPolynomial.X (.inl 1) * (MvPolynomial.X (.inl 0) + MvPolynomial.X (.inl 1))) ^
        (2 * κ + 1)) with hT
  have hT_deg : T ∈ wittDegLe p (fun _ : AbcVar r => m + 1) (ZMod p) 1
      ((2 * (2 * κ + 1) : ℕ) : ℝ) := by
    have hl : (MvPolynomial.X (.inl 1) * (MvPolynomial.X (.inl 0) + MvPolynomial.X (.inl 1)) :
        MvPolynomial (AbcVar r) (ZMod p)).IsHomogeneous 2 :=
      (MvPolynomial.isHomogeneous_X _ _).mul
        ((MvPolynomial.isHomogeneous_X _ _).add (MvPolynomial.isHomogeneous_X _ _))
    exact wittHomog_le_wittDegLe (frobGroundEmbed_isHomogeneous hdep1 (hl.pow (2 * κ + 1)))
  have hT_k : T ∈ wittDegLe p (fun _ : AbcVar r => m + 1) (ZMod p) 1 (k : ℝ) :=
    wittDegLe_mono (fun _ => le_rfl)
      (by exact_mod_cast (show 2 * (2 * κ + 1) ≤ k by omega)) hT_deg
  have hT_τ : T ∈ wittDegLe p (fun _ : AbcVar r => m + 1) (ZMod p) τ ((2 * (κ : ℝ) + 1) / 2) := by
    intro a ha
    have h1 := wittPolyWeight_mono (p := p) (ω := τ) (ω' := fun _ => (1 / 4 : ℝ))
      (fun l => (hτ l).2) a
    rw [wittPolyWeight_const_mul] at h1
    have h2 := hT_deg a ha
    push_cast at h2
    linarith
  have key : ∀ (ℓ q₁ q₂ : MvPolynomial (Fin 2) (ZMod p)),
      ℓ.IsHomogeneous 1 →
      q₁.IsHomogeneous (2 * (2 * κ + 1) - δ) →
      q₂.IsHomogeneous (2 * (2 * κ + 1) - (3 * κ + 2)) →
      (MvPolynomial.X 1 * (MvPolynomial.X 0 + MvPolynomial.X 1)) ^ (2 * κ + 1) =
        h * q₁ + ℓ ^ (3 * κ + 2) * q₂ →
      ∀ V : MvPolynomial (WittCoordVar (AbcVar r) (fun _ => m + 1)) (ZMod p),
        V = frobGroundEmbed p (fun _ : AbcVar r => m + 1) (ZMod p)
              (MvPolynomial.rename Sum.inl ℓ) ^ (3 * κ + 2) →
      T ∈ (Submodule.span (ZMod p) {V} ⊔
            relWittSubmodule p (ZMod p) (m + 1) k (abcRelWittVec p (ZMod p) r m) ⊔
            abcWittNull p (ZMod p) r m D N κ k τ 1) *
            wittDegLe p (fun _ : AbcVar r => m + 1) (ZMod p) 1 (k : ℝ) := by
    intro ℓ q₁ q₂ _hℓ hq₁ hq₂ heq V hV
    have hT_split : T =
        embedBivarWitt p r m (frobGroundEmbed p (fun _ : Fin 2 => m + 1) (ZMod p) h) *
          frobGroundEmbed p (fun _ : AbcVar r => m + 1) (ZMod p) (MvPolynomial.rename Sum.inl q₁) +
        V * frobGroundEmbed p (fun _ : AbcVar r => m + 1) (ZMod p) (MvPolynomial.rename Sum.inl q₂) := by
      have heq' := congrArg (fun f => frobGroundEmbed p (fun _ : AbcVar r => m + 1) (ZMod p)
        (MvPolynomial.rename Sum.inl f)) heq
      rw [hV, hU.2 h, hT]
      simp only [map_add, map_mul, map_pow, MvPolynomial.rename_X] at heq' ⊢
      linear_combination heq'
    have hq₁_deg : frobGroundEmbed p (fun _ : AbcVar r => m + 1) (ZMod p)
        (MvPolynomial.rename Sum.inl q₁) ∈
        wittDegLe p (fun _ : AbcVar r => m + 1) (ZMod p) 1
          ((2 * (2 * κ + 1) - δ : ℕ) : ℝ) :=
      wittHomog_le_wittDegLe (frobGroundEmbed_isHomogeneous hdep1 hq₁.rename_isHomogeneous)
    have hq₂_deg : frobGroundEmbed p (fun _ : AbcVar r => m + 1) (ZMod p)
        (MvPolynomial.rename Sum.inl q₂) ∈
        wittDegLe p (fun _ : AbcVar r => m + 1) (ZMod p) 1 (k : ℝ) :=
      wittDegLe_mono (fun _ => le_rfl)
        (by exact_mod_cast (show 2 * (2 * κ + 1) - (3 * κ + 2) ≤ k by omega))
        (wittHomog_le_wittDegLe (frobGroundEmbed_isHomogeneous hdep1 hq₂.rename_isHomogeneous))
    rw [hT_split]
    refine add_mem ?_ ?_
    · refine submodule_mul_mono le_sup_right
        (fun _ hx => wittDegLe_mono (fun _ => le_rfl) ?_ hx)
        (submodule_mul_wittDegLe_add hA hq₁_deg)
      have hsum_le : δ + (2 * (2 * κ + 1) - δ) ≤ k := by omega
      exact_mod_cast hsum_le
    · exact Submodule.mul_mem_mul
        (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self V)))
        hq₂_deg
  refine Submodule.mem_sup_right ?_
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hT_k, hT_τ⟩,
    Submodule.mem_iInf _ |>.2 fun f => ?_⟩
  rcases f with x | i
  · simpa [abcFactorMult] using Submodule.mul_mem_mul
      (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_span_singleton_self
          (1 : MvPolynomial (WittCoordVar (AbcVar r) (fun _ => m + 1)) (ZMod p)))))
      hT_k
  · have h1 : δ ≤ 2 * κ + 1 := by omega
    have h2 : δ + (3 * κ + 2) ≤ 2 * (2 * κ + 1) := by omega
    fin_cases i
    · obtain ⟨q₁, q₂, hq₁, hq₂, heq⟩ := homog_fin2_bezout_X1 h0 hh h1 h2
      exact key (MvPolynomial.X 1) q₁ q₂ (MvPolynomial.isHomogeneous_X _ _) hq₁ hq₂ heq _
        (by simp [abcFactorPoly, abcFactorMult, abcLinear])
    · obtain ⟨q₁, q₂, hq₁, hq₂, heq⟩ := homog_fin2_bezout_sum h0 hh h1 h2
      exact key (MvPolynomial.X 0 + MvPolynomial.X 1) q₁ q₂
        ((MvPolynomial.isHomogeneous_X _ _).add (MvPolynomial.isHomogeneous_X _ _)) hq₁ hq₂ heq _
        (by simp [abcFactorPoly, abcFactorMult, abcLinear])

/-- Threshold rational `abc` predicate `(1 - 1 / j) * log c < log (naturalRadical (a * b * c))`
    above `B ≤ log c` (`P/M41697.w252312`). -/
def AbcAboveThreshold (j B : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (B : ℝ) ≤ Real.log (c : ℝ) →
    (1 - 1 / (j : ℝ)) * Real.log (c : ℝ) < Real.log (naturalRadical (a * b * c) : ℝ)

private lemma abc_ordered_contradiction_zmod
    {j r m D N κ k B a b c : ℕ}
    (hj : 0 < j) (hr : 0 < r) (hm : 1 ≤ m) (hDN : 2 * D ≤ N)
    (hSlope : AbcSlopeBudget j r m D N) (hk : abcSystemSize r N κ ≤ k) (hB : 2 ≤ B)
    (hCert : Stage1BivarNullCert r m D N κ)
    (hWaist : CleanIntegerPrimeVanishingCriterion (AbcVar r) (Fin 3) (AbcFactor r) (m + 1) 2 k B B)
    (ha : 0 < a) (hab : a ≤ b) (hcop : a.Coprime b) (hc : a + b = c)
    (hBc : (B : ℝ) ≤ Real.log (c : ℝ))
    (h_viol : Real.log (naturalRadical (a * b * c) : ℝ) ≤ (1 - 1 / (j : ℝ)) * Real.log (c : ℝ)) :
    False := by
  have hL : (2 : ℝ) ≤ Real.log (c : ℝ) := le_trans (by exact_mod_cast hB) hBc
  have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hc4 : 4 ≤ c := by
    have h1 : Real.exp 2 ≤ (c : ℝ) := by
      rw [← Real.exp_log hc0]
      exact Real.exp_le_exp.2 hL
    have h2 : (2 : ℝ) + 1 < Real.exp 2 := Real.add_one_lt_exp (by norm_num)
    have h3 : (3 : ℝ) < (c : ℝ) := by linarith
    have h4 : 3 < c := by exact_mod_cast h3
    omega
  obtain ⟨z, τ, hza, hzb, hτ, hrel, hst⟩ :=
    two_stage_abc_counterexample_witness j r m D N κ k a b c hj hr hDN hSlope hk ha hab hcop hc
      hc4 h_viol
  have hr2 : r ^ 2 + 1 ≤ k := by
    have h1 : r ^ 2 + 1 ≤ (r + 2) ^ 3 := by nlinarith [Nat.zero_le r]
    have h2 : (r + 2) ^ 3 ≤ (r + 2) ^ 3 * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
    unfold abcSystemSize at hk
    linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (Nat.le_add_left 1 _) hr2
  have hsys := abc_rule_system_height_bounds r k B (4 * Real.log (c : ℝ)) hr2 (by linarith)
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
  have hbcR : (b : ℝ) ≤ (c : ℝ) := by exact_mod_cast (show b ≤ c by omega)
  have hM_ne : ((b : ℤ) * (c : ℤ)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (show b ≠ 0 by omega)) (by exact_mod_cast (show c ≠ 0 by omega))
  have hM_ht : intLogHeight ((b : ℤ) * (c : ℤ)) ≤ (k : ℝ) * (4 * Real.log (c : ℝ)) := by
    have he : max 1 |(((b : ℤ) * (c : ℤ) : ℤ) : ℝ)| = (b : ℝ) * (c : ℝ) := by
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact max_eq_right (by nlinarith)
    have hlb : Real.log (b : ℝ) ≤ Real.log (c : ℝ) := Real.log_le_log (by linarith) hbcR
    unfold intLogHeight
    rw [he, Real.log_mul (by positivity) (by positivity)]
    nlinarith
  obtain ⟨p, hp, hpM, hkp, hF⟩ :=
    hWaist (4 * Real.log (c : ℝ)) z (abcRelPoly r) (abcFactorPoly r) (abcFactorMult r m D κ) τ
      (abcStageSlope D N κ τ) ((b : ℤ) * (c : ℤ)) (by linarith)
      (fun l => ⟨(hτ l).2.1, (hτ l).2.2⟩)
      (fun i => ⟨hsys.1 i, hrel i⟩)
      (fun s hs => by
        obtain ⟨h1, h2, h3, h4⟩ := hst s hs
        exact ⟨fun f => ⟨hsys.2 s f, (h1 f).1, (h1 f).2.1, by linarith [(h1 f).2.2]⟩, h2, h3, h4⟩)
      hM_ne hM_ht
  have hK := stage2_null_ideal_membership p r m D N κ k τ hCert hm hDN hk hkp
    (fun l => ⟨(hτ l).1, (hτ l).2.2⟩)
  have h0 := hF _ hK
  rw [wittEval_intWittLift_frobGroundEmbed] at h0
  simp only [map_pow, map_mul, map_add, MvPolynomial.aeval_X] at h0
  have hza' : (z (.inl 0) : ZMod p) = ((a : ℤ) : ZMod p) := congrArg Int.cast hza
  have hzb' : (z (.inl 1) : ZMod p) = ((b : ℤ) : ZMod p) := congrArg Int.cast hzb
  rw [hza', hzb'] at h0
  have hpb : ¬ (p : ℤ) ∣ (b : ℤ) := fun hd => hpM (dvd_mul_of_dvd_left hd _)
  have hpc : ¬ (p : ℤ) ∣ (c : ℤ) := fun hd => hpM (dvd_mul_of_dvd_right hd _)
  have hb_ne : ((b : ℤ) : ZMod p) ≠ 0 :=
    mt (CharP.intCast_eq_zero_iff (ZMod p) p _).1 hpb
  have hab_ne : ((a : ℤ) : ZMod p) ^ p ^ m + ((b : ℤ) : ZMod p) ^ p ^ m ≠ 0 := by
    have he : (a : ℤ) + (b : ℤ) = (c : ℤ) := by exact_mod_cast hc
    rw [← add_pow_char_pow, ← Int.cast_add, he]
    exact pow_ne_zero _ (mt (CharP.intCast_eq_zero_iff (ZMod p) p _).1 hpc)
  exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hb_ne) hab_ne) h0

/-- **`P/M03901.w378110` (Over `ZMod p`, `0` `AlgebraicClosure`):**
    Combines the 2-stage counterexample witness, Stage-2 `abcWittNull` membership, and
    `CleanIntegerPrimeVanishingCriterion` over `ZMod p` to deduce
    `(1 - 1 / j) * log c < log (naturalRadical (a * b * c))` for all coprime `a + b = c` with
    `B ≤ log c`! -/
theorem abc_above_threshold_of_stage1_and_waist
    (j r m D N κ k B : ℕ)
    (hj : 0 < j) (hr : 0 < r) (hm : 1 ≤ m) (hDN : 2 * D ≤ N)
    (hSlope : AbcSlopeBudget j r m D N) (hk : abcSystemSize r N κ ≤ k) (hB : 2 ≤ B)
    (hCert : Stage1BivarNullCert r m D N κ)
    (hWaist : CleanIntegerPrimeVanishingCriterion (AbcVar r) (Fin 3) (AbcFactor r) (m + 1) 2 k B B) :
    AbcAboveThreshold j B := by
  intro a b c ha hb hcop hc hBc
  by_contra hnot
  have h_viol := not_lt.1 hnot
  rcases le_total a b with hab | hba
  · exact abc_ordered_contradiction_zmod hj hr hm hDN hSlope hk hB hCert hWaist
      ha hab hcop hc hBc h_viol
  · refine abc_ordered_contradiction_zmod hj hr hm hDN hSlope hk hB hCert hWaist
      hb hba hcop.symm (by omega) hBc ?_
    rwa [mul_comm b a]

/-!
### Parameter Schedule & Exponential Size Bounds (`P/M09223`, `P/M59357`, `P/M58480`, `P/M38351`)
-/

/--Exact dyadic log-depth schedule `4 * j - j / 11 - 2` (`P/M09223.w100910`), coinciding with
   `4 * j - 2` for `2 ≤ j < 11` and cancelling `+ 3 * (j / 11)` in `M74499.w410714` for all `j ≥ 2`. -/
def abcLogDepth (j : ℕ) : ℕ := 4 * j - j / 11 - 2

lemma abcLogDepth_eq_four_mul_sub_two_of_lt_eleven {j : ℕ} (hj : j < 11) :
    abcLogDepth j = 4 * j - 2 := by
  unfold abcLogDepth
  omega

def abcWittDepth (j : ℕ) : ℕ := 2 ^ abcLogDepth j
def abcBucketCount (j : ℕ) : ℕ := 600 * j
def abcTimeUnit (j : ℕ) : ℕ := 40 * (abcWittDepth j + 1) ^ 2
def abcVanishOrder (j : ℕ) : ℕ := 10 * abcTimeUnit j * (2 * abcLogDepth j + 5)
def abcTotalDeg (j : ℕ) : ℕ := 2 * abcVanishOrder j + 77 * abcTimeUnit j
def abcScheduleSize (j : ℕ) : ℕ :=
  abcSystemSize (abcBucketCount j) (abcTotalDeg j)
    (wittElimClosedBound 2 (abcWittDepth j) (abcTotalDeg j))
def abcScheduleThreshold (B : ℕ → ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℕ :=
  B (3 * abcBucketCount j + 5) 2 (abcWittDepth j + 1) (abcScheduleSize j) + 2

/-- **`P/M59357.v929803`:** The parameter schedule satisfies `AbcSlopeBudget`, `1000 ≤ abcTimeUnit j`,
    `3 * abcBucketCount j + 5 ≤ abcScheduleSize j`, and `abcWittDepth j + 1 ≤ abcScheduleSize j`
    for all `2 ≤ j`. -/
theorem abc_parameter_schedule_valid (j : ℕ) (hj : 2 ≤ j) :
    AbcSlopeBudget j (abcBucketCount j) (abcWittDepth j) (abcVanishOrder j) (abcTotalDeg j) ∧
    1000 ≤ abcTimeUnit j ∧
    3 * abcBucketCount j + 5 ≤ abcScheduleSize j ∧
    abcWittDepth j + 1 ≤ abcScheduleSize j := by
  have hL : 4 ≤ abcLogDepth j ∧ 86 * j + 11 ≤ 11 * (2 * abcLogDepth j + 5) := by
    unfold abcLogDepth; omega
  have hm : 16 ≤ abcWittDepth j :=
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ abcLogDepth j := Nat.pow_le_pow_right (by norm_num) hL.1
  have hsize_base : (abcBucketCount j + 2) ^ 3 * (abcTotalDeg j + 1) ≤ abcScheduleSize j := by
    unfold abcScheduleSize abcSystemSize; omega
  have hs : 289 ≤ (abcWittDepth j + 1) ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold AbcSlopeBudget abcTotalDeg abcVanishOrder abcTimeUnit abcBucketCount
    have hL2 := hL.2
    generalize (abcWittDepth j + 1) ^ 2 = s at hs ⊢
    generalize 2 * abcLogDepth j + 5 = t at hL2 ⊢
    have key : j * (3092 * s + 1) ≤ 396 * s * t := by nlinarith
    nlinarith [key]
  · unfold abcTimeUnit; omega
  · have hr : 3 * abcBucketCount j + 5 ≤ (abcBucketCount j + 2) ^ 3 := by
      generalize abcBucketCount j = r
      have h4 : 2 ^ 2 ≤ (r + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      calc 3 * r + 5 ≤ 2 ^ 2 * (r + 2) := by norm_num; omega
        _ ≤ (r + 2) ^ 2 * (r + 2) := Nat.mul_le_mul_right _ h4
        _ = (r + 2) ^ 3 := by ring
    have hmul : (abcBucketCount j + 2) ^ 3 ≤
        (abcBucketCount j + 2) ^ 3 * (abcTotalDeg j + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  · have hN : abcWittDepth j + 1 ≤ abcTotalDeg j + 1 := by
      unfold abcTotalDeg abcTimeUnit; nlinarith
    have hmul : abcTotalDeg j + 1 ≤
        (abcBucketCount j + 2) ^ 3 * (abcTotalDeg j + 1) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega

/-- Also verifies `AbcSlopeBudget` for the simplified `L = 4 * j - 2` schedule across all `2 ≤ j`. -/
theorem abc_slope_budget_at_4j_sub_2 (j : ℕ) (hj : 2 ≤ j) :
    let L := 4 * j - 2
    let m := 2 ^ L
    let t := 40 * (m + 1) ^ 2
    let D := 10 * t * (2 * L + 5)
    let N := 2 * D + 77 * t
    AbcSlopeBudget j (600 * j) m D N := by
  intro L m t D N
  have hL1 : 6 ≤ L := by dsimp [L]; omega
  have hL2 : 86 * j + 11 ≤ 11 * (2 * L + 5) := by dsimp [L]; omega
  have hm : 64 ≤ m :=
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL1
  have hs : 289 ≤ (m + 1) ^ 2 := by nlinarith
  dsimp [AbcSlopeBudget, N, D, t]
  generalize (m + 1) ^ 2 = s at hs ⊢
  generalize 2 * L + 5 = u at hL2 ⊢
  have key : j * (3092 * s + 1) ≤ 396 * s * u := by nlinarith
  nlinarith [key]

private lemma two_mul_add_five_le_pow (L : ℕ) : 2 * L + 5 ≤ 2 ^ (L + 3) := by
  have h := Nat.lt_two_pow_self (n := L)
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  rw [pow_add]; omega

private lemma total_deg_le_two_pow (L : ℕ) :
    2 * (10 * (40 * (2 ^ L + 1) ^ 2) * (2 * L + 5)) + 77 * (40 * (2 ^ L + 1) ^ 2) ≤
      2 ^ (3 * L + 16) := by
  have hU : 40 * (2 ^ L + 1) ^ 2 ≤ 2 ^ (2 * L + 8) := by
    have hsucc : 2 ^ L + 1 ≤ 2 ^ (L + 1) := by
      have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
      rw [pow_succ]; omega
    calc 40 * (2 ^ L + 1) ^ 2 ≤ 2 ^ 6 * (2 ^ (L + 1)) ^ 2 := by gcongr; norm_num
      _ = 2 ^ (2 * L + 8) := by rw [← pow_mul, ← pow_add]; ring_nf
  have hA : 20 * (2 * L + 5) + 77 ≤ 2 ^ (L + 8) := by
    have h5 := two_mul_add_five_le_pow L
    rw [pow_add] at h5 ⊢; omega
  calc 2 * (10 * (40 * (2 ^ L + 1) ^ 2) * (2 * L + 5)) + 77 * (40 * (2 ^ L + 1) ^ 2)
      = 40 * (2 ^ L + 1) ^ 2 * (20 * (2 * L + 5) + 77) := by ring
    _ ≤ 2 ^ (2 * L + 8) * 2 ^ (L + 8) := Nat.mul_le_mul hU hA
    _ = 2 ^ (3 * L + 16) := by rw [← pow_add]; ring_nf

private lemma wittElimClosedBound_le_two_pow (L N : ℕ) (hN : N ≤ 2 ^ (3 * L + 16)) :
    wittElimClosedBound 2 (2 ^ L) N ≤ 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1)) := by
  unfold wittElimClosedBound
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ (3 * L + 16) := Nat.one_le_two_pow
  have e1 : 2 ^ (3 * L + 17) = 2 * 2 ^ (3 * L + 16) := by ring
  have e2 : 2 ^ (L + 3) = 8 * 2 ^ L := by ring
  have e3 : 2 * 2 ^ L = 2 ^ (L + 1) := by ring
  have hN1 : N + 1 ≤ 2 ^ (3 * L + 17) := by omega
  have ha : 2 * (2 ^ L + 1) + 2 ≤ 2 ^ (L + 3) := by omega
  have hf : (2 * 2 ^ L).factorial ≤ 2 ^ ((L + 1) * (2 * 2 ^ L)) :=
    calc (2 * 2 ^ L).factorial ≤ (2 * 2 ^ L) ^ (2 * 2 ^ L) := Nat.factorial_le_pow _
      _ = 2 ^ ((L + 1) * (2 * 2 ^ L)) := by rw [pow_mul 2 (L + 1), ← e3]
  have hp : (N + 1) ^ (2 * 2 ^ L) ≤ (2 ^ (3 * L + 17)) ^ (2 * 2 ^ L) := Nat.pow_le_pow_left hN1 _
  calc (2 * (2 ^ L + 1) + 2) * N * (2 * 2 ^ L).factorial * (N + 1) ^ (2 * 2 ^ L)
      ≤ 2 ^ (L + 3) * 2 ^ (3 * L + 16) * 2 ^ ((L + 1) * (2 * 2 ^ L)) *
          (2 ^ (3 * L + 17)) ^ (2 * 2 ^ L) := by gcongr
    _ = 2 ^ (L + 3 + (3 * L + 16) + (L + 1) * (2 * 2 ^ L) + (3 * L + 17) * (2 * 2 ^ L)) := by
        rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    _ ≤ 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1)) :=
        Nat.pow_le_pow_right (by norm_num) (by ring_nf; omega)

/-- **`P/M58480.w336478`:** Exponential upper bound `abcScheduleSize j ≤ 2^(48 * j * (abcWittDepth j + 1))`
    for all `2 ≤ j`. -/
theorem abc_schedule_size_exp_bound (j : ℕ) (hj : 2 ≤ j) :
    abcScheduleSize j ≤ 2 ^ (48 * j * (abcWittDepth j + 1)) := by
  have hL : 6 ≤ abcLogDepth j ∧ abcLogDepth j + 2 ≤ 4 * j ∧ j ≤ abcLogDepth j := by
    unfold abcLogDepth; omega
  obtain ⟨hL6, h4, hjL⟩ := hL
  have hN := total_deg_le_two_pow (abcLogDepth j)
  have hs : abcScheduleSize j =
      (600 * j + 2) ^ 3 *
        (2 * (10 * (40 * (2 ^ abcLogDepth j + 1) ^ 2) * (2 * abcLogDepth j + 5)) +
          77 * (40 * (2 ^ abcLogDepth j + 1) ^ 2) + 1) +
      4 * wittElimClosedBound 2 (2 ^ abcLogDepth j)
        (2 * (10 * (40 * (2 ^ abcLogDepth j + 1) ^ 2) * (2 * abcLogDepth j + 5)) +
          77 * (40 * (2 ^ abcLogDepth j + 1) ^ 2)) + 2 := rfl
  rw [hs, show abcWittDepth j = 2 ^ abcLogDepth j from rfl]
  generalize 2 * (10 * (40 * (2 ^ abcLogDepth j + 1) ^ 2) * (2 * abcLogDepth j + 5)) +
    77 * (40 * (2 ^ abcLogDepth j + 1) ^ 2) = N at hN ⊢
  generalize abcLogDepth j = L at *
  have hκ := wittElimClosedBound_le_two_pow L N hN
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hL_pow : L < 2 ^ L := Nat.lt_two_pow_self
  have e1 : 2 ^ (3 * L + 17) = 2 * 2 ^ (3 * L + 16) := by ring
  have e2 : 2 ^ (L + 10) = 1024 * 2 ^ L := by ring
  have h2 : 1 ≤ 2 ^ (3 * L + 16) := Nat.one_le_two_pow
  have hN1 : N + 1 ≤ 2 ^ (3 * L + 17) := by omega
  have hr : 600 * j + 2 ≤ 2 ^ (L + 10) := by omega
  have hE : 6 * L + 47 ≤ (4 * L + 19) * (2 * 2 ^ L + 1) := by nlinarith
  have hF : (4 * L + 19) * (2 * 2 ^ L + 1) + 3 ≤ 48 * j * (2 ^ L + 1) := by
    generalize 2 ^ L = d at *
    have hd6 : 6 * d ≤ L * d := Nat.mul_le_mul_right d hL6
    have hd4 : (L + 2) * (d + 1) ≤ 4 * j * (d + 1) := Nat.mul_le_mul_right (d + 1) h4
    nlinarith
  have hterm1 : (600 * j + 2) ^ 3 * (N + 1) ≤ 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1)) :=
    calc (600 * j + 2) ^ 3 * (N + 1) ≤ (2 ^ (L + 10)) ^ 3 * 2 ^ (3 * L + 17) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hr 3) hN1
      _ = 2 ^ (6 * L + 47) := by
          have he : (L + 10) * 3 + (3 * L + 17) = 6 * L + 47 := by ring
          rw [← pow_mul, ← pow_add, he]
      _ ≤ 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1)) := Nat.pow_le_pow_right (by norm_num) hE
  have hpow_pos : 1 ≤ 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1)) := Nat.one_le_two_pow
  have e8 : 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1) + 3) =
      8 * 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1)) := by ring
  calc _ ≤ 2 ^ ((4 * L + 19) * (2 * 2 ^ L + 1) + 3) := by omega
    _ ≤ 2 ^ (48 * j * (2 ^ L + 1)) := Nat.pow_le_pow_right (by norm_num) hF

/-- **`P/M38351.w014220`:** Wires Section 1's `q3_frame_harmonic_siegel_excess`,
    `abc_parameter_schedule_valid`, `Stage1SiegelEliminationCert`, and
    `UniformVanishingBudget CleanIntegerPrimeVanishingCriterion B` into
    `AbcAboveThreshold j (abcScheduleThreshold B j)` for all `2 ≤ j`. -/
theorem abc_uniform_budget_to_above_threshold
    (hSiegel : Stage1SiegelEliminationCert)
    (B : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hB : UniformVanishingBudget CleanIntegerPrimeVanishingCriterion B)
    (j : ℕ) (hj : 2 ≤ j) :
    AbcAboveThreshold j (abcScheduleThreshold B j) := by
  obtain ⟨hSlope, hunit, hsize, hdepth_size⟩ := abc_parameter_schedule_valid j hj
  have hdepth1 : 1 ≤ abcWittDepth j := Nat.one_le_two_pow
  have hT : (0 : ℝ) < 20 * (abcTimeUnit j : ℝ) / Real.log 2 := by
    have hu : (1000 : ℝ) ≤ (abcTimeUnit j : ℝ) := by exact_mod_cast hunit
    exact div_pos (by linarith) (Real.log_pos one_lt_two)
  have hCert : Stage1BivarNullCert (abcBucketCount j) (abcWittDepth j) (abcVanishOrder j)
      (abcTotalDeg j) (wittElimClosedBound 2 (abcWittDepth j) (abcTotalDeg j)) :=
    hSiegel (abcBucketCount j) (abcWittDepth j) (abcVanishOrder j) (5 * abcTimeUnit j)
      (abcTotalDeg j) (20 * (abcTimeUnit j : ℝ) / Real.log 2) hT hdepth1 (by omega)
      (by unfold abcTotalDeg; omega)
      (q3_frame_harmonic_siegel_excess (abcLogDepth j) (abcTimeUnit j) hunit)
  have hWaist0 := hB (AbcVar (abcBucketCount j)) (Fin 3) (AbcFactor (abcBucketCount j))
    (abcWittDepth j + 1) 2 (3 * abcBucketCount j + 5) (abcScheduleSize j)
    (by simp [Fintype.card_sum, Fintype.card_prod]; omega)
    (by simp)
    (by simp [Fintype.card_sum, Fintype.card_prod])
    (by omega) hsize (by omega) hdepth_size (by omega)
  refine abc_above_threshold_of_stage1_and_waist j (abcBucketCount j) (abcWittDepth j)
    (abcVanishOrder j) (abcTotalDeg j)
    (wittElimClosedBound 2 (abcWittDepth j) (abcTotalDeg j))
    (abcScheduleSize j) (abcScheduleThreshold B j)
    (by omega) (by unfold abcBucketCount; omega) hdepth1
    (by unfold abcTotalDeg; omega) hSlope le_rfl
    (by unfold abcScheduleThreshold; omega) hCert ?_
  exact hWaist0.mono (by unfold abcScheduleThreshold; omega) (by unfold abcScheduleThreshold; omega)

end Section3UpperWaistAndWitness

/-!
## Section 4 — Master Tower-Budget Closure (`w761092 w257939` & `w257939_q9`), Official Front-Page `tower 3 (12 * n + 90)` Effective Rational `abc`, & Triple-Log Quantitative `abc`
-/

section Section4MasterBudgetAndFrontPageAbc

/-- Alias `natRad` for `naturalRadical` (`∏ p ∈ m.primeFactors, p`). -/
abbrev natRad (m : ℕ) : ℕ := naturalRadical m

/-- Official front-page rational `abc` predicate at `(ε, K)`
    (matching `Statements/AbcInequalityRationals.lean` token-for-token). -/
def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)

/-- Official power-of-2 tower `tower h x`
    (matching `Statements/AbcInequalityRationals.lean` token-for-token). -/
def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

lemma tower_mono_right (h : ℕ) {x y : ℕ} (hxy : x ≤ y) : tower h x ≤ tower h y := by
  induction h with
  | zero => exact hxy
  | succ h ih => exact Nat.pow_le_pow_right (by norm_num) ih

/-- Official front-page effective rational `abc` statement
    `∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)`
    (matching `Statements/AbcInequalityRationals.lean` token-for-token). -/
def AbcInequality : Prop :=
  ∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)

/-- Official `Statement` alias (`Statements/AbcInequalityRationals.Statement`). -/
def Statement : Prop := AbcInequality

/-!
### Concrete Master Tower-Budget Hierarchy (`P/M69332`, `P/M54950`, `P/M09223`, `P/M67108`, `P/M12451`)
-/

/-- Base floor parameter `max (max n 10) M` (`P/M69332.w847092`). -/
def w847092 (M n : ℕ) : ℕ := max (max n 10) M

/-- Witt-depth linear scale exponent `84 * n + 94 + max (max n 10) 2000` (`P/M54950.v533259`). -/
def v533259 (n : ℕ) : ℕ := 84 * n + 94 + w847092 2000 n

/-- Original `Q^200` rule-system prime-supply budget (`P/M12451.w257939`). -/
def w257939 (n m : ℕ) : ℕ :=
  ((100 * m ^ 3) ^ 200 * 3 ^ (100 * n ^ 2)) ^ (v533259 n * 530)

/-- `Q^9`-tightened rule-system prime-supply budget (`P/M12451.w257939_q9`). -/
def w257939_q9 (n m : ℕ) : ℕ :=
  ((100 * m ^ 3) ^ 9 * 3 ^ (100 * n ^ 2)) ^ (v533259 n * 530)

/-- Pointwise dominance `w257939_q9 n m ≤ w257939 n m` (`P/M12451.w257939_q9_le_w257939`). -/
theorem w257939_q9_le_w257939 (n m : ℕ) : w257939_q9 n m ≤ w257939 n m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [w257939_q9, w257939]
  · have hpos : 0 < 100 * m ^ 3 := by positivity
    exact Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hpos (by norm_num))) _

/-- Localization degree-expansion factor (`P/M09223.w783123`). -/
def w783123 (a s n k : ℕ) : ℕ :=
  (2 * k + 2) ^ ((4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2))

/-- Outer height-to-rule-system reduction budget (`P/M09223.w935577`). -/
def w935577 (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (10 ^ 4 * k ^ 8 * (F ((4 * s + 2) * a) s n (1000 * k ^ 8) + 1)) ^ 2

/-- Auxiliary square-root logarithmic width factor (`P/M67108.w879222`). -/
def w879222 (b : ℕ) : ℕ := 2 * Nat.sqrt (Nat.log 2 (6 * b) + 1) + 3

/-- Metric length-space amplification factor (`P/M67108.w885786`). -/
def w885786 (c n E : ℕ) : ℕ :=
  4 * 2 ^ (c * (Nat.log 2 n + 2) * n ^ 2 * w879222 (c * n) ^ 2) *
    (128 * n ^ 3 * w879222 (c * n) ^ 2 * (c * n) ^ 4 * E ^ 4) ^ (c * n)

/-- Inner metric-to-rule-system composition (`P/M67108.w693083`). -/
def w693083 (L : ℕ → ℕ → ℕ) (c n E k : ℕ) : ℕ :=
  L n ((k + 1) * w885786 c n E ^ 2)

/-- Error-discretization denominator `(2 * k + 2)^(4 * s + 12)` (`P/M67108.w673512`). -/
def w673512 (s k : ℕ) : ℕ := (2 * k + 2) ^ (4 * s + 12)

/-- Middle localization budget composition (`P/M67108.w262951`). -/
def w262951 (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (F ((2 * s + 3) * a) n (w673512 s k) (w783123 a s n k) + 1) * w783123 a s n k

/-- Concrete master budget `w935577 (w262951 (w693083 L))` (`P/M67108.w761092`). -/
def masterBudget (L : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  w935577 (w262951 (w693083 L))

/-- Alias matching `P/M67108.w761092`. -/
abbrev w761092 (L : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ := masterBudget L

/-- Alias matching `P/M09223.w710886`. -/
abbrev w710886 (B : ℕ → ℕ → ℕ → ℕ → ℕ) (j : ℕ) : ℕ := abcScheduleThreshold B j

theorem masterBudget_mono {L₁ L₂ : ℕ → ℕ → ℕ}
    (hL : ∀ n m, L₁ n m ≤ L₂ n m) (a s n k : ℕ) :
    masterBudget L₁ a s n k ≤ masterBudget L₂ a s n k := by
  unfold masterBudget w935577 w262951 w693083
  gcongr
  exact hL _ _

theorem masterBudget_q9_le_orig (a s n k : ℕ) :
    masterBudget w257939_q9 a s n k ≤ masterBudget w257939 a s n k :=
  masterBudget_mono w257939_q9_le_w257939 a s n k

theorem abcScheduleThreshold_q9_le_orig (j : ℕ) :
    abcScheduleThreshold (masterBudget w257939_q9) j ≤
      abcScheduleThreshold (masterBudget w257939) j :=
  Nat.add_le_add_right (masterBudget_q9_le_orig _ _ _ _) 2

/-!
### Concrete Exponential Master-Budget Reduction (`P/M06157`)
-/

private lemma mul_le_two_pow_add {x y a b : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b) :
    x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul hx hy).trans_eq (pow_add 2 a b).symm

private lemma pow_le_two_pow_mul {x a : ℕ} (hx : x ≤ 2 ^ a) (k : ℕ) :
    x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left hx k).trans_eq (pow_mul 2 a k).symm

private lemma le_two_pow_mono {x a b : ℕ} (hx : x ≤ 2 ^ a) (hab : a ≤ b) :
    x ≤ 2 ^ b :=
  hx.trans (Nat.pow_le_pow_right two_pos hab)

private lemma add_le_two_pow_succ {x y a b : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b)
    (hba : b ≤ a) : x + y ≤ 2 ^ (a + 1) := by
  have hy' := le_two_pow_mono hy hba
  rw [pow_succ]
  omega

private lemma succ_le_two_pow_succ {x a : ℕ} (hx : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) :=
  add_le_two_pow_succ hx (b := 0) le_rfl (Nat.zero_le a)

/-- **`P/M06157.w042108`:** `6 * b ≤ 2 ^ x → w879222 b ^ 2 ≤ 8 * x + 26`. -/
theorem sqrt_log_factor_sq_le {b x : ℕ} (h : 6 * b ≤ 2 ^ x) :
    w879222 b ^ 2 ≤ 8 * x + 26 := by
  have h₁ : Nat.log 2 (6 * b) ≤ x :=
    (Nat.log_mono_right h).trans_eq (Nat.log_pow one_lt_two x)
  have h₂ := Nat.sqrt_le' (Nat.log 2 (6 * b) + 1)
  unfold w879222
  generalize Nat.sqrt (Nat.log 2 (6 * b) + 1) = r at h₂
  have h₃ : (2 * r + 3) ^ 2 ≤ 8 * r ^ 2 + 18 := by
    zify
    nlinarith [sq_nonneg (2 * (r : ℤ) - 3)]
  omega

/-- **`P/M06157.w146044`:** `2 ^ (n ^ 2) ≤ w885786 c n E` for `c, n, E > 0`. -/
theorem two_pow_sq_le_w885786 {c n E : ℕ} (hc : 0 < c) (hn : 0 < n) (hE : 0 < E) :
    2 ^ n ^ 2 ≤ w885786 c n E := by
  have hpos : 0 < w879222 (c * n) := Nat.succ_pos _
  have h : n ^ 2 ≤ c * (Nat.log 2 n + 2) * n ^ 2 * w879222 (c * n) ^ 2 :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  exact ((Nat.pow_le_pow_right two_pos h).trans (Nat.le_mul_of_pos_left _ four_pos)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

/-- **`P/M06157.w891601`:** Exponential upper bound on `w885786 c n E`. -/
theorem w885786_le_two_pow {c n E j : ℕ}
    (hj : 2 ≤ j) (hc : c ≤ 2 ^ 17 * j) (hn : 65 ≤ n) (hn' : n < 2 ^ (4 * j - 1))
    (hE : E ≤ 2 ^ (7700 * (j * n))) :
    w885786 c n E ≤ 2 ^ (2 ^ 17 * ((160 * j + 31517) * (j * n * (j * n)))) := by
  have hjn65 : j * 65 ≤ j * n := Nat.mul_le_mul_left j hn
  have hb : c * n ≤ 2 ^ (17 + j + (4 * j - 1)) :=
    mul_le_two_pow_add
      (hc.trans (mul_le_two_pow_add (le_refl (2 ^ 17)) Nat.lt_two_pow_self.le)) hn'.le
  have hd : w879222 (c * n) ^ 2 ≤ 40 * j + 178 :=
    (sqrt_log_factor_sq_le
      (mul_le_two_pow_add (show 6 ≤ 2 ^ 3 by norm_num) hb)).trans (by omega)
  have hl : Nat.log 2 n + 2 ≤ 4 * j := by
    have hlog := Nat.log_lt_of_lt_pow (by omega) hn'
    omega
  have h₁ : c * (Nat.log 2 n + 2) * n ^ 2 * w879222 (c * n) ^ 2 ≤
      2 ^ 17 * ((160 * j + 712) * (j * n * (j * n))) :=
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul hc hl)) hd).trans_eq (by ring)
  have h₂ : 128 * n ^ 3 * w879222 (c * n) ^ 2 * (c * n) ^ 4 * E ^ 4 ≤
      2 ^ (30804 * (j * n)) :=
    le_two_pow_mono
      (mul_le_two_pow_add
        (mul_le_two_pow_add
          (mul_le_two_pow_add
            (mul_le_two_pow_add (show 128 ≤ 2 ^ 7 by norm_num) (pow_le_two_pow_mul hn'.le 3))
            (hd.trans Nat.lt_two_pow_self.le))
          (pow_le_two_pow_mul hb 4))
        (pow_le_two_pow_mul hE 4))
      (by omega)
  have h₃ : 30804 * (j * n) * (c * n) ≤ 2 ^ 17 * (30804 * (j * n * (j * n))) :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right n hc)).trans_eq (by ring)
  have h₄ : 0 < j * n * (j * n) := by positivity
  refine le_two_pow_mono
    (mul_le_two_pow_add
      (mul_le_two_pow_add (show 4 ≤ 2 ^ 2 by norm_num) (Nat.pow_le_pow_right two_pos h₁))
      (pow_le_two_pow_mul h₂ _)) ?_
  have e : (160 * j + 31517) * (j * n * (j * n)) =
      (160 * j + 712) * (j * n * (j * n)) + 30805 * (j * n * (j * n)) := by
    ring
  omega

/-- **`P/M06157.w086910` (Unconditional via Section 3's `abc_schedule_size_exp_bound`):**
    For any polynomial-growth rule budget `L (depth j + 1) m ≤ m ^ K` above `m ≥ 2^((depth j + 1)^2)`,
    `abcScheduleThreshold (masterBudget L) j ≤ 2^(2^28 * j^2 * (j + 300) * (depth j + 1)^2 * K)`. -/
theorem master_budget_schedule_exp_bound
    (L : ℕ → ℕ → ℕ) (K j : ℕ) (hj : 2 ≤ j) (hK : 1 ≤ K)
    (hL : ∀ m, 2 ^ (abcWittDepth j + 1) ^ 2 ≤ m → L (abcWittDepth j + 1) m ≤ m ^ K) :
    abcScheduleThreshold (masterBudget L) j ≤
      2 ^ (2 ^ 28 * j ^ 2 * (j + 300) * (abcWittDepth j + 1) ^ 2 * K) := by
  have hk := abc_schedule_size_exp_bound j hj
  have hn : 65 ≤ abcWittDepth j + 1 :=
    Nat.succ_le_succ ((show 64 = 2 ^ 6 from rfl).trans_le
      (Nat.pow_le_pow_right two_pos (show 6 ≤ abcLogDepth j by unfold abcLogDepth; omega)))
  have hn' : abcWittDepth j + 1 < 2 ^ (4 * j - 1) := by
    have h : 2 ^ (abcLogDepth j + 1) ≤ 2 ^ (4 * j - 1) :=
      Nat.pow_le_pow_right two_pos (by unfold abcLogDepth; omega)
    rw [pow_succ] at h
    unfold abcWittDepth at hn ⊢
    omega
  simp only [abcScheduleThreshold, masterBudget, w935577, w262951, w693083]
  generalize abcWittDepth j + 1 = n at *
  generalize abcScheduleSize j = k at *
  obtain ⟨a, ha, a₁, a₂⟩ :
      ∃ a, (4 * 2 + 2) * (3 * abcBucketCount j + 5) = a ∧ 0 < a ∧ a ≤ 18030 * j :=
    ⟨_, rfl, by omega, by unfold abcBucketCount; omega⟩
  rw [ha]
  rw [mul_assoc] at hk
  have hjn65 : j * 65 ≤ j * n := Nat.mul_le_mul_left j hn
  have hk8 := pow_le_two_pow_mul hk 8
  have hX : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (385 * (j * n)) :=
    le_two_pow_mono
      (add_le_two_pow_succ
        (mul_le_two_pow_add (show 2 ≤ 2 ^ 1 by norm_num)
          (mul_le_two_pow_add (show 1000 ≤ 2 ^ 10 by norm_num) hk8))
        (show 2 ≤ 2 ^ 1 by norm_num) (by omega))
      (by omega)
  have hR : w783123 a 2 n (1000 * k ^ 8) ≤ 2 ^ (1068999085 * (j * n * (j * n))) := by
    have h₁ : (2 * 2 + 3) * a * n ≤ 126210 * (j * n) :=
      (Nat.mul_le_mul_right n (show (2 * 2 + 3) * a ≤ 126210 * j by omega)).trans_eq
        (mul_assoc _ _ _)
    have h₂ : (4 * 2 + 14) * ((2 * 2 + 3) * a * n) + 10 * (2 + 2) ≤ 2776621 * (j * n) := by omega
    exact le_two_pow_mono (pow_le_two_pow_mul hX _) ((Nat.mul_le_mul_left _ h₂).trans_eq (by ring))
  have hD := w885786_le_two_pow (c := (2 * 2 + 3) * a) (E := w673512 2 (1000 * k ^ 8))
    hj (by omega) hn hn' (le_two_pow_mono (pow_le_two_pow_mul hX (4 * 2 + 12)) (by omega))
  have hD' := two_pow_sq_le_w885786 (c := (2 * 2 + 3) * a) (n := n)
    (E := w673512 2 (1000 * k ^ 8)) (by omega) (by omega) (Nat.pow_pos (by omega))
  generalize w783123 a 2 n (1000 * k ^ 8) = R at *
  generalize w885786 ((2 * 2 + 3) * a) n (w673512 2 (1000 * k ^ 8)) = D at *
  have hjn_sq : j * n ≤ j * n * (j * n) := Nat.le_mul_self _
  have e₁ : 2 ^ 28 * j ^ 2 * (j + 300) * n ^ 2 * K =
      2 ^ 28 * ((j * (j * n * (j * n)) + 300 * (j * n * (j * n))) * K) := by
    ring
  rw [show (160 * j + 31517) * (j * n * (j * n)) =
    160 * (j * (j * n * (j * n))) + 31517 * (j * n * (j * n)) by ring] at hD
  generalize j * n * (j * n) = U at *
  have hm : (R + 1) * D ^ 2 ≤ 2 ^ (41943040 * (j * U + 300 * U)) :=
    le_two_pow_mono
      (mul_le_two_pow_add (succ_le_two_pow_succ hR) (pow_le_two_pow_mul hD 2)) (by omega)
  have hL_bound :=
    (hL _ (hD'.trans ((Nat.le_self_pow two_ne_zero D).trans
      (Nat.le_mul_of_pos_left _ R.succ_pos)))).trans (pow_le_two_pow_mul hm K)
  have hW : j * U + 300 * U ≤ (j * U + 300 * U) * K := Nat.le_mul_of_pos_right _ hK
  rw [mul_assoc] at hL_bound
  refine le_two_pow_mono
    (add_le_two_pow_succ
      (pow_le_two_pow_mul
        (mul_le_two_pow_add (mul_le_two_pow_add (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) hk8)
          (succ_le_two_pow_succ (mul_le_two_pow_add (succ_le_two_pow_succ hL_bound) hR))) 2)
      (show 2 ≤ 2 ^ 1 by norm_num) (by omega)) ?_
  rw [e₁]
  omega

/-!
### Scale-Parameter Closure & `tower 2 (12 * j + 65)` Master Budget Bounds (`P/M74499`)
-/

/-- **`P/M74499.w819447`:** `v533259 n * 530 ≤ 2 ^ 21 * n` for `0 < n`. -/
theorem v533259_mul_530_le {n : ℕ} (hn : 0 < n) : v533259 n * 530 ≤ 2 ^ 21 * n := by
  unfold v533259 w847092
  omega

/-- **`P/M74499.w724269`:** Concrete Taylor-series `12! = 479,001,600` proof that
    `(Q * 3^(100 * n^2))^(v533259 n * 530) ≤ J` yields a valid Witt-tower scale parameter `t`. -/
theorem scale_param_exists_of_exp_budget (n : ℕ) (Q J : ℝ)
    (hn : 0 < n) (hQ : 1 ≤ Q)
    (hJ_budget : (Q * 3 ^ (100 * n ^ 2)) ^ (v533259 n * 530) ≤ J) :
    ∃ t : ℝ, Q ≤ t ∧ t ^ (v533259 n * 530) ≤ J ∧
      5 * (2 * Real.log J + 4) ^ n ≤ Real.sqrt t := by
  have hK_le := v533259_mul_530_le hn
  have hK0 : 0 < v533259 n * 530 := by unfold v533259; omega
  generalize v533259 n * 530 = K at hJ_budget hK_le hK0 ⊢
  have K1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK0
  have hKR : (K : ℝ) ≤ 2 ^ 21 * (n : ℝ) := by exact_mod_cast hK_le
  have n1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have three : Real.exp (100 * (n : ℝ) ^ 2) ≤ 3 ^ (100 * n ^ 2) := by
    have e : Real.exp (100 * (n : ℝ) ^ 2) = Real.exp 1 ^ (100 * n ^ 2) := by
      rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [e]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have p1 : (1 : ℝ) ≤ 3 ^ (100 * n ^ 2) := one_le_pow₀ (by norm_num)
  have hQ3_pos : 0 < Q * 3 ^ (100 * n ^ 2) := by positivity
  have hJ_pos : 0 < J := (pow_pos hQ3_pos _).trans_le hJ_budget
  obtain ⟨y, hy⟩ : ∃ y, Real.log J = (K : ℝ) * y := ⟨Real.log J / (K : ℝ), by field_simp⟩
  have hB : Q * 3 ^ (100 * n ^ 2) ≤ Real.exp y := by
    rw [← Real.exp_log hQ3_pos, Real.exp_le_exp]
    have hlog := Real.log_le_log (pow_pos hQ3_pos _) hJ_budget
    rw [Real.log_pow, hy] at hlog
    exact le_of_mul_le_mul_left hlog (by linarith)
  have hy_lb : 100 * (n : ℝ) ^ 2 ≤ y :=
    Real.exp_le_exp.1 (three.trans (le_trans (by nlinarith) hB))
  refine ⟨Real.exp y, le_trans (by nlinarith) hB,
    by rw [← Real.exp_nat_mul, ← hy, Real.exp_log hJ_pos], ?_⟩
  obtain ⟨x, hx⟩ : ∃ x, y = 4 * (n : ℝ) * x := ⟨y / (4 * (n : ℝ)), by field_simp⟩
  have hx_lb : 25 * (n : ℝ) ≤ x := by
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 4 * (n : ℝ) by linarith)
    nlinarith
  have x0 : 25 ≤ x := by linarith
  have taylor : x ^ 12 / (12 : ℕ).factorial ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x (by linarith) 12
  have fact : ((12 : ℕ).factorial : ℝ) = 479001600 := by norm_num [Nat.factorial]
  have nine : (25 : ℝ) ^ 9 ≤ x ^ 9 := pow_le_pow_left₀ (by norm_num) x0 9
  have hnnx_le : 625 * ((n : ℝ) * (n : ℝ) * x) ≤ x ^ 3 := by
    have hsq : 25 * (n : ℝ) * (25 * (n : ℝ)) ≤ x * x :=
      mul_le_mul hx_lb hx_lb (by linarith) (by linarith)
    nlinarith
  have nn : 25 ≤ (n : ℝ) * (n : ℝ) * x := by nlinarith
  have small : 7000 * x ^ 3 ≤ Real.exp x := by
    refine le_trans ?_ taylor
    rw [fact, le_div_iff₀ (by norm_num), show x ^ 12 = x ^ 9 * x ^ 3 by ring]
    have hx3 : 0 ≤ x ^ 3 := by positivity
    nlinarith
  have hexp_half : 5 ≤ Real.exp (x / 2) := le_trans (by linarith) (Real.add_one_le_exp _)
  have base : 2 * Real.log J + 4 ≤ Real.exp (x / 2) * Real.exp x := by
    have h₁ : (K : ℝ) * y ≤ 2 ^ 21 * (n : ℝ) * (4 * (n : ℝ) * x) := by
      rw [hx]; exact mul_le_mul_of_nonneg_right hKR (by positivity)
    have h₂ : 5 * Real.exp x ≤ Real.exp (x / 2) * Real.exp x :=
      mul_le_mul_of_nonneg_right hexp_half (Real.exp_pos _).le
    rw [hy]
    nlinarith
  have hlogJ_nn : 0 ≤ 2 * Real.log J + 4 := by
    have hKy : 0 ≤ (K : ℝ) * y := by rw [hx]; positivity
    rw [hy]; linarith
  have root : Real.sqrt (Real.exp y) =
      Real.exp ((n : ℝ) * (x / 2)) * (Real.exp (x / 2) * Real.exp x) ^ n := by
    rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_half, hx]
    congr 1
    ring
  rw [root]
  exact mul_le_mul
    (hexp_half.trans (Real.exp_le_exp.2 (by nlinarith)))
    (pow_le_pow_left₀ hlogJ_nn base n)
    (pow_nonneg hlogJ_nn n)
    (Real.exp_pos _).le

/-- **`P/M74499.w140807`:** `j ^ 2 * (j + 300) ≤ 2 ^ (15 + 3 * (j / 11))` for all `j : ℕ`. -/
theorem cubic_poly_le_two_pow_div11 (j : ℕ) :
    j ^ 2 * (j + 300) ≤ 2 ^ (15 + 3 * (j / 11)) := by
  have key : ∀ q : ℕ, (11 * q + 10) ^ 2 * (11 * q + 310) ≤ 2 ^ (15 + 3 * q) := by
    intro q
    induction q with
    | zero => norm_num
    | succ q ih =>
      rw [show 15 + 3 * (q + 1) = 15 + 3 * q + 3 by ring, pow_add]
      refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
      nlinarith [Nat.zero_le q, Nat.zero_le (q ^ 2), Nat.zero_le (q ^ 3)]
  exact le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)) (key (j / 11))

/-- **`P/M74499.w410714` (Original `w257939` Budget):**
    `abcScheduleThreshold (masterBudget w257939) j ≤ tower 2 (12 * j + 65)` for all `2 ≤ j`. -/
theorem masterBudget_w257939_le_tower2 (j : ℕ) (hj : 2 ≤ j) :
    abcScheduleThreshold (masterBudget w257939) j ≤ tower 2 (12 * j + 65) := by
  have hL6 : 6 ≤ abcLogDepth j := by unfold abcLogDepth; omega
  have hD64 : 64 ≤ abcWittDepth j :=
    (Nat.pow_le_pow_right (by norm_num) hL6 : 2 ^ 6 ≤ 2 ^ abcLogDepth j)
  have hD_cube : (abcWittDepth j + 1) ^ 3 ≤ 2 * 2 ^ (3 * abcLogDepth j) := by
    rw [mul_comm 3, pow_mul]
    change _ ≤ 2 * abcWittDepth j ^ 3
    generalize abcWittDepth j = D at hD64
    nlinarith [Nat.mul_le_mul_right (D * D) hD64, Nat.mul_le_mul_right D hD64]
  have H := master_budget_schedule_exp_bound w257939 (2 ^ 26 * (abcWittDepth j + 1)) j hj
    (by omega) fun m hm => by
      generalize abcWittDepth j = D at hD64 hm
      have h₁ : 100 ^ 200 ≤ m := by
        have h100 : 100 ≤ 2 ^ 7 := by norm_num
        have hgen : ∀ e : ℕ, 7 * e ≤ (D + 1) ^ 2 → 100 ^ e ≤ m := fun e he =>
          ((Nat.pow_le_pow_left h100 e).trans_eq (pow_mul 2 7 e).symm).trans
            ((Nat.pow_le_pow_right two_pos he).trans hm)
        exact hgen 200 (by nlinarith)
      have h₂ : 3 ^ (100 * (D + 1) ^ 2) ≤ m ^ 200 :=
        calc 3 ^ (100 * (D + 1) ^ 2) ≤ (2 ^ 2) ^ (100 * (D + 1) ^ 2) :=
              Nat.pow_le_pow_left (by norm_num) _
          _ = (2 ^ (D + 1) ^ 2) ^ 200 := by
              rw [← pow_mul, ← pow_mul, show 2 * (100 * (D + 1) ^ 2) = (D + 1) ^ 2 * 200 by ring]
          _ ≤ m ^ 200 := Nat.pow_le_pow_left hm 200
      have h₃ : (100 * m ^ 3) ^ 200 * 3 ^ (100 * (D + 1) ^ 2) ≤ m ^ 801 := by
        rw [mul_pow, ← pow_mul, show 801 = 1 + 3 * 200 + 200 from rfl, pow_add, pow_add, pow_one]
        exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h₁) h₂
      have m1 : 0 < m := lt_of_lt_of_le (Nat.two_pow_pos _) hm
      refine (Nat.pow_le_pow_left h₃ _).trans ?_
      rw [← pow_mul]
      refine Nat.pow_le_pow_right m1 ?_
      unfold v533259 w847092
      omega
  change _ ≤ 2 ^ 2 ^ (12 * j + 65)
  refine H.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  calc 2 ^ 28 * j ^ 2 * (j + 300) * (abcWittDepth j + 1) ^ 2 * (2 ^ 26 * (abcWittDepth j + 1))
      = 2 ^ 54 * (j ^ 2 * (j + 300)) * (abcWittDepth j + 1) ^ 3 := by ring
    _ ≤ 2 ^ 54 * 2 ^ (15 + 3 * (j / 11)) * (2 * 2 ^ (3 * abcLogDepth j)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (cubic_poly_le_two_pow_div11 j)) hD_cube
    _ = 2 ^ (54 + (15 + 3 * (j / 11)) + (1 + 3 * abcLogDepth j)) := by
        rw [pow_add 2 (54 + _), pow_add 2 54, pow_add 2 1, pow_one]
    _ ≤ 2 ^ (12 * j + 65) :=
        Nat.pow_le_pow_right (by norm_num) (by unfold abcLogDepth; omega)

/-- **Direct Sharp `Q^9` Master-Budget Bound (`12 * j + 62` vs `12 * j + 65`):**
    Because `w257939_q9` replaces `(100 * m^3)^200` (`m^801`) by `(100 * m^3)^9` (`m^228`),
    `K` drops from `2^26 * (D + 1)` to `2^24 * (D + 1)`, tightening the inner exponent to `12 * j + 62`. -/
theorem masterBudget_w257939_q9_le_tower2_sharp (j : ℕ) (hj : 2 ≤ j) :
    abcScheduleThreshold (masterBudget w257939_q9) j ≤ tower 2 (12 * j + 62) := by
  have hL6 : 6 ≤ abcLogDepth j := by unfold abcLogDepth; omega
  have hD64 : 64 ≤ abcWittDepth j :=
    (Nat.pow_le_pow_right (by norm_num) hL6 : 2 ^ 6 ≤ 2 ^ abcLogDepth j)
  have hD_cube : (abcWittDepth j + 1) ^ 3 ≤ 2 * 2 ^ (3 * abcLogDepth j) := by
    rw [mul_comm 3, pow_mul]
    change _ ≤ 2 * abcWittDepth j ^ 3
    generalize abcWittDepth j = D at hD64
    nlinarith [Nat.mul_le_mul_right (D * D) hD64, Nat.mul_le_mul_right D hD64]
  have H := master_budget_schedule_exp_bound w257939_q9 (2 ^ 24 * (abcWittDepth j + 1)) j hj
    (by omega) fun m hm => by
      generalize abcWittDepth j = D at hD64 hm
      have sq : 63 ≤ (D + 1) ^ 2 := by nlinarith
      have h₁ : 100 ^ 9 ≤ m :=
        calc 100 ^ 9 ≤ (2 ^ 7) ^ 9 := Nat.pow_le_pow_left (by norm_num) 9
          _ = 2 ^ 63 := by norm_num
          _ ≤ m := (Nat.pow_le_pow_right (by norm_num) sq).trans hm
      have h₂ : 3 ^ (100 * (D + 1) ^ 2) ≤ m ^ 200 :=
        calc 3 ^ (100 * (D + 1) ^ 2) ≤ (2 ^ 2) ^ (100 * (D + 1) ^ 2) :=
              Nat.pow_le_pow_left (by norm_num) _
          _ = (2 ^ (D + 1) ^ 2) ^ 200 := by
              rw [← pow_mul, ← pow_mul, show 2 * (100 * (D + 1) ^ 2) = (D + 1) ^ 2 * 200 by ring]
          _ ≤ m ^ 200 := Nat.pow_le_pow_left hm 200
      have h₃ : (100 * m ^ 3) ^ 9 * 3 ^ (100 * (D + 1) ^ 2) ≤ m ^ 228 := by
        rw [mul_pow, ← pow_mul, show 228 = 1 + 3 * 9 + 200 from rfl, pow_add, pow_add, pow_one]
        exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h₁) h₂
      have m1 : 0 < m := lt_of_lt_of_le (Nat.two_pow_pos _) hm
      refine (Nat.pow_le_pow_left h₃ _).trans ?_
      rw [← pow_mul]
      refine Nat.pow_le_pow_right m1 ?_
      unfold v533259 w847092
      omega
  change _ ≤ 2 ^ 2 ^ (12 * j + 62)
  refine H.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  calc 2 ^ 28 * j ^ 2 * (j + 300) * (abcWittDepth j + 1) ^ 2 * (2 ^ 24 * (abcWittDepth j + 1))
      = 2 ^ 52 * (j ^ 2 * (j + 300)) * (abcWittDepth j + 1) ^ 3 := by ring
    _ ≤ 2 ^ 52 * 2 ^ (15 + 3 * (j / 11)) * (2 * 2 ^ (3 * abcLogDepth j)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (cubic_poly_le_two_pow_div11 j)) hD_cube
    _ = 2 ^ (52 + (15 + 3 * (j / 11)) + (1 + 3 * abcLogDepth j)) := by
        rw [pow_add 2 (52 + _), pow_add 2 52, pow_add 2 1, pow_one]
    _ ≤ 2 ^ (12 * j + 62) :=
        Nat.pow_le_pow_right (by norm_num) (by unfold abcLogDepth; omega)

/-- **`P/M74499.w410714` (`Q^9`-Tightened `w257939_q9` Budget):**
    `abcScheduleThreshold (masterBudget w257939_q9) j ≤ tower 2 (12 * j + 65)` for all `2 ≤ j`. -/
theorem masterBudget_w257939_q9_le_tower2 (j : ℕ) (hj : 2 ≤ j) :
    abcScheduleThreshold (masterBudget w257939_q9) j ≤ tower 2 (12 * j + 65) :=
  (masterBudget_w257939_q9_le_tower2_sharp j hj).trans (tower_mono_right 2 (by omega))

/-!
### Official Front-Page `tower 3 (12 * n + 90)` Effective Rational `abc` (`P/M86911` + `P/M12451`)
-/

private lemma exp_nat_le_four_pow (B : ℕ) : Real.exp (B : ℝ) ≤ (4 : ℝ) ^ B := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) B

private lemma four_pow_le_tower3_succ (B x : ℕ) (hB : B ≤ tower 2 x) :
    4 ^ B ≤ tower 3 (x + 1) := by
  have hB' : B ≤ 2 ^ 2 ^ x := by simpa [tower] using hB
  have h1 : 2 ≤ 2 ^ 2 ^ x :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ x := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have h2 : 2 ^ 2 ^ (x + 1) = 2 ^ 2 ^ x * 2 ^ 2 ^ x := by rw [pow_succ, pow_mul, sq]
  have hT : 2 * B ≤ 2 ^ 2 ^ (x + 1) := by rw [h2]; nlinarith
  simp only [tower]
  calc 4 ^ B = 2 ^ (2 * B) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ 2 ^ 2 ^ (x + 1) := Nat.pow_le_pow_right (by norm_num) hT

/-- **`P/M86911.w430051`:** Removes `(B : ℝ) ≤ Real.log c` across ALL coprime `a + b = c` (`0 < a`, `0 < b`)
    by splitting into `log c < B` (`c < exp B ≤ 4^B ≤ tower 3 (x + 1)`) and `B ≤ log c`
    (`(1 + 1 / (n + 1)) * (1 - 1 / (n + 2)) = 1`), yielding
    `NaturalInequalityAt (1 / (n + 1)) (tower 3 (x + 1) : ℕ)`. -/
theorem above_threshold_to_naturalInequalityAt_tower3
    (n B x : ℕ) (hB : B ≤ tower 2 x) (habc : AbcAboveThreshold (n + 2) B) :
    NaturalInequalityAt (1 / (n + 1)) (tower 3 (x + 1) : ℕ) := by
  intro a b c ha hb hab hc
  set R : ℕ := naturalRadical (a * b * c)
  set K : ℕ := tower 3 (x + 1)
  have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hR_pos : 0 < R := naturalRadical_pos (a * b * c)
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_pos
  have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hR_rpow : (1 : ℝ) ≤ (R : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) :=
    Real.one_le_rpow hR1 (by linarith)
  have hK : (4 : ℝ) ^ B ≤ (K : ℝ) := by exact_mod_cast four_pow_le_tower3_succ B x hB
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := (one_le_pow₀ (by norm_num)).trans hK
  have hcases : (c : ℝ) ≤ (R : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) ∨ (c : ℝ) ≤ (K : ℝ) := by
    rcases lt_or_ge (Real.log (c : ℝ)) (B : ℝ) with hlt | hge
    · right
      have h1 : (c : ℝ) < Real.exp (B : ℝ) := (Real.log_lt_iff_lt_exp hc0).1 hlt
      linarith [exp_nat_le_four_pow B]
    · left
      have h := habc a b c ha hb hab hc hge
      push_cast at h
      have hrecip : (1 + 1 / ((n : ℝ) + 1)) * (1 - 1 / ((n : ℝ) + 2)) = 1 := by
        field_simp
        ring
      have hlog_le : Real.log (c : ℝ) ≤ (1 + 1 / ((n : ℝ) + 1)) * Real.log (R : ℝ) :=
        calc Real.log (c : ℝ) =
              (1 + 1 / ((n : ℝ) + 1)) * ((1 - 1 / ((n : ℝ) + 2)) * Real.log (c : ℝ)) := by
              rw [← mul_assoc, hrecip, one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_left h.le (by linarith)
      rw [← Real.log_le_log_iff hc0 (by positivity), Real.log_rpow (by positivity)]
      exact hlog_le
  rcases hcases with h1 | h2
  · calc (c : ℝ) ≤ 1 * (R : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) := by rw [one_mul]; exact h1
      _ ≤ (K : ℝ) * (R : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) := by gcongr
  · calc (c : ℝ) ≤ (K : ℝ) * 1 := by rw [mul_one]; exact h2
      _ ≤ (K : ℝ) * (R : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) := by gcongr

/-- **`P/M12451.w070138` (`Q^9` Schedule-to-Front-Page Conversion):**
    Converts `∀ j ≥ 2, AbcAboveThreshold j (abcScheduleThreshold (masterBudget w257939_q9) j)`
    directly into `AbcInequality`. -/
theorem above_threshold_schedule_q9_to_abcInequality
    (h : ∀ j, 2 ≤ j → AbcAboveThreshold j (abcScheduleThreshold (masterBudget w257939_q9) j)) :
    AbcInequality := by
  intro n
  have hx : 12 * (n + 2) + 65 + 1 = 12 * n + 90 := by omega
  rw [← hx]
  exact above_threshold_to_naturalInequalityAt_tower3 n
    (abcScheduleThreshold (masterBudget w257939_q9) (n + 2))
    (12 * (n + 2) + 65)
    (masterBudget_w257939_q9_le_tower2 (n + 2) (by omega))
    (h (n + 2) (by omega))

/-- **Official Front-Page `tower 3 (12 * n + 90)` Effective Rational `abc` From the `Q^9` Upper Waist
    (`P/M86911.w430051` + `P/M12451.w070138`):**
    Removes `(B : ℝ) ≤ Real.log c` completely across ALL coprime `a + b = c` (`0 < a`, `0 < b`)
    to establish `AbcInequality` (`∀ n : ℕ, NaturalInequalityAt (1 / (n + 1)) (tower 3 (12 * n + 90) : ℕ)`)
    from `Stage1SiegelEliminationCert` and
    `UniformVanishingBudget CleanIntegerPrimeVanishingCriterion (masterBudget w257939_q9)`
    with `0` `AlgebraicClosure`, `0` Zorn, and `0` `Ultrafilter`! -/
theorem shtarki_effective_rational_abc_tower3
    (hSiegel : Stage1SiegelEliminationCert)
    (hWaist : UniformVanishingBudget CleanIntegerPrimeVanishingCriterion
      (masterBudget w257939_q9)) :
    AbcInequality :=
  above_threshold_schedule_q9_to_abcInequality fun j hj =>
    abc_uniform_budget_to_above_threshold hSiegel (masterBudget w257939_q9) hWaist j hj

/-- Companion front-page `AbcInequality` theorem for the original `w257939` (`Q^200`) budget. -/
theorem shtarki_effective_rational_abc_tower3_orig
    (hSiegel : Stage1SiegelEliminationCert)
    (hWaist : UniformVanishingBudget CleanIntegerPrimeVanishingCriterion
      (masterBudget w257939)) :
    AbcInequality := by
  intro n
  have hx : 12 * (n + 2) + 65 + 1 = 12 * n + 90 := by omega
  rw [← hx]
  exact above_threshold_to_naturalInequalityAt_tower3 n
    (abcScheduleThreshold (masterBudget w257939) (n + 2))
    (12 * (n + 2) + 65)
    (masterBudget_w257939_le_tower2 (n + 2) (by omega))
    (abc_uniform_budget_to_above_threshold hSiegel (masterBudget w257939) hWaist (n + 2) (by omega))

/-!
### Quantitative Triple-Log `o(log c)` Rational `abc` (`P/M77181` + `P/M12451`)
-/

private lemma tower2_le_log_of_triple_logb (n c : ℕ) (hc : 4 ≤ c)
    (hx : (n : ℝ) + 1 ≤ Real.logb 2 (Real.logb 2 (Real.logb 2 (c : ℝ)))) :
    (tower 2 n : ℝ) ≤ Real.log (c : ℝ) := by
  have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hlogb1 : (2 : ℝ) ≤ Real.logb 2 (c : ℝ) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hc0]
    norm_num
    exact_mod_cast hc
  have hlogb2 : 0 < Real.logb 2 (Real.logb 2 (c : ℝ)) :=
    Real.logb_pos one_lt_two (by linarith)
  have h2 : (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ)) ≤ Real.logb 2 (Real.logb 2 (c : ℝ)) := by
    rw [← Real.le_logb_iff_rpow_le one_lt_two hlogb2]
    push_cast
    exact hx
  rw [Real.rpow_natCast] at h2
  have h3 : (2 : ℝ) ^ (((2 ^ (n + 1) : ℕ) : ℝ)) ≤ Real.logb 2 (c : ℝ) := by
    rw [← Real.le_logb_iff_rpow_le one_lt_two (by linarith)]
    push_cast
    exact h2
  rw [Real.rpow_natCast] at h3
  have hM : tower 2 n = 2 ^ 2 ^ n := by simp [tower]
  have hsq : (2 : ℝ) ^ 2 ^ (n + 1) = ((2 : ℝ) ^ 2 ^ n) ^ 2 := by
    rw [pow_succ, pow_mul]
  have hM2 : (2 : ℝ) ≤ (2 : ℝ) ^ 2 ^ n :=
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ n := pow_le_pow_right₀ (by norm_num) Nat.one_le_two_pow
  have hlog_eq : Real.log (c : ℝ) = Real.log 2 * Real.logb 2 (c : ℝ) := by
    rw [← Real.log_div_log]
    field_simp
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have h := clean_log_two_bounds.1
    linarith
  rw [hM, hlog_eq]
  push_cast
  rw [hsq] at h3
  nlinarith [mul_le_mul_of_nonneg_left h3 (le_of_lt (lt_trans (by norm_num) hlog2))]

/-- **`P/M77181.w293536`:** General `tower 2 (A * j + C)` threshold-family conversion into the
    explicit `o(log c)` triple-log radical bound above `A + C + 1 < log₂ log₂ log₂ c`. -/
theorem above_threshold_to_triple_log_bound (A C : ℕ) (hA : 0 < A)
    (h_thresh : ∀ j, 2 ≤ j → ∃ B ≤ tower 2 (A * j + C), AbcAboveThreshold j B) :
    ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
      ((A + C + 1 : ℕ) : ℝ) < Real.logb 2 (Real.logb 2 (Real.logb 2 (c : ℝ))) →
      Real.log (c : ℝ) - Real.log (naturalRadical (a * b * c) : ℝ) ≤
        (A : ℝ) * Real.log (c : ℝ) /
          (Real.logb 2 (Real.logb 2 (Real.logb 2 (c : ℝ))) - ((A + C + 1 : ℕ) : ℝ)) := by
  intro a b c ha hb hab habc hc hx
  have hc1 : (1 : ℝ) < (c : ℝ) := by exact_mod_cast (show 1 < c by omega)
  have hlogc : 0 < Real.log (c : ℝ) := Real.log_pos hc1
  have hlogR : 0 ≤ Real.log (naturalRadical (a * b * c) : ℝ) := Real.log_natCast_nonneg _
  have hA' : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  set x := Real.logb 2 (Real.logb 2 (Real.logb 2 (c : ℝ)))
  have hd : 0 < x - ((A + C + 1 : ℕ) : ℝ) := by linarith
  rw [le_div_iff₀ hd]
  set j := ⌊(x - (C : ℝ) - 1) / (A : ℝ)⌋₊
  have hj_gt : x - ((A + C + 1 : ℕ) : ℝ) < (A : ℝ) * (j : ℝ) := by
    have hlt := (div_lt_iff₀ hA').1 (Nat.lt_floor_add_one ((x - (C : ℝ) - 1) / (A : ℝ)))
    push_cast
    linarith
  rcases lt_or_ge j 2 with hj | hj
  · have hj1 : (j : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hj
    have hxA : x - ((A + C + 1 : ℕ) : ℝ) ≤ (A : ℝ) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hxA hlogc.le,
      mul_le_mul_of_nonneg_right
        (show Real.log (c : ℝ) - Real.log (naturalRadical (a * b * c) : ℝ) ≤ Real.log (c : ℝ)
          by linarith) hd.le]
  · obtain ⟨B, hB, hR⟩ := h_thresh j hj
    have hfl : (j : ℝ) ≤ (x - (C : ℝ) - 1) / (A : ℝ) :=
      Nat.floor_le (div_nonneg (by push_cast at hx; linarith) hA'.le)
    have hn : ((A * j + C : ℕ) : ℝ) + 1 ≤ x := by
      have hle := (le_div_iff₀ hA').1 hfl
      push_cast
      linarith
    have hBc : (B : ℝ) ≤ Real.log (c : ℝ) :=
      le_trans (by exact_mod_cast hB) (tower2_le_log_of_triple_logb (A * j + C) c hc hn)
    have hR' := hR a b c ha hb hab habc hBc
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    have e : (1 - 1 / (j : ℝ)) * Real.log (c : ℝ) * (j : ℝ) =
        Real.log (c : ℝ) * (j : ℝ) - Real.log (c : ℝ) := by
      field_simp
    have hdiff_j :
        (Real.log (c : ℝ) - Real.log (naturalRadical (a * b * c) : ℝ)) * (j : ℝ) <
          Real.log (c : ℝ) := by
      nlinarith [mul_lt_mul_of_pos_right hR' hj_pos]
    rcases le_or_gt (Real.log (c : ℝ) - Real.log (naturalRadical (a * b * c) : ℝ)) 0 with hD | hD
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hD hd.le]
    · nlinarith [mul_le_mul_of_nonneg_left hj_gt.le hD.le,
        mul_le_mul_of_nonneg_left hdiff_j.le hA'.le]

/-- **Sharp `(78 : ℝ)` Triple-Log Quantitative Rational `abc` (`P/M12451.w489035`):**
    From `A = 12`, `C = 65` (`A + C + 1 = 78`), establishes the explicit `o(log c)` radical bound
    for all coprime `a + b = c` (`4 ≤ c`) with `78 < log₂ log₂ log₂ c`. -/
theorem shtarki_quantitative_triple_log_abc_78
    (hSiegel : Stage1SiegelEliminationCert)
    (hWaist : UniformVanishingBudget CleanIntegerPrimeVanishingCriterion
      (masterBudget w257939_q9)) :
    ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
      (78 : ℝ) < Real.logb 2 (Real.logb 2 (Real.logb 2 (c : ℝ))) →
      Real.log (c : ℝ) - Real.log (naturalRadical (a * b * c) : ℝ) ≤
        12 * Real.log (c : ℝ) /
          (Real.logb 2 (Real.logb 2 (Real.logb 2 (c : ℝ))) - 78) := by
  have hgen := above_threshold_to_triple_log_bound 12 65 (by norm_num) fun j hj =>
    ⟨abcScheduleThreshold (masterBudget w257939_q9) j,
      masterBudget_w257939_q9_le_tower2 j hj,
      abc_uniform_budget_to_above_threshold hSiegel (masterBudget w257939_q9) hWaist j hj⟩
  intro a b c ha hb hab habc hc hx
  simpa using hgen a b c ha hb hab habc hc (by simpa using hx)

/-- **Quantitative Triple-Log `o(log c)` Rational `abc` Above `(91 : ℝ)`
    (`P/M77181.w293536` + `P/M12451.w489035`):**
    For all coprime `a + b = c` (`0 < a`, `0 < b`, `4 ≤ c`) with
    `(91 : ℝ) < Real.logb 2 (Real.logb 2 (Real.logb 2 (c : ℝ)))`, proves both the sharp `- 78`
    bound and the `- 91` triple-log bound! -/
theorem shtarki_quantitative_triple_log_abc
    (hSiegel : Stage1SiegelEliminationCert)
    (hWaist : UniformVanishingBudget CleanIntegerPrimeVanishingCriterion
      (masterBudget w257939_q9)) :
    ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 4 ≤ c →
      (91 : ℝ) < Real.logb 2 (Real.logb 2 (Real.logb 2 (c : ℝ))) →
      Real.log (c : ℝ) - Real.log (naturalRadical (a * b * c) : ℝ) ≤
        12 * Real.log (c : ℝ) /
          (Real.logb 2 (Real.logb 2 (Real.logb 2 (c : ℝ))) - 91) := by
  intro a b c ha hb hab habc hc hx
  set L3 := Real.logb 2 (Real.logb 2 (Real.logb 2 (c : ℝ)))
  have h78 := shtarki_quantitative_triple_log_abc_78 hSiegel hWaist a b c ha hb hab habc hc
    (by linarith)
  refine h78.trans ?_
  have hlogc : 0 ≤ 12 * Real.log (c : ℝ) := by
    have hc1 : (1 : ℝ) < (c : ℝ) := by exact_mod_cast (show 1 < c by omega)
    linarith [Real.log_pos hc1]
  rw [div_le_div_iff₀ (show (0 : ℝ) < L3 - 78 by linarith) (show (0 : ℝ) < L3 - 91 by linarith)]
  nlinarith

end Section4MasterBudgetAndFrontPageAbc

end ShtarkiAbcUpperWaistAndWitt

end

/-!
## Section 5 — `#print axioms` & Zero-`AlgebraicClosure` / Zero-Zorn / Zero-Ultrafilter Compile-Time DAG Audit
-/

#print axioms ShtarkiAbcUpperWaistAndWitt.harmonic_63_ge
#print axioms ShtarkiAbcUpperWaistAndWitt.clean_log_two_bounds
#print axioms ShtarkiAbcUpperWaistAndWitt.log_add_05693_le_harmonic
#print axioms ShtarkiAbcUpperWaistAndWitt.fourth_root_half_bounds
#print axioms ShtarkiAbcUpperWaistAndWitt.neg_log_one_sub_fourth_root_half_le
#print axioms ShtarkiAbcUpperWaistAndWitt.q3_frame_harmonic_siegel_excess
#print axioms ShtarkiAbcUpperWaistAndWitt.frobGroundEmbed_isHomogeneous
#print axioms ShtarkiAbcUpperWaistAndWitt.wittEval_frobGroundEmbed_any_lift
#print axioms ShtarkiAbcUpperWaistAndWitt.wittEval_intWittLift_frobGroundEmbed
#print axioms ShtarkiAbcUpperWaistAndWitt.ground_extract_of_dep_one
#print axioms ShtarkiAbcUpperWaistAndWitt.exists_domain_ker_vec_of_lt
#print axioms ShtarkiAbcUpperWaistAndWitt.det_ne_zero_of_vecMul_eq_zero
#print axioms ShtarkiAbcUpperWaistAndWitt.wittSubTopDeriv_iterate_prime
#print axioms ShtarkiAbcUpperWaistAndWitt.positive_witt_coord_wronskian_elimination
#print axioms ShtarkiAbcUpperWaistAndWitt.positive_witt_coord_wronskian_elimination_zmod
#print axioms ShtarkiAbcUpperWaistAndWitt.CleanIntegerPrimeVanishingCriterion.mono
#print axioms ShtarkiAbcUpperWaistAndWitt.homog_fin2_bezout_X1
#print axioms ShtarkiAbcUpperWaistAndWitt.homog_fin2_bezout_sum
#print axioms ShtarkiAbcUpperWaistAndWitt.abc_rule_system_height_bounds
#print axioms ShtarkiAbcUpperWaistAndWitt.prime_multiplicity_radical_bucketing
#print axioms ShtarkiAbcUpperWaistAndWitt.two_stage_abc_counterexample_witness
#print axioms ShtarkiAbcUpperWaistAndWitt.embedBivarWitt_degLe_and_frobGround
#print axioms ShtarkiAbcUpperWaistAndWitt.stage0_bivariate_slope_bound
#print axioms ShtarkiAbcUpperWaistAndWitt.stage0_exponent_margin_bound
#print axioms ShtarkiAbcUpperWaistAndWitt.stage2_null_ideal_membership
#print axioms ShtarkiAbcUpperWaistAndWitt.abc_above_threshold_of_stage1_and_waist
#print axioms ShtarkiAbcUpperWaistAndWitt.abc_parameter_schedule_valid
#print axioms ShtarkiAbcUpperWaistAndWitt.abc_slope_budget_at_4j_sub_2
#print axioms ShtarkiAbcUpperWaistAndWitt.abc_schedule_size_exp_bound
#print axioms ShtarkiAbcUpperWaistAndWitt.abc_uniform_budget_to_above_threshold
#print axioms ShtarkiAbcUpperWaistAndWitt.w257939_q9_le_w257939
#print axioms ShtarkiAbcUpperWaistAndWitt.master_budget_schedule_exp_bound
#print axioms ShtarkiAbcUpperWaistAndWitt.scale_param_exists_of_exp_budget
#print axioms ShtarkiAbcUpperWaistAndWitt.cubic_poly_le_two_pow_div11
#print axioms ShtarkiAbcUpperWaistAndWitt.masterBudget_w257939_le_tower2
#print axioms ShtarkiAbcUpperWaistAndWitt.masterBudget_w257939_q9_le_tower2_sharp
#print axioms ShtarkiAbcUpperWaistAndWitt.masterBudget_w257939_q9_le_tower2
#print axioms ShtarkiAbcUpperWaistAndWitt.above_threshold_to_naturalInequalityAt_tower3
#print axioms ShtarkiAbcUpperWaistAndWitt.shtarki_effective_rational_abc_tower3
#print axioms ShtarkiAbcUpperWaistAndWitt.shtarki_effective_rational_abc_tower3_orig
#print axioms ShtarkiAbcUpperWaistAndWitt.above_threshold_to_triple_log_bound
#print axioms ShtarkiAbcUpperWaistAndWitt.shtarki_quantitative_triple_log_abc_78
#print axioms ShtarkiAbcUpperWaistAndWitt.shtarki_quantitative_triple_log_abc

section TransitiveDAGAudit

open Lean Elab Command in
private def checkStrictForbiddenSeg (seg : String) : Bool :=
  let s := ((seg.toLower.replace "zorn_free" "").replace "zornfree" "")
  (s.splitOn "ultrafilter").length > 1 ||
  (s.splitOn "algebraicclosure").length > 1 ||
  (s.splitOn "zorn").length > 1

open Lean Elab Command in
private def checkFullModuleForbiddenName (n : Name) : Bool :=
  let s := ((n.toString.toLower.replace "zorn_free" "").replace "zornfree" "")
  (s.splitOn "ultrafilter").length > 1 ||
  (s.splitOn "algebraicclosure").length > 1 ||
  (s.splitOn "zorn_subset_nonempty").length > 1 ||
  (s.splitOn "ofvectorspace").length > 1 ||
  (s.splitOn "exists_linearindepon_extension").length > 1 ||
  (s.splitOn "of_divisionring").length > 1 ||
  (s.splitOn "hasranknullity").length > 1 ||
  (s.splitOn "finrank").length > 1

open Lean Elab Command in
private partial def hasStrictForbiddenSeg (n : Name) (okSegs : NameSet) : Bool × NameSet :=
  if okSegs.contains n then
    (false, okSegs)
  else
    match n with
    | .anonymous => (false, okSegs)
    | .num pre _ =>
        let (badPre, okSegs') := hasStrictForbiddenSeg pre okSegs
        (badPre, if badPre then okSegs' else okSegs'.insert n)
    | .str pre seg =>
        if checkStrictForbiddenSeg seg then
          (true, okSegs)
        else
          let (badPre, okSegs') := hasStrictForbiddenSeg pre okSegs
          (badPre, if badPre then okSegs' else okSegs'.insert n)

open Lean Elab Command in
private def walkTransitiveDAG (env : Environment) (roots : List Name)
    (stopAt : Name → Bool) (isForbidden : Name → Bool) :
    CommandElabM (Nat × List Name) := do
  for r in roots do
    if (env.find? r).isNone then
      throwError m!"TransitiveDAGAudit MISSING ROOT: {r}"
  let mut visited : NameSet := {}
  let mut queue : Array Name := #[]
  let mut bad : Array Name := #[]
  for r in roots do
    if !visited.contains r then
      visited := visited.insert r
      queue := queue.push r
  while h : queue.size > 0 do
    let curr := queue[queue.size - 1]'(Nat.sub_lt h Nat.zero_lt_one)
    queue := queue.pop
    if isForbidden curr then
      bad := bad.push curr
    if !stopAt curr then
      if let some info := env.find? curr then
        let typeConsts := info.type.getUsedConstants
        for u in typeConsts do
          if !visited.contains u then
            visited := visited.insert u
            queue := queue.push u
        let valConsts := match info with
          | .thmInfo t => t.value.getUsedConstants
          | .defnInfo d => d.value.getUsedConstants
          | .opaqueInfo o => o.value.getUsedConstants
          | _ => #[]
        for u in valConsts do
          if !visited.contains u then
            visited := visited.insert u
            queue := queue.push u
  return (visited.size, bad.toList)

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let pureZornFreeRoots : List Name := [
    `ShtarkiAbcUpperWaistAndWitt.harmonic_63_ge,
    `ShtarkiAbcUpperWaistAndWitt.clean_log_two_bounds,
    `ShtarkiAbcUpperWaistAndWitt.log_add_05693_le_harmonic,
    `ShtarkiAbcUpperWaistAndWitt.fourth_root_half_bounds,
    `ShtarkiAbcUpperWaistAndWitt.neg_log_one_sub_fourth_root_half_le,
    `ShtarkiAbcUpperWaistAndWitt.q3_frame_harmonic_siegel_excess,
    `ShtarkiAbcUpperWaistAndWitt.frobGroundEmbed_isHomogeneous,
    `ShtarkiAbcUpperWaistAndWitt.wittEval_frobGroundEmbed_any_lift,
    `ShtarkiAbcUpperWaistAndWitt.ground_extract_of_dep_one,
    `ShtarkiAbcUpperWaistAndWitt.exists_domain_ker_vec_of_lt,
    `ShtarkiAbcUpperWaistAndWitt.det_ne_zero_of_vecMul_eq_zero,
    `ShtarkiAbcUpperWaistAndWitt.wittSubTopDeriv_iterate_prime,
    `ShtarkiAbcUpperWaistAndWitt.positive_witt_coord_wronskian_elimination,
    `ShtarkiAbcUpperWaistAndWitt.positive_witt_coord_wronskian_elimination_zmod,
    `ShtarkiAbcUpperWaistAndWitt.homog_fin2_bezout_X1,
    `ShtarkiAbcUpperWaistAndWitt.homog_fin2_bezout_sum,
    `ShtarkiAbcUpperWaistAndWitt.abc_rule_system_height_bounds,
    `ShtarkiAbcUpperWaistAndWitt.prime_multiplicity_radical_bucketing,
    `ShtarkiAbcUpperWaistAndWitt.two_stage_abc_counterexample_witness,
    `ShtarkiAbcUpperWaistAndWitt.embedBivarWitt_degLe_and_frobGround,
    `ShtarkiAbcUpperWaistAndWitt.stage0_bivariate_slope_bound,
    `ShtarkiAbcUpperWaistAndWitt.stage0_exponent_margin_bound,
    `ShtarkiAbcUpperWaistAndWitt.abc_parameter_schedule_valid,
    `ShtarkiAbcUpperWaistAndWitt.abc_slope_budget_at_4j_sub_2,
    `ShtarkiAbcUpperWaistAndWitt.abc_schedule_size_exp_bound,
    `ShtarkiAbcUpperWaistAndWitt.w257939_q9_le_w257939,
    `ShtarkiAbcUpperWaistAndWitt.master_budget_schedule_exp_bound,
    `ShtarkiAbcUpperWaistAndWitt.scale_param_exists_of_exp_budget,
    `ShtarkiAbcUpperWaistAndWitt.cubic_poly_le_two_pow_div11,
    `ShtarkiAbcUpperWaistAndWitt.masterBudget_w257939_le_tower2,
    `ShtarkiAbcUpperWaistAndWitt.masterBudget_w257939_q9_le_tower2_sharp,
    `ShtarkiAbcUpperWaistAndWitt.masterBudget_w257939_q9_le_tower2,
    `ShtarkiAbcUpperWaistAndWitt.above_threshold_to_naturalInequalityAt_tower3,
    `ShtarkiAbcUpperWaistAndWitt.above_threshold_to_triple_log_bound
  ]
  let allRoots : List Name := pureZornFreeRoots ++ [
    `ShtarkiAbcUpperWaistAndWitt.wittEval_intWittLift_frobGroundEmbed,
    `ShtarkiAbcUpperWaistAndWitt.CleanIntegerPrimeVanishingCriterion.mono,
    `ShtarkiAbcUpperWaistAndWitt.stage2_null_ideal_membership,
    `ShtarkiAbcUpperWaistAndWitt.abc_above_threshold_of_stage1_and_waist,
    `ShtarkiAbcUpperWaistAndWitt.abc_uniform_budget_to_above_threshold,
    `ShtarkiAbcUpperWaistAndWitt.shtarki_effective_rational_abc_tower3,
    `ShtarkiAbcUpperWaistAndWitt.shtarki_effective_rational_abc_tower3_orig,
    `ShtarkiAbcUpperWaistAndWitt.shtarki_quantitative_triple_log_abc_78,
    `ShtarkiAbcUpperWaistAndWitt.shtarki_quantitative_triple_log_abc
  ]
  -- 1. Full unpruned transitive kernel DAG across ALL 43 root theorems:
  --    0 ultrafilter, 0 algebraicclosure, 0 linear-algebra Zorn / finrank / ofVectorSpace.
  let (fullCount, fullBad) ← walkTransitiveDAG env allRoots (fun _ => false) checkFullModuleForbiddenName
  if !fullBad.isEmpty then
    throwError m!"TransitiveDAGAudit FAILED on full 43-root DAG: {fullBad}"
  -- 2. Strict substring "zorn" / "ultrafilter" / "algebraicclosure" check on all 34 pure engines
  --    (completely unpruned) AND on all 43 roots modulo Mathlib's upstream WittVector.wittStructureInt
  --    (`ZMod.pow_card -> Nat.card -> Cardinal.toNat -> zorn_subset`).
  let (pureCount, pureBad) ← walkTransitiveDAG env pureZornFreeRoots (fun _ => false)
    (fun n => (hasStrictForbiddenSeg n {}).1)
  if !pureBad.isEmpty then
    throwError m!"TransitiveDAGAudit FAILED strict substring zorn check on 34 pure engines: {pureBad}"
  let (_, modWittBad) ← walkTransitiveDAG env allRoots
    (fun n => n == `ZMod.pow_card)
    (fun n => (hasStrictForbiddenSeg n {}).1)
  if !modWittBad.isEmpty then
    throwError m!"TransitiveDAGAudit FAILED strict substring zorn check outside ZMod.pow_card: {modWittBad}"
  logInfo m!"TransitiveDAGAudit PASSED: {fullCount} full transitive kernel declarations across {allRoots.length} root theorems (0 ultrafilter, 0 algebraicclosure, 0 linear-algebra Zorn/finrank/ofVectorSpace; {pureCount} declarations across {pureZornFreeRoots.length} pure engines with 0 substring 'zorn' unpruned, and 0 substring 'zorn' across all {allRoots.length} roots outside WittVector's ZMod.pow_card)."

end TransitiveDAGAudit
