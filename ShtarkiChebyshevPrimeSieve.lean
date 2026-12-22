import Lean
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Int.NatPrime
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ShtarkiChebyshevPrimeSieve.lean — Unconditional Zorn-Free & Ultrafilter-Free Chebyshev Prime-Window & Bad-Prime Sieving Engine

Clean-room Lean 4.34.1 formalization for Group ZULU's Shtarki Mark X campaign (Task 6), discharging
unfiltered and bad-prime-sieved prime-window existence (`P_all` / `P_good` in
`ShtarkiAbcElementaryBridge.lean`) **100% unconditionally** with `0` `sorry`, `0` custom `axiom`s,
`0` warnings, `0` Zorn constants, and `0` Ultrafilter constants across the entire transitive Lean
kernel DAG:

- **Section 1 (Central Binomial Lower Bound):**
  Proves `(4 ^ n : ℕ) ≤ (2 * n + 1) * Nat.centralBinom n` directly from the binomial expansion
  `(1 + 1) ^ (2 * n) = ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k` and
  `Nat.choose_le_centralBinom`, and deduces on `ℝ`:
  `(2 * n : ℝ) * Real.log 2 - Real.log (2 * n + 1 : ℝ) ≤ Real.log (Nat.centralBinom n : ℝ)`.
- **Section 2 (Elementary Kummer / Legendre Prime-Power Bounds on `Nat.centralBinom n`):**
  Establishes for every prime `p`:
  `((Nat.centralBinom n).factorization p) ≤ Nat.log p (2 * n)`,
  `p ^ ((Nat.centralBinom n).factorization p) ≤ 2 * n` (for `1 ≤ n`), and
  `(Nat.centralBinom n).factorization p ≤ 1` whenever `Nat.sqrt (2 * n) < p` (`2 * n < p ^ 2`).
- **Section 3 (One-Line Chebyshev `ϑ(2n)` Prime-Log-Sum Lower Bound):**
  Splits `(Nat.centralBinom n).primeFactors ⊆ primesUpTo (2 * n)` at `Nat.sqrt (2 * n)` to prove
  `chebyshev_theta_explicit_lower_bound` for all `1 ≤ n` and `chebyshev_theta_linear_lower_bound`
  (`(n : ℝ) / 2 ≤ chebyshevTheta (2 * n)`) for all `128 ≤ n` using only elementary rational-pade
  logarithm inequalities (`(2 : ℝ) / 3 ≤ Real.log 2` from `Real.le_log_one_add_of_nonneg`, avoiding
  calculus/MVT/Rolle/`isCompact_Icc` ultrafilter paths), together with explicit unboundedness of
  `chebyshevTheta N`.
- **Section 4 (Cutoff & Bad-Prime Sieved Unconditional Prime-Window Supply):**
  Defines `goodPrimeWindow k N M_bad`, bounds both the small-prime cutoff sum (`p ≤ k`) and the
  bad-prime divisor sum (`(p : ℤ) ∣ M_bad` for `M_bad ≠ 0`), and proves
  `goodPrimeWindow_log_sum_lower_bound`, `exists_unconditional_good_prime_window` (with explicit
  closed-form `N = goodPrimeWindowBound L k M_bad`), `exists_prime_gt_not_dvd`, and
  `infinitely_many_good_primes`.
- **Section 5 (`#print axioms` & Compile-Time `TransitiveDAGAudit`):**
  Audits the entire transitive kernel constant closure of all theorems and definitions in this
  module at compile time, verifying `0` `"zorn"` and `0` `"ultrafilter"` constants.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open scoped BigOperators

namespace ShtarkiChebyshevPrimeSieve

/-! ## Section 1: Central Binomial Lower Bound (`4 ^ n ≤ (2 * n + 1) * Nat.centralBinom n`) -/

/-- Elementary binomial-sum lower bound on the central binomial coefficient:
    `4 ^ n = ∑_{k=0}^{2n} C(2n, k) ≤ (2n + 1) * C(2n, n)`. -/
theorem four_pow_le_two_mul_add_one_mul_centralBinom (n : ℕ) :
    4 ^ n ≤ (2 * n + 1) * Nat.centralBinom n := by
  have h4 : 4 ^ n = (1 + 1) ^ (2 * n) := by
    change (2 ^ 2) ^ n = 2 ^ (2 * n)
    rw [← pow_mul]
  calc 4 ^ n
      = (1 + 1) ^ (2 * n) := h4
    _ = ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k := by
        simpa only [one_add_one_eq_two] using (Nat.sum_range_choose (2 * n)).symm
    _ ≤ ∑ _k ∈ Finset.range (2 * n + 1), Nat.centralBinom n :=
        Finset.sum_le_sum fun k _ => Nat.choose_le_centralBinom k n
    _ = (2 * n + 1) * Nat.centralBinom n := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Logarithmic central binomial lower bound on `ℝ` (valid for all `n : ℕ`):
    `(2 * n : ℝ) * Real.log 2 - Real.log (2 * n + 1 : ℝ) ≤ Real.log (Nat.centralBinom n : ℝ)`. -/
theorem centralBinom_log_lower_bound_all (n : ℕ) :
    (2 * n : ℝ) * Real.log 2 - Real.log (2 * n + 1 : ℝ) ≤
      Real.log (Nat.centralBinom n : ℝ) := by
  have hnat : ((4 ^ n : ℕ) : ℝ) ≤ (((2 * n + 1) * Nat.centralBinom n : ℕ) : ℝ) := by
    exact_mod_cast four_pow_le_two_mul_add_one_mul_centralBinom n
  have h4_pos : (0 : ℝ) < ((4 ^ n : ℕ) : ℝ) := by positivity
  have h2n1_ne : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hcb_pos : 0 < Nat.centralBinom n := Nat.centralBinom_pos n
  have hcb_ne : (Nat.centralBinom n : ℝ) ≠ 0 := by exact_mod_cast hcb_pos.ne'
  have hlog : Real.log ((4 ^ n : ℕ) : ℝ) ≤
      Real.log ((((2 * n + 1) * Nat.centralBinom n : ℕ) : ℝ)) :=
    Real.log_le_log h4_pos hnat
  have h4_log : Real.log ((4 ^ n : ℕ) : ℝ) = (2 * n : ℝ) * Real.log 2 := by
    have h4_eq : ((4 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (2 * n) := by
      push_cast
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    rw [h4_eq, Real.log_pow]
    push_cast
    ring
  have hrhs_log : Real.log ((((2 * n + 1) * Nat.centralBinom n : ℕ) : ℝ)) =
      Real.log (2 * n + 1 : ℝ) + Real.log (Nat.centralBinom n : ℝ) := by
    push_cast
    exact Real.log_mul h2n1_ne hcb_ne
  linarith

/-- Logarithmic central binomial lower bound on `ℝ` for `1 ≤ n`:
    `(2 * n : ℝ) * Real.log 2 - Real.log (2 * n + 1 : ℝ) ≤ Real.log (Nat.centralBinom n : ℝ)`. -/
theorem centralBinom_log_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    (2 * n : ℝ) * Real.log 2 - Real.log (2 * n + 1 : ℝ) ≤
      Real.log (Nat.centralBinom n : ℝ) := by
  have _ : 0 < n := hn
  exact centralBinom_log_lower_bound_all n

/-! ## Section 2: Elementary Kummer / Legendre Prime-Power Bound on `Nat.centralBinom n` -/

/-- Kummer / Legendre logarithmic multiplicity bound on `Nat.centralBinom n`:
    for every prime `p`, `(Nat.centralBinom n).factorization p ≤ Nat.log p (2 * n)`. -/
theorem centralBinom_factorization_le_log (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (Nat.centralBinom n).factorization p ≤ Nat.log p (2 * n) := by
  have _ := hp.pos
  exact Nat.factorization_choose_le_log

/-- Kummer / Legendre prime-power bound on `Nat.centralBinom n`:
    for `1 ≤ n` and every prime `p`, `p ^ ((Nat.centralBinom n).factorization p) ≤ 2 * n`. -/
theorem centralBinom_pow_factorization_le {n : ℕ} (hn : 1 ≤ n) {p : ℕ} (hp : p.Prime) :
    p ^ ((Nat.centralBinom n).factorization p) ≤ 2 * n := by
  have _ := hp.pos
  have h2n : 0 < 2 * n := by omega
  exact Nat.pow_factorization_choose_le h2n

/-- If `Nat.sqrt (2 * n) < p`, then `2 * n < p ^ 2`. -/
theorem two_mul_lt_sq_of_sqrt_lt (n : ℕ) {p : ℕ} (hsqrt : Nat.sqrt (2 * n) < p) :
    2 * n < p ^ 2 := by
  have hsucc : Nat.sqrt (2 * n) + 1 ≤ p := Nat.succ_le_of_lt hsqrt
  have hlt : 2 * n < (Nat.sqrt (2 * n) + 1) ^ 2 := by
    simpa only [sq] using Nat.lt_succ_sqrt (2 * n)
  exact lt_of_lt_of_le hlt (Nat.pow_le_pow_left hsucc 2)

/-- Large-prime multiplicity bound on `Nat.centralBinom n`:
    for every prime `p > Nat.sqrt (2 * n)` (so `2 * n < p ^ 2`),
    `(Nat.centralBinom n).factorization p ≤ 1`. -/
theorem centralBinom_factorization_le_one_of_sqrt_lt (n : ℕ) {p : ℕ} (hp : p.Prime)
    (hsqrt : Nat.sqrt (2 * n) < p) :
    (Nat.centralBinom n).factorization p ≤ 1 := by
  have _ := hp.pos
  exact Nat.factorization_choose_le_one (two_mul_lt_sq_of_sqrt_lt n hsqrt)

/-! ## Section 3: One-Line Chebyshev `ϑ(2n)` Prime-Log-Sum Lower Bound -/

/-- Finite set of all prime numbers `p ≤ N`. -/
def primesUpTo (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter Nat.Prime

/-- First Chebyshev function `ϑ(N) = ∑_{p ≤ N, p prime} log p`. -/
def chebyshevTheta (N : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo N, Real.log (p : ℝ)

@[simp]
lemma mem_primesUpTo {N p : ℕ} : p ∈ primesUpTo N ↔ p ≤ N ∧ p.Prime := by
  simp only [primesUpTo, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

lemma primesUpTo_mono {M N : ℕ} (hMN : M ≤ N) : primesUpTo M ⊆ primesUpTo N := by
  intro p hp
  rw [mem_primesUpTo] at hp ⊢
  exact ⟨hp.1.trans hMN, hp.2⟩

lemma chebyshevTheta_nonneg (N : ℕ) : 0 ≤ chebyshevTheta N :=
  Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p

lemma chebyshevTheta_mono {M N : ℕ} (hMN : M ≤ N) : chebyshevTheta M ≤ chebyshevTheta N :=
  Finset.sum_le_sum_of_subset_of_nonneg (primesUpTo_mono hMN)
    fun p _ _ => Real.log_natCast_nonneg p

/-- Since neither `0` nor `1` is prime (and `primesUpTo N ⊆ Finset.Icc 1 N`),
    there are at most `N` primes up to `N`. -/
theorem card_primesUpTo_le (N : ℕ) : (primesUpTo N).card ≤ N := by
  have hsub : primesUpTo N ⊆ Finset.Icc 1 N := by
    intro p hp
    rw [mem_primesUpTo] at hp
    exact Finset.mem_Icc.2 ⟨hp.2.one_le, hp.1⟩
  calc (primesUpTo N).card
      ≤ (Finset.Icc 1 N).card := Finset.card_le_card hsub
    _ = N := by simp

/-- Exact prime-factorization expansion of `Real.log (Nat.centralBinom n : ℝ)`. -/
theorem log_centralBinom_eq_sum_primeFactors (n : ℕ) :
    Real.log (Nat.centralBinom n : ℝ) =
      ∑ p ∈ (Nat.centralBinom n).primeFactors,
        ((Nat.centralBinom n).factorization p : ℝ) * Real.log (p : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

/-- Every prime factor of `Nat.centralBinom n` lies in `primesUpTo (2 * n)`. -/
theorem centralBinom_primeFactors_subset_primesUpTo (n : ℕ) :
    (Nat.centralBinom n).primeFactors ⊆ primesUpTo (2 * n) := by
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpos : 0 < (Nat.centralBinom n).factorization p := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
    exact Nat.pos_of_ne_zero hp
  exact mem_primesUpTo.2 ⟨Nat.le_two_mul_of_factorization_centralBinom_pos hpos, hp_prime⟩

/-- Upper bound on `Real.log (Nat.centralBinom n : ℝ)` obtained by splitting
    `(Nat.centralBinom n).primeFactors ⊆ primesUpTo (2 * n)` at `Nat.sqrt (2 * n)`:
    small primes (`p ≤ √(2n)`) contribute at most `√(2n) * log(2n)` and large primes
    (`√(2n) < p ≤ 2n`) have multiplicity `≤ 1` and contribute at most `ϑ(2n)`. -/
theorem log_centralBinom_le_sqrt_mul_log_add_chebyshevTheta {n : ℕ} (hn : 1 ≤ n) :
    Real.log (Nat.centralBinom n : ℝ) ≤
      (Nat.sqrt (2 * n) : ℝ) * Real.log (2 * n : ℝ) + chebyshevTheta (2 * n) := by
  set s := Nat.sqrt (2 * n)
  let term : ℕ → ℝ := fun p => ((Nat.centralBinom n).factorization p : ℝ) * Real.log (p : ℝ)
  have hterm_nonneg : ∀ p : ℕ, 0 ≤ term p := fun p =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)
  have hle_full : Real.log (Nat.centralBinom n : ℝ) ≤ ∑ p ∈ primesUpTo (2 * n), term p := by
    rw [log_centralBinom_eq_sum_primeFactors]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (centralBinom_primeFactors_subset_primesUpTo n) fun p _ _ => hterm_nonneg p
  have hsplit :
      (∑ p ∈ (primesUpTo (2 * n)).filter (fun p => p ≤ s), term p) +
        (∑ p ∈ (primesUpTo (2 * n)).filter (fun p => ¬ p ≤ s), term p) =
      ∑ p ∈ primesUpTo (2 * n), term p :=
    Finset.sum_filter_add_sum_filter_not (primesUpTo (2 * n)) (fun p => p ≤ s) term
  have hsmall :
      ∑ p ∈ (primesUpTo (2 * n)).filter (fun p => p ≤ s), term p ≤
        (s : ℝ) * Real.log (2 * n : ℝ) := by
    have hpt : ∀ p ∈ (primesUpTo (2 * n)).filter (fun p => p ≤ s),
        term p ≤ Real.log (2 * n : ℝ) := by
      intro p hp
      have hp_prime : p.Prime := (mem_primesUpTo.1 (Finset.mem_filter.1 hp).1).2
      have hpow_nat : p ^ ((Nat.centralBinom n).factorization p) ≤ 2 * n :=
        centralBinom_pow_factorization_le hn hp_prime
      have hpow_real : ((p : ℝ) ^ ((Nat.centralBinom n).factorization p)) ≤ (2 * n : ℝ) := by
        exact_mod_cast hpow_nat
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
      have hlog := Real.log_le_log (pow_pos hp_pos _) hpow_real
      rwa [Real.log_pow] at hlog
    have hsub_s : (primesUpTo (2 * n)).filter (fun p => p ≤ s) ⊆ primesUpTo s := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      exact mem_primesUpTo.2 ⟨hp2, (mem_primesUpTo.1 hp1).2⟩
    have hcard : (((primesUpTo (2 * n)).filter (fun p => p ≤ s)).card : ℝ) ≤ (s : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub_s).trans (card_primesUpTo_le s)
    have hlog2n_nonneg : 0 ≤ Real.log (2 * n : ℝ) := by
      have h1 : (1 : ℝ) ≤ (2 * n : ℝ) := by
        have h2n : 1 ≤ 2 * n := by omega
        exact_mod_cast h2n
      exact Real.log_nonneg h1
    calc ∑ p ∈ (primesUpTo (2 * n)).filter (fun p => p ≤ s), term p
        ≤ ∑ _p ∈ (primesUpTo (2 * n)).filter (fun p => p ≤ s), Real.log (2 * n : ℝ) :=
          Finset.sum_le_sum hpt
      _ = (((primesUpTo (2 * n)).filter (fun p => p ≤ s)).card : ℝ) * Real.log (2 * n : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (s : ℝ) * Real.log (2 * n : ℝ) :=
          mul_le_mul_of_nonneg_right hcard hlog2n_nonneg
  have hlarge :
      ∑ p ∈ (primesUpTo (2 * n)).filter (fun p => ¬ p ≤ s), term p ≤
        chebyshevTheta (2 * n) := by
    calc ∑ p ∈ (primesUpTo (2 * n)).filter (fun p => ¬ p ≤ s), term p
        ≤ ∑ p ∈ (primesUpTo (2 * n)).filter (fun p => ¬ p ≤ s), Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
          have hp_prime : p.Prime := (mem_primesUpTo.1 hp1).2
          have hle1 : (Nat.centralBinom n).factorization p ≤ 1 :=
            centralBinom_factorization_le_one_of_sqrt_lt n hp_prime (Nat.lt_of_not_le hp2)
          have hle1_real : ((Nat.centralBinom n).factorization p : ℝ) ≤ 1 := by
            exact_mod_cast hle1
          simpa only [term, one_mul] using
            mul_le_mul_of_nonneg_right hle1_real (Real.log_natCast_nonneg p)
      _ ≤ chebyshevTheta (2 * n) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun p _ _ => Real.log_natCast_nonneg p
  linarith

/-- **Explicit One-Line Chebyshev `ϑ(2n)` Lower Bound (`chebyshev_theta_explicit_lower_bound`):**
    For all `1 ≤ n`,
    `(2 * n : ℝ) * Real.log 2 - Real.log (2 * n + 1 : ℝ) - (Nat.sqrt (2 * n) : ℝ) * Real.log (2 * n : ℝ) ≤ chebyshevTheta (2 * n)`. -/
theorem chebyshev_theta_explicit_lower_bound {n : ℕ} (hn : 1 ≤ n) :
    (2 * n : ℝ) * Real.log 2 - Real.log (2 * n + 1 : ℝ) -
      (Nat.sqrt (2 * n) : ℝ) * Real.log (2 * n : ℝ) ≤
        chebyshevTheta (2 * n) := by
  have hlow := centralBinom_log_lower_bound hn
  have hup := log_centralBinom_le_sqrt_mul_log_add_chebyshevTheta hn
  linarith

/-- Elementary rational lower bound `(2 : ℝ) / 3 ≤ Real.log 2` obtained directly from
    `Real.le_log_one_add_of_nonneg` (zero calculus / MVT / `isCompact_Icc` ultrafilter dependencies). -/
lemma two_thirds_le_log_two : (2 : ℝ) / 3 ≤ Real.log 2 := by
  have h := Real.le_log_one_add_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1)
  norm_num at h
  exact h

/-- **Linear Chebyshev `ϑ(2n)` Lower Bound (`chebyshev_theta_linear_lower_bound`):**
    For all `128 ≤ n`, `(n : ℝ) / 2 ≤ chebyshevTheta (2 * n)`. -/
theorem chebyshev_theta_linear_lower_bound {n : ℕ} (hn : 128 ≤ n) :
    (n : ℝ) / 2 ≤ chebyshevTheta (2 * n) := by
  have hn1 : 1 ≤ n := by omega
  have hexp := chebyshev_theta_explicit_lower_bound hn1
  set s : ℕ := Nat.sqrt (2 * n)
  have hs16_nat : 16 ≤ s := Nat.le_sqrt.2 (by omega : 16 * 16 ≤ 2 * n)
  have hs_sq_nat : s * s ≤ 2 * n := Nat.sqrt_le (2 * n)
  have hlt_succ_nat : 2 * n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (2 * n)
  have hle_succ_nat : 2 * n + 1 ≤ (s + 1) * (s + 1) := hlt_succ_nat
  have hs16 : (16 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs16_nat
  have hs_sq : (s : ℝ) ^ 2 ≤ (2 * n : ℝ) := by
    have h : ((s * s : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast hs_sq_nat
    push_cast at h
    nlinarith
  have h2n_le_succ : (2 * n : ℝ) ≤ ((s : ℝ) + 1) ^ 2 := by
    have h : ((2 * n : ℕ) : ℝ) ≤ (((s + 1) * (s + 1) : ℕ) : ℝ) := by
      exact_mod_cast hlt_succ_nat.le
    push_cast at h
    nlinarith
  have h2n1_le_succ : (2 * n + 1 : ℝ) ≤ ((s : ℝ) + 1) ^ 2 := by
    have h : ((2 * n + 1 : ℕ) : ℝ) ≤ (((s + 1) * (s + 1) : ℕ) : ℝ) := by
      exact_mod_cast hle_succ_nat
    push_cast at h
    nlinarith
  have h2n_pos : (0 : ℝ) < (2 * n : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 0 < n := by omega
      exact_mod_cast this
    linarith
  have h2n1_pos : (0 : ℝ) < (2 * n + 1 : ℝ) := by linarith
  have hlog_2n : Real.log (2 * n : ℝ) ≤ 2 * Real.log ((s : ℝ) + 1) := by
    have h := Real.log_le_log h2n_pos h2n_le_succ
    rwa [Real.log_pow, Nat.cast_two] at h
  have hlog_2n1 : Real.log (2 * n + 1 : ℝ) ≤ 2 * Real.log ((s : ℝ) + 1) := by
    have h := Real.log_le_log h2n1_pos h2n1_le_succ
    rwa [Real.log_pow, Nat.cast_two] at h
  have hlog_s1 : Real.log ((s : ℝ) + 1) ≤ 3 * Real.log 2 + ((s : ℝ) + 1) / 8 - 1 := by
    have hs1_eq : (s : ℝ) + 1 = ((2 : ℝ) ^ 3) * (((s : ℝ) + 1) / 8) := by ring
    have hdiv_pos : (0 : ℝ) < ((s : ℝ) + 1) / 8 := by linarith
    have hmul : Real.log ((s : ℝ) + 1) =
        Real.log ((2 : ℝ) ^ 3) + Real.log (((s : ℝ) + 1) / 8) := by
      conv_lhs => rw [hs1_eq]
      exact Real.log_mul (by norm_num) hdiv_pos.ne'
    rw [hmul, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos hdiv_pos]
  have hs_nonneg : (0 : ℝ) ≤ (s : ℝ) := by linarith
  have hpen :
      Real.log (2 * n + 1 : ℝ) + (s : ℝ) * Real.log (2 * n : ℝ) ≤
        6 * ((s : ℝ) + 1) * Real.log 2 + ((s : ℝ) + 1) ^ 2 / 4 - 2 * ((s : ℝ) + 1) := by
    have h1 : Real.log (2 * n + 1 : ℝ) + (s : ℝ) * Real.log (2 * n : ℝ) ≤
        2 * ((s : ℝ) + 1) * Real.log ((s : ℝ) + 1) := by
      have hmul_s := mul_le_mul_of_nonneg_left hlog_2n hs_nonneg
      linarith
    have h2 : 2 * ((s : ℝ) + 1) * Real.log ((s : ℝ) + 1) ≤
        2 * ((s : ℝ) + 1) * (3 * Real.log 2 + ((s : ℝ) + 1) / 8 - 1) :=
      mul_le_mul_of_nonneg_left hlog_s1 (by linarith)
    nlinarith
  have hcoeff_nonneg : 0 ≤ (2 * n : ℝ) - 6 * ((s : ℝ) + 1) := by
    nlinarith [sq_nonneg ((s : ℝ) - 16)]
  have hlog2_mul :
      ((2 * n : ℝ) - 6 * ((s : ℝ) + 1)) * ((2 : ℝ) / 3) ≤
        ((2 * n : ℝ) - 6 * ((s : ℝ) + 1)) * Real.log 2 :=
    mul_le_mul_of_nonneg_left two_thirds_le_log_two hcoeff_nonneg
  nlinarith [sq_nonneg ((s : ℝ) - 16)]

/-- Explicit window bound `N = 2 * max 128 ⌈2 * L⌉₊` guaranteeing `L ≤ chebyshevTheta N`. -/
def chebyshevWindowBound (L : ℝ) : ℕ :=
  2 * max 128 ⌈2 * L⌉₊

/-- Unconditional explicit evaluation of `chebyshevWindowBound`:
    for every `L : ℝ`, `L ≤ chebyshevTheta (chebyshevWindowBound L)`. -/
theorem chebyshevWindowBound_spec (L : ℝ) :
    L ≤ chebyshevTheta (chebyshevWindowBound L) := by
  set n : ℕ := max 128 ⌈2 * L⌉₊
  have hn128 : 128 ≤ n := le_max_left 128 ⌈2 * L⌉₊
  have hn_ceil : ⌈2 * L⌉₊ ≤ n := le_max_right 128 ⌈2 * L⌉₊
  have h2L : 2 * L ≤ (n : ℝ) :=
    (Nat.le_ceil (2 * L)).trans (by exact_mod_cast hn_ceil)
  have htheta := chebyshev_theta_linear_lower_bound hn128
  change L ≤ chebyshevTheta (2 * n)
  linarith

/-- Unboundedness of Chebyshev's prime-log sum `chebyshevTheta`:
    for any `L : ℝ`, there exists `N : ℕ` (explicitly `chebyshevWindowBound L`) with
    `L ≤ chebyshevTheta N`. -/
theorem exists_chebyshevTheta_ge (L : ℝ) :
    ∃ N : ℕ, L ≤ chebyshevTheta N :=
  ⟨chebyshevWindowBound L, chebyshevWindowBound_spec L⟩

/-! ## Section 4: Cutoff & Bad-Prime Sieved Unconditional Prime-Window Supply -/

/-- Sieved prime window: primes `p ≤ N` with `k < p` and `¬ (p : ℤ) ∣ M_bad`. -/
def goodPrimeWindow (k N : ℕ) (M_bad : ℤ) : Finset ℕ :=
  ((primesUpTo N).filter (fun p => k < p)).filter (fun p => ¬ (p : ℤ) ∣ M_bad)

@[simp]
lemma mem_goodPrimeWindow {k N : ℕ} {M_bad : ℤ} {p : ℕ} :
    p ∈ goodPrimeWindow k N M_bad ↔
      p ≤ N ∧ p.Prime ∧ k < p ∧ ¬ (p : ℤ) ∣ M_bad := by
  simp only [goodPrimeWindow, Finset.mem_filter, mem_primesUpTo]
  tauto

lemma goodPrimeWindow_prime_gt_not_dvd {k N : ℕ} {M_bad : ℤ} {p : ℕ}
    (hp : p ∈ goodPrimeWindow k N M_bad) :
    p.Prime ∧ k < p ∧ ¬ (p : ℤ) ∣ M_bad := by
  obtain ⟨_, hp1, hp2, hp3⟩ := mem_goodPrimeWindow.1 hp
  exact ⟨hp1, hp2, hp3⟩

/-- Cutoff prime log-sum bound (sharp form via `chebyshevTheta k`):
    `∑_{p ≤ N, p ≤ k} log p ≤ chebyshevTheta k`. -/
theorem cutoff_prime_log_sum_le_chebyshevTheta (k N : ℕ) :
    ∑ p ∈ (primesUpTo N).filter (fun p => p ≤ k), Real.log (p : ℝ) ≤
      chebyshevTheta k := by
  have hsub : (primesUpTo N).filter (fun p => p ≤ k) ⊆ primesUpTo k := by
    intro p hp
    obtain ⟨hpN, hpk⟩ := Finset.mem_filter.1 hp
    exact mem_primesUpTo.2 ⟨hpk, (mem_primesUpTo.1 hpN).2⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => Real.log_natCast_nonneg p

/-- Elementary upper bound `chebyshevTheta k ≤ (k : ℝ) * Real.log (k + 1 : ℝ)`. -/
theorem chebyshevTheta_le_mul_log_succ (k : ℕ) :
    chebyshevTheta k ≤ (k : ℝ) * Real.log (k + 1 : ℝ) := by
  have hpt : ∀ p ∈ primesUpTo k, Real.log (p : ℝ) ≤ Real.log (k + 1 : ℝ) := by
    intro p hp
    obtain ⟨hpk, hp_prime⟩ := mem_primesUpTo.1 hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hle : (p : ℝ) ≤ (k + 1 : ℝ) := by
      have : p ≤ k + 1 := by omega
      exact_mod_cast this
    exact Real.log_le_log hp_pos hle
  have hcard : ((primesUpTo k).card : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast card_primesUpTo_le k
  have hlog_nonneg : 0 ≤ Real.log (k + 1 : ℝ) :=
    Real.log_nonneg (by linarith [k.cast_nonneg (α := ℝ)])
  calc chebyshevTheta k
      ≤ ∑ _p ∈ primesUpTo k, Real.log (k + 1 : ℝ) := Finset.sum_le_sum hpt
    _ = ((primesUpTo k).card : ℝ) * Real.log (k + 1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (k : ℝ) * Real.log (k + 1 : ℝ) :=
        mul_le_mul_of_nonneg_right hcard hlog_nonneg

/-- Cutoff prime log-sum bound (explicit `(k : ℝ) * Real.log (k + 1 : ℝ)` form):
    `∑_{p ≤ N, p ≤ k} log p ≤ (k : ℝ) * Real.log (k + 1 : ℝ)`. -/
theorem cutoff_prime_log_sum_le_mul_log_succ (k N : ℕ) :
    ∑ p ∈ (primesUpTo N).filter (fun p => p ≤ k), Real.log (p : ℝ) ≤
      (k : ℝ) * Real.log (k + 1 : ℝ) :=
  (cutoff_prime_log_sum_le_chebyshevTheta k N).trans (chebyshevTheta_le_mul_log_succ k)

/-- Every prime `p ∈ primesUpTo N` dividing `M_bad ≠ 0` lies in `M_bad.natAbs.primeFactors`. -/
theorem bad_primesUpTo_subset_primeFactors (N : ℕ) {M_bad : ℤ} (hM : M_bad ≠ 0) :
    (primesUpTo N).filter (fun p : ℕ => (p : ℤ) ∣ M_bad) ⊆ M_bad.natAbs.primeFactors := by
  intro p hp
  obtain ⟨hpN, hdvd⟩ := Finset.mem_filter.1 hp
  exact Nat.mem_primeFactors.2
    ⟨(mem_primesUpTo.1 hpN).2, Int.natCast_dvd.1 hdvd, Int.natAbs_ne_zero.2 hM⟩

/-- For any nonzero natural number `m`, `∑_{p ∈ m.primeFactors} log p ≤ log m`. -/
theorem sum_primeFactors_log_le_log {m : ℕ} (hm : m ≠ 0) :
    ∑ p ∈ m.primeFactors, Real.log (p : ℝ) ≤ Real.log (m : ℝ) := by
  have _ := hm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  refine Finset.sum_le_sum fun p hp => ?_
  have hpos : 1 ≤ m.factorization p := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
    exact Nat.one_le_iff_ne_zero.2 hp
  have h1 : (1 : ℝ) ≤ (m.factorization p : ℝ) := by exact_mod_cast hpos
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right h1 (Real.log_natCast_nonneg p)

/-- Bad-prime divisor log-sum bounds for `M_bad ≠ 0`:
    `∑_{p ≤ N, p ∣ M_bad} log p ≤ ∑_{p ∈ M_bad.natAbs.primeFactors} log p ≤ log |M_bad|`. -/
theorem bad_prime_log_sum_bounds (N : ℕ) {M_bad : ℤ} (hM : M_bad ≠ 0) :
    ∑ p ∈ (primesUpTo N).filter (fun p : ℕ => (p : ℤ) ∣ M_bad), Real.log (p : ℝ) ≤
      ∑ p ∈ M_bad.natAbs.primeFactors, Real.log (p : ℝ) ∧
    ∑ p ∈ M_bad.natAbs.primeFactors, Real.log (p : ℝ) ≤
      Real.log (M_bad.natAbs : ℝ) := by
  refine ⟨?_, sum_primeFactors_log_le_log (Int.natAbs_ne_zero.2 hM)⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (bad_primesUpTo_subset_primeFactors N hM) fun p _ _ => Real.log_natCast_nonneg p

/-- Exact sieving lower bound for arbitrary `N : ℕ` and `M_bad ≠ 0`:
    `chebyshevTheta N - chebyshevTheta k - ∑_{p ∈ M_bad.natAbs.primeFactors} log p`
    `≤ ∑_{p ∈ goodPrimeWindow k N M_bad} log p`. -/
theorem goodPrimeWindow_log_sum_ge_chebyshevTheta_sub (k N : ℕ) {M_bad : ℤ} (hM : M_bad ≠ 0) :
    chebyshevTheta N - chebyshevTheta k -
      ∑ p ∈ M_bad.natAbs.primeFactors, Real.log (p : ℝ) ≤
        ∑ p ∈ goodPrimeWindow k N M_bad, Real.log (p : ℝ) := by
  set P_gt : Finset ℕ := (primesUpTo N).filter (fun p => k < p)
  have hsplit_k :
      (∑ p ∈ P_gt, Real.log (p : ℝ)) +
        (∑ p ∈ (primesUpTo N).filter (fun p => ¬ k < p), Real.log (p : ℝ)) =
      chebyshevTheta N :=
    Finset.sum_filter_add_sum_filter_not (primesUpTo N) (fun p => k < p)
      (fun p => Real.log (p : ℝ))
  have hfilter_le :
      (primesUpTo N).filter (fun p => ¬ k < p) = (primesUpTo N).filter (fun p => p ≤ k) :=
    Finset.filter_congr fun p _ => not_lt
  have hcut :
      ∑ p ∈ (primesUpTo N).filter (fun p => ¬ k < p), Real.log (p : ℝ) ≤ chebyshevTheta k := by
    rw [hfilter_le]
    exact cutoff_prime_log_sum_le_chebyshevTheta k N
  have hsplit_bad :
      (∑ p ∈ P_gt.filter (fun p : ℕ => (p : ℤ) ∣ M_bad), Real.log (p : ℝ)) +
        (∑ p ∈ goodPrimeWindow k N M_bad, Real.log (p : ℝ)) =
      ∑ p ∈ P_gt, Real.log (p : ℝ) :=
    Finset.sum_filter_add_sum_filter_not P_gt (fun p : ℕ => (p : ℤ) ∣ M_bad)
      (fun p => Real.log (p : ℝ))
  have hsub_bad :
      P_gt.filter (fun p : ℕ => (p : ℤ) ∣ M_bad) ⊆
        (primesUpTo N).filter (fun p : ℕ => (p : ℤ) ∣ M_bad) := by
    intro p hp
    obtain ⟨hp_gt, hdvd⟩ := Finset.mem_filter.1 hp
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hp_gt).1, hdvd⟩
  have hbad :
      ∑ p ∈ P_gt.filter (fun p : ℕ => (p : ℤ) ∣ M_bad), Real.log (p : ℝ) ≤
        ∑ p ∈ M_bad.natAbs.primeFactors, Real.log (p : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub_bad fun p _ _ => Real.log_natCast_nonneg p).trans
      (bad_prime_log_sum_bounds N hM).1
  linarith

/-- **Sieved Linear Prime-Window Lower Bound (`goodPrimeWindow_log_sum_lower_bound`):**
    For all `128 ≤ n` and `M_bad ≠ 0`,
    `(n : ℝ) / 2 - chebyshevTheta k - ∑ p ∈ M_bad.natAbs.primeFactors, Real.log (p : ℝ)`
    `≤ ∑ p ∈ goodPrimeWindow k (2 * n) M_bad, Real.log (p : ℝ)`. -/
theorem goodPrimeWindow_log_sum_lower_bound (k : ℕ) {n : ℕ} (hn : 128 ≤ n)
    {M_bad : ℤ} (hM : M_bad ≠ 0) :
    (n : ℝ) / 2 - chebyshevTheta k -
      ∑ p ∈ M_bad.natAbs.primeFactors, Real.log (p : ℝ) ≤
        ∑ p ∈ goodPrimeWindow k (2 * n) M_bad, Real.log (p : ℝ) := by
  have hlin := chebyshev_theta_linear_lower_bound hn
  have hsieve := goodPrimeWindow_log_sum_ge_chebyshevTheta_sub k (2 * n) hM
  linarith

/-- Explicit half-window bound `n` for `goodPrimeWindow k (2 * n) M_bad` to exceed log-weight `L`. -/
def goodPrimeWindowHalfBound (L : ℝ) (k : ℕ) (M_bad : ℤ) : ℕ :=
  max 128 ⌈2 * (L + chebyshevTheta k + ∑ p ∈ M_bad.natAbs.primeFactors, Real.log (p : ℝ))⌉₊

/-- Explicit closed-form upper bound `N = 2 * goodPrimeWindowHalfBound L k M_bad` guaranteeing
    `L ≤ ∑ p ∈ goodPrimeWindow k N M_bad, Real.log (p : ℝ)`. -/
def goodPrimeWindowBound (L : ℝ) (k : ℕ) (M_bad : ℤ) : ℕ :=
  2 * goodPrimeWindowHalfBound L k M_bad

/-- **Explicit Closed-Form Good-Prime Window Specification (`goodPrimeWindowBound_spec`):**
    For any `L : ℝ`, any cutoff `k : ℕ`, and any `M_bad : ℤ` (`M_bad ≠ 0`), at
    `N := goodPrimeWindowBound L k M_bad`:
    1. Every `p ∈ goodPrimeWindow k N M_bad` satisfies `p.Prime ∧ k < p ∧ ¬ (p : ℤ) ∣ M_bad`, and
    2. `L ≤ ∑ p ∈ goodPrimeWindow k N M_bad, Real.log (p : ℝ)`. -/
theorem goodPrimeWindowBound_spec (L : ℝ) (k : ℕ) {M_bad : ℤ} (hM : M_bad ≠ 0) :
    (∀ p ∈ goodPrimeWindow k (goodPrimeWindowBound L k M_bad) M_bad,
      p.Prime ∧ k < p ∧ ¬ (p : ℤ) ∣ M_bad) ∧
    L ≤ ∑ p ∈ goodPrimeWindow k (goodPrimeWindowBound L k M_bad) M_bad, Real.log (p : ℝ) := by
  refine ⟨fun _ hp => goodPrimeWindow_prime_gt_not_dvd hp, ?_⟩
  set B : ℝ := L + chebyshevTheta k + ∑ p ∈ M_bad.natAbs.primeFactors, Real.log (p : ℝ)
  set n : ℕ := goodPrimeWindowHalfBound L k M_bad
  have hn128 : 128 ≤ n := le_max_left 128 ⌈2 * B⌉₊
  have hn_ceil : ⌈2 * B⌉₊ ≤ n := le_max_right 128 ⌈2 * B⌉₊
  have h2B : 2 * B ≤ (n : ℝ) :=
    (Nat.le_ceil (2 * B)).trans (by exact_mod_cast hn_ceil)
  have hlow := goodPrimeWindow_log_sum_lower_bound k hn128 hM
  change L ≤ ∑ p ∈ goodPrimeWindow k (2 * n) M_bad, Real.log (p : ℝ)
  dsimp [B] at h2B
  linarith

/-- **Unconditional Sieved Good-Prime Window Supply (`exists_unconditional_good_prime_window`):**
    For ANY `L : ℝ`, any cutoff `k : ℕ`, and any `M_bad : ℤ` (`M_bad ≠ 0`), there exists an
    explicit `N : ℕ` (`goodPrimeWindowBound L k M_bad`) such that every
    `p ∈ goodPrimeWindow k N M_bad` satisfies `p.Prime ∧ k < p ∧ ¬ (p : ℤ) ∣ M_bad` AND
    `L ≤ ∑ p ∈ goodPrimeWindow k N M_bad, Real.log (p : ℝ)`. -/
theorem exists_unconditional_good_prime_window (L : ℝ) (k : ℕ) {M_bad : ℤ} (hM : M_bad ≠ 0) :
    ∃ N : ℕ,
      (∀ p ∈ goodPrimeWindow k N M_bad, p.Prime ∧ k < p ∧ ¬ (p : ℤ) ∣ M_bad) ∧
      L ≤ ∑ p ∈ goodPrimeWindow k N M_bad, Real.log (p : ℝ) :=
  ⟨goodPrimeWindowBound L k M_bad, goodPrimeWindowBound_spec L k hM⟩

/-- Unconditional finset-packaged prime-window witness directly discharging `(P_all : Finset ℕ)` in
    `ShtarkiAbcElementaryBridge.lean` with arbitrary lower cutoff `k < p` and bad-prime avoidance. -/
theorem exists_unconditional_good_prime_finset (L : ℝ) (k : ℕ) {M_bad : ℤ} (hM : M_bad ≠ 0) :
    ∃ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ k < p ∧ ¬ (p : ℤ) ∣ M_bad) ∧
      L ≤ ∑ p ∈ P, Real.log (p : ℝ) :=
  ⟨goodPrimeWindow k (goodPrimeWindowBound L k M_bad) M_bad,
   goodPrimeWindowBound_spec L k hM⟩

/-- **Euclid–Chebyshev Good-Prime Existence (`exists_prime_gt_not_dvd`):**
    For any cutoff `k : ℕ` and any `M_bad : ℤ` (`M_bad ≠ 0`), there exists a prime `p > k`
    with `¬ (p : ℤ) ∣ M_bad`. -/
theorem exists_prime_gt_not_dvd (k : ℕ) {M_bad : ℤ} (hM : M_bad ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ k < p ∧ ¬ (p : ℤ) ∣ M_bad := by
  obtain ⟨N, hmem, hsum⟩ := exists_unconditional_good_prime_window 1 k hM
  have hne : (goodPrimeWindow k N M_bad).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hsum
    linarith
  obtain ⟨p, hp⟩ := hne
  exact ⟨p, hmem p hp⟩

/-- **Infinitely Many Good Primes (`infinitely_many_good_primes`):**
    For any nonzero integer `M_bad ≠ 0`, the set of primes `p` with `¬ (p : ℤ) ∣ M_bad`
    is infinite. -/
theorem infinitely_many_good_primes {M_bad : ℤ} (hM : M_bad ≠ 0) :
    { p : ℕ | p.Prime ∧ ¬ (p : ℤ) ∣ M_bad }.Infinite := by
  intro hfin
  let k : ℕ := hfin.toFinset.sup id
  obtain ⟨p, hp_prime, hkp, hndvd⟩ := exists_prime_gt_not_dvd k hM
  have hp_mem : p ∈ hfin.toFinset := hfin.mem_toFinset.2 ⟨hp_prime, hndvd⟩
  have hle : p ≤ k := Finset.le_sup (f := id) hp_mem
  omega

end ShtarkiChebyshevPrimeSieve

/-! ## Section 5: `#print axioms` & Compile-Time `TransitiveDAGAudit` (`0` Zorn, `0` Ultrafilter) -/

#print axioms ShtarkiChebyshevPrimeSieve.four_pow_le_two_mul_add_one_mul_centralBinom
#print axioms ShtarkiChebyshevPrimeSieve.centralBinom_log_lower_bound_all
#print axioms ShtarkiChebyshevPrimeSieve.centralBinom_log_lower_bound
#print axioms ShtarkiChebyshevPrimeSieve.centralBinom_factorization_le_log
#print axioms ShtarkiChebyshevPrimeSieve.centralBinom_pow_factorization_le
#print axioms ShtarkiChebyshevPrimeSieve.two_mul_lt_sq_of_sqrt_lt
#print axioms ShtarkiChebyshevPrimeSieve.centralBinom_factorization_le_one_of_sqrt_lt
#print axioms ShtarkiChebyshevPrimeSieve.card_primesUpTo_le
#print axioms ShtarkiChebyshevPrimeSieve.log_centralBinom_eq_sum_primeFactors
#print axioms ShtarkiChebyshevPrimeSieve.centralBinom_primeFactors_subset_primesUpTo
#print axioms ShtarkiChebyshevPrimeSieve.log_centralBinom_le_sqrt_mul_log_add_chebyshevTheta
#print axioms ShtarkiChebyshevPrimeSieve.chebyshev_theta_explicit_lower_bound
#print axioms ShtarkiChebyshevPrimeSieve.two_thirds_le_log_two
#print axioms ShtarkiChebyshevPrimeSieve.chebyshev_theta_linear_lower_bound
#print axioms ShtarkiChebyshevPrimeSieve.chebyshevWindowBound_spec
#print axioms ShtarkiChebyshevPrimeSieve.exists_chebyshevTheta_ge
#print axioms ShtarkiChebyshevPrimeSieve.cutoff_prime_log_sum_le_chebyshevTheta
#print axioms ShtarkiChebyshevPrimeSieve.chebyshevTheta_le_mul_log_succ
#print axioms ShtarkiChebyshevPrimeSieve.cutoff_prime_log_sum_le_mul_log_succ
#print axioms ShtarkiChebyshevPrimeSieve.bad_primesUpTo_subset_primeFactors
#print axioms ShtarkiChebyshevPrimeSieve.sum_primeFactors_log_le_log
#print axioms ShtarkiChebyshevPrimeSieve.bad_prime_log_sum_bounds
#print axioms ShtarkiChebyshevPrimeSieve.goodPrimeWindow_log_sum_ge_chebyshevTheta_sub
#print axioms ShtarkiChebyshevPrimeSieve.goodPrimeWindow_log_sum_lower_bound
#print axioms ShtarkiChebyshevPrimeSieve.goodPrimeWindowBound_spec
#print axioms ShtarkiChebyshevPrimeSieve.exists_unconditional_good_prime_window
#print axioms ShtarkiChebyshevPrimeSieve.exists_unconditional_good_prime_finset
#print axioms ShtarkiChebyshevPrimeSieve.exists_prime_gt_not_dvd
#print axioms ShtarkiChebyshevPrimeSieve.infinitely_many_good_primes

section TransitiveDAGAudit

open Lean Elab Command in
run_cmd do
  let charToLowerASCII (c : Char) : Char :=
    if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then Char.ofNat (c.toNat + 32) else c
  let rec containsZorn : List Char → Bool
    | 'z' :: 'o' :: 'r' :: 'n' :: _ => true
    | _ :: rest => containsZorn rest
    | [] => false
  let rec containsUltrafilter : List Char → Bool
    | 'u' :: 'l' :: 't' :: 'r' :: 'a' :: 'f' :: 'i' :: 'l' :: 't' :: 'e' :: 'r' :: _ => true
    | _ :: rest => containsUltrafilter rest
    | [] => false
  let env ← getEnv
  let roots : Array Name := #[
    ``ShtarkiChebyshevPrimeSieve.four_pow_le_two_mul_add_one_mul_centralBinom,
    ``ShtarkiChebyshevPrimeSieve.centralBinom_log_lower_bound_all,
    ``ShtarkiChebyshevPrimeSieve.centralBinom_log_lower_bound,
    ``ShtarkiChebyshevPrimeSieve.centralBinom_factorization_le_log,
    ``ShtarkiChebyshevPrimeSieve.centralBinom_pow_factorization_le,
    ``ShtarkiChebyshevPrimeSieve.two_mul_lt_sq_of_sqrt_lt,
    ``ShtarkiChebyshevPrimeSieve.centralBinom_factorization_le_one_of_sqrt_lt,
    ``ShtarkiChebyshevPrimeSieve.primesUpTo,
    ``ShtarkiChebyshevPrimeSieve.chebyshevTheta,
    ``ShtarkiChebyshevPrimeSieve.mem_primesUpTo,
    ``ShtarkiChebyshevPrimeSieve.primesUpTo_mono,
    ``ShtarkiChebyshevPrimeSieve.chebyshevTheta_nonneg,
    ``ShtarkiChebyshevPrimeSieve.chebyshevTheta_mono,
    ``ShtarkiChebyshevPrimeSieve.card_primesUpTo_le,
    ``ShtarkiChebyshevPrimeSieve.log_centralBinom_eq_sum_primeFactors,
    ``ShtarkiChebyshevPrimeSieve.centralBinom_primeFactors_subset_primesUpTo,
    ``ShtarkiChebyshevPrimeSieve.log_centralBinom_le_sqrt_mul_log_add_chebyshevTheta,
    ``ShtarkiChebyshevPrimeSieve.chebyshev_theta_explicit_lower_bound,
    ``ShtarkiChebyshevPrimeSieve.two_thirds_le_log_two,
    ``ShtarkiChebyshevPrimeSieve.chebyshev_theta_linear_lower_bound,
    ``ShtarkiChebyshevPrimeSieve.chebyshevWindowBound,
    ``ShtarkiChebyshevPrimeSieve.chebyshevWindowBound_spec,
    ``ShtarkiChebyshevPrimeSieve.exists_chebyshevTheta_ge,
    ``ShtarkiChebyshevPrimeSieve.goodPrimeWindow,
    ``ShtarkiChebyshevPrimeSieve.mem_goodPrimeWindow,
    ``ShtarkiChebyshevPrimeSieve.goodPrimeWindow_prime_gt_not_dvd,
    ``ShtarkiChebyshevPrimeSieve.cutoff_prime_log_sum_le_chebyshevTheta,
    ``ShtarkiChebyshevPrimeSieve.chebyshevTheta_le_mul_log_succ,
    ``ShtarkiChebyshevPrimeSieve.cutoff_prime_log_sum_le_mul_log_succ,
    ``ShtarkiChebyshevPrimeSieve.bad_primesUpTo_subset_primeFactors,
    ``ShtarkiChebyshevPrimeSieve.sum_primeFactors_log_le_log,
    ``ShtarkiChebyshevPrimeSieve.bad_prime_log_sum_bounds,
    ``ShtarkiChebyshevPrimeSieve.goodPrimeWindow_log_sum_ge_chebyshevTheta_sub,
    ``ShtarkiChebyshevPrimeSieve.goodPrimeWindow_log_sum_lower_bound,
    ``ShtarkiChebyshevPrimeSieve.goodPrimeWindowHalfBound,
    ``ShtarkiChebyshevPrimeSieve.goodPrimeWindowBound,
    ``ShtarkiChebyshevPrimeSieve.goodPrimeWindowBound_spec,
    ``ShtarkiChebyshevPrimeSieve.exists_unconditional_good_prime_window,
    ``ShtarkiChebyshevPrimeSieve.exists_unconditional_good_prime_finset,
    ``ShtarkiChebyshevPrimeSieve.exists_prime_gt_not_dvd,
    ``ShtarkiChebyshevPrimeSieve.infinitely_many_good_primes
  ]
  let mut visited : NameSet := NameSet.empty
  let mut parent : Std.HashMap Name Name := {}
  let mut queue : Array Name := #[]
  for r in roots do
    if (env.find? r).isNone then
      throwError m!"TransitiveDAGAudit: missing root theorem {r}"
    if !visited.contains r then
      visited := visited.insert r
      queue := queue.push r
  let mut qIdx : Nat := 0
  let mut zornHits : Array (Name × List Name) := #[]
  let mut ultraHits : Array (Name × List Name) := #[]
  while qIdx < queue.size do
    let curr := queue[qIdx]!
    qIdx := qIdx + 1
    let lowerChars := curr.toString.toList.map charToLowerASCII
    if containsZorn lowerChars then
      let mut path : List Name := [curr]
      let mut pCurr := curr
      while parent.contains pCurr do
        let pNext := parent.getD pCurr Name.anonymous
        path := pNext :: path
        pCurr := pNext
      zornHits := zornHits.push (curr, path)
    if containsUltrafilter lowerChars then
      let mut path : List Name := [curr]
      let mut pCurr := curr
      while parent.contains pCurr do
        let pNext := parent.getD pCurr Name.anonymous
        path := pNext :: path
        pCurr := pNext
      ultraHits := ultraHits.push (curr, path)
    match env.find? curr with
    | none => throwError m!"TransitiveDAGAudit: missing kernel constant {curr}"
    | some info =>
        for dep in info.type.getUsedConstants do
          if !visited.contains dep then
            visited := visited.insert dep
            parent := parent.insert dep curr
            queue := queue.push dep
        let valDeps : Array Name := match info with
          | .thmInfo v => v.value.getUsedConstants
          | .defnInfo v => v.value.getUsedConstants
          | .opaqueInfo v => v.value.getUsedConstants
          | _ => #[]
        for dep in valDeps do
          if !visited.contains dep then
            visited := visited.insert dep
            parent := parent.insert dep curr
            queue := queue.push dep
  if !zornHits.isEmpty || !ultraHits.isEmpty then
    for (bad, path) in (zornHits ++ ultraHits).toList.take 10 do
      logInfo m!"FORBIDDEN HIT: {bad} via {path}"
    throwError m!"TransitiveDAGAudit FAILED: zornHits={zornHits.size}, ultraHits={ultraHits.size}"
  logInfo m!"TransitiveDAGAudit PASSED: {queue.size} transitive kernel constants audited across {roots.size} root declarations; 0 Zorn hits, 0 Ultrafilter hits."

end TransitiveDAGAudit
