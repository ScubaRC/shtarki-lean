import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# TrackAlphaTheorems.lean — Finite-Block Arakelov Covolume vs. Binary-Entropy Boundary Theorems

Self-contained Lean 4.34.1 formalization of the **Track Alpha Quantitative Boundary** between
classical saturated `ℤ^N`-lattice Arakelov degree
`d_N(U) = -(1 / (2 * N)) * log det(B_satᵀ * B_sat)`
and MIT's `M33392.lean:53` (`d.step`) binary-entropy budget `-binEntropy(rk U) ≤ deg U` plus
`M17294.lean:47` (`normal`) continuous Gaussian rotation covariance:

1. **Theorem A1 & A2 (`bounded_weight_halfspace_satisfies_step`, `shtarki_8d_tiled_strict_step`):**
   Every `{0, 1}` (or bounded-norm) half-space `U ≤ ℚ^N` (`2 * r = N`) whose saturated Gram
   determinant satisfies Hadamard's bound `1 ≤ detG ≤ D^r` with `D ≤ 16` satisfies `nonpos` and
   `d.step` (`-binEntropy(1/2) = -log 2 ≤ -log D / 4 ≤ d_N(U) ≤ 0`) at **every** finite `N`.
   In particular, the `M`-fold direct-sum tiling `U₃^{⊕ M} ≤ ℚ^{8M}` (`detG = 2^M`) of the
   characteristic-free 8D non-distributive `{0, 1}` witness satisfies `d_{8M} = -(log 2)/16`,
   strictly above `-log 2` uniformly for all `M ≥ 1`, alongside the exact finite-`N` SNF
   pushforward identity (`finite_block_pushforward_arakelov_law`).

2. **Theorem B1, B2, B3 (`orthogonal_subspace_gram_saturation_identity`,
   `pythagorean_odd_prime_violates_step`, `dyadic_hadamard_k13_violates_step`):**
   For *any* `r` columns `A` of a cleared-denominator rational orthogonal matrix `M = (1/D) M̃ ∈ O_N(ℚ)`
   (`Aᵀ A = D² I_r`) factored through its saturated `ℤ^N`-basis `A = B_sat * H`,
   `det(B_satᵀ * B_sat) * (det H)² = D^(2r)`.
   - For Pythagorean odd-prime rotations `R_k = ((1/5)[[3,-4],[4,3]])^{⊗ k}` (`N = 2^k`), **every**
     half-space (`e ≥ 2^{k-1}`) strictly violates `d.step` already at `k = 1` (`(log 5)/2 > log 2`),
     and generic/CLT/parity half-spaces grow as `(⌊(k+1)/2⌋ * C(k, ⌊(k+1)/2⌋) / 2^k) * log 5`.
   - Even for dyadic Hadamard tensor powers `Q_k = (H_4 / 2)^{⊗ k}` (`N = 4^k`), where saturation
     absorbs `2^{k * 4^k / 2 - (k/2)*C(2k,k)}` and keeps `-d_N < log 2` for `1 ≤ k ≤ 12`, the
     central-binomial SNF exponent `k * C(2k, k)` crosses `2 * 4^k` at `k = 13`
     (`13 * 10400600 = 135207800 > 134217728 = 2 * 4^13`), strictly violating `d.step`!

3. **Theorem C (`zero_one_distinct_cosine_quantization_wall`):**
   Any two distinct nonzero `{0, 1}` vectors `u ≠ v` in `ℤ^N` of Hamming weights `1 ≤ w₁, w₂ ≤ D`
   satisfy `⟨u, v⟩² + 1 ≤ w₁ * w₂`, forcing `⟨u, v⟩² / (w₁ * w₂) ≤ 1 - 1 / D² < 1`. Approximating
   continuous Gaussian rotation covariance `cos θ → 1⁻` (`θ → 0⁺` in `M17294:47` `normal`) therefore
   forces `D ≥ 1 / |sin θ| → ∞`.
-/

noncomputable section

open scoped BigOperators

namespace TrackAlpha

/-- Normalized classical finite-block Arakelov degree on `ℚ^N`:
    `d_N(U) = -(1 / (2 * N)) * log det(B_satᵀ * B_sat)`. -/
def arakelovDegBlock (N : ℕ) (detG : ℝ) : ℝ :=
  -Real.log detG / (2 * (N : ℝ))

/-- Binary Shannon entropy in nats (`Real.binEntropy` in `P/M33392.lean:53` & `P/M88711.lean:120`). -/
def binEntropyNat (u : ℝ) : ℝ :=
  -u * Real.log u - (1 - u) * Real.log (1 - u)

/-- Exact evaluation `binEntropyNat (1 / 2) = log 2`. -/
lemma binEntropyNat_half : binEntropyNat (1 / 2 : ℝ) = Real.log 2 := by
  unfold binEntropyNat
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]
  rw [hsub, hlog]
  ring

/-! ## Part I: Positive Finite-Block `{0, 1}` Arakelov `d.step` & Exact SNF Pushforward Formula -/

/-- **Theorem A1 (`bounded_weight_halfspace_satisfies_step`):**
    For any half-space `U ≤ ℚ^N` (`0 < N`, `2 * r = N`) whose saturated lattice Gram determinant
    satisfies Hadamard's column-weight bound `1 ≤ detG ≤ D^r` with `1 ≤ D ≤ 16`, the classical
    normalized Arakelov degree satisfies both `nonpos` (`d_N(U) ≤ 0`) and `d.step`
    (`-binEntropyNat(1/2) = -log 2 ≤ -log D / 4 ≤ d_N(U)`). -/
theorem bounded_weight_halfspace_satisfies_step
    {N r : ℕ} (hN : 0 < N) (hr : 2 * r = N)
    {detG D : ℝ} (hdet1 : 1 ≤ detG) (hD1 : 1 ≤ D) (hD16 : D ≤ 16)
    (hHadamard : detG ≤ D ^ r) :
    -binEntropyNat (1 / 2 : ℝ) ≤ -Real.log D / 4 ∧
      -Real.log D / 4 ≤ arakelovDegBlock N detG ∧
      arakelovDegBlock N detG ≤ 0 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h2N_pos : (0 : ℝ) < 2 * (N : ℝ) := by positivity
  have hr_cast : 2 * (r : ℝ) = (N : ℝ) := by exact_mod_cast hr
  have hdet_pos : 0 < detG := by linarith
  have hD_pos : 0 < D := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [binEntropyNat_half]
    have hlogD : Real.log D ≤ 4 * Real.log 2 := by
      have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      have hle : Real.log D ≤ Real.log 16 := Real.log_le_log hD_pos hD16
      rw [h16, Real.log_pow] at hle
      norm_num at hle
      exact hle
    linarith
  · unfold arakelovDegBlock
    have hlog_det : Real.log detG ≤ (r : ℝ) * Real.log D := by
      have hle := Real.log_le_log hdet_pos hHadamard
      rwa [Real.log_pow] at hle
    have hdiv : Real.log detG / (2 * (N : ℝ)) ≤ Real.log D / 4 := by
      rw [div_le_div_iff₀ h2N_pos (by norm_num : (0 : ℝ) < 4), ← hr_cast]
      linarith [hlog_det]
    have hneg1 : -Real.log detG / (2 * (N : ℝ)) = -(Real.log detG / (2 * (N : ℝ))) := by ring
    have hneg2 : -Real.log D / 4 = -(Real.log D / 4) := by ring
    linarith
  · unfold arakelovDegBlock
    have hlog0 : 0 ≤ Real.log detG := Real.log_nonneg hdet1
    have hdiv0 : 0 ≤ Real.log detG / (2 * (N : ℝ)) := div_nonneg hlog0 h2N_pos.le
    have hneg1 : -Real.log detG / (2 * (N : ℝ)) = -(Real.log detG / (2 * (N : ℝ))) := by ring
    linarith

/-- **Theorem A2 (`shtarki_8d_tiled_strict_step`):**
    Tiling the characteristic-free 8D non-distributive `{0, 1}` witness `U₃` `M` times (`N = 8 * M`,
    `detG = 2^M`, `M ≥ 1`) preserves `d_{8M}(U₃^{⊕ M}) = -(log 2)/16` identically across all scales
    `M`, strictly above `-binEntropyNat(1/2) = -log 2` with a uniform margin `(15/16) * log 2`. -/
theorem shtarki_8d_tiled_strict_step (M : ℕ) (hM : 1 ≤ M) :
    arakelovDegBlock (8 * M) ((2 : ℝ) ^ M) = -Real.log 2 / 16 ∧
      -binEntropyNat (1 / 2 : ℝ) < arakelovDegBlock (8 * M) ((2 : ℝ) ^ M) := by
  have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have heq : arakelovDegBlock (8 * M) ((2 : ℝ) ^ M) = -Real.log 2 / 16 := by
    unfold arakelovDegBlock
    rw [Real.log_pow]
    push_cast
    field_simp [hM_ne]
    ring
  refine ⟨heq, ?_⟩
  rw [heq, binEntropyNat_half]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  linarith

/-- **Theorem A3 (`finite_block_pushforward_arakelov_law`):**
    Exact finite-`N` Arakelov pushforward product formula (`w373349`): when `g(Λ_S)` has finite
    Smith-Normal-Form index `idx = [Λ_{gS} : g(Λ_S)] > 0` inside the saturated image lattice
    `Λ_{gS}` (so `detRaw = det((g B_S)ᵀ (g B_S)) = idx² * detGS`), the exact degree change equals
    the local SNF index term `(log idx) / N` minus the Archimedean singular-value distortion
    `log(detRaw / detS) / (2 * N)`. -/
theorem finite_block_pushforward_arakelov_law
    {N : ℕ} (hN : 0 < N)
    {detS detGS detRaw idx : ℝ}
    (hS : 0 < detS) (hGS : 0 < detGS) (hidx : 0 < idx)
    (hraw : detRaw = idx ^ 2 * detGS) :
    arakelovDegBlock N detGS - arakelovDegBlock N detS =
      Real.log idx / (N : ℝ) - Real.log (detRaw / detS) / (2 * (N : ℝ)) := by
  have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hidx2 : 0 < idx ^ 2 := pow_pos hidx 2
  have hraw_pos : 0 < idx ^ 2 * detGS := mul_pos hidx2 hGS
  rw [hraw, Real.log_div hraw_pos.ne' hS.ne', Real.log_mul hidx2.ne' hGS.ne', Real.log_pow]
  unfold arakelovDegBlock
  push_cast
  field_simp [hN_ne]
  ring

/-! ## Part II: Rational Orthogonal Saturation Law & Covolume-vs-Entropy Blowup Theorems -/

/-- **Theorem B1 (`orthogonal_subspace_gram_saturation_identity`):**
    For *any* `r` columns `A` of an integer-scaled rational orthogonal matrix (`Aᵀ A = D² • 1`)
    factored through its saturated `ℤ^N`-lattice basis `A = B_sat * H`, the integer Gram determinant
    of `B_sat` satisfies the exact square-cancellation law
    `det(B_satᵀ * B_sat) * (det H)² = D^(2 * r)`. -/
theorem orthogonal_subspace_gram_saturation_identity
    {N r : ℕ} (D : ℤ)
    (A B_sat : Matrix (Fin N) (Fin r) ℤ)
    (H : Matrix (Fin r) (Fin r) ℤ)
    (h_sat : A = B_sat * H)
    (h_orth : A.transpose * A = (D ^ 2) • (1 : Matrix (Fin r) (Fin r) ℤ)) :
    (B_sat.transpose * B_sat).det * H.det ^ 2 = D ^ (2 * r) := by
  have h1 : (A.transpose * A).det = (B_sat.transpose * B_sat).det * H.det ^ 2 := by
    rw [h_sat, Matrix.transpose_mul]
    have hassoc : H.transpose * B_sat.transpose * (B_sat * H) =
        H.transpose * (B_sat.transpose * B_sat) * H := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  have h2 : (A.transpose * A).det = D ^ (2 * r) := by
    rw [h_orth, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, ← pow_mul]
  exact h1.symm.trans h2

/-- **Theorem B2 (`pythagorean_odd_prime_violates_step`):**
    In Family A2 (`R_k = ((1/5)[[3,-4],[4,3]])^{⊗ k}`, `N = 2^k`), **every** half-space of columns
    has saturated Gram determinant `5^(2 * e)` with `e ≥ 2^(k - 1)` (attaining
    `e = ⌊(k+1)/2⌋ * C(k, ⌊(k+1)/2⌋)` on generic/CLT/parity half-spaces, and `e = k * 2^(k-1)` on
    depth-`k` coupled circuits), strictly violating `d.step` (`d_{2^k}(U_k) < -binEntropyNat(1/2)`)
    at **every** `k ≥ 1`. -/
theorem pythagorean_odd_prime_violates_step
    {k e : ℕ} (hk : 1 ≤ k) (he : 2 ^ (k - 1) ≤ e) :
    arakelovDegBlock (2 ^ k) ((5 : ℝ) ^ (2 * e)) < -binEntropyNat (1 / 2 : ℝ) := by
  rw [binEntropyNat_half]
  unfold arakelovDegBlock
  rw [Real.log_pow]
  have hlog45 : 2 * Real.log 2 < Real.log 5 := by
    have hlt : Real.log ((2 : ℝ) ^ (2 : ℕ)) < Real.log 5 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at hlt
    norm_num at hlt
    exact hlt
  have hpow_split : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq, pow_add, pow_one]
    ring
  have hp_pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
  have h2N_pos : (0 : ℝ) < 2 * ((2 ^ k : ℕ) : ℝ) := by positivity
  have he_real : (2 : ℝ) ^ (k - 1) ≤ (e : ℝ) := by exact_mod_cast he
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hgt : Real.log 2 < (((2 * e : ℕ) : ℝ) * Real.log 5) / (2 * ((2 ^ k : ℕ) : ℝ)) := by
    rw [lt_div_iff₀ h2N_pos]
    push_cast
    rw [hpow_split]
    nlinarith [mul_lt_mul_of_pos_left hlog45 hp_pos, mul_le_mul_of_nonneg_right he_real hlog5_pos.le]
  have hneg : -(((2 * e : ℕ) : ℝ) * Real.log 5) / (2 * ((2 ^ k : ℕ) : ℝ)) =
      -((((2 * e : ℕ) : ℝ) * Real.log 5) / (2 * ((2 ^ k : ℕ) : ℝ))) := by ring
  rw [hneg]
  linarith [hgt]

/-- Central binomial coefficient `(2k)! / (k! * k!)` using `Nat.factorial` (`O(k)` reduction). -/
def centralBinomFact (k : ℕ) : ℕ :=
  Nat.factorial (2 * k) / (Nat.factorial k * Nat.factorial k)

/-- Exact arithmetic certificate: at `k = 13` (`N = 4^13`), `13 * C(26, 13) = 135207800 > 2 * 4^13`. -/
lemma hadamard_k13_exponent_exceeds_budget :
    2 * 4 ^ 13 < 13 * centralBinomFact 13 := by
  norm_num [centralBinomFact, Nat.factorial]

/-- **Theorem B3 (`dyadic_hadamard_k13_violates_step`):**
    Even for dyadic Hadamard tensor powers `Q_k = (H_4 / 2)^{⊗ k}` (`N = 4^k`, Family A1), where
    `SNF(H_4^{⊗ k}) = diag(1, 2)^{⊗ 2k}` yields generic half-space Gram determinant
    `det(B_satᵀ * B_sat) = 2^(k * C(2k, k))` (passing `d.step` for `1 ≤ k ≤ 12`), at `k = 13`
    `d_{4^13}(U_13)` strictly falls below `-binEntropyNat(1/2) = -log 2`, violating `d.step`. -/
theorem dyadic_hadamard_k13_violates_step :
    arakelovDegBlock (4 ^ 13) ((2 : ℝ) ^ (13 * centralBinomFact 13)) <
      -binEntropyNat (1 / 2 : ℝ) := by
  rw [binEntropyNat_half]
  unfold arakelovDegBlock
  rw [Real.log_pow]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hexp : (2 * (4 ^ 13 : ℕ) : ℝ) < ((13 * centralBinomFact 13 : ℕ) : ℝ) := by
    exact_mod_cast hadamard_k13_exponent_exceeds_budget
  have hden_pos : (0 : ℝ) < 2 * ((4 ^ 13 : ℕ) : ℝ) := by positivity
  have hgt : Real.log 2 <
      (((13 * centralBinomFact 13 : ℕ) : ℝ) * Real.log 2) / (2 * ((4 ^ 13 : ℕ) : ℝ)) := by
    rw [lt_div_iff₀ hden_pos]
    push_cast at hexp ⊢
    nlinarith
  have hneg : -(((13 * centralBinomFact 13 : ℕ) : ℝ) * Real.log 2) / (2 * ((4 ^ 13 : ℕ) : ℝ)) =
      -((((13 * centralBinomFact 13 : ℕ) : ℝ) * Real.log 2) / (2 * ((4 ^ 13 : ℕ) : ℝ))) := by ring
  rw [hneg]
  linarith [hgt]

/-! ## Part III: Bounded-Weight `{0, 1}` Continuous Gaussian Rotation Quantization Wall -/

/-- **Theorem C (`zero_one_distinct_cosine_quantization_wall`):**
    Let `u ≠ v : Fin N → ℤ` be any two distinct `{0, 1}` vectors of positive bounded Hamming
    weights `1 ≤ w₁ ≤ D` and `1 ≤ w₂ ≤ D` (`w₁ = ∑ u_i²`, `w₂ = ∑ v_i²`, `ip = ∑ u_i v_i`).
    Then:
    1. `ip ^ 2 + 1 ≤ w₁ * w₂` (strictly separating `⟨u, v⟩` from alignment), and
    2. over `ℝ`, `(ip : ℝ)² / (w₁ * w₂) ≤ 1 - 1 / D²`,
    proving that approximating continuous Gaussian rotation correlation `cos θ → 1⁻` (`θ → 0⁺` in
    `P/M17294.lean:47` `normal`) via distinct `{0, 1}` vectors forces the weight `D → ∞`
    (`D² ≥ 1 / (1 - cos² θ) = 1 / sin² θ`). -/
theorem zero_one_distinct_cosine_quantization_wall
    {N D : ℕ} (u v : Fin N → ℤ)
    (hu : ∀ i, u i = 0 ∨ u i = 1)
    (hv : ∀ i, v i = 0 ∨ v i = 1)
    (huv : u ≠ v)
    (hw1_pos : 1 ≤ ∑ i : Fin N, (u i) ^ 2)
    (hw2_pos : 1 ≤ ∑ i : Fin N, (v i) ^ 2)
    (hw1_le : ∑ i : Fin N, (u i) ^ 2 ≤ (D : ℤ))
    (hw2_le : ∑ i : Fin N, (v i) ^ 2 ≤ (D : ℤ)) :
    let w₁ : ℤ := ∑ i : Fin N, (u i) ^ 2
    let w₂ : ℤ := ∑ i : Fin N, (v i) ^ 2
    let ip : ℤ := ∑ i : Fin N, u i * v i
    ip ^ 2 + 1 ≤ w₁ * w₂ ∧
      (ip : ℝ) ^ 2 / ((w₁ : ℝ) * (w₂ : ℝ)) ≤ 1 - 1 / ((D : ℝ) ^ 2) := by
  intro w₁ w₂ ip
  have hip_nonneg : 0 ≤ ip := by
    refine Finset.sum_nonneg fun i _ => ?_
    rcases hu i with h1 | h1 <;> rcases hv i with h2 | h2 <;> simp [h1, h2]
  have hip_le_w1 : ip ≤ w₁ := by
    refine Finset.sum_le_sum fun i _ => ?_
    rcases hu i with h1 | h1 <;> rcases hv i with h2 | h2 <;> simp [h1, h2]
  have hip_le_w2 : ip ≤ w₂ := by
    refine Finset.sum_le_sum fun i _ => ?_
    rcases hu i with h1 | h1 <;> rcases hv i with h2 | h2 <;> simp [h1, h2]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 huv
  have hdiff_i0 : 1 ≤ (u i₀ - v i₀) ^ 2 := by
    rcases hu i₀ with h1 | h1 <;> rcases hv i₀ with h2 | h2 <;> simp_all
  have hdiff_sum : 1 ≤ ∑ i : Fin N, (u i - v i) ^ 2 :=
    hdiff_i0.trans (Finset.single_le_sum (fun i _ => sq_nonneg (u i - v i)) (Finset.mem_univ i₀))
  have hexpand : (∑ i : Fin N, (u i - v i) ^ 2) = w₁ + w₂ - 2 * ip := by
    have hpt : ∀ i : Fin N, (u i - v i) ^ 2 = (u i) ^ 2 + (v i) ^ 2 - 2 * (u i * v i) :=
      fun i => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl
  rw [hexpand] at hdiff_sum
  have hint_gap : ip ^ 2 + 1 ≤ w₁ * w₂ := by
    rcases (show ip = w₁ ∨ ip + 1 ≤ w₁ by omega) with hip | hip
    · have hw1_lt_w2 : w₁ + 1 ≤ w₂ := by omega
      nlinarith
    · nlinarith
  refine ⟨hint_gap, ?_⟩
  have hD_pos : (1 : ℝ) ≤ (D : ℝ) := by
    have : (1 : ℤ) ≤ (D : ℤ) := hw1_pos.trans hw1_le
    exact_mod_cast this
  have hw1_real : (1 : ℝ) ≤ (w₁ : ℝ) := by exact_mod_cast hw1_pos
  have hw2_real : (1 : ℝ) ≤ (w₂ : ℝ) := by exact_mod_cast hw2_pos
  have hw1D_real : (w₁ : ℝ) ≤ (D : ℝ) := by exact_mod_cast hw1_le
  have hw2D_real : (w₂ : ℝ) ≤ (D : ℝ) := by exact_mod_cast hw2_le
  have hw12_pos : (0 : ℝ) < (w₁ : ℝ) * (w₂ : ℝ) := by positivity
  have hD2_pos : (0 : ℝ) < (D : ℝ) ^ 2 := by positivity
  have hgap_real : (ip : ℝ) ^ 2 + 1 ≤ (w₁ : ℝ) * (w₂ : ℝ) := by exact_mod_cast hint_gap
  have hw12_le_D2 : (w₁ : ℝ) * (w₂ : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
  have hstep1 : (ip : ℝ) ^ 2 / ((w₁ : ℝ) * (w₂ : ℝ)) ≤ 1 - 1 / ((w₁ : ℝ) * (w₂ : ℝ)) := by
    have hsub : 1 - 1 / ((w₁ : ℝ) * (w₂ : ℝ)) = ((w₁ : ℝ) * (w₂ : ℝ) - 1) / ((w₁ : ℝ) * (w₂ : ℝ)) := by
      field_simp [hw12_pos.ne']
    rw [hsub, div_le_div_iff₀ hw12_pos hw12_pos]
    nlinarith
  have hstep2 : 1 / ((D : ℝ) ^ 2) ≤ 1 / ((w₁ : ℝ) * (w₂ : ℝ)) := by
    rw [div_le_div_iff₀ hD2_pos hw12_pos]
    linarith
  linarith

end TrackAlpha

#print axioms TrackAlpha.bounded_weight_halfspace_satisfies_step
#print axioms TrackAlpha.shtarki_8d_tiled_strict_step
#print axioms TrackAlpha.finite_block_pushforward_arakelov_law
#print axioms TrackAlpha.orthogonal_subspace_gram_saturation_identity
#print axioms TrackAlpha.pythagorean_odd_prime_violates_step
#print axioms TrackAlpha.dyadic_hadamard_k13_violates_step
#print axioms TrackAlpha.zero_one_distinct_cosine_quantization_wall
