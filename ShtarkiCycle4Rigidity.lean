import Mathlib

/-!
# Shtarki Formalization — Mark IX Task 1 (`Cycle_4` Rigidity & Ultrafilter-Free Cone Separation)

Clean-room Lean 4.34.1 formalization of Boxes 1 → 3 for Group ZULU's Shtarki campaign:
- **`C4_1`**: Exact clean-room `P/M32970` `Cycle_4` target, `SplitCycleTerm N` 4-cycle sign-table
  contractions, `mod ℤ` phase approximation `ApproxCycle4ModZ`, integer phase shifts, dyadic
  doubling/scaling (`P/M32970.w746401.w765033`), and the odd-dyadic reduction from `θ = 1/2` to
  every `(2k + 1) / 2^(r + 1)` (`P/M32970.w856709 → w026558`).
- **`C4_2`**: Constructive dual-cut matrix-rank / kernel-orthogonality rigidity of `Cycle_4`
  (proving unconditional real `Z = 0` exponential lower bounds `2^N ≤ J` across both single-cut
  regimes AND `2^(N - 1) ≤ R₁ + R₂` / `2^(N - 1) ≤ J` across simultaneous mixed vertical +
  horizontal twisted cuts, using elementary `Nat`-inductive Gaussian elimination with zero
  `Module.finrank` / `Cardinal` / Zorn dependencies), together with clean-room `mod ℤ` wrap-around
  invariants and reduction lemmas from MIT's `P/M17755.w380695`, `P/M22577.v891008`, and
  `P/M64017.w162778`.
- **`C4_3`**: Multiplicative bit-split tensoring `SplitCycleTerm N₁ → SplitCycleTerm N₂ →
  SplitCycleTerm (N₁ + N₂)`, exact sharpness (`J = 2^N` strict-`±1` decomposition of `Cycle_4(N)`
  with `Z = 0, acc = 0`), remainder padding `n = l * L + r`, and the clean-room contrapositive of
  `P/M84683.w404808`.
- **Referee Scope Boundary (Unconditional Internal Theorems vs. External MIT `hExpLB` Closure):**
  1. *Unconditionally proved inside this module:* All real (`Z = 0`) exponential lower bounds
     (`2^N ≤ J` single-cut, `2^(N - 1) ≤ R₁ + R₂` twisted mixed-cut, `2^(N - 1) ≤ J` mixed
     bipartite `p_j ∈ {0, N}`), `J = 2^N` strict-`±1` sharpness, bounded-`L^∞` forced `Z = 0`,
     the `h_j = 0` parity obstruction at `θ = 1/2`, and the algebraic `mod ℤ` phase-reduction,
     tensor-power `2^A` wrap-absorption, dyadic-window level-splitting, and block-amplification
     engines (`P/M32970`, `P/M17755.w380695`, `P/M22577.v891008`, `P/M64017.w162778`,
     `P/M84683.w404808`).
  2. *External MIT closure (`hExpLB` hypothesis of `block_tensor_noncompression_of_exp_lower_bound`):*
     Discharging `w026558` unconditionally for arbitrary unbounded `Z(x) ∈ ℤ` and unrestricted
     intermediate splits `0 < p_j < N` in MIT's archive additionally invokes the rotated-2D-grid
     embedding and `𝔽_2^k`-expander dyadic-window collision contradiction (`P/M37296` + `P/M22157`
     + `P/M89301` → `P/M91195.w423685`), which plugs directly into `hExpLB`.
- **`C4_4`**: Completely constructive / sequential-compactness (**zero `Ultrafilter`, zero Zorn**,
  machine-certified across the entire transitive Lean/Mathlib proof DAG in `TransitiveDAGAudit`)
  1D Bolzano–Weierstrass bisection, Cantor diagonalization, sequential Strassen-cone limit
  extraction (replacing `Q/M19235.Cone.v054060`), `Nat`-inductive Riesz/Hahn–Banach cone
  separation on countably generated spaces (replacing `P/M00329` / `P/M51174`), and explicit
  4-point `C_4` metric separation above all split-cycle edge loads.
-/

namespace ShtarkiCycle4Rigidity

open Finset Filter Topology

/-!
## Section `C4_1`: Clean-Room `P/M32970` `Cycle_4` Phase-Approx & Dyadic Odd-Denominator Reduction
-/
section C4_1

/-- Integer-valued `Cycle_4` diagonal indicator on `Fin 4 → Fin (2 ^ N)` (clean-room `M32970.w747749`). -/
def cycle4TargetInt (N : ℕ) (x : Fin 4 → Fin (2 ^ N)) : ℤ :=
  if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

/-- Real-valued `Cycle_4` target matching opposite legs `0 ↔ 2` and `1 ↔ 3`. -/
def cycle4Target (N : ℕ) (x : Fin 4 → Fin (2 ^ N)) : ℝ :=
  if x 0 = x 2 ∧ x 1 = x 3 then 1 else 0

theorem cycle4Target_eq_intCast (N : ℕ) (x : Fin 4 → Fin (2 ^ N)) :
    cycle4Target N x = (cycle4TargetInt N x : ℝ) := by
  unfold cycle4Target cycle4TargetInt
  split_ifs <;> simp

theorem cycle4Target_nonneg (N : ℕ) (x : Fin 4 → Fin (2 ^ N)) :
    0 ≤ cycle4Target N x := by
  unfold cycle4Target
  split_ifs <;> norm_num

theorem cycle4Target_le_one (N : ℕ) (x : Fin 4 → Fin (2 ^ N)) :
    cycle4Target N x ≤ 1 := by
  unfold cycle4Target
  split_ifs <;> norm_num

theorem abs_cycle4Target_le_one (N : ℕ) (x : Fin 4 → Fin (2 ^ N)) :
    |cycle4Target N x| ≤ 1 := by
  rw [abs_of_nonneg (cycle4Target_nonneg N x)]
  exact cycle4Target_le_one N x

/-- Rank-1 split-leg sign-table 4-cycle contraction (clean-room `P/M32970.w737099`).
    `SignType` (`{-1, 0, +1}`) matches `P/M32970.w737099` bit-for-bit; strict `±1` tables are
    tracked by `SplitCycleTerm.IsPmOne`, and every lower bound proved for `SplitCycleTerm`
    holds a fortiori for strict `±1` tables. -/
structure SplitCycleTerm (N : ℕ) where
  p : ℕ
  hp : p ≤ N
  h : ℕ
  t0 : Fin (2 ^ N) → Fin (2 ^ p) → Fin (2 ^ (N - p)) → SignType
  t1 : Fin (2 ^ N) → Fin (2 ^ p) → Fin (2 ^ (N - p)) → SignType
  t2 : Fin (2 ^ N) → Fin (2 ^ p) → Fin (2 ^ (N - p)) → SignType
  t3 : Fin (2 ^ N) → Fin (2 ^ p) → Fin (2 ^ (N - p)) → SignType

/-- Indexed table view `Fin 4 → ... → SignType` matching `P/M32970.w737099.table`. -/
def SplitCycleTerm.table {N : ℕ} (t : SplitCycleTerm N) :
    Fin 4 → Fin (2 ^ N) → Fin (2 ^ t.p) → Fin (2 ^ (N - t.p)) → SignType
  | 0 => t.t0
  | 1 => t.t1
  | 2 => t.t2
  | 3 => t.t3

/-- Predicate witnessing that all four tables take strict `±1` values (`≠ 0`). -/
def SplitCycleTerm.IsPmOne {N : ℕ} (t : SplitCycleTerm N) : Prop :=
  (∀ x a c, t.t0 x a c ≠ 0) ∧
  (∀ x a d, t.t1 x a d ≠ 0) ∧
  (∀ x b d, t.t2 x b d ≠ 0) ∧
  (∀ x b c, t.t3 x b c ≠ 0)

/-- Zero `SplitCycleTerm` used for padding and dyadic wrap-around absorption. -/
def SplitCycleTerm.zero (N : ℕ) : SplitCycleTerm N where
  p := 0
  hp := Nat.zero_le N
  h := 0
  t0 := fun _ _ _ => 0
  t1 := fun _ _ _ => 0
  t2 := fun _ _ _ => 0
  t3 := fun _ _ _ => 0

/-- Unscaled integer 4-cycle contraction numerator of a `SplitCycleTerm`. -/
def SplitCycleTerm.intSum {N : ℕ} (t : SplitCycleTerm N) (x : Fin 4 → Fin (2 ^ N)) : ℤ :=
  ∑ a : Fin (2 ^ t.p), ∑ b : Fin (2 ^ t.p), ∑ c : Fin (2 ^ (N - t.p)), ∑ d : Fin (2 ^ (N - t.p)),
    (t.t0 (x 0) a c : ℤ) * (t.t1 (x 1) a d : ℤ) *
      (t.t2 (x 2) b d : ℤ) * (t.t3 (x 3) b c : ℤ)

/-- Real evaluation `eval` of a `SplitCycleTerm` (clean-room `P/M32970.w737099.v080867`). -/
noncomputable def SplitCycleTerm.eval {N : ℕ} (t : SplitCycleTerm N)
    (x : Fin 4 → Fin (2 ^ N)) : ℝ :=
  (∑ a : Fin (2 ^ t.p), ∑ b : Fin (2 ^ t.p), ∑ c : Fin (2 ^ (N - t.p)), ∑ d : Fin (2 ^ (N - t.p)),
    (t.t0 (x 0) a c : ℝ) * (t.t1 (x 1) a d : ℝ) *
      (t.t2 (x 2) b d : ℝ) * (t.t3 (x 3) b c : ℝ)) / (2 : ℝ) ^ t.h

theorem SplitCycleTerm.eval_eq_intSum_div {N : ℕ} (t : SplitCycleTerm N)
    (x : Fin 4 → Fin (2 ^ N)) :
    t.eval x = (t.intSum x : ℝ) / (2 : ℝ) ^ t.h := by
  simp [SplitCycleTerm.eval, SplitCycleTerm.intSum, SignType.intCast_cast]

@[simp]
theorem SplitCycleTerm.eval_zero (N : ℕ) (x : Fin 4 → Fin (2 ^ N)) :
    (SplitCycleTerm.zero N).eval x = 0 := by
  simp [SplitCycleTerm.eval, SplitCycleTerm.zero]

/-- Pointwise `mod ℤ` approximation of `θ * cycle4Target N` by `J` split-cycle terms
    within `L^∞` error `acc` (clean-room `P/M32970.w746401`). -/
def ApproxCycle4ModZ (N J : ℕ) (θ acc : ℝ) : Prop :=
  ∃ (t : Fin J → SplitCycleTerm N) (Z : (Fin 4 → Fin (2 ^ N)) → ℤ), ∀ x,
    |θ * cycle4Target N x - ∑ j, (t j).eval x - (Z x : ℝ)| ≤ acc

/-- Real (`Z = 0`) pointwise approximation of `θ * cycle4Target N` by `J` split-cycle terms. -/
def ApproxCycle4Real (N J : ℕ) (θ acc : ℝ) : Prop :=
  ∃ t : Fin J → SplitCycleTerm N, ∀ x,
    |θ * cycle4Target N x - ∑ j, (t j).eval x| ≤ acc

theorem ApproxCycle4Real.toModZ {N J : ℕ} {θ acc : ℝ} (H : ApproxCycle4Real N J θ acc) :
    ApproxCycle4ModZ N J θ acc := by
  obtain ⟨t, ht⟩ := H
  exact ⟨t, fun _ => 0, fun x => by simpa using ht x⟩

theorem ApproxCycle4ModZ.mono {N J : ℕ} {θ acc acc' : ℝ} (h : acc ≤ acc')
    (H : ApproxCycle4ModZ N J θ acc) : ApproxCycle4ModZ N J θ acc' := by
  obtain ⟨t, Z, hZ⟩ := H
  exact ⟨t, Z, fun x => (hZ x).trans h⟩

theorem ApproxCycle4ModZ.mono_J {N J J' : ℕ} {θ acc : ℝ} (hJ : J ≤ J')
    (H : ApproxCycle4ModZ N J θ acc) : ApproxCycle4ModZ N J' θ acc := by
  obtain ⟨t, Z, hZ⟩ := H
  let t' : Fin J' → SplitCycleTerm N := fun j =>
    if hj : j.1 < J then t ⟨j.1, hj⟩ else SplitCycleTerm.zero N
  refine ⟨t', Z, fun x => ?_⟩
  let emb : Fin J ↪ Fin J' := Fin.castLEEmb hJ
  have hsum : ∑ j : Fin J', (t' j).eval x = ∑ j : Fin J, (t j).eval x := by
    calc ∑ j : Fin J', (t' j).eval x
        = ∑ j ∈ univ.map emb, (t' j).eval x := by
          refine (Finset.sum_subset (subset_univ _) fun j _ hjnot => ?_).symm
          have hge : ¬ j.1 < J := fun hlt =>
            hjnot (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, mem_univ _, Fin.ext rfl⟩)
          simp [t', hge]
      _ = ∑ j : Fin J, (t' (emb j)).eval x := Finset.sum_map univ emb (fun j => (t' j).eval x)
      _ = ∑ j : Fin J, (t j).eval x := Finset.sum_congr rfl fun j _ => by simp [t', emb, j.isLt]
  rw [hsum]
  exact hZ x

/-- Additive closure of `ApproxCycle4ModZ`: concatenating `J₁` and `J₂` terms adds phases
    and accuracies `(J₁ + J₂, θ₁ + θ₂, acc₁ + acc₂)`. -/
theorem ApproxCycle4ModZ.add {N J₁ J₂ : ℕ} {θ₁ θ₂ acc₁ acc₂ : ℝ}
    (H₁ : ApproxCycle4ModZ N J₁ θ₁ acc₁) (H₂ : ApproxCycle4ModZ N J₂ θ₂ acc₂) :
    ApproxCycle4ModZ N (J₁ + J₂) (θ₁ + θ₂) (acc₁ + acc₂) := by
  obtain ⟨t₁, Z₁, h₁⟩ := H₁
  obtain ⟨t₂, Z₂, h₂⟩ := H₂
  let t : Fin (J₁ + J₂) → SplitCycleTerm N :=
    Fin.addCases (motive := fun _ => SplitCycleTerm N) t₁ t₂
  refine ⟨t, fun x => Z₁ x + Z₂ x, fun x => ?_⟩
  have hsum : ∑ j : Fin (J₁ + J₂), (t j).eval x =
      (∑ j : Fin J₁, (t₁ j).eval x) + ∑ j : Fin J₂, (t₂ j).eval x := by
    rw [Fin.sum_univ_add]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by simp [t]
    · exact Finset.sum_congr rfl fun j _ => by simp [t]
  have heq : (θ₁ + θ₂) * cycle4Target N x -
        ∑ j : Fin (J₁ + J₂), (t j).eval x - ((Z₁ x + Z₂ x : ℤ) : ℝ) =
      (θ₁ * cycle4Target N x - ∑ j, (t₁ j).eval x - (Z₁ x : ℝ)) +
        (θ₂ * cycle4Target N x - ∑ j, (t₂ j).eval x - (Z₂ x : ℝ)) := by
    rw [hsum]
    push_cast
    ring
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add (h₁ x) (h₂ x))

/-- Shifting `θ` by any integer `k : ℤ` preserves `J` and `acc` by absorbing `k * cycle4TargetInt`
    directly into `Z(x)` (`cycle4Target N x ∈ {0, 1} ⊆ ℤ`). -/
theorem ApproxCycle4ModZ.int_shift {N J : ℕ} {θ acc : ℝ} (k : ℤ)
    (H : ApproxCycle4ModZ N J θ acc) : ApproxCycle4ModZ N J (θ + (k : ℝ)) acc := by
  obtain ⟨t, Z, hZ⟩ := H
  refine ⟨t, fun x => Z x + k * cycle4TargetInt N x, fun x => ?_⟩
  have heq : (θ + (k : ℝ)) * cycle4Target N x - ∑ j, (t j).eval x -
        ((Z x + k * cycle4TargetInt N x : ℤ) : ℝ) =
      θ * cycle4Target N x - ∑ j, (t j).eval x - (Z x : ℝ) := by
    rw [cycle4Target_eq_intCast]
    push_cast
    ring
  rw [heq]
  exact hZ x

/-- Clean-room `P/M32970.w746401.w765033`: scaling phase and error by `2 ^ r` preserves `J`
    with zero term-count blowup by absorbing terms with `h < r` into `Z(x)`. -/
theorem ApproxCycle4ModZ.dyadic_scale_exact {N J : ℕ} {θ acc : ℝ} (r : ℕ)
    (H : ApproxCycle4ModZ N J θ acc) :
    ApproxCycle4ModZ N J ((2 : ℝ) ^ r * θ) ((2 : ℝ) ^ r * acc) := by
  classical
  obtain ⟨t, Z, hZ⟩ := H
  let t' : Fin J → SplitCycleTerm N := fun j =>
    if r ≤ (t j).h then { t j with h := (t j).h - r }
    else { t j with
      t0 := fun _ _ _ => 0
      t1 := fun _ _ _ => 0
      t2 := fun _ _ _ => 0
      t3 := fun _ _ _ => 0 }
  let W : Fin J → (Fin 4 → Fin (2 ^ N)) → ℤ := fun j x =>
    if r ≤ (t j).h then 0 else (t j).intSum x * (2 : ℤ) ^ (r - (t j).h)
  have hkey : ∀ j x, (t' j).eval x + (W j x : ℝ) = (2 : ℝ) ^ r * (t j).eval x := by
    intro j x
    by_cases hr : r ≤ (t j).h
    · simp only [t', W, hr, ↓reduceIte, Int.cast_zero, add_zero]
      rw [SplitCycleTerm.eval_eq_intSum_div, SplitCycleTerm.eval_eq_intSum_div]
      change ((t j).intSum x : ℝ) / (2 : ℝ) ^ ((t j).h - r) =
        (2 : ℝ) ^ r * (((t j).intSum x : ℝ) / (2 : ℝ) ^ (t j).h)
      have hpow : (2 : ℝ) ^ (t j).h = (2 : ℝ) ^ ((t j).h - r) * (2 : ℝ) ^ r := by
        rw [← pow_add, Nat.sub_add_cancel hr]
      rw [hpow]
      field_simp
    · simp only [t', W, hr, ↓reduceIte]
      have hev0 : ({ t j with
          t0 := fun _ _ _ => 0, t1 := fun _ _ _ => 0,
          t2 := fun _ _ _ => 0, t3 := fun _ _ _ => 0 } : SplitCycleTerm N).eval x = 0 := by
        simp [SplitCycleTerm.eval]
      rw [hev0, zero_add]
      push_cast
      rw [SplitCycleTerm.eval_eq_intSum_div]
      have hpow : (2 : ℝ) ^ r = (2 : ℝ) ^ (r - (t j).h) * (2 : ℝ) ^ (t j).h := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hpow]
      field_simp
  refine ⟨t', fun x => (2 : ℤ) ^ r * Z x + ∑ j, W j x, fun x => ?_⟩
  have hsum : (∑ j, (t' j).eval x) + ∑ j, (W j x : ℝ) =
      (2 : ℝ) ^ r * ∑ j, (t j).eval x := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hkey j x
  have heq : (2 : ℝ) ^ r * θ * cycle4Target N x - ∑ j, (t' j).eval x -
        (((2 : ℤ) ^ r * Z x + ∑ j, W j x : ℤ) : ℝ) =
      (2 : ℝ) ^ r * (θ * cycle4Target N x - ∑ j, (t j).eval x - (Z x : ℝ)) := by
    push_cast
    linear_combination (-1 : ℝ) * hsum
  rw [heq, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left (hZ x) (by positivity)

/-- Dyadic phase doubling `(J, θ, acc) → (2 * J, 2 * θ, 2 * acc)` via `ApproxCycle4ModZ.add`
    (valid even without using `0 ∈ SignType`). -/
theorem ApproxCycle4ModZ.dyadic_double {N J : ℕ} {θ acc : ℝ}
    (H : ApproxCycle4ModZ N J θ acc) :
    ApproxCycle4ModZ N (2 * J) (2 * θ) (2 * acc) := by
  have h2 := H.add H
  simpa [two_mul] using h2

/-- Iterated dyadic phase scaling `(J, θ, acc) → (2 ^ r * J, 2 ^ r * θ, 2 ^ r * acc)`. -/
theorem ApproxCycle4ModZ.dyadic_pow {N J : ℕ} {θ acc : ℝ} (r : ℕ)
    (H : ApproxCycle4ModZ N J θ acc) :
    ApproxCycle4ModZ N (2 ^ r * J) ((2 : ℝ) ^ r * θ) ((2 : ℝ) ^ r * acc) := by
  induction r with
  | zero => simpa using H
  | succ r ih =>
    have hd := ih.dyadic_double
    have hJ : 2 * (2 ^ r * J) = 2 ^ (r + 1) * J := by ring
    have hθ : 2 * ((2 : ℝ) ^ r * θ) = (2 : ℝ) ^ (r + 1) * θ := by ring
    have hacc : 2 * ((2 : ℝ) ^ r * acc) = (2 : ℝ) ^ (r + 1) * acc := by ring
    rwa [hJ, hθ, hacc] at hd

/-- Forward odd-dyadic reduction to `θ = 1 / 2` with **zero `J` loss**:
    any `mod ℤ` approximation at phase `(2k + 1) / 2^(r + 1)` immediately induces a `mod ℤ`
    approximation at phase `1 / 2` with the exact same `J` and error `2 ^ r * acc`. -/
theorem ApproxCycle4ModZ.to_half_of_odd_dyadic {N J : ℕ} {acc : ℝ} (k : ℤ) (r : ℕ)
    (H : ApproxCycle4ModZ N J ((2 * (k : ℝ) + 1) / (2 : ℝ) ^ (r + 1)) acc) :
    ApproxCycle4ModZ N J (1 / 2) ((2 : ℝ) ^ r * acc) := by
  have hscale := H.dyadic_scale_exact r
  have hphase : (2 : ℝ) ^ r * ((2 * (k : ℝ) + 1) / (2 : ℝ) ^ (r + 1)) =
      (1 / 2 : ℝ) + (k : ℝ) := by
    rw [pow_succ]
    field_simp
    ring
  rw [hphase] at hscale
  have hshift := hscale.int_shift (-k)
  simpa using hshift

/-- Forward odd-dyadic reduction to `θ = 1 / 2` using only `dyadic_pow` + `int_shift`
    (multiplying term count by `2 ^ r`). -/
theorem ApproxCycle4ModZ.to_half_of_odd_dyadic_pow {N J : ℕ} {acc : ℝ} (k : ℤ) (r : ℕ)
    (H : ApproxCycle4ModZ N J ((2 * (k : ℝ) + 1) / (2 : ℝ) ^ (r + 1)) acc) :
    ApproxCycle4ModZ N (2 ^ r * J) (1 / 2) ((2 : ℝ) ^ r * acc) := by
  have hscale := H.dyadic_pow r
  have hphase : (2 : ℝ) ^ r * ((2 * (k : ℝ) + 1) / (2 : ℝ) ^ (r + 1)) =
      (1 / 2 : ℝ) + (k : ℝ) := by
    rw [pow_succ]
    field_simp
    ring
  rw [hphase] at hscale
  have hshift := hscale.int_shift (-k)
  simpa using hshift

/-- Clean-room `P/M32970.w856709 → w026558` generalized to arbitrary odd numerators `2k + 1`:
    any lower bound ruling out `θ = 1 / 2` at accuracy `2 ^ r * acc` transfers immediately to
    `θ = (2k + 1) / 2 ^ (r + 1)` for every `k : ℤ` and `r : ℕ` with zero loss in `J`! -/
theorem odd_dyadic_phase_lower_bound_of_half {N B r : ℕ} {acc : ℝ}
    (hHalf : ∀ J : ℕ, J ≤ B → ¬ ApproxCycle4ModZ N J (1 / 2) ((2 : ℝ) ^ r * acc))
    (k : ℤ) {J : ℕ} (hJ : J ≤ B) :
    ¬ ApproxCycle4ModZ N J ((2 * (k : ℝ) + 1) / (2 : ℝ) ^ (r + 1)) acc :=
  fun H => hHalf J hJ (H.to_half_of_odd_dyadic k r)

/-- Asymptotic clean-room `P/M32970.w856709.v905047`: an exponential `(1 / 2) mod ℤ` lower bound
    at accuracy `1 / 2 ^ (C * N)` implies an exponential `(1 / 2 ^ ((C + 1) * N)) mod ℤ` lower
    bound at accuracy `1 / 2 ^ (2 * (C + 1) * N)`. -/
theorem asymptotic_dyadic_lower_bound_of_half
    (H : ∃ (δ : ℝ) (C : ℕ), 0 < δ ∧ ∃ᶠ N : ℕ in Filter.atTop, ∀ J : ℕ,
      (J : ℝ) ≤ (2 : ℝ) ^ (δ * (N : ℝ)) →
        ¬ ApproxCycle4ModZ N J (1 / 2) (1 / (2 : ℝ) ^ (C * N))) :
    ∃ (δ : ℝ) (C' : ℕ), 0 < δ ∧ ∃ᶠ N : ℕ in Filter.atTop, ∀ J : ℕ,
      (J : ℝ) ≤ (2 : ℝ) ^ (δ * (N : ℝ)) →
        ¬ ApproxCycle4ModZ N J (1 / (2 : ℝ) ^ (C' * N)) (1 / (2 : ℝ) ^ (2 * C' * N)) := by
  obtain ⟨δ, C, hδ, hFreq⟩ := H
  refine ⟨δ, C + 1, hδ, (hFreq.and_eventually (Filter.eventually_ge_atTop 1)).mono ?_⟩
  rintro N ⟨hN, hN1⟩ J hJ hApprox
  set r := (C + 1) * N - 1
  have hr : (C + 1) * N = r + 1 :=
    (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos C) hN1)).symm
  have hθ : (1 : ℝ) / (2 : ℝ) ^ ((C + 1) * N) =
      (2 * ((0 : ℤ) : ℝ) + 1) / (2 : ℝ) ^ (r + 1) := by
    rw [hr]
    simp
  rw [hθ] at hApprox
  have hHalf := hApprox.to_half_of_odd_dyadic 0 r
  refine hN J hJ (hHalf.mono ?_)
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

end C4_1

/-!
## Section `C4_2`: Constructive Dual-Cut Matrix-Rank Rigidity & `mod ℤ` Wrap-Around Analysis
-/
section C4_2

/-- Elementary Finset Cauchy–Schwarz `(∑ i, f i) ^ 2 ≤ card ι * ∑ i, (f i) ^ 2`. -/
theorem sq_sum_le_card_mul_sum_sq {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∑ i : ι, f i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (f i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i : ι, ∑ j : ι, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : (∑ i : ι, ∑ j : ι, (f i - f j) ^ 2) =
      2 * ((Fintype.card ι : ℝ) * ∑ i : ι, (f i) ^ 2 - (∑ i : ι, f i) ^ 2) := by
    have h1 : ∀ i : ι, ∑ j : ι, (f i - f j) ^ 2 =
        (Fintype.card ι : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j : ι, f j) + ∑ j : ι, (f j) ^ 2 := by
      intro i
      have hsub : ∀ j : ι, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 :=
        fun _ => by ring
      simp only [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, card_univ, nsmul_eq_mul]
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, card_univ, nsmul_eq_mul]
    ring
  linarith

/-- **Zorn-Free `Nat`-Inductive Homogeneous Gaussian Elimination (`m < n`):**
    Every `m × n` real matrix `A : Fin m → Fin n → ℝ` with strictly fewer rows than columns
    (`m < n`) admits a nonzero right-kernel vector `φ : Fin n → ℝ` (`∃ j, φ j ≠ 0`) satisfying
    `∀ r, ∑ c, A r c * φ c = 0`. Proved by elementary `Nat`-induction with pivot column swapping,
    completely avoiding `Module.finrank`, `Cardinal`, Schroeder–Bernstein, and Zorn's Lemma. -/
theorem exists_ker_vec_of_lt :
    ∀ {m n : ℕ}, m < n → ∀ A : Fin m → Fin n → ℝ,
      ∃ φ : Fin n → ℝ, (∃ j : Fin n, φ j ≠ 0) ∧ ∀ r : Fin m, ∑ c : Fin n, A r c * φ c = 0
  | 0, n, h0n, _ =>
      let j₀ : Fin n := ⟨0, h0n⟩
      ⟨fun c => if c = j₀ then 1 else 0, ⟨j₀, by simp [j₀]⟩, fun r => Fin.elim0 r⟩
  | m + 1, n, hlt, A => by
      classical
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 :=
        ⟨n - 1, (Nat.sub_add_cancel (by have := hlt; omega)).symm⟩
      have hmk : m < k := by omega
      by_cases hpiv : ∃ c₀ : Fin (k + 1), A 0 c₀ ≠ 0
      · obtain ⟨c₀, hc₀⟩ := hpiv
        let σ : Fin (k + 1) ≃ Fin (k + 1) := Equiv.swap c₀ (Fin.last k)
        let p : ℝ := A 0 (σ (Fin.last k))
        have hp : p ≠ 0 := by simpa [p, σ, Equiv.swap_apply_right] using hc₀
        let B : Fin m → Fin k → ℝ := fun r c =>
          A r.succ (σ c.castSucc) - (A r.succ (σ (Fin.last k)) / p) * A 0 (σ c.castSucc)
        obtain ⟨ψ, ⟨j₀, hj₀⟩, hψ⟩ := exists_ker_vec_of_lt hmk B
        let z : ℝ := -(∑ c : Fin k, A 0 (σ c.castSucc) * ψ c) / p
        let φ' : Fin (k + 1) → ℝ := Fin.snoc ψ z
        let φ : Fin (k + 1) → ℝ := fun c => φ' (σ.symm c)
        have hreidx : ∀ r : Fin (m + 1),
            (∑ c : Fin (k + 1), A r c * φ c) =
              (∑ c : Fin k, A r (σ c.castSucc) * ψ c) + A r (σ (Fin.last k)) * z := by
          intro r
          rw [← Equiv.sum_comp σ (fun c => A r c * φ c)]
          have hφσ : ∀ x : Fin (k + 1), φ (σ x) = φ' x := fun x => by simp [φ]
          simp_rw [hφσ]
          rw [Fin.sum_univ_castSucc]
          simp [φ']
        refine ⟨φ, ⟨σ j₀.castSucc, by simp [φ, φ', hj₀]⟩, fun r => ?_⟩
        rw [hreidx r]
        refine Fin.cases ?_ ?_ r
        · have hmul : p * z = -(∑ c : Fin k, A 0 (σ c.castSucc) * ψ c) :=
            mul_div_cancel₀ _ hp
          change (∑ c : Fin k, A 0 (σ c.castSucc) * ψ c) + p * z = 0
          linarith [hmul]
        · intro r'
          have hB : (∑ c : Fin k, B r' c * ψ c) =
              (∑ c : Fin k, A r'.succ (σ c.castSucc) * ψ c) -
                (A r'.succ (σ (Fin.last k)) / p) * (∑ c : Fin k, A 0 (σ c.castSucc) * ψ c) := by
            simp only [B, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have hz : A r'.succ (σ (Fin.last k)) * z =
              -((A r'.succ (σ (Fin.last k)) / p) * (∑ c : Fin k, A 0 (σ c.castSucc) * ψ c)) := by
            simp only [z, div_eq_mul_inv]
            ring
          linarith [hψ r', hB, hz]
      · push Not at hpiv
        obtain ⟨ψ, ⟨j₀, hj₀⟩, hψ⟩ :=
          exists_ker_vec_of_lt hmk (fun r c => A r.succ c.castSucc)
        let φ : Fin (k + 1) → ℝ := Fin.snoc ψ 0
        refine ⟨φ, ⟨j₀.castSucc, by simpa [φ] using hj₀⟩, fun r => ?_⟩
        refine Fin.cases ?_ ?_ r
        · simp [hpiv]
        · intro r'
          rw [Fin.sum_univ_castSucc]
          simp only [φ, Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
          exact hψ r'

/-- **Master Constructive Kernel-Orthogonality Lower Bound:**
    If a `card Idx × card Idx` scaled permutation matrix `(if i = σ j then θ else 0)` is
    pointwise approximated within `acc` by a sum of `card K` rank-1 outer products `u k i * v k j`
    and `acc * card Idx < |θ|`, then `card Idx ≤ card K`!
    Completely amplitude-independent (invariant under arbitrary `1 / 2 ^ h` scaling) and proved via
    Zorn-free `Nat`-inductive Gaussian elimination (`exists_ker_vec_of_lt`). -/
theorem bijection_outer_product_approx_card_le
    {Idx K : Type*} [Fintype Idx] [DecidableEq Idx] [Fintype K]
    (σ : Idx ≃ Idx) (u v : K → Idx → ℝ) {θ acc : ℝ}
    (hApprox : ∀ i j : Idx, |(if i = σ j then θ else 0) - ∑ k : K, u k i * v k j| ≤ acc)
    (hAcc : acc * (Fintype.card Idx : ℝ) < |θ|) :
    Fintype.card Idx ≤ Fintype.card K := by
  by_contra hlt
  push Not at hlt
  have : Nonempty Idx := Fintype.card_pos_iff.mp (Nat.zero_le _ |>.trans_lt hlt)
  let i₀ : Idx := Classical.arbitrary Idx
  have hacc_nn : 0 ≤ acc := (abs_nonneg _).trans (hApprox i₀ i₀)
  let eK : K ≃ Fin (Fintype.card K) := Fintype.equivFin K
  let eIdx : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  obtain ⟨φFin, ⟨jFin, hjFin⟩, hkerFin⟩ :=
    exists_ker_vec_of_lt hlt (fun r c => v (eK.symm r) (eIdx.symm c))
  let φ : Idx → ℝ := fun j => φFin (eIdx j)
  let j₀ : Idx := eIdx.symm jFin
  have hj₀ : φ j₀ ≠ 0 := by simpa [φ, j₀] using hjFin
  have hLφ : ∀ k : K, ∑ j : Idx, v k j * φ j = 0 := by
    intro k
    have hk := hkerFin (eK k)
    rw [Equiv.symm_apply_apply] at hk
    rw [← Equiv.sum_comp eIdx.symm (fun j => v k j * φ j)]
    simpa [φ] using hk
  let S₂ : ℝ := ∑ j : Idx, (φ j) ^ 2
  have hS₂_pos : 0 < S₂ :=
    Finset.sum_pos' (fun j _ => sq_nonneg (φ j)) ⟨j₀, mem_univ j₀, sq_pos_of_ne_zero hj₀⟩
  have hkill : ∀ i : Idx, ∑ j : Idx, (∑ k : K, u k i * v k j) * φ j = 0 := by
    intro i
    calc ∑ j : Idx, (∑ k : K, u k i * v k j) * φ j
        = ∑ k : K, u k i * ∑ j : Idx, v k j * φ j := by
          simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
      _ = 0 := by simp [hLφ]
  let E : Idx → Idx → ℝ := fun i j => (if i = σ j then θ else 0) - ∑ k : K, u k i * v k j
  have hQ_eq : (∑ i : Idx, φ (σ.symm i) * ∑ j : Idx, E i j * φ j) = θ * S₂ := by
    have hrow : ∀ i : Idx, ∑ j : Idx, E i j * φ j = θ * φ (σ.symm i) := by
      intro i
      simp only [E, sub_mul, Finset.sum_sub_distrib, hkill i, sub_zero]
      rw [Finset.sum_eq_single (σ.symm i)]
      · have hi : i = σ (σ.symm i) := (σ.apply_symm_apply i).symm
        simp [← hi]
      · intro j _ hj
        have hne' : i ≠ σ j := fun h => hj (by rw [h, σ.symm_apply_apply])
        simp [hne']
      · intro hmem
        exact (hmem (mem_univ _)).elim
    simp only [hrow]
    calc ∑ i : Idx, φ (σ.symm i) * (θ * φ (σ.symm i))
        = θ * ∑ i : Idx, (φ (σ.symm i)) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = θ * S₂ := by
          congr 1
          exact Equiv.sum_comp σ.symm (fun j => (φ j) ^ 2)
  let S₁ : ℝ := ∑ j : Idx, |φ j|
  have hS₁_symm : (∑ i : Idx, |φ (σ.symm i)|) = S₁ :=
    Equiv.sum_comp σ.symm (fun j => |φ j|)
  have hQ_le : |θ * S₂| ≤ acc * S₁ ^ 2 := by
    rw [← hQ_eq]
    calc |∑ i : Idx, φ (σ.symm i) * ∑ j : Idx, E i j * φ j|
        ≤ ∑ i : Idx, |φ (σ.symm i) * ∑ j : Idx, E i j * φ j| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Idx, |φ (σ.symm i)| * (acc * S₁) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc |∑ j : Idx, E i j * φ j|
              ≤ ∑ j : Idx, |E i j * φ j| := abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : Idx, acc * |φ j| := by
                refine Finset.sum_le_sum fun j _ => ?_
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_right (hApprox i j) (abs_nonneg _)
            _ = acc * S₁ := by rw [← Finset.mul_sum]
      _ = acc * S₁ ^ 2 := by
          rw [← Finset.sum_mul, hS₁_symm]
          ring
  have hCS : S₁ ^ 2 ≤ (Fintype.card Idx : ℝ) * S₂ := by
    have h := sq_sum_le_card_mul_sum_sq (fun j : Idx => |φ j|)
    simpa [S₁, S₂, sq_abs] using h
  have hbound : |θ| * S₂ ≤ (acc * (Fintype.card Idx : ℝ)) * S₂ := by
    calc |θ| * S₂ = |θ * S₂| := by rw [abs_mul, abs_of_pos hS₂_pos]
      _ ≤ acc * S₁ ^ 2 := hQ_le
      _ ≤ acc * ((Fintype.card Idx : ℝ) * S₂) := mul_le_mul_of_nonneg_left hCS hacc_nn
      _ = (acc * (Fintype.card Idx : ℝ)) * S₂ := by ring
  have hle := le_of_mul_le_mul_right hbound hS₂_pos
  linarith

/-- Horizontal 2-leg flattening `{0, 1} | {2, 3}` of a 4-point function on `Fin (2 ^ N)`. -/
def horzFlattening {N : ℕ} (F : (Fin 4 → Fin (2 ^ N)) → ℝ)
    (u v : Fin (2 ^ N) × Fin (2 ^ N)) : ℝ :=
  F ![u.1, u.2, v.1, v.2]

/-- Vertical 2-leg flattening `{0, 3} | {1, 2}` of a 4-point function on `Fin (2 ^ N)`. -/
def vertFlattening {N : ℕ} (F : (Fin 4 → Fin (2 ^ N)) → ℝ)
    (u v : Fin (2 ^ N) × Fin (2 ^ N)) : ℝ :=
  F ![u.1, v.1, v.2, u.2]

/-- Across the horizontal cut `{0, 1} | {2, 3}`, `cycle4Target N` is the exact `4^N × 4^N`
    identity kernel `if u = v then 1 else 0`. -/
theorem horzFlattening_cycle4Target (N : ℕ) (u v : Fin (2 ^ N) × Fin (2 ^ N)) :
    horzFlattening (cycle4Target N) u v = if u = v then 1 else 0 := by
  unfold horzFlattening cycle4Target
  exact if_congr (by simp [Prod.ext_iff]) rfl rfl

/-- Across the vertical cut `{0, 3} | {1, 2}`, `cycle4Target N` is the exact `4^N × 4^N`
    swap permutation kernel `if u = prodComm v then 1 else 0`. -/
theorem vertFlattening_cycle4Target (N : ℕ) (u v : Fin (2 ^ N) × Fin (2 ^ N)) :
    vertFlattening (cycle4Target N) u v = if u = Equiv.prodComm _ _ v then 1 else 0 := by
  unfold vertFlattening cycle4Target
  exact if_congr (by simp [Prod.ext_iff]; tauto) rfl rfl

/-- Exact Frobenius / `L^2` norm squared `4 ^ N` of `cycle4Target N`. -/
theorem cycle4Target_sum_sq (N : ℕ) :
    (∑ u : Fin (2 ^ N) × Fin (2 ^ N), ∑ v : Fin (2 ^ N) × Fin (2 ^ N),
      (horzFlattening (cycle4Target N) u v) ^ 2) = (4 : ℝ) ^ N := by
  simp only [horzFlattening_cycle4Target]
  have hinner : ∀ u : Fin (2 ^ N) × Fin (2 ^ N),
      (∑ v : Fin (2 ^ N) × Fin (2 ^ N), (if u = v then (1 : ℝ) else 0) ^ 2) = 1 := by
    intro u
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hvu; simp [Ne.symm hvu]
    · intro h; exact (h (mem_univ u)).elim
  simp only [hinner, Finset.sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  push_cast
  rw [← sq, ← pow_mul, mul_comm, pow_mul]
  norm_num

/-- Vertical left factor of `t : SplitCycleTerm N` indexed by `(a, b) ∈ Fin (2^p) × Fin (2^p)`. -/
noncomputable def SplitCycleTerm.vertLeft {N : ℕ} (t : SplitCycleTerm N)
    (ab : Fin (2 ^ t.p) × Fin (2 ^ t.p)) (u : Fin (2 ^ N) × Fin (2 ^ N)) : ℝ :=
  (∑ c : Fin (2 ^ (N - t.p)), (t.t0 u.1 ab.1 c : ℝ) * (t.t3 u.2 ab.2 c : ℝ)) / (2 : ℝ) ^ t.h

/-- Vertical right factor of `t : SplitCycleTerm N` indexed by `(a, b) ∈ Fin (2^p) × Fin (2^p)`. -/
def SplitCycleTerm.vertRight {N : ℕ} (t : SplitCycleTerm N)
    (ab : Fin (2 ^ t.p) × Fin (2 ^ t.p)) (v : Fin (2 ^ N) × Fin (2 ^ N)) : ℝ :=
  ∑ d : Fin (2 ^ (N - t.p)), (t.t1 v.1 ab.1 d : ℝ) * (t.t2 v.2 ab.2 d : ℝ)

/-- **Vertical Cut Factorization Theorem:** Every `SplitCycleTerm N` factors across `{0, 3} | {1, 2}`
    into at most `4 ^ t.p` rank-1 outer products over `Fin (2 ^ t.p) × Fin (2 ^ t.p)`. -/
theorem SplitCycleTerm.vertFlattening_eq_outer_sum {N : ℕ} (t : SplitCycleTerm N)
    (u v : Fin (2 ^ N) × Fin (2 ^ N)) :
    vertFlattening t.eval u v =
      ∑ ab : Fin (2 ^ t.p) × Fin (2 ^ t.p), t.vertLeft ab u * t.vertRight ab v := by
  have h0 : (![u.1, v.1, v.2, u.2] : Fin 4 → Fin (2 ^ N)) 0 = u.1 := rfl
  have h1 : (![u.1, v.1, v.2, u.2] : Fin 4 → Fin (2 ^ N)) 1 = v.1 := rfl
  have h2 : (![u.1, v.1, v.2, u.2] : Fin 4 → Fin (2 ^ N)) 2 = v.2 := rfl
  have h3 : (![u.1, v.1, v.2, u.2] : Fin 4 → Fin (2 ^ N)) 3 = u.2 := rfl
  unfold vertFlattening SplitCycleTerm.eval SplitCycleTerm.vertLeft SplitCycleTerm.vertRight
  rw [h0, h1, h2, h3, Fintype.sum_prod_type]
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => by ring

/-- Horizontal top factor of `t : SplitCycleTerm N` indexed by `(c, d) ∈ Fin (2^(N-p))²`. -/
noncomputable def SplitCycleTerm.horzTop {N : ℕ} (t : SplitCycleTerm N)
    (cd : Fin (2 ^ (N - t.p)) × Fin (2 ^ (N - t.p))) (u : Fin (2 ^ N) × Fin (2 ^ N)) : ℝ :=
  (∑ a : Fin (2 ^ t.p), (t.t0 u.1 a cd.1 : ℝ) * (t.t1 u.2 a cd.2 : ℝ)) / (2 : ℝ) ^ t.h

/-- Horizontal bottom factor of `t : SplitCycleTerm N` indexed by `(c, d) ∈ Fin (2^(N-p))²`. -/
def SplitCycleTerm.horzBot {N : ℕ} (t : SplitCycleTerm N)
    (cd : Fin (2 ^ (N - t.p)) × Fin (2 ^ (N - t.p))) (v : Fin (2 ^ N) × Fin (2 ^ N)) : ℝ :=
  ∑ b : Fin (2 ^ t.p), (t.t2 v.1 b cd.2 : ℝ) * (t.t3 v.2 b cd.1 : ℝ)

/-- **Horizontal Cut Factorization Theorem:** Every `SplitCycleTerm N` factors across `{0, 1} | {2, 3}`
    into at most `4 ^ (N - t.p)` rank-1 outer products over `Fin (2 ^ (N - t.p))²`. -/
theorem SplitCycleTerm.horzFlattening_eq_outer_sum {N : ℕ} (t : SplitCycleTerm N)
    (u v : Fin (2 ^ N) × Fin (2 ^ N)) :
    horzFlattening t.eval u v =
      ∑ cd : Fin (2 ^ (N - t.p)) × Fin (2 ^ (N - t.p)), t.horzTop cd u * t.horzBot cd v := by
  have h0 : (![u.1, u.2, v.1, v.2] : Fin 4 → Fin (2 ^ N)) 0 = u.1 := rfl
  have h1 : (![u.1, u.2, v.1, v.2] : Fin 4 → Fin (2 ^ N)) 1 = u.2 := rfl
  have h2 : (![u.1, u.2, v.1, v.2] : Fin 4 → Fin (2 ^ N)) 2 = v.1 := rfl
  have h3 : (![u.1, u.2, v.1, v.2] : Fin 4 → Fin (2 ^ N)) 3 = v.2 := rfl
  unfold horzFlattening SplitCycleTerm.eval SplitCycleTerm.horzTop SplitCycleTerm.horzBot
  rw [h0, h1, h2, h3, Fintype.sum_prod_type]
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  let f (a b : Fin (2 ^ t.p)) (c d : Fin (2 ^ (N - t.p))) : ℝ :=
    (t.t0 u.1 a c : ℝ) * (t.t1 u.2 a d : ℝ) * (t.t2 v.1 b d : ℝ) * (t.t3 v.2 b c : ℝ)
  change (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = _
  have hswap : (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
    calc (∑ a, ∑ b, ∑ c, ∑ d, f a b c d)
        = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
          Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_comm]
      _ = ∑ c, ∑ a, ∑ b, ∑ d, f a b c d := by rw [Finset.sum_comm]
      _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_comm]
      _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d :=
          Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_comm]
  rw [hswap]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by simp only [f]; ring

/-- Universal Dual-Cut Single-Term Bottleneck: every `SplitCycleTerm N` has vertical factor count
    `4 ^ t.p ≤ 2 ^ N` when `2 * t.p ≤ N`, and horizontal factor count `4 ^ (N - t.p) ≤ 2 ^ N`
    when `2 * t.p > N`, so `min (4 ^ t.p) (4 ^ (N - t.p)) ≤ 2 ^ N` unconditionally! -/
theorem SplitCycleTerm.min_cut_factors_le_two_pow {N : ℕ} (t : SplitCycleTerm N) :
    min (4 ^ t.p) (4 ^ (N - t.p)) ≤ 2 ^ N := by
  have h4 : ∀ k : ℕ, 4 ^ k = 2 ^ (2 * k) := fun k => by
    rw [show 4 = 2 ^ 2 from rfl, ← pow_mul]
  rw [h4, h4]
  by_cases hp2 : 2 * t.p ≤ N
  · exact (min_le_left _ _).trans (Nat.pow_le_pow_right (by norm_num) hp2)
  · exact (min_le_right _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- **Unconditional Real (`Z = 0`) Vertical-Regime Exponential Lower Bound (`2 ^ N ≤ J`):**
    Any real approximation of `θ * cycle4Target N` within `acc` (`acc * 4^N < |θ|`) by `J`
    split-cycle terms with `2 * p_j ≤ N` requires `2 ^ N ≤ J`. -/
theorem real_vertical_regime_exp_lower_bound {N J : ℕ} {θ acc : ℝ}
    (t : Fin J → SplitCycleTerm N) (hp : ∀ j, 2 * (t j).p ≤ N)
    (hApprox : ∀ x, |θ * cycle4Target N x - ∑ j, (t j).eval x| ≤ acc)
    (hAcc : acc * (4 : ℝ) ^ N < |θ|) :
    2 ^ N ≤ J := by
  let ePair : ∀ j : Fin J,
      Fin (2 ^ (t j).p) × Fin (2 ^ (t j).p) ≃ Fin (2 ^ (2 * (t j).p)) := fun j =>
    finProdFinEquiv.trans (Fin.castOrderIso (by rw [← pow_add, ← two_mul])).toEquiv
  let uVec : Fin J × Fin (2 ^ N) → Fin (2 ^ N) × Fin (2 ^ N) → ℝ := fun jr u =>
    if hr : jr.2.1 < 2 ^ (2 * (t jr.1).p) then
      (t jr.1).vertLeft ((ePair jr.1).symm ⟨jr.2.1, hr⟩) u
    else 0
  let vVec : Fin J × Fin (2 ^ N) → Fin (2 ^ N) × Fin (2 ^ N) → ℝ := fun jr v =>
    if hr : jr.2.1 < 2 ^ (2 * (t jr.1).p) then
      (t jr.1).vertRight ((ePair jr.1).symm ⟨jr.2.1, hr⟩) v
    else 0
  have hFlat : ∀ u v : Fin (2 ^ N) × Fin (2 ^ N),
      |(if u = Equiv.prodComm (Fin (2 ^ N)) (Fin (2 ^ N)) v then θ else 0) -
        ∑ k : Fin J × Fin (2 ^ N), uVec k u * vVec k v| ≤ acc := by
    intro u v
    have hx := hApprox ![u.1, v.1, v.2, u.2]
    have htarget : θ * cycle4Target N ![u.1, v.1, v.2, u.2] =
        if u = Equiv.prodComm (Fin (2 ^ N)) (Fin (2 ^ N)) v then θ else 0 := by
      change θ * vertFlattening (cycle4Target N) u v = _
      rw [vertFlattening_cycle4Target, mul_ite, mul_one, mul_zero]
    have hsum : (∑ j : Fin J, (t j).eval ![u.1, v.1, v.2, u.2]) =
        ∑ k : Fin J × Fin (2 ^ N), uVec k u * vVec k v := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      change vertFlattening (t j).eval u v = _
      rw [(t j).vertFlattening_eq_outer_sum u v]
      let emb : Fin (2 ^ (2 * (t j).p)) ↪ Fin (2 ^ N) :=
        Fin.castLEEmb (Nat.pow_le_pow_right (by norm_num) (hp j))
      have hpad : (∑ r : Fin (2 ^ N), uVec (j, r) u * vVec (j, r) v) =
          ∑ s : Fin (2 ^ (2 * (t j).p)),
            (t j).vertLeft ((ePair j).symm s) u * (t j).vertRight ((ePair j).symm s) v := by
        rw [← Finset.sum_subset (subset_univ (univ.map emb))]
        · rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp [uVec, vVec, emb]
        · intro r _ hrnot
          have hge : ¬ r.1 < 2 ^ (2 * (t j).p) := fun hlt =>
            hrnot (Finset.mem_map.mpr ⟨⟨r.1, hlt⟩, mem_univ _, Fin.ext rfl⟩)
          simp [uVec, vVec, hge]
      rw [hpad]
      exact (Equiv.sum_comp (ePair j).symm
        (fun ab => (t j).vertLeft ab u * (t j).vertRight ab v)).symm
    rwa [htarget, hsum] at hx
  have hCardIdx : (Fintype.card (Fin (2 ^ N) × Fin (2 ^ N)) : ℝ) = (4 : ℝ) ^ N := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hAcc' : acc * (Fintype.card (Fin (2 ^ N) × Fin (2 ^ N)) : ℝ) < |θ| := by
    rwa [hCardIdx]
  have hle := bijection_outer_product_approx_card_le
    (Equiv.prodComm (Fin (2 ^ N)) (Fin (2 ^ N))) uVec vVec hFlat hAcc'
  simp only [Fintype.card_prod, Fintype.card_fin] at hle
  exact Nat.le_of_mul_le_mul_right hle (Nat.two_pow_pos N)

/-- **Unconditional Real (`Z = 0`) Horizontal-Regime Exponential Lower Bound (`2 ^ N ≤ J`):**
    Any real approximation of `θ * cycle4Target N` within `acc` (`acc * 4^N < |θ|`) by `J`
    split-cycle terms with `N ≤ 2 * p_j` (in particular `2 * p_j > N`) requires `2 ^ N ≤ J`. -/
theorem real_horizontal_regime_exp_lower_bound {N J : ℕ} {θ acc : ℝ}
    (t : Fin J → SplitCycleTerm N) (hp : ∀ j, N ≤ 2 * (t j).p)
    (hApprox : ∀ x, |θ * cycle4Target N x - ∑ j, (t j).eval x| ≤ acc)
    (hAcc : acc * (4 : ℝ) ^ N < |θ|) :
    2 ^ N ≤ J := by
  let ePair : ∀ j : Fin J,
      Fin (2 ^ (N - (t j).p)) × Fin (2 ^ (N - (t j).p)) ≃ Fin (2 ^ (2 * (N - (t j).p))) :=
    fun j => finProdFinEquiv.trans (Fin.castOrderIso (by rw [← pow_add, ← two_mul])).toEquiv
  let uVec : Fin J × Fin (2 ^ N) → Fin (2 ^ N) × Fin (2 ^ N) → ℝ := fun jr u =>
    if hr : jr.2.1 < 2 ^ (2 * (N - (t jr.1).p)) then
      (t jr.1).horzTop ((ePair jr.1).symm ⟨jr.2.1, hr⟩) u
    else 0
  let vVec : Fin J × Fin (2 ^ N) → Fin (2 ^ N) × Fin (2 ^ N) → ℝ := fun jr v =>
    if hr : jr.2.1 < 2 ^ (2 * (N - (t jr.1).p)) then
      (t jr.1).horzBot ((ePair jr.1).symm ⟨jr.2.1, hr⟩) v
    else 0
  have hFlat : ∀ u v : Fin (2 ^ N) × Fin (2 ^ N),
      |(if u = Equiv.refl (Fin (2 ^ N) × Fin (2 ^ N)) v then θ else 0) -
        ∑ k : Fin J × Fin (2 ^ N), uVec k u * vVec k v| ≤ acc := by
    intro u v
    have hx := hApprox ![u.1, u.2, v.1, v.2]
    have htarget : θ * cycle4Target N ![u.1, u.2, v.1, v.2] =
        if u = Equiv.refl (Fin (2 ^ N) × Fin (2 ^ N)) v then θ else 0 := by
      change θ * horzFlattening (cycle4Target N) u v = _
      rw [horzFlattening_cycle4Target, mul_ite, mul_one, mul_zero]
      exact if_congr Iff.rfl rfl rfl
    have hsum : (∑ j : Fin J, (t j).eval ![u.1, u.2, v.1, v.2]) =
        ∑ k : Fin J × Fin (2 ^ N), uVec k u * vVec k v := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      change horzFlattening (t j).eval u v = _
      rw [(t j).horzFlattening_eq_outer_sum u v]
      have hsub : 2 * (N - (t j).p) ≤ N := by
        have := hp j; have := (t j).hp; omega
      let emb : Fin (2 ^ (2 * (N - (t j).p))) ↪ Fin (2 ^ N) :=
        Fin.castLEEmb (Nat.pow_le_pow_right (by norm_num) hsub)
      have hpad : (∑ r : Fin (2 ^ N), uVec (j, r) u * vVec (j, r) v) =
          ∑ s : Fin (2 ^ (2 * (N - (t j).p))),
            (t j).horzTop ((ePair j).symm s) u * (t j).horzBot ((ePair j).symm s) v := by
        rw [← Finset.sum_subset (subset_univ (univ.map emb))]
        · rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp [uVec, vVec, emb]
        · intro r _ hrnot
          have hge : ¬ r.1 < 2 ^ (2 * (N - (t j).p)) := fun hlt =>
            hrnot (Finset.mem_map.mpr ⟨⟨r.1, hlt⟩, mem_univ _, Fin.ext rfl⟩)
          simp [uVec, vVec, hge]
      rw [hpad]
      exact (Equiv.sum_comp (ePair j).symm
        (fun cd => (t j).horzTop cd u * (t j).horzBot cd v)).symm
    rwa [htarget, hsum] at hx
  have hCardIdx : (Fintype.card (Fin (2 ^ N) × Fin (2 ^ N)) : ℝ) = (4 : ℝ) ^ N := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hAcc' : acc * (Fintype.card (Fin (2 ^ N) × Fin (2 ^ N)) : ℝ) < |θ| := by
    rwa [hCardIdx]
  have hle := bijection_outer_product_approx_card_le
    (Equiv.refl (Fin (2 ^ N) × Fin (2 ^ N))) uVec vVec hFlat hAcc'
  simp only [Fintype.card_prod, Fintype.card_fin] at hle
  exact Nat.le_of_mul_le_mul_right hle (Nat.two_pow_pos N)

/-- Sub-bit decomposition `Fin (2 ^ N) ≃ Fin (2 ^ m) × Fin (2 ^ (N - m))` for `m ≤ N`. -/
def finSubSplit (m N : ℕ) (hm : m ≤ N) :
    Fin (2 ^ N) ≃ Fin (2 ^ m) × Fin (2 ^ (N - m)) :=
  (Fin.castOrderIso (by rw [← pow_add, Nat.add_sub_cancel' hm])).toEquiv.trans
    finProdFinEquiv.symm

/-- Index type `(Q₁ × Q₁) × (Q₂ × Q₂)` for the Twisted Mixed Cut `ℐ | 𝒥` combining Horizontal
    `{0, 1} | {2, 3}` on the high `m` bits with Vertical `{0, 3} | {1, 2}` on the low `N - m` bits. -/
abbrev TwistedCutIdx (m N : ℕ) :=
  (Fin (2 ^ m) × Fin (2 ^ m)) × (Fin (2 ^ (N - m)) × Fin (2 ^ (N - m)))

/-- Point reconstruction `ℐ × 𝒥 → (Fin 4 → Fin (2 ^ N))` for the Twisted Mixed Cut. -/
def twistedPoint {m N : ℕ} (hm : m ≤ N) (row col : TwistedCutIdx m N) :
    Fin 4 → Fin (2 ^ N) :=
  let e := (finSubSplit m N hm).symm
  ![e (row.1.1, row.2.1), e (row.1.2, col.2.1), e (col.1.1, col.2.2), e (col.1.2, row.2.2)]

/-- **Simultaneous Mixed Dual-Cut Exponential Lower Bound (`2 ^ (N - 1) ≤ R₁ + R₂`):**
    If `θ * cycle4Target N` is approximated within `acc` (`acc * 4^N < |θ|`) by ANY simultaneous
    sum of `R₁` vertical rank-1 terms `U_r(x₀, x₃) * V_r(x₁, x₂)` AND `R₂` horizontal rank-1
    terms `A_s(x₀, x₁) * B_s(x₂, x₃)`, then `4 ^ N ≤ R₁ * 4 ^ (N / 2) + R₂ * 4 ^ (N - N / 2)`,
    forcing `2 ^ (N - 1) ≤ R₁ + R₂` unconditionally! -/
theorem real_mixed_dual_cut_exp_lower_bound {N R₁ R₂ : ℕ} {θ acc : ℝ}
    (U V : Fin R₁ → Fin (2 ^ N) × Fin (2 ^ N) → ℝ)
    (A B : Fin R₂ → Fin (2 ^ N) × Fin (2 ^ N) → ℝ)
    (hApprox : ∀ x : Fin 4 → Fin (2 ^ N),
      |θ * cycle4Target N x -
        ((∑ r : Fin R₁, U r (x 0, x 3) * V r (x 1, x 2)) +
          ∑ s : Fin R₂, A s (x 0, x 1) * B s (x 2, x 3))| ≤ acc)
    (hAcc : acc * (4 : ℝ) ^ N < |θ|) :
    4 ^ N ≤ R₁ * 4 ^ (N / 2) + R₂ * 4 ^ (N - N / 2) ∧ 2 ^ (N - 1) ≤ R₁ + R₂ := by
  set m := N / 2
  have hm : m ≤ N := Nat.div_le_self N 2
  let Idx := TwistedCutIdx m N
  let e := (finSubSplit m N hm).symm
  let σ : Idx ≃ Idx := (Equiv.refl _).prodCongr (Equiv.prodComm _ _)
  let K₁ := Fin R₁ × (Fin (2 ^ m) × Fin (2 ^ m))
  let K₂ := Fin R₂ × (Fin (2 ^ (N - m)) × Fin (2 ^ (N - m)))
  let K := K₁ ⊕ K₂
  let uVec : K → Idx → ℝ
    | .inl ⟨r, ab⟩, row =>
        U r (e (row.1.1, row.2.1), e (ab.1, row.2.2)) * (if row.1.2 = ab.2 then 1 else 0)
    | .inr ⟨s, cd⟩, row =>
        A s (e (row.1.1, row.2.1), e (row.1.2, cd.1)) * (if row.2.2 = cd.2 then 1 else 0)
  let vVec : K → Idx → ℝ
    | .inl ⟨r, ab⟩, col =>
        (if col.1.2 = ab.1 then 1 else 0) * V r (e (ab.2, col.2.1), e (col.1.1, col.2.2))
    | .inr ⟨s, cd⟩, col =>
        (if col.2.1 = cd.1 then 1 else 0) * B s (e (col.1.1, col.2.2), e (col.1.2, cd.2))
  have hCardIdx : Fintype.card Idx = 4 ^ N := by
    simp only [Idx, TwistedCutIdx, Fintype.card_prod, Fintype.card_fin]
    calc (2 ^ m * 2 ^ m) * (2 ^ (N - m) * 2 ^ (N - m))
        = (2 ^ m * 2 ^ (N - m)) * (2 ^ m * 2 ^ (N - m)) := by ring
      _ = 2 ^ N * 2 ^ N := by rw [← pow_add, Nat.add_sub_cancel' hm]
      _ = 4 ^ N := by rw [← pow_add, ← two_mul, pow_mul]; rfl
  have hFlat : ∀ row col : Idx,
      |(if row = σ col then θ else 0) - ∑ k : K, uVec k row * vVec k col| ≤ acc := by
    intro row col
    have hx := hApprox (twistedPoint hm row col)
    have hpt0 : twistedPoint hm row col 0 = e (row.1.1, row.2.1) := rfl
    have hpt1 : twistedPoint hm row col 1 = e (row.1.2, col.2.1) := rfl
    have hpt2 : twistedPoint hm row col 2 = e (col.1.1, col.2.2) := rfl
    have hpt3 : twistedPoint hm row col 3 = e (col.1.2, row.2.2) := rfl
    have htarget : θ * cycle4Target N (twistedPoint hm row col) =
        if row = σ col then θ else 0 := by
      unfold cycle4Target
      rw [hpt0, hpt1, hpt2, hpt3, mul_ite, mul_one, mul_zero]
      have heq : (e (row.1.1, row.2.1) = e (col.1.1, col.2.2) ∧
          e (row.1.2, col.2.1) = e (col.1.2, row.2.2)) ↔ row = σ col := by
        rcases row with ⟨⟨r11, r12⟩, ⟨r21, r22⟩⟩
        rcases col with ⟨⟨c11, c12⟩, ⟨c21, c22⟩⟩
        change (e (r11, r21) = e (c11, c22) ∧ e (r12, c21) = e (c12, r22)) ↔
          (((r11, r12), (r21, r22)) :
            (Fin (2 ^ m) × Fin (2 ^ m)) × (Fin (2 ^ (N - m)) × Fin (2 ^ (N - m)))) =
            ((c11, c12), (c22, c21))
        simp only [e.injective.eq_iff, Prod.mk.injEq]
        constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> exact ⟨⟨h1, h3⟩, h2, h4.symm⟩
      exact if_congr heq rfl rfl
    have hsum : ∑ k : K, uVec k row * vVec k col =
        (∑ r : Fin R₁, U r (e (row.1.1, row.2.1), e (col.1.2, row.2.2)) *
            V r (e (row.1.2, col.2.1), e (col.1.1, col.2.2))) +
          ∑ s : Fin R₂, A s (e (row.1.1, row.2.1), e (row.1.2, col.2.1)) *
            B s (e (col.1.1, col.2.2), e (col.1.2, row.2.2)) := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      congr 1
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single (col.1.2, row.1.2)]
        · simp [uVec, vVec]
        · rintro ⟨a, b⟩ _ hab
          simp only [uVec, vVec]
          by_cases hb : row.1.2 = b
          · have ha : col.1.2 ≠ a := fun h => hab (Prod.ext h.symm hb.symm)
            simp [hb, ha]
          · simp [hb]
        · intro h; exact (h (mem_univ _)).elim
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_eq_single (col.2.1, row.2.2)]
        · simp [uVec, vVec]
        · rintro ⟨c, d⟩ _ hcd
          simp only [uVec, vVec]
          by_cases hd : row.2.2 = d
          · have hc : col.2.1 ≠ c := fun h => hcd (Prod.ext h.symm hd.symm)
            simp [hd, hc]
          · simp [hd]
        · intro h; exact (h (mem_univ _)).elim
    rw [htarget] at hx
    rw [hpt0, hpt1, hpt2, hpt3] at hx
    rwa [← hsum] at hx
  have hAcc' : acc * (Fintype.card Idx : ℝ) < |θ| := by
    rwa [hCardIdx, Nat.cast_pow, Nat.cast_ofNat]
  have hle := bijection_outer_product_approx_card_le σ uVec vVec hFlat hAcc'
  rw [hCardIdx] at hle
  have hCardK : Fintype.card K = R₁ * 4 ^ m + R₂ * 4 ^ (N - m) := by
    simp only [K, K₁, K₂, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h4a : ∀ k, 2 ^ k * 2 ^ k = 4 ^ k := fun k => by
      rw [← pow_add, ← two_mul, pow_mul]
      rfl
    rw [h4a, h4a]
  rw [hCardK] at hle
  refine ⟨hle, ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · have hm0 : m = 0 := rfl
    simp only [hm0, Nat.zero_sub, pow_zero, mul_one] at hle ⊢
    exact hle
  · have h1 : 4 ^ m ≤ 2 ^ (N + 1) := by
      rw [show 4 = 2 ^ 2 from rfl, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 4 ^ (N - m) ≤ 2 ^ (N + 1) := by
      rw [show 4 = 2 ^ 2 from rfl, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hmul : 2 ^ (N - 1) * 2 ^ (N + 1) ≤ (R₁ + R₂) * 2 ^ (N + 1) := by
      calc 2 ^ (N - 1) * 2 ^ (N + 1)
          = 2 ^ (2 * N) := by rw [← pow_add]; congr 1; omega
        _ = 4 ^ N := by rw [pow_mul]; rfl
        _ ≤ R₁ * 4 ^ m + R₂ * 4 ^ (N - m) := hle
        _ ≤ R₁ * 2 ^ (N + 1) + R₂ * 2 ^ (N + 1) :=
            Nat.add_le_add (Nat.mul_le_mul_left R₁ h1) (Nat.mul_le_mul_left R₂ h2)
        _ = (R₁ + R₂) * 2 ^ (N + 1) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.two_pow_pos (N + 1))

/-- **Mixed Bipartite Split-Cut Cone Real Lower Bound (`2 ^ (N - 1) ≤ J`):**
    Any real (`Z = 0`) approximation of `θ * cycle4Target N` within `acc` (`acc * 4^N < |θ|`)
    by `J` mixed bipartite split-cycle terms (`p_j = 0` OR `p_j = N`, matching `P/M22308.v632250`)
    requires `2 ^ (N - 1) ≤ J` (and `2 ^ N ≤ J` for even `N`). -/
theorem real_bipartite_split_cone_exp_lower_bound {N J : ℕ} {θ acc : ℝ}
    (t : Fin J → SplitCycleTerm N) (hbip : ∀ j, (t j).p = 0 ∨ (t j).p = N)
    (hApprox : ∀ x, |θ * cycle4Target N x - ∑ j, (t j).eval x| ≤ acc)
    (hAcc : acc * (4 : ℝ) ^ N < |θ|) :
    2 ^ (N - 1) ≤ J := by
  classical
  let sV : Finset (Fin J) := univ.filter fun j => (t j).p = 0
  let sH : Finset (Fin J) := univ.filter fun j => (t j).p ≠ 0
  let eV : Fin #sV ≃ sV := (sV.equivFin).symm
  let eH : Fin #sH ≃ sH := (sH.equivFin).symm
  have hV_eq : ∀ j : sV, ∀ x : Fin 4 → Fin (2 ^ N),
      (t j.1).eval x = (t j.1).vertLeft (⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩) (x 0, x 3) *
        (t j.1).vertRight (⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩) (x 1, x 2) := by
    intro j x
    have hp0 : (t j.1).p = 0 := (Finset.mem_filter.mp j.2).2
    have hfl := (t j.1).vertFlattening_eq_outer_sum (x 0, x 3) (x 1, x 2)
    have hpt : (![x 0, x 1, x 2, x 3] : Fin 4 → Fin (2 ^ N)) = x := by
      ext i; fin_cases i <;> rfl
    simp only [vertFlattening, hpt] at hfl
    rw [hfl]
    have hcard1 : Fintype.card (Fin (2 ^ (t j.1).p) × Fin (2 ^ (t j.1).p)) = 1 := by
      simp [hp0]
    rw [Finset.sum_eq_single (⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩)]
    · intro ab _ hab
      exact (hab (Fintype.card_le_one_iff.mp hcard1.le ab _)).elim
    · intro h; exact (h (mem_univ _)).elim
  have hH_eq : ∀ j : sH, ∀ x : Fin 4 → Fin (2 ^ N),
      (t j.1).eval x = (t j.1).horzTop (⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩) (x 0, x 1) *
        (t j.1).horzBot (⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩) (x 2, x 3) := by
    intro j x
    have hpN : (t j.1).p = N := (hbip j.1).resolve_left (Finset.mem_filter.mp j.2).2
    have hfl := (t j.1).horzFlattening_eq_outer_sum (x 0, x 1) (x 2, x 3)
    have hpt : (![x 0, x 1, x 2, x 3] : Fin 4 → Fin (2 ^ N)) = x := by
      ext i; fin_cases i <;> rfl
    simp only [horzFlattening, hpt] at hfl
    rw [hfl]
    have hcard1 : Fintype.card (Fin (2 ^ (N - (t j.1).p)) × Fin (2 ^ (N - (t j.1).p))) = 1 := by
      simp [hpN]
    rw [Finset.sum_eq_single (⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩)]
    · intro cd _ hcd
      exact (hcd (Fintype.card_le_one_iff.mp hcard1.le cd _)).elim
    · intro h; exact (h (mem_univ _)).elim
  let U : Fin #sV → Fin (2 ^ N) × Fin (2 ^ N) → ℝ := fun r =>
    (t (eV r).1).vertLeft (⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩)
  let V : Fin #sV → Fin (2 ^ N) × Fin (2 ^ N) → ℝ := fun r =>
    (t (eV r).1).vertRight (⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩)
  let A : Fin #sH → Fin (2 ^ N) × Fin (2 ^ N) → ℝ := fun s =>
    (t (eH s).1).horzTop (⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩)
  let B : Fin #sH → Fin (2 ^ N) × Fin (2 ^ N) → ℝ := fun s =>
    (t (eH s).1).horzBot (⟨0, Nat.two_pow_pos _⟩, ⟨0, Nat.two_pow_pos _⟩)
  have hMixed : ∀ x,
      |θ * cycle4Target N x -
        ((∑ r : Fin #sV, U r (x 0, x 3) * V r (x 1, x 2)) +
          ∑ s : Fin #sH, A s (x 0, x 1) * B s (x 2, x 3))| ≤ acc := by
    intro x
    have hsplit : (∑ j : Fin J, (t j).eval x) =
        (∑ r : Fin #sV, U r (x 0, x 3) * V r (x 1, x 2)) +
          ∑ s : Fin #sH, A s (x 0, x 1) * B s (x 2, x 3) := by
      rw [← Finset.sum_filter_add_sum_filter_not univ (fun j : Fin J => (t j).p = 0)]
      congr 1
      · rw [← Finset.sum_coe_sort sV, ← Equiv.sum_comp eV]
        exact Finset.sum_congr rfl fun r _ => hV_eq (eV r) x
      · rw [← Finset.sum_coe_sort sH, ← Equiv.sum_comp eH]
        exact Finset.sum_congr rfl fun s _ => hH_eq (eH s) x
    rw [← hsplit]
    exact hApprox x
  have hres := (real_mixed_dual_cut_exp_lower_bound U V A B hMixed hAcc).2
  have hcard : #sV + #sH = J := by
    have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin J)))
      (fun j : Fin J => (t j).p = 0)
    simpa [sV, sH] using h
  rwa [hcard] at hres

/-!
### `mod ℤ` Wrap-Around Core Mechanisms (`P/M17755`, `P/M22577`, `P/M64017`) & Scope Boundary

The theorems below establish unconditionally:
1. Bounded-`L^∞` forced `Z = 0` (`forced_zero_wrap_of_linf_bound`) and the `h_j = 0` integer-table
   parity impossibility at phase `θ = 1 / 2` for arbitrary `J` and `Z(x) ∈ ℤ`
   (`no_half_phase_modZ_of_zero_shifts`);
2. The three algebraic `mod ℤ` reduction engines from MIT's primary sources:
   - `P/M17755.w380695` (`half_phase_even_wrap_decomposition`: `Cycle_4 = D + E + 2 * Z`);
   - `P/M22577.v891008` (`even_wrap_tensor_power_mod_two_pow`: `2 ^ A` wrap-around absorption in
     `M`-fold tensor powers under phase `1 / 2 ^ A`);
   - `P/M64017.w162778` (`dyadic_window_level_split`: isolating active shifts `0 < h_j ≤ hi + lo`).

*Referee Note on Full Unbounded-`Z` Closure:* In MIT's archive, closing `w026558` unconditionally
for arbitrary unbounded `Z(x) ∈ ℤ` and unrestricted intermediate `0 < p_j < N` combines these
algebraic engines with the rotated-2D-grid embedding and `𝔽_2^k`-expander dyadic-window collision
(`P/M37296` + `P/M22157` + `P/M89301` → `P/M91195.w423685`), which enters Section `C4_3` via the
explicit `hExpLB` hypothesis of `block_tensor_noncompression_of_exp_lower_bound`.
-/

/-- Pointwise `4 ^ N` bound on the unscaled integer numerator `t.intSum x`
    (clean-room `P/M13128.w833474` / `P/M17755.w744481`). -/
theorem SplitCycleTerm.abs_intSum_le_four_pow {N : ℕ} (t : SplitCycleTerm N)
    (x : Fin 4 → Fin (2 ^ N)) :
    |t.intSum x| ≤ (4 : ℤ) ^ N := by
  have hbd : ∀ (m : ℕ) (f : Fin m → ℤ) (c : ℤ),
      (∀ i, |f i| ≤ c) → |∑ i : Fin m, f i| ≤ (m : ℤ) * c := fun m f c hf =>
    (abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ c fun i _ => hf i).trans (by simp))
  have hsgn : ∀ s : SignType, |(s : ℤ)| ≤ 1 := by decide
  unfold SplitCycleTerm.intSum
  refine (hbd _ _ _ fun a => hbd _ _ _ fun b => hbd _ _ _ fun c => hbd _ _ 1 fun d => ?_).trans ?_
  · simp only [← SignType.coe_mul]
    exact hsgn _
  · rw [mul_one]
    push_cast
    have h1 : (2 : ℤ) ^ t.p * (2 : ℤ) ^ (N - t.p) = (2 : ℤ) ^ N := by
      rw [← pow_add, Nat.add_sub_cancel' t.hp]
    exact le_of_eq <|
      calc (2 : ℤ) ^ t.p * ((2 : ℤ) ^ t.p * ((2 : ℤ) ^ (N - t.p) * (2 : ℤ) ^ (N - t.p)))
          = ((2 : ℤ) ^ t.p * (2 : ℤ) ^ (N - t.p)) * ((2 : ℤ) ^ t.p * (2 : ℤ) ^ (N - t.p)) := by
              ring
        _ = (2 : ℤ) ^ N * (2 : ℤ) ^ N := by rw [h1]
        _ = (4 : ℤ) ^ N := by rw [← pow_add, ← two_mul, pow_mul]; norm_num

/-- **Bounded-`L^∞` Forced `Z = 0` Lemma:** Whenever `|θ| + |F x| + acc < 1`, any integer
    wrap-around `Z x : ℤ` satisfying `|θ * cycle4Target N x - F x - Z x| ≤ acc` is forced to `0`. -/
theorem forced_zero_wrap_of_linf_bound {N : ℕ} {θ acc : ℝ}
    {F : (Fin 4 → Fin (2 ^ N)) → ℝ} {Z : (Fin 4 → Fin (2 ^ N)) → ℤ}
    (x : Fin 4 → Fin (2 ^ N))
    (hApprox : |θ * cycle4Target N x - F x - (Z x : ℝ)| ≤ acc)
    (hSmall : |θ| + |F x| + acc < 1) :
    Z x = 0 := by
  have hC : |θ * cycle4Target N x| ≤ |θ| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg θ) (abs_cycle4Target_le_one N x)
  obtain ⟨ha1, ha2⟩ := abs_le.mp hApprox
  obtain ⟨hc1, hc2⟩ := abs_le.mp hC
  have hf1 := neg_abs_le (F x)
  have hf2 := le_abs_self (F x)
  have hloR : ((-1 : ℤ) : ℝ) < (Z x : ℝ) := by push_cast; linarith
  have hhiR : (Z x : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
  have hloZ : (-1 : ℤ) < Z x := Int.cast_lt.mp hloR
  have hhiZ : Z x < (1 : ℤ) := Int.cast_lt.mp hhiR
  omega

/-- **`mod ℤ` Parity Obstruction at `h_j = 0` (`θ = 1 / 2`):**
    Pure unscaled sign-table integer sums (`h_j = 0`) can NEVER approximate `(1 / 2) * cycle4Target N`
    modulo `ℤ` to accuracy `acc < 1 / 2`, for ANY term count `J : ℕ` and ANY `Z : _ → ℤ`, because
    at `x = 0`, `cycle4Target N 0 = 1` is odd while `2 * (∑ S_j + Z) ∈ 2ℤ` is even! -/
theorem no_half_phase_modZ_of_zero_shifts {N J : ℕ} {acc : ℝ} (hacc : acc < 1 / 2)
    (t : Fin J → SplitCycleTerm N) (hh : ∀ j, (t j).h = 0)
    (Z : (Fin 4 → Fin (2 ^ N)) → ℤ) :
    ¬ (∀ x, |(1 / 2 : ℝ) * cycle4Target N x - ∑ j, (t j).eval x - (Z x : ℝ)| ≤ acc) := by
  intro H
  let x₀ : Fin 4 → Fin (2 ^ N) := fun _ => ⟨0, Nat.two_pow_pos N⟩
  have hx₀ := H x₀
  have hc₀ : cycle4Target N x₀ = 1 := by simp [cycle4Target, x₀]
  let S : ℤ := ∑ j, (t j).intSum x₀
  have hsum_int : (∑ j, (t j).eval x₀) = (S : ℝ) := by
    simp only [S]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [SplitCycleTerm.eval_eq_intSum_div, hh j, pow_zero, div_one]
  rw [hc₀, hsum_int] at hx₀
  obtain ⟨h1, h2⟩ := abs_le.mp hx₀
  have hloR : ((-1 : ℤ) : ℝ) < ((1 - 2 * (S + Z x₀) : ℤ) : ℝ) := by
    push_cast; linarith
  have hhiR : ((1 - 2 * (S + Z x₀) : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by
    push_cast; linarith
  have hloZ : (-1 : ℤ) < 1 - 2 * (S + Z x₀) := Int.cast_lt.mp hloR
  have hhiZ : 1 - 2 * (S + Z x₀) < (1 : ℤ) := Int.cast_lt.mp hhiR
  omega

/-- Clean-room `P/M17755.w380695`: multiplying a `(1 / 2) mod ℤ` approximation by `2` decomposes
    `cycle4Target N` into `D + E + 2 * Z`, where `D = 2 * ∑ t_j.eval`, `|E| ≤ 2 * acc`, and
    the wrap-around component `2 * Z(x) ∈ 2ℤ` is an **even integer** bounded by `2 * J * 4^N + 1 + 2*acc`. -/
theorem half_phase_even_wrap_decomposition {N J : ℕ} {acc : ℝ}
    (H : ApproxCycle4ModZ N J (1 / 2) acc) :
    ∃ (t : Fin J → SplitCycleTerm N) (E : (Fin 4 → Fin (2 ^ N)) → ℝ)
      (Z : (Fin 4 → Fin (2 ^ N)) → ℤ),
      (∀ x, cycle4Target N x = (2 * ∑ j, (t j).eval x) + E x + (2 * (Z x : ℝ)) ∧
        |E x| ≤ 2 * acc ∧
        |2 * (Z x : ℝ)| ≤ 2 * (J : ℝ) * (4 : ℝ) ^ N + 1 + 2 * acc) := by
  obtain ⟨t, Z, hZ⟩ := H
  let E : (Fin 4 → Fin (2 ^ N)) → ℝ := fun x =>
    2 * ((1 / 2 : ℝ) * cycle4Target N x - ∑ j, (t j).eval x - (Z x : ℝ))
  refine ⟨t, E, Z, fun x => ⟨by simp only [E]; ring, ?_, ?_⟩⟩
  · simp only [E, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (hZ x) (by norm_num)
  · have hsum_bd : |∑ j, (t j).eval x| ≤ (J : ℝ) * (4 : ℝ) ^ N := by
      calc |∑ j, (t j).eval x|
          ≤ ∑ j, |(t j).eval x| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin J, (4 : ℝ) ^ N := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [SplitCycleTerm.eval_eq_intSum_div, abs_div,
              abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (t j).h)]
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (t j).h := one_le_pow₀ (by norm_num)
            refine (div_le_self (abs_nonneg _) h1).trans ?_
            exact_mod_cast (t j).abs_intSum_le_four_pow x
        _ = (J : ℝ) * (4 : ℝ) ^ N := by simp
    have hE_bd : |E x| ≤ 2 * acc := by
      simp only [E, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (hZ x) (by norm_num)
    have h2Z : 2 * (Z x : ℝ) = cycle4Target N x - 2 * (∑ j, (t j).eval x) - E x := by
      simp only [E]; ring
    have hC_bd := abs_cycle4Target_le_one N x
    calc |2 * (Z x : ℝ)|
        = |cycle4Target N x + (-(2 * ∑ j, (t j).eval x)) + (-E x)| := by rw [h2Z]; ring_nf
      _ ≤ |cycle4Target N x + (-(2 * ∑ j, (t j).eval x))| + |-E x| := abs_add_le _ _
      _ ≤ |cycle4Target N x| + |-(2 * ∑ j, (t j).eval x)| + |-E x| := by
          linarith [abs_add_le (cycle4Target N x) (-(2 * ∑ j, (t j).eval x))]
      _ = |cycle4Target N x| + 2 * |∑ j, (t j).eval x| + |E x| := by
          rw [abs_neg, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * (J : ℝ) * (4 : ℝ) ^ N + 1 + 2 * acc := by linarith

/-- Clean-room `P/M22577.v891008` Even-Wrap Tensor-Power `2 ^ A` Absorption Invariant:
    In an `M`-fold tensor product `∏ i, (D i + 2 * Z i)`, every subset `S` with `A ≤ #S`
    carries `≥ A` even-integer wrap-around factors `2 * Z i`, hence is divisible by `2 ^ A` and
    collapses into an exact integer `Z_absorbed : ℤ` under dyadic phase `1 / 2 ^ A`, leaving ONLY
    terms with `#S < A` (at least `M - A` split-term factors `D i`)! -/
theorem even_wrap_tensor_power_mod_two_pow {M A : ℕ} (D Z : Fin M → ℤ) :
    ∃ Z_absorbed : ℤ,
      ((1 : ℝ) / (2 : ℝ) ^ A) * (∏ i : Fin M, ((D i : ℝ) + 2 * (Z i : ℝ))) =
        ((1 : ℝ) / (2 : ℝ) ^ A) *
          (∑ S ∈ (univ : Finset (Finset (Fin M))).filter (fun S => #S < A),
            (∏ i ∈ Sᶜ, (D i : ℝ)) * (∏ i ∈ S, (2 * (Z i : ℝ)))) +
          (Z_absorbed : ℝ) := by
  classical
  let tailInt : ℤ :=
    ∑ S ∈ (univ : Finset (Finset (Fin M))).filter (fun S => A ≤ #S),
      (2 : ℤ) ^ (#S - A) * (∏ i ∈ Sᶜ, D i) * (∏ i ∈ S, Z i)
  refine ⟨tailInt, ?_⟩
  have hexpand : (∏ i : Fin M, ((D i : ℝ) + 2 * (Z i : ℝ))) =
      ∑ S : Finset (Fin M), (∏ i ∈ Sᶜ, (D i : ℝ)) * (∏ i ∈ S, (2 * (Z i : ℝ))) := by
    have hcomm : (∏ i : Fin M, ((D i : ℝ) + 2 * (Z i : ℝ))) =
        ∏ i : Fin M, (2 * (Z i : ℝ) + (D i : ℝ)) :=
      Finset.prod_congr rfl fun i _ => add_comm _ _
    rw [hcomm, Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hcompl : univ \ S = Sᶜ := by ext i; simp
    rw [hcompl, mul_comm]
  rw [hexpand,
    ← Finset.sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin M))) (fun S => #S < A)]
  have hnot : (univ : Finset (Finset (Fin M))).filter (fun S => ¬ #S < A) =
      (univ : Finset (Finset (Fin M))).filter (fun S => A ≤ #S) := by
    ext S; simp
  rw [hnot, mul_add]
  congr 1
  have htail : (∑ S ∈ (univ : Finset (Finset (Fin M))).filter (fun S => A ≤ #S),
        (∏ i ∈ Sᶜ, (D i : ℝ)) * (∏ i ∈ S, (2 * (Z i : ℝ)))) =
      (2 : ℝ) ^ A * (tailInt : ℝ) := by
    simp only [tailInt]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hAS : A ≤ #S := (Finset.mem_filter.mp hS).2
    have hprod2 : (∏ i ∈ S, (2 * (Z i : ℝ))) = (2 : ℝ) ^ #S * ∏ i ∈ S, (Z i : ℝ) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    rw [hprod2]
    have hpow : (2 : ℝ) ^ #S = (2 : ℝ) ^ A * (2 : ℝ) ^ (#S - A) := by
      rw [← pow_add, Nat.add_sub_cancel' hAS]
    rw [hpow]
    ring
  rw [htail]
  field_simp

/-- Clean-room `P/M64017.w162778` Dyadic Window Level-Splitting Lemma (bridging `ApproxCycle4ModZ`
    at phase `1 / 2 ^ hi` to `P/M95262.v092584` → `P/M22157.v211985`):
    Given `|(1 / 2^hi) * a - ∑ t_j / 2^{h_j} - Z| ≤ 1 / 2^(hi + acc + 1)` with bounded integer
    loads `|a| ≤ 2^b` and `∑ |t_j| ≤ 2^b`:
    - zero-shift terms (`h_j = 0`) merge into `2^hi * (Z + ∑_{h_j = 0} t_j)`;
    - deep-shift terms (`h_j > hi + lo`, `acc + b + 1 ≤ lo`) contribute `≤ 1 / 2^(acc + 1)`;
    - only the bounded dyadic window `0 < h_j ≤ hi + lo` survives within `1 / 2^acc`! -/
theorem dyadic_window_level_split {J lo hi acc z b : ℕ} {a Z : ℤ}
    (t : Fin J → ℤ) (h : Fin J → ℕ)
    (ha : |a| ≤ (2 : ℤ) ^ b) (ht : (∑ j, |t j|) ≤ (2 : ℤ) ^ b)
    (hlo : acc + b + 1 ≤ lo) (hz : b + 2 ≤ z)
    (H : |(1 / (2 : ℝ) ^ hi) * (a : ℝ) - ∑ j, (t j : ℝ) / (2 : ℝ) ^ h j - (Z : ℝ)| ≤
      1 / (2 : ℝ) ^ (hi + acc + 1)) :
    |(a : ℝ) -
        (∑ j ∈ univ.filter (fun j => 0 < h j ∧ h j ≤ hi + lo),
          (2 : ℝ) ^ ((hi : ℤ) - (h j : ℤ)) * (t j : ℝ)) -
        (2 : ℝ) ^ hi * ((Z + ∑ j ∈ univ.filter (fun j => h j = 0), t j : ℤ) : ℝ)| ≤
      1 / (2 : ℝ) ^ acc ∧
    |Z + ∑ j ∈ univ.filter (fun j => h j = 0), t j| ≤ (2 : ℤ) ^ z := by
  have hsplit : (2 : ℝ) ^ hi * ∑ j, (t j : ℝ) / (2 : ℝ) ^ h j =
      (∑ j ∈ univ.filter (fun j => 0 < h j ∧ h j ≤ hi + lo),
        (2 : ℝ) ^ ((hi : ℤ) - (h j : ℤ)) * (t j : ℝ)) +
      (2 : ℝ) ^ hi * (∑ j ∈ univ.filter (fun j => h j = 0), (t j : ℝ)) +
      (∑ j ∈ univ.filter (fun j => hi + lo < h j),
        (2 : ℝ) ^ ((hi : ℤ) - (h j : ℤ)) * (t j : ℝ)) := by
    simp only [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
    by_cases h0 : h j = 0
    · simp [h0]
    · by_cases hle : h j ≤ hi + lo
      · have h1 : 0 < h j ∧ h j ≤ hi + lo := ⟨by omega, hle⟩
        have h2 : ¬ (hi + lo < h j) := by omega
        simp [h0, h1, h2]; ring
      · have h1 : ¬ (0 < h j ∧ h j ≤ hi + lo) := by omega
        have h2 : hi + lo < h j := by omega
        simp [h0, h1, h2]; ring
  have hB : (∑ j, |(t j : ℝ)|) ≤ (2 : ℝ) ^ b := by exact_mod_cast ht
  have hTail : |∑ j ∈ univ.filter (fun j => hi + lo < h j),
      (2 : ℝ) ^ ((hi : ℤ) - (h j : ℤ)) * (t j : ℝ)| ≤ 1 / (2 : ℝ) ^ (acc + 1) := by
    calc |∑ j ∈ univ.filter (fun j => hi + lo < h j),
            (2 : ℝ) ^ ((hi : ℤ) - (h j : ℤ)) * (t j : ℝ)|
        ≤ ∑ j ∈ univ.filter (fun j => hi + lo < h j),
            (1 / (2 : ℝ) ^ (acc + 1 + b)) * |(t j : ℝ)| := by
          refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
          rw [abs_mul, abs_of_pos (zpow_pos (by norm_num) _)]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [one_div, ← zpow_natCast, ← zpow_neg]
          have hj' : hi + lo < h j := (Finset.mem_filter.mp hj).2
          exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ ≤ (1 / (2 : ℝ) ^ (acc + 1 + b)) * (2 : ℝ) ^ b := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun _ _ _ => abs_nonneg _).trans hB
      _ = 1 / (2 : ℝ) ^ (acc + 1) := by rw [pow_add]; field_simp
  have hhp : (0 : ℝ) < (2 : ℝ) ^ hi := by positivity
  have hErr : |(a : ℝ) -
      (∑ j ∈ univ.filter (fun j => 0 < h j ∧ h j ≤ hi + lo),
        (2 : ℝ) ^ ((hi : ℤ) - (h j : ℤ)) * (t j : ℝ)) -
      (2 : ℝ) ^ hi * ((Z + ∑ j ∈ univ.filter (fun j => h j = 0), t j : ℤ) : ℝ)| ≤
      1 / (2 : ℝ) ^ acc := by
    have hident : (a : ℝ) -
        (∑ j ∈ univ.filter (fun j => 0 < h j ∧ h j ≤ hi + lo),
          (2 : ℝ) ^ ((hi : ℤ) - (h j : ℤ)) * (t j : ℝ)) -
        (2 : ℝ) ^ hi * ((Z + ∑ j ∈ univ.filter (fun j => h j = 0), t j : ℤ) : ℝ) =
      (2 : ℝ) ^ hi * ((1 / (2 : ℝ) ^ hi) * (a : ℝ) - ∑ j, (t j : ℝ) / (2 : ℝ) ^ h j - (Z : ℝ)) +
        ∑ j ∈ univ.filter (fun j => hi + lo < h j),
          (2 : ℝ) ^ ((hi : ℤ) - (h j : ℤ)) * (t j : ℝ) := by
      push_cast
      have hcancel : (2 : ℝ) ^ hi * (1 / (2 : ℝ) ^ hi) = 1 := mul_one_div_cancel hhp.ne'
      linear_combination hsplit - (a : ℝ) * hcancel
    rw [hident]
    calc |(2 : ℝ) ^ hi *
            ((1 / (2 : ℝ) ^ hi) * (a : ℝ) - ∑ j, (t j : ℝ) / (2 : ℝ) ^ h j - (Z : ℝ)) +
          ∑ j ∈ univ.filter (fun j => hi + lo < h j),
            (2 : ℝ) ^ ((hi : ℤ) - (h j : ℤ)) * (t j : ℝ)|
        ≤ (2 : ℝ) ^ hi * (1 / (2 : ℝ) ^ (hi + acc + 1)) + 1 / (2 : ℝ) ^ (acc + 1) := by
          refine (abs_add_le _ _).trans (add_le_add ?_ hTail)
          rw [abs_mul, abs_of_pos hhp]
          exact mul_le_mul_of_nonneg_left H hhp.le
      _ = 1 / (2 : ℝ) ^ acc := by
          rw [show hi + acc + 1 = hi + (acc + 1) by ring, pow_add, pow_succ]
          field_simp
          ring
  refine ⟨hErr, ?_⟩
  have hMid : |∑ j ∈ univ.filter (fun j => 0 < h j ∧ h j ≤ hi + lo),
      (2 : ℝ) ^ ((hi : ℤ) - (h j : ℤ)) * (t j : ℝ)| ≤ (2 : ℝ) ^ hi * (2 : ℝ) ^ b := by
    calc |∑ j ∈ univ.filter (fun j => 0 < h j ∧ h j ≤ hi + lo),
            (2 : ℝ) ^ ((hi : ℤ) - (h j : ℤ)) * (t j : ℝ)|
        ≤ ∑ j ∈ univ.filter (fun j => 0 < h j ∧ h j ≤ hi + lo),
            (2 : ℝ) ^ hi * |(t j : ℝ)| := by
          refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul, abs_of_pos (zpow_pos (by norm_num) _)]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [← zpow_natCast]
          exact zpow_le_zpow_right₀ (by norm_num) (by omega)
      _ ≤ (2 : ℝ) ^ hi * (2 : ℝ) ^ b := by
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ hhp.le
          exact (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
            fun _ _ _ => abs_nonneg _).trans hB
  have hP1 : (1 : ℝ) ≤ (2 : ℝ) ^ hi := one_le_pow₀ (by norm_num)
  have hQ1 : (1 : ℝ) ≤ (2 : ℝ) ^ b := one_le_pow₀ (by norm_num)
  have hz' : (2 : ℝ) ^ b * 4 ≤ (2 : ℝ) ^ z := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hz
  have hErr1 : |(a : ℝ) -
      (∑ j ∈ univ.filter (fun j => 0 < h j ∧ h j ≤ hi + lo),
        (2 : ℝ) ^ ((hi : ℤ) - (h j : ℤ)) * (t j : ℝ)) -
      (2 : ℝ) ^ hi * ((Z + ∑ j ∈ univ.filter (fun j => h j = 0), t j : ℤ) : ℝ)| ≤ 1 :=
    hErr.trans (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
  have haR : |(a : ℝ)| ≤ (2 : ℝ) ^ b := by exact_mod_cast ha
  suffices hZR : |((Z + ∑ j ∈ univ.filter (fun j => h j = 0), t j : ℤ) : ℝ)| ≤ (2 : ℝ) ^ z by
    exact_mod_cast hZR
  obtain ⟨he1, he2⟩ := abs_le.mp hErr1
  obtain ⟨ha1, ha2⟩ := abs_le.mp haR
  obtain ⟨hm1, hm2⟩ := abs_le.mp hMid
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hP1) (sub_nonneg.mpr hQ1),
    mul_nonneg (sub_nonneg.mpr hP1) (sub_nonneg.mpr hz')]

end C4_2

/-!
## Section `C4_3`: `P/M84683.w404808` Block-Tensor Amplification & Contrapositive
-/
section C4_3

/-- Canonical bit-splitting equivalence `Fin (2 ^ (N₁ + N₂)) ≃ Fin (2 ^ N₁) × Fin (2 ^ N₂)`. -/
def bitSplitEquiv (N₁ N₂ : ℕ) :
    Fin (2 ^ (N₁ + N₂)) ≃ Fin (2 ^ N₁) × Fin (2 ^ N₂) :=
  (Fin.castOrderIso (pow_add 2 N₁ N₂)).toEquiv.trans finProdFinEquiv.symm

/-- `cycle4Target (N₁ + N₂)` factors multiplicatively under `bitSplitEquiv N₁ N₂`. -/
theorem cycle4Target_add_split (N₁ N₂ : ℕ) (x : Fin 4 → Fin (2 ^ (N₁ + N₂))) :
    cycle4Target (N₁ + N₂) x =
      cycle4Target N₁ (fun i => (bitSplitEquiv N₁ N₂ (x i)).1) *
        cycle4Target N₂ (fun i => (bitSplitEquiv N₁ N₂ (x i)).2) := by
  simp only [cycle4Target, ← (bitSplitEquiv N₁ N₂).injective.eq_iff, Prod.ext_iff]
  by_cases h02a : (bitSplitEquiv N₁ N₂ (x 0)).1 = (bitSplitEquiv N₁ N₂ (x 2)).1 <;>
    by_cases h02b : (bitSplitEquiv N₁ N₂ (x 0)).2 = (bitSplitEquiv N₁ N₂ (x 2)).2 <;>
    by_cases h13a : (bitSplitEquiv N₁ N₂ (x 1)).1 = (bitSplitEquiv N₁ N₂ (x 3)).1 <;>
    by_cases h13b : (bitSplitEquiv N₁ N₂ (x 1)).2 = (bitSplitEquiv N₁ N₂ (x 3)).2 <;>
    simp [h02a, h02b, h13a, h13b]

theorem cycle4TargetInt_add_split (N₁ N₂ : ℕ) (x : Fin 4 → Fin (2 ^ (N₁ + N₂))) :
    cycle4TargetInt (N₁ + N₂) x =
      cycle4TargetInt N₁ (fun i => (bitSplitEquiv N₁ N₂ (x i)).1) *
        cycle4TargetInt N₂ (fun i => (bitSplitEquiv N₁ N₂ (x i)).2) := by
  have hR := cycle4Target_add_split N₁ N₂ x
  simp only [cycle4Target_eq_intCast] at hR
  exact_mod_cast hR

/-- Multiplicative tensor product of two `SplitCycleTerm`s (`N₁` and `N₂` → `N₁ + N₂`),
    adding split parameters `p₁ + p₂` and dyadic shifts `h₁ + h₂`. -/
def SplitCycleTerm.tensor {N₁ N₂ : ℕ} (t₁ : SplitCycleTerm N₁) (t₂ : SplitCycleTerm N₂) :
    SplitCycleTerm (N₁ + N₂) :=
  let hq : (N₁ + N₂) - (t₁.p + t₂.p) = (N₁ - t₁.p) + (N₂ - t₂.p) := by
    have := t₁.hp; have := t₂.hp; omega
  let eX := bitSplitEquiv N₁ N₂
  let eA := bitSplitEquiv t₁.p t₂.p
  let eC : Fin (2 ^ ((N₁ + N₂) - (t₁.p + t₂.p))) ≃
      Fin (2 ^ (N₁ - t₁.p)) × Fin (2 ^ (N₂ - t₂.p)) :=
    (Fin.castOrderIso (by rw [hq])).toEquiv.trans (bitSplitEquiv (N₁ - t₁.p) (N₂ - t₂.p))
  { p := t₁.p + t₂.p
    hp := Nat.add_le_add t₁.hp t₂.hp
    h := t₁.h + t₂.h
    t0 := fun x a c => t₁.t0 (eX x).1 (eA a).1 (eC c).1 * t₂.t0 (eX x).2 (eA a).2 (eC c).2
    t1 := fun x a d => t₁.t1 (eX x).1 (eA a).1 (eC d).1 * t₂.t1 (eX x).2 (eA a).2 (eC d).2
    t2 := fun x b d => t₁.t2 (eX x).1 (eA b).1 (eC d).1 * t₂.t2 (eX x).2 (eA b).2 (eC d).2
    t3 := fun x b c => t₁.t3 (eX x).1 (eA b).1 (eC c).1 * t₂.t3 (eX x).2 (eA b).2 (eC c).2 }

theorem SplitCycleTerm.tensor_isPmOne {N₁ N₂ : ℕ} {t₁ : SplitCycleTerm N₁}
    {t₂ : SplitCycleTerm N₂} (h₁ : t₁.IsPmOne) (h₂ : t₂.IsPmOne) :
    (t₁.tensor t₂).IsPmOne := by
  have hmul : ∀ a b : SignType, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := by decide
  exact ⟨fun x a c => hmul _ _ (h₁.1 _ _ _) (h₂.1 _ _ _),
    fun x a d => hmul _ _ (h₁.2.1 _ _ _) (h₂.2.1 _ _ _),
    fun x b d => hmul _ _ (h₁.2.2.1 _ _ _) (h₂.2.2.1 _ _ _),
    fun x b c => hmul _ _ (h₁.2.2.2 _ _ _) (h₂.2.2.2 _ _ _)⟩

/-- Multiplicative evaluation law `(t₁.tensor t₂).eval x = t₁.eval x₁ * t₂.eval x₂`. -/
theorem SplitCycleTerm.tensor_eval {N₁ N₂ : ℕ} (t₁ : SplitCycleTerm N₁) (t₂ : SplitCycleTerm N₂)
    (x : Fin 4 → Fin (2 ^ (N₁ + N₂))) :
    (t₁.tensor t₂).eval x =
      t₁.eval (fun i => (bitSplitEquiv N₁ N₂ (x i)).1) *
        t₂.eval (fun i => (bitSplitEquiv N₁ N₂ (x i)).2) := by
  let hq : (N₁ + N₂) - (t₁.p + t₂.p) = (N₁ - t₁.p) + (N₂ - t₂.p) := by
    have := t₁.hp; have := t₂.hp; omega
  let eX := bitSplitEquiv N₁ N₂
  let eA := bitSplitEquiv t₁.p t₂.p
  let eC : Fin (2 ^ ((N₁ + N₂) - (t₁.p + t₂.p))) ≃
      Fin (2 ^ (N₁ - t₁.p)) × Fin (2 ^ (N₂ - t₂.p)) :=
    (Fin.castOrderIso (by rw [hq])).toEquiv.trans (bitSplitEquiv (N₁ - t₁.p) (N₂ - t₂.p))
  let f₁ (a₁ b₁ : Fin (2 ^ t₁.p)) (c₁ d₁ : Fin (2 ^ (N₁ - t₁.p))) : ℝ :=
    (t₁.t0 (eX (x 0)).1 a₁ c₁ : ℝ) * (t₁.t1 (eX (x 1)).1 a₁ d₁ : ℝ) *
      (t₁.t2 (eX (x 2)).1 b₁ d₁ : ℝ) * (t₁.t3 (eX (x 3)).1 b₁ c₁ : ℝ)
  let f₂ (a₂ b₂ : Fin (2 ^ t₂.p)) (c₂ d₂ : Fin (2 ^ (N₂ - t₂.p))) : ℝ :=
    (t₂.t0 (eX (x 0)).2 a₂ c₂ : ℝ) * (t₂.t1 (eX (x 1)).2 a₂ d₂ : ℝ) *
      (t₂.t2 (eX (x 2)).2 b₂ d₂ : ℝ) * (t₂.t3 (eX (x 3)).2 b₂ c₂ : ℝ)
  have h1 : ∀ {X₁ X₂ : Type} [Fintype X₁] [Fintype X₂] (p : X₁ → ℝ) (q : X₂ → ℝ),
      (∑ z : X₁ × X₂, p z.1 * q z.2) = (∑ x₁, p x₁) * (∑ x₂, q x₂) := by
    intro X₁ X₂ _ _ p q
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    dsimp only
    rw [← Finset.mul_sum]
  have hsum4 : (∑ a : Fin (2 ^ t₁.p) × Fin (2 ^ t₂.p),
      ∑ b : Fin (2 ^ t₁.p) × Fin (2 ^ t₂.p),
      ∑ c : Fin (2 ^ (N₁ - t₁.p)) × Fin (2 ^ (N₂ - t₂.p)),
      ∑ d : Fin (2 ^ (N₁ - t₁.p)) × Fin (2 ^ (N₂ - t₂.p)),
        f₁ a.1 b.1 c.1 d.1 * f₂ a.2 b.2 c.2 d.2) =
      (∑ a₁, ∑ b₁, ∑ c₁, ∑ d₁, f₁ a₁ b₁ c₁ d₁) *
        (∑ a₂, ∑ b₂, ∑ c₂, ∑ d₂, f₂ a₂ b₂ c₂ d₂) := by
    trans (∑ a : Fin (2 ^ t₁.p) × Fin (2 ^ t₂.p),
      ∑ b : Fin (2 ^ t₁.p) × Fin (2 ^ t₂.p),
      ∑ c : Fin (2 ^ (N₁ - t₁.p)) × Fin (2 ^ (N₂ - t₂.p)),
        (∑ d₁, f₁ a.1 b.1 c.1 d₁) * (∑ d₂, f₂ a.2 b.2 c.2 d₂))
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => h1 (f₁ a.1 b.1 c.1) (f₂ a.2 b.2 c.2)
    trans (∑ a : Fin (2 ^ t₁.p) × Fin (2 ^ t₂.p),
      ∑ b : Fin (2 ^ t₁.p) × Fin (2 ^ t₂.p),
        (∑ c₁, ∑ d₁, f₁ a.1 b.1 c₁ d₁) * (∑ c₂, ∑ d₂, f₂ a.2 b.2 c₂ d₂))
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        h1 (fun c₁ => ∑ d₁, f₁ a.1 b.1 c₁ d₁) (fun c₂ => ∑ d₂, f₂ a.2 b.2 c₂ d₂)
    trans (∑ a : Fin (2 ^ t₁.p) × Fin (2 ^ t₂.p),
        (∑ b₁, ∑ c₁, ∑ d₁, f₁ a.1 b₁ c₁ d₁) * (∑ b₂, ∑ c₂, ∑ d₂, f₂ a.2 b₂ c₂ d₂))
    · refine Finset.sum_congr rfl fun a _ =>
        h1 (fun b₁ => ∑ c₁, ∑ d₁, f₁ a.1 b₁ c₁ d₁) (fun b₂ => ∑ c₂, ∑ d₂, f₂ a.2 b₂ c₂ d₂)
    exact h1 (fun a₁ => ∑ b₁, ∑ c₁, ∑ d₁, f₁ a₁ b₁ c₁ d₁)
      (fun a₂ => ∑ b₂, ∑ c₂, ∑ d₂, f₂ a₂ b₂ c₂ d₂)
  change (∑ a, ∑ b, ∑ c, ∑ d,
      ((t₁.t0 (eX (x 0)).1 (eA a).1 (eC c).1 * t₂.t0 (eX (x 0)).2 (eA a).2 (eC c).2 : SignType) : ℝ) *
      ((t₁.t1 (eX (x 1)).1 (eA a).1 (eC d).1 * t₂.t1 (eX (x 1)).2 (eA a).2 (eC d).2 : SignType) : ℝ) *
      ((t₁.t2 (eX (x 2)).1 (eA b).1 (eC d).1 * t₂.t2 (eX (x 2)).2 (eA b).2 (eC d).2 : SignType) : ℝ) *
      ((t₁.t3 (eX (x 3)).1 (eA b).1 (eC c).1 * t₂.t3 (eX (x 3)).2 (eA b).2 (eC c).2 : SignType) : ℝ)) /
      (2 : ℝ) ^ (t₁.h + t₂.h) = _
  have hnum : (∑ a, ∑ b, ∑ c, ∑ d,
      ((t₁.t0 (eX (x 0)).1 (eA a).1 (eC c).1 * t₂.t0 (eX (x 0)).2 (eA a).2 (eC c).2 : SignType) : ℝ) *
      ((t₁.t1 (eX (x 1)).1 (eA a).1 (eC d).1 * t₂.t1 (eX (x 1)).2 (eA a).2 (eC d).2 : SignType) : ℝ) *
      ((t₁.t2 (eX (x 2)).1 (eA b).1 (eC d).1 * t₂.t2 (eX (x 2)).2 (eA b).2 (eC d).2 : SignType) : ℝ) *
      ((t₁.t3 (eX (x 3)).1 (eA b).1 (eC c).1 * t₂.t3 (eX (x 3)).2 (eA b).2 (eC c).2 : SignType) : ℝ)) =
      (∑ a₁, ∑ b₁, ∑ c₁, ∑ d₁, f₁ a₁ b₁ c₁ d₁) *
        (∑ a₂, ∑ b₂, ∑ c₂, ∑ d₂, f₂ a₂ b₂ c₂ d₂) := by
    rw [← Equiv.sum_comp eA.symm]
    simp_rw [Equiv.apply_symm_apply]
    refine (Finset.sum_congr rfl fun a _ => ?_).trans hsum4
    rw [← Equiv.sum_comp eA.symm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Equiv.sum_comp eC.symm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Equiv.sum_comp eC.symm]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Equiv.apply_symm_apply, SignType.coe_mul, f₁, f₂]
    ring
  rw [hnum, pow_add, ← div_mul_div_comm]
  rfl

/-- Strict `±1` bit parity sign `(-1) ^ u.1 : SignType` on `Fin (2 ^ 1)`. -/
private def bitParitySign (u : Fin (2 ^ 1)) : SignType :=
  if u.1 = 0 then 1 else -1

/-- First exact `N = 1` strict-`±1` split term (`p = 0, h = 2`):
    `((-1)^x₀ + (-1)^x₃) * ((-1)^x₁ + (-1)^x₂) / 4`. -/
def splitTermOneVert : SplitCycleTerm 1 where
  p := 0
  hp := by omega
  h := 2
  t0 := fun x _ c => if c.1 = 0 then bitParitySign x else 1
  t1 := fun x _ d => if d.1 = 0 then bitParitySign x else 1
  t2 := fun x _ d => if d.1 = 0 then 1 else bitParitySign x
  t3 := fun x _ c => if c.1 = 0 then 1 else bitParitySign x

/-- Second exact `N = 1` strict-`±1` split term (`p = 1, h = 2`):
    `(1 - (-1)^(x₀ + x₁)) * (1 - (-1)^(x₂ + x₃)) / 4`. -/
def splitTermOneHorz : SplitCycleTerm 1 where
  p := 1
  hp := by omega
  h := 2
  t0 := fun x a _ => if a.1 = 0 then 1 else bitParitySign x
  t1 := fun x a _ => if a.1 = 0 then 1 else -bitParitySign x
  t2 := fun x b _ => if b.1 = 0 then 1 else bitParitySign x
  t3 := fun x b _ => if b.1 = 0 then 1 else -bitParitySign x

private theorem splitTermOneVert_isPmOne : splitTermOneVert.IsPmOne := by
  have hb : ∀ x : Fin (2 ^ 1), bitParitySign x ≠ 0 := by
    intro x; unfold bitParitySign; split_ifs <;> decide
  refine ⟨fun x _ c => ?_, fun x _ d => ?_, fun x _ d => ?_, fun x _ c => ?_⟩ <;>
    dsimp [splitTermOneVert] <;> split_ifs <;> first | exact hb x | decide

private theorem splitTermOneHorz_isPmOne : splitTermOneHorz.IsPmOne := by
  have hb : ∀ x : Fin (2 ^ 1), bitParitySign x ≠ 0 ∧ -bitParitySign x ≠ 0 := by
    intro x; unfold bitParitySign; split_ifs <;> decide
  refine ⟨fun x a _ => ?_, fun x a _ => ?_, fun x b _ => ?_, fun x b _ => ?_⟩ <;>
    dsimp [splitTermOneHorz] <;> split_ifs <;> first | exact (hb x).1 | exact (hb x).2 | decide

private theorem cycle4Target_one_eq_vert_add_horz (y : Fin 4 → Fin (2 ^ 1)) :
    cycle4Target 1 y = splitTermOneVert.eval y + splitTermOneHorz.eval y := by
  rw [cycle4Target_eq_intCast, SplitCycleTerm.eval_eq_intSum_div, SplitCycleTerm.eval_eq_intSum_div]
  have h4 : (4 : ℤ) * cycle4TargetInt 1 y =
      splitTermOneVert.intSum y + splitTermOneHorz.intSum y := by
    have hy0 : y 0 = ![y 0, y 1, y 2, y 3] 0 := rfl
    have hy1 : y 1 = ![y 0, y 1, y 2, y 3] 1 := rfl
    have hy2 : y 2 = ![y 0, y 1, y 2, y 3] 2 := rfl
    have hy3 : y 3 = ![y 0, y 1, y 2, y 3] 3 := rfl
    unfold cycle4TargetInt SplitCycleTerm.intSum
    rw [hy0, hy1, hy2, hy3]
    revert y
    intro y
    generalize y 0 = y0, y 1 = y1, y 2 = y2, y 3 = y3
    revert y0 y1 y2 y3
    decide
  have hR : (4 : ℝ) * (cycle4TargetInt 1 y : ℝ) =
      (splitTermOneVert.intSum y : ℝ) + (splitTermOneHorz.intSum y : ℝ) := by
    exact_mod_cast h4
  have hhV : splitTermOneVert.h = 2 := rfl
  have hhH : splitTermOneHorz.h = 2 := rfl
  rw [hhV, hhH]
  linarith

/-- **Sharpness Witness (`J = 2 ^ N` with strict `±1` tables, `Z = 0, acc = 0`):**
    For every `N : ℕ`, `cycle4Target N` admits an exact `2 ^ N`-term representation by strict `±1`
    `SplitCycleTerm N`s, demonstrating that our `2 ^ N` lower bounds in `C4_2` are tight! -/
theorem cycle4Target_exact_two_pow_terms (N : ℕ) :
    ∃ t : Fin (2 ^ N) → SplitCycleTerm N,
      (∀ j, (t j).IsPmOne) ∧ ∀ x, cycle4Target N x = ∑ j, (t j).eval x := by
  induction N with
  | zero =>
    let t0 : SplitCycleTerm 0 :=
      { p := 0, hp := le_rfl, h := 0,
        t0 := fun _ _ _ => 1, t1 := fun _ _ _ => 1,
        t2 := fun _ _ _ => 1, t3 := fun _ _ _ => 1 }
    have h1ne : (1 : SignType) ≠ 0 := by decide
    have ht0Pm : t0.IsPmOne :=
      ⟨fun _ _ _ => h1ne, fun _ _ _ => h1ne, fun _ _ _ => h1ne, fun _ _ _ => h1ne⟩
    refine ⟨fun _ => t0, fun _ => ht0Pm, fun x => ?_⟩
    have h02 : x 0 = x 2 := Fin.ext (by omega)
    have h13 : x 1 = x 3 := Fin.ext (by omega)
    have hcard : #(univ : Finset (Fin (2 ^ 0))) = 1 := rfl
    simp [cycle4Target, h02, h13, SplitCycleTerm.eval, t0, hcard]
  | succ N ih =>
    obtain ⟨tN, hPm, hEq⟩ := ih
    let base : Fin (2 ^ 1) → SplitCycleTerm 1 := ![splitTermOneVert, splitTermOneHorz]
    have hBasePm : ∀ k : Fin (2 ^ 1), (base k).IsPmOne := by
      intro k
      fin_cases k
      · exact splitTermOneVert_isPmOne
      · exact splitTermOneHorz_isPmOne
    let eIdx : Fin (2 ^ (N + 1)) ≃ Fin (2 ^ N) × Fin (2 ^ 1) := bitSplitEquiv N 1
    refine ⟨fun j => (tN (eIdx j).1).tensor (base (eIdx j).2),
      fun j => SplitCycleTerm.tensor_isPmOne (hPm _) (hBasePm _), fun x => ?_⟩
    rw [cycle4Target_add_split N 1 x, hEq, cycle4Target_one_eq_vert_add_horz]
    have hBaseSum : ∀ y, splitTermOneVert.eval y + splitTermOneHorz.eval y =
        ∑ k : Fin (2 ^ 1), (base k).eval y := by
      intro y
      simp [base, Fin.sum_univ_two]
    rw [hBaseSum, ← Equiv.sum_comp eIdx.symm]
    simp_rw [Equiv.apply_symm_apply]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ => ((tN j₁).tensor_eval (base j₂) x).symm

/-- Remainder padding (`M → M + r`): any `ApproxCycle4ModZ M J θ acc` lifts to `M + r` bits with
    `J * 2 ^ r` terms (sharpening MIT's `J * 4 ^ r` remainder bound in `P/M13128.v758983`!) and
    identical phase `θ` and accuracy `acc`. -/
theorem ApproxCycle4ModZ.pad_remainder {M J : ℕ} {θ acc : ℝ} (r : ℕ)
    (H : ApproxCycle4ModZ M J θ acc) :
    ApproxCycle4ModZ (M + r) (J * 2 ^ r) θ acc := by
  obtain ⟨t, Z, hZ⟩ := H
  obtain ⟨s, -, hsEq⟩ := cycle4Target_exact_two_pow_terms r
  let eJ : Fin (J * 2 ^ r) ≃ Fin J × Fin (2 ^ r) := finProdFinEquiv.symm
  refine ⟨fun idx => (t (eJ idx).1).tensor (s (eJ idx).2),
    fun x => Z (fun i => (bitSplitEquiv M r (x i)).1) *
      cycle4TargetInt r (fun i => (bitSplitEquiv M r (x i)).2), fun x => ?_⟩
  let x₁ : Fin 4 → Fin (2 ^ M) := fun i => (bitSplitEquiv M r (x i)).1
  let x₂ : Fin 4 → Fin (2 ^ r) := fun i => (bitSplitEquiv M r (x i)).2
  have hsum : (∑ idx : Fin (J * 2 ^ r), ((t (eJ idx).1).tensor (s (eJ idx).2)).eval x) =
      (∑ j : Fin J, (t j).eval x₁) * cycle4Target r x₂ := by
    rw [← Equiv.sum_comp eJ.symm]
    simp_rw [Equiv.apply_symm_apply]
    rw [Fintype.sum_prod_type, hsEq x₂, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => (t j).tensor_eval (s k) x
  have heq : θ * cycle4Target (M + r) x -
      (∑ idx : Fin (J * 2 ^ r), ((t (eJ idx).1).tensor (s (eJ idx).2)).eval x) -
      ((Z x₁ * cycle4TargetInt r x₂ : ℤ) : ℝ) =
      (θ * cycle4Target M x₁ - ∑ j, (t j).eval x₁ - (Z x₁ : ℝ)) * cycle4Target r x₂ := by
    rw [cycle4Target_add_split M r x, hsum]
    push_cast
    rw [← cycle4Target_eq_intCast]
    ring
  rw [heq, abs_mul]
  have hle1 := abs_cycle4Target_le_one r x₂
  have h0 : 0 ≤ acc := (abs_nonneg _).trans (hZ x₁)
  calc |θ * cycle4Target M x₁ - ∑ j, (t j).eval x₁ - (Z x₁ : ℝ)| * |cycle4Target r x₂|
      ≤ acc * 1 := mul_le_mul (hZ x₁) hle1 (abs_nonneg _) h0
    _ = acc := mul_one acc

/-- Clean-room `P/M84683.w404808` Euclidean Division `n = l * L + r` Block-Tensor Amplification:
    if block multiples `l * L` (`l ≥ l₀`) admit `mod ℤ` approximations with `J ≤ exp((η / 2) * n)`
    terms and error `exp(-2 * L * C * l)`, then every sufficiently large `n` admits an `ApproxCycle4ModZ`
    within `exp(η * n)` terms and accuracy `exp(-C * n)`. -/
theorem block_tensor_amplification_modZ {L l₀ : ℕ} {η C : ℝ}
    (hL : 1 ≤ L) (hη : 0 < η) (hC : 0 ≤ C)
    (hBlocks : ∀ (l : ℕ), l₀ ≤ l → ∀ θ : ℝ, ∃ J : ℕ,
      (J : ℝ) ≤ Real.exp ((η / 2) * ((l * L : ℕ) : ℝ)) ∧
        ApproxCycle4ModZ (l * L) J θ (Real.exp (-(2 * (L : ℝ) * C * (l : ℝ))))) :
    ∀ (n : ℕ), max L (max (L * l₀) ⌈(2 / η) * (2 : ℝ) ^ L⌉₊) ≤ n → ∀ θ : ℝ,
      ∃ J' : ℕ, (J' : ℝ) ≤ Real.exp (η * (n : ℝ)) ∧
        ApproxCycle4ModZ n J' θ (Real.exp (-C * (n : ℝ))) := by
  intro n hn θ
  have hnL : L ≤ n := (le_max_left _ _).trans hn
  have hnRest : max (L * l₀) ⌈(2 / η) * (2 : ℝ) ^ L⌉₊ ≤ n := (le_max_right _ _).trans hn
  have hnL0 : L * l₀ ≤ n := (le_max_left _ _).trans hnRest
  have hnCeil : ⌈(2 / η) * (2 : ℝ) ^ L⌉₊ ≤ n := (le_max_right _ _).trans hnRest
  set l := n / L
  set r := n % L
  have hdiv : l * L + r = n := by rw [mul_comm]; exact Nat.div_add_mod n L
  have hr : r < L := Nat.mod_lt n (by omega)
  have hl_ge : l₀ ≤ l := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hnL0)
  have hl_pos : 1 ≤ l := (Nat.one_le_div_iff (by omega)).mpr hnL
  obtain ⟨J, hJ, hA⟩ := hBlocks l hl_ge θ
  have hPad : ApproxCycle4ModZ n (J * 2 ^ r) θ (Real.exp (-(2 * (L : ℝ) * C * (l : ℝ)))) := by
    have hPad0 := hA.pad_remainder r
    rwa [hdiv] at hPad0
  have hnl : (n : ℝ) ≤ 2 * (L : ℝ) * (l : ℝ) := by
    have hnat : n ≤ 2 * L * l := by nlinarith [hdiv, hr, hl_pos]
    exact_mod_cast hnat
  refine ⟨J * 2 ^ r, ?_, hPad.mono ?_⟩
  · have hE : Real.exp (η * (n : ℝ)) =
        Real.exp ((η / 2) * (n : ℝ)) * Real.exp ((η / 2) * (n : ℝ)) := by
      rw [← Real.exp_add]; ring_nf
    rw [hE, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · refine hJ.trans (Real.exp_le_exp.mpr ?_)
      have hle_n : ((l * L : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : l * L ≤ n)
      nlinarith
    · have hrpow : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hr.le
      have hnR : (2 / η) * (2 : ℝ) ^ L ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hnCeil)
      have hmul_η : (2 : ℝ) ^ L ≤ (η / 2) * (n : ℝ) := by
        have := (div_le_iff₀ hη).mp (show (2 * (2 : ℝ) ^ L) / η ≤ (n : ℝ) by
          simpa [div_mul_eq_mul_div] using hnR)
        linarith
      exact hrpow.trans (hmul_η.trans ((le_add_of_nonneg_right zero_le_one).trans
        (Real.add_one_le_exp ((η / 2) * (n : ℝ)))))
  · refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left hnl hC
    linarith

/-- Helper: `Real.exp (-x) ≤ 1 / 2 ^ k` whenever `(k : ℝ) ≤ x` (clean-room `P/M84683.w854259`). -/
private theorem exp_neg_le_one_div_two_pow {k : ℕ} {x : ℝ} (h : (k : ℝ) ≤ x) :
    Real.exp (-x) ≤ 1 / (2 : ℝ) ^ k := by
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  rw [one_div, ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_nat_mul, ← Real.exp_neg,
    Real.exp_le_exp]
  nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))]

/-- **Exact Clean-Room Contrapositive of `P/M84683.w404808` / `w026558.w481863`:**
    An asymptotic exponential `mod ℤ` lower bound against `Cycle_4` forces a quantitative
    per-block non-compression gap on infinitely many block counts `l` for every block size `L ≥ 1`! -/
theorem block_tensor_noncompression_of_exp_lower_bound
    (hExpLB : ∃ (δ : ℝ) (C : ℕ), 0 < δ ∧ ∃ᶠ n : ℕ in Filter.atTop, ∀ J : ℕ,
      (J : ℝ) ≤ (2 : ℝ) ^ (δ * (n : ℝ)) →
        ¬ ApproxCycle4ModZ n J (1 / (2 : ℝ) ^ (C * n)) (1 / (2 : ℝ) ^ (2 * C * n)))
    (L : ℕ) (hL : 1 ≤ L) :
    ∃ (δ : ℝ) (C : ℕ), 0 < δ ∧ ∀ l₀ : ℕ, ∃ l ≥ max l₀ 1, ∃ θ : ℝ, ∀ J : ℕ,
      (J : ℝ) ≤ Real.exp ((δ * Real.log 2 / 2) * ((l * L : ℕ) : ℝ)) →
        ¬ ApproxCycle4ModZ (l * L) J θ
            (Real.exp (-(2 * (L : ℝ) * (2 * (C : ℝ) + 1) * (l : ℝ)))) := by
  obtain ⟨δ, C, hδ, hFreq⟩ := hExpLB
  refine ⟨δ, C, hδ, fun l₀ => ?_⟩
  by_contra hAll
  push Not at hAll
  set η : ℝ := δ * Real.log 2
  have hη : 0 < η := mul_pos hδ (Real.log_pos (by norm_num))
  set C' : ℝ := 2 * (C : ℝ) + 1
  have hC' : 0 ≤ C' := by positivity
  let N₀ : ℕ := max (L * max l₀ 1) (max L ⌈(2 / η) * (2 : ℝ) ^ L⌉₊)
  obtain ⟨n, hnLB, hnGe⟩ := (hFreq.and_eventually (Filter.eventually_ge_atTop N₀)).exists
  have hnL : L ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hnGe
  have hl_pos : 1 ≤ n / L := (Nat.one_le_div_iff (by omega)).mpr hnL
  have hl_ge : max l₀ 1 ≤ n / L := by
    refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
    rw [mul_comm]
    exact (le_max_left _ _).trans hnGe
  set l := n / L
  set r := n % L
  have hdiv : l * L + r = n := by rw [mul_comm]; exact Nat.div_add_mod n L
  have hr : r < L := Nat.mod_lt n (by omega)
  obtain ⟨J, hJ, hA⟩ := hAll l hl_ge (1 / (2 : ℝ) ^ (C * n))
  have hPad : ApproxCycle4ModZ n (J * 2 ^ r) (1 / (2 : ℝ) ^ (C * n))
      (Real.exp (-(2 * (L : ℝ) * C' * (l : ℝ)))) := by
    have hPad0 := hA.pad_remainder r
    rwa [hdiv] at hPad0
  have hJR : ((J * 2 ^ r : ℕ) : ℝ) ≤ (2 : ℝ) ^ (δ * (n : ℝ)) := by
    have hpow : (2 : ℝ) ^ (δ * (n : ℝ)) = Real.exp (η * (n : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      congr 1
      simp only [η]
      ring
    rw [hpow]
    have hE : Real.exp (η * (n : ℝ)) =
        Real.exp ((η / 2) * (n : ℝ)) * Real.exp ((η / 2) * (n : ℝ)) := by
      rw [← Real.exp_add]; ring_nf
    rw [hE, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · refine hJ.trans (Real.exp_le_exp.mpr ?_)
      have hle_n : ((l * L : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : l * L ≤ n)
      nlinarith
    · have hrpow : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hr.le
      have hnCeil : ⌈(2 / η) * (2 : ℝ) ^ L⌉₊ ≤ n :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hnGe
      have hnR : (2 / η) * (2 : ℝ) ^ L ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hnCeil)
      have hmul_η : (2 : ℝ) ^ L ≤ (η / 2) * (n : ℝ) := by
        have := (div_le_iff₀ hη).mp (show (2 * (2 : ℝ) ^ L) / η ≤ (n : ℝ) by
          simpa [div_mul_eq_mul_div] using hnR)
        linarith
      exact hrpow.trans (hmul_η.trans ((le_add_of_nonneg_right zero_le_one).trans
        (Real.add_one_le_exp ((η / 2) * (n : ℝ)))))
  have hAcc_le : Real.exp (-(2 * (L : ℝ) * C' * (l : ℝ))) ≤
      1 / (2 : ℝ) ^ (2 * C * n) := by
    have hnl : (n : ℝ) ≤ 2 * (L : ℝ) * (l : ℝ) := by
      have hnat : n ≤ 2 * L * l := by nlinarith [hdiv, hr, hl_pos]
      exact_mod_cast hnat
    have h1 : Real.exp (-(2 * (L : ℝ) * C' * (l : ℝ))) ≤ Real.exp (-(C' * (n : ℝ))) := by
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hnl hC'
      linarith
    refine h1.trans (exp_neg_le_one_div_two_pow ?_)
    simp only [C']
    push_cast
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
  exact hnLB (J * 2 ^ r) hJR (hPad.mono hAcc_le)

end C4_3

/-!
## Section `C4_4`: Ultrafilter-Free, Zorn-Free 4-Point & Countable Cone Separation
Replacing `Q/M19235.Cone.v054060` (Tychonoff + `Ultrafilter.of atTop`) and `P/M51174.w389242`
(Zorn's Lemma) with explicit 1D Bolzano–Weierstrass interval bisection, Cantor diagonalization,
and `Nat`-inductive Riesz/Hahn–Banach cone extension.
-/
section C4_4

/-- Single step of 1D Bolzano–Weierstrass interval bisection on `[p.1, p.2]`. -/
noncomputable def bisectStep (x : ℕ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := by
  classical
  exact if ∀ N : ℕ, ∃ n ≥ N, p.1 ≤ x n ∧ x n ≤ (p.1 + p.2) / 2
    then (p.1, (p.1 + p.2) / 2)
    else ((p.1 + p.2) / 2, p.2)

/-- Iterated interval sequence `[lo_m, hi_m]` starting from `[a, b]`. -/
noncomputable def bisectSeq (a b : ℝ) (x : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (a, b)
  | m + 1 => bisectStep x (bisectSeq a b x m)

private theorem bisectSeq_spec {a b : ℝ} (hab : a ≤ b) (x : ℕ → ℝ)
    (hx : ∀ n, a ≤ x n ∧ x n ≤ b) :
    (∀ m, (bisectSeq a b x m).1 ≤ (bisectSeq a b x (m + 1)).1 ∧
          (bisectSeq a b x (m + 1)).2 ≤ (bisectSeq a b x m).2) ∧
    (∀ m, (bisectSeq a b x m).2 - (bisectSeq a b x m).1 = (b - a) / (2 : ℝ) ^ m) ∧
    (∀ m N, ∃ n ≥ N, (bisectSeq a b x m).1 ≤ x n ∧ x n ≤ (bisectSeq a b x m).2) := by
  have hlen : ∀ m, (bisectSeq a b x m).2 - (bisectSeq a b x m).1 = (b - a) / (2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp [bisectSeq]
    | succ m ih =>
      simp only [bisectSeq, bisectStep]
      split_ifs <;> dsimp only <;> rw [pow_succ] <;> field_simp at ih ⊢ <;> linarith
  have hle : ∀ m, (bisectSeq a b x m).1 ≤ (bisectSeq a b x m).2 := by
    intro m
    have h0 : 0 ≤ (b - a) / (2 : ℝ) ^ m := div_nonneg (sub_nonneg.mpr hab) (by positivity)
    linarith [hlen m]
  refine ⟨fun m => ?_, hlen, fun m => ?_⟩
  · have hm := hle m
    simp only [bisectSeq, bisectStep]
    split_ifs <;> dsimp only <;> constructor <;> linarith
  · induction m with
    | zero => exact fun N => ⟨N, le_rfl, (hx N).1, (hx N).2⟩
    | succ m ih =>
      intro N
      simp only [bisectSeq, bisectStep]
      split_ifs with hleft
      · exact hleft N
      · push Not at hleft
        obtain ⟨N₀, hN₀⟩ := hleft
        obtain ⟨n, hnMax, hnLo, hnHi⟩ := ih (max N N₀)
        refine ⟨n, (le_max_left N N₀).trans hnMax, ?_, hnHi⟩
        have hgt := hN₀ n ((le_max_right N N₀).trans hnMax) hnLo
        exact hgt.le

/-- **Constructive/Sequential 1D Bolzano–Weierstrass Theorem (`[a, b] ⊆ ℝ`):**
    Proved directly via interval bisection with explicit geometric rate `(b - a) / 2 ^ m`
    (**zero `IsCompact`, zero `Ultrafilter`, zero Zorn**). -/
theorem bolzano_weierstrass_Icc {a b : ℝ} (hab : a ≤ b) (x : ℕ → ℝ)
    (hx : ∀ n, a ≤ x n ∧ x n ≤ b) :
    ∃ (φ : ℕ → ℕ) (L : ℝ),
      StrictMono φ ∧ a ≤ L ∧ L ≤ b ∧
      (∀ m : ℕ, |x (φ m) - L| ≤ (b - a) / (2 : ℝ) ^ m) ∧
      Filter.Tendsto (fun m => x (φ m)) Filter.atTop (𝓝 L) := by
  obtain ⟨hstep, hlen, hinf⟩ := bisectSeq_spec hab x hx
  have hmono_lo : Monotone (fun m => (bisectSeq a b x m).1) :=
    monotone_nat_of_le_succ fun m => (hstep m).1
  have hanti_hi : Antitone (fun m => (bisectSeq a b x m).2) :=
    antitone_nat_of_succ_le fun m => (hstep m).2
  have hlo_le_hi : ∀ k m, (bisectSeq a b x k).1 ≤ (bisectSeq a b x m).2 := by
    intro k m
    have hmm : (bisectSeq a b x m).1 ≤ (bisectSeq a b x m).2 := by
      have : 0 ≤ (b - a) / (2 : ℝ) ^ m := div_nonneg (sub_nonneg.mpr hab) (by positivity)
      linarith [hlen m]
    rcases le_total k m with hkm | hmk
    · exact (hmono_lo hkm).trans hmm
    · have hkk : (bisectSeq a b x k).1 ≤ (bisectSeq a b x k).2 := by
        have : 0 ≤ (b - a) / (2 : ℝ) ^ k := div_nonneg (sub_nonneg.mpr hab) (by positivity)
        linarith [hlen k]
      exact hkk.trans (hanti_hi hmk)
  let φ : ℕ → ℕ := fun m =>
    Nat.recOn m (Classical.choose (hinf 0 0))
      (fun k prev => Classical.choose (hinf (k + 1) (prev + 1)))
  have hφ_strict : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun m => ?_
    have hspec := (Classical.choose_spec (hinf (m + 1) (φ m + 1))).1
    change φ m < Classical.choose (hinf (m + 1) (φ m + 1))
    omega
  have hφ_mem : ∀ m, (bisectSeq a b x m).1 ≤ x (φ m) ∧ x (φ m) ≤ (bisectSeq a b x m).2 := by
    intro m
    cases m with
    | zero => exact (Classical.choose_spec (hinf 0 0)).2
    | succ k => exact (Classical.choose_spec (hinf (k + 1) (φ k + 1))).2
  let S : Set ℝ := Set.range fun m => (bisectSeq a b x m).1
  have hS_ne : S.Nonempty := ⟨a, 0, rfl⟩
  have hS_bdd : BddAbove S := ⟨b, by
    rintro _ ⟨k, rfl⟩
    exact hlo_le_hi k 0⟩
  let L : ℝ := sSup S
  have hL_lo : ∀ m, (bisectSeq a b x m).1 ≤ L := fun m => le_csSup hS_bdd ⟨m, rfl⟩
  have hL_hi : ∀ m, L ≤ (bisectSeq a b x m).2 := fun m =>
    csSup_le hS_ne (by rintro _ ⟨k, rfl⟩; exact hlo_le_hi k m)
  have haL : a ≤ L := hL_lo 0
  have hLb : L ≤ b := hL_hi 0
  have hrate : ∀ m : ℕ, |x (φ m) - L| ≤ (b - a) / (2 : ℝ) ^ m := by
    intro m
    rw [← hlen m, abs_le]
    have hxm := hφ_mem m
    have hLm1 := hL_lo m
    have hLm2 := hL_hi m
    constructor <;> linarith
  have htend : Filter.Tendsto (fun m => x (φ m)) Filter.atTop (𝓝 L) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Filter.Tendsto (fun m : ℕ => (b - a) * ((1 / 2 : ℝ) ^ m)) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (b - a)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) h0
    rw [Real.norm_eq_abs, one_div_pow]
    simpa [div_eq_mul_inv] using hrate m
  exact ⟨φ, L, hφ_strict, haL, hLb, hrate, htend⟩

/-- **Explicit `Nat.rec` Cantor Diagonal Subsequence Theorem (`ℕ → ℕ → ℝ`):**
    Extracts a single strictly increasing diagonal subsequence `diag : ℕ → ℕ` along which
    every coordinate sequence `f i` (`i : ℕ`) converges to `L i ∈ [a i, b i]` with explicit
    rate `(b i - a i) / 2 ^ m` for all `m ≥ i` (**zero Tychonoff, zero `Ultrafilter`**). -/
theorem cantor_diagonal_subseq (a b : ℕ → ℝ) (hab : ∀ i, a i ≤ b i)
    (f : ℕ → ℕ → ℝ) (hf : ∀ i n, a i ≤ f i n ∧ f i n ≤ b i) :
    ∃ (diag : ℕ → ℕ) (L : ℕ → ℝ),
      StrictMono diag ∧
      (∀ i, a i ≤ L i ∧ L i ≤ b i) ∧
      (∀ i m, i ≤ m → |f i (diag m) - L i| ≤ (b i - a i) / (2 : ℝ) ^ m) ∧
      (∀ i, Filter.Tendsto (fun m => f i (diag m)) Filter.atTop (𝓝 (L i))) := by
  let Stage := { ψ : ℕ → ℕ // StrictMono ψ }
  have step : ∀ (i : ℕ) (prev : Stage),
      ∃ (σ : ℕ → ℕ) (Li : ℝ), StrictMono σ ∧ a i ≤ Li ∧ Li ≤ b i ∧
        ∀ m, |f i (prev.1 (σ m)) - Li| ≤ (b i - a i) / (2 : ℝ) ^ m := by
    intro i prev
    obtain ⟨σ, Li, hσ, haLi, hLib, hrate, -⟩ :=
      bolzano_weierstrass_Icc (hab i) (fun n => f i (prev.1 n)) (fun n => hf i (prev.1 n))
    exact ⟨σ, Li, hσ, haLi, hLib, hrate⟩
  let chain : ℕ → Stage := fun i =>
    Nat.recOn i
      ⟨Classical.choose (step 0 ⟨id, strictMono_id⟩),
        (Classical.choose_spec (step 0 ⟨id, strictMono_id⟩)).choose_spec.1⟩
      (fun k prev =>
        let σ := Classical.choose (step (k + 1) prev)
        have hσ : StrictMono σ := (Classical.choose_spec (step (k + 1) prev)).choose_spec.1
        ⟨prev.1 ∘ σ, prev.2.comp hσ⟩)
  let L : ℕ → ℝ := fun i =>
    match i with
    | 0 => (Classical.choose_spec (step 0 ⟨id, strictMono_id⟩)).choose
    | k + 1 => (Classical.choose_spec (step (k + 1) (chain k))).choose
  have hL_bdd : ∀ i, a i ≤ L i ∧ L i ≤ b i := by
    intro i
    cases i with
    | zero =>
      have hs := (Classical.choose_spec (step 0 ⟨id, strictMono_id⟩)).choose_spec
      exact ⟨hs.2.1, hs.2.2.1⟩
    | succ k =>
      have hs := (Classical.choose_spec (step (k + 1) (chain k))).choose_spec
      exact ⟨hs.2.1, hs.2.2.1⟩
  have hchain_rate : ∀ i m, |f i ((chain i).1 m) - L i| ≤ (b i - a i) / (2 : ℝ) ^ m := by
    intro i
    cases i with
    | zero =>
      exact (Classical.choose_spec (step 0 ⟨id, strictMono_id⟩)).choose_spec.2.2.2
    | succ k =>
      exact (Classical.choose_spec (step (k + 1) (chain k))).choose_spec.2.2.2
  have hsub : ∀ i d, ∃ τ : ℕ → ℕ, StrictMono τ ∧ (chain (i + d)).1 = (chain i).1 ∘ τ := by
    intro i d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨τ, hτ, heq⟩ := ih
      let σ := Classical.choose (step (i + d + 1) (chain (i + d)))
      have hσ : StrictMono σ :=
        (Classical.choose_spec (step (i + d + 1) (chain (i + d)))).choose_spec.1
      refine ⟨τ ∘ σ, hτ.comp hσ, ?_⟩
      change (chain (i + d)).1 ∘ σ = (chain i).1 ∘ (τ ∘ σ)
      rw [heq]
      rfl
  let diag : ℕ → ℕ := fun m => (chain m).1 m
  have hdiag_mono : StrictMono diag := by
    refine strictMono_nat_of_lt_succ fun m => ?_
    let σ := Classical.choose (step (m + 1) (chain m))
    have hσ : StrictMono σ := (Classical.choose_spec (step (m + 1) (chain m))).choose_spec.1
    have hle : m + 1 ≤ σ (m + 1) := hσ.id_le (m + 1)
    exact (chain m).2 (Nat.lt_succ_self m |>.trans_le hle)
  have hdiag_rate : ∀ i m, i ≤ m → |f i (diag m) - L i| ≤ (b i - a i) / (2 : ℝ) ^ m := by
    intro i m him
    obtain ⟨τ, hτ, heq⟩ := hsub i (m - i)
    have hmi : i + (m - i) = m := Nat.add_sub_cancel' him
    have heq' : (chain m).1 = (chain i).1 ∘ τ := by rwa [hmi] at heq
    have hdm : diag m = (chain i).1 (τ m) := congrFun heq' m
    rw [hdm]
    refine (hchain_rate i (τ m)).trans ?_
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr (hab i)) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (hτ.id_le m))
  have hdiag_tend : ∀ i, Filter.Tendsto (fun m => f i (diag m)) Filter.atTop (𝓝 (L i)) := by
    intro i
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Filter.Tendsto (fun m : ℕ => (b i - a i) * ((1 / 2 : ℝ) ^ m)) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (b i - a i)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((Filter.eventually_ge_atTop i).mono fun m hm => ?_) h0
    rw [Real.norm_eq_abs, one_div_pow]
    simpa [div_eq_mul_inv] using hdiag_rate i m hm
  exact ⟨diag, L, hdiag_mono, hL_bdd, hdiag_rate, hdiag_tend⟩

/-- Sequentially closed Strassen cone on a countable tensor monoid `M`
    (ultrafilter-free clean-room counterpart to `Q/M19235.Cone`). -/
structure SeqCone {M : Type*} [Mul M] [One M] (c : M → ℝ) (C : Set (M → ℝ)) : Prop where
  seq_closed : ∀ (q : ℕ → M → ℝ) (g : M → ℝ),
    (∀ m, q m ∈ C) → (∀ u, Filter.Tendsto (fun m => q m u) Filter.atTop (𝓝 (g u))) → g ∈ C
  add : ∀ f ∈ C, ∀ g ∈ C, f + g ∈ C
  smul : ∀ f ∈ C, ∀ a : ℝ, 0 ≤ a → a • f ∈ C
  tr : ∀ f ∈ C, ∀ S, (fun U => f (S * U)) ∈ C
  comm : ∀ f ∈ C, ∀ S T U, f (S * (T * U)) = f (T * (S * U))
  one : ∀ f ∈ C, ∀ S, f (S * 1) = f S
  bdd : ∀ f ∈ C, ∀ U, 0 ≤ f U ∧ f U ≤ c U * f 1

/-- **Ultrafilter-Free Countable Replacement for `Q/M19235.Cone.v054060`:**
    Replaces `isCompact_univ_pi` (Tychonoff) + `(Ultrafilter.of atTop).map q` with
    `cantor_diagonal_subseq` along any surjective enumeration `enum : ℕ → M`! -/
theorem SeqCone.limit_of_approx_ineq {M : Type*} [Mul M] [One M] [Countable M]
    {c : M → ℝ} {C : Set (M → ℝ)} (hC : SeqCone c C)
    (R : Set (ℝ × M × ℝ × M)) (e : ℝ × M × ℝ × M → ℝ)
    (H : ∀ ε > 0, ∃ f ∈ C, 0 < f 1 ∧
      ∀ r ∈ R, r.1 * f r.2.1 ≤ r.2.2.1 * f r.2.2.2 + ε * e r * f 1) :
    ∃ g ∈ C, g 1 = 1 ∧ ∀ r ∈ R, r.1 * g r.2.1 ≤ r.2.2.1 * g r.2.2.2 := by
  have : Nonempty M := ⟨1⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat M
  choose p hpC hp1 hpR using fun n : ℕ => H (1 / ((n : ℝ) + 1)) (by positivity)
  let q : ℕ → M → ℝ := fun n => (p n 1)⁻¹ • p n
  have hqC : ∀ n, q n ∈ C := fun n => hC.smul _ (hpC n) _ (inv_nonneg.mpr (hp1 n).le)
  have hq1 : ∀ n, q n 1 = 1 := fun n => by simp [q, (hp1 n).ne']
  have hqbdd : ∀ i n, 0 ≤ q n (enum i) ∧ q n (enum i) ≤ c (enum i) := by
    intro i n
    have hb := hC.bdd (q n) (hqC n) (enum i)
    rwa [hq1 n, mul_one] at hb
  have h0c : ∀ i, 0 ≤ c (enum i) := fun i => (hqbdd i 0).1.trans (hqbdd i 0).2
  obtain ⟨diag, L, hdiag_mono, -, -, htend⟩ :=
    cantor_diagonal_subseq (fun _ => 0) (fun i => c (enum i)) h0c
      (fun i n => q n (enum i)) hqbdd
  choose idx hidx using henum
  let g : M → ℝ := fun u => L (idx u)
  have hgtend : ∀ u : M, Filter.Tendsto (fun m => q (diag m) u) Filter.atTop (𝓝 (g u)) := by
    intro u
    have h := htend (idx u)
    rwa [hidx u] at h
  have hgC : g ∈ C := hC.seq_closed (fun m => q (diag m)) g (fun m => hqC (diag m)) hgtend
  have hg1 : g 1 = 1 :=
    tendsto_nhds_unique (hgtend 1) (tendsto_const_nhds.congr fun m => (hq1 (diag m)).symm)
  refine ⟨g, hgC, hg1, fun r hr => ?_⟩
  have hε : Filter.Tendsto (fun m : ℕ => 1 / ((diag m : ℝ) + 1)) Filter.atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hdiag_mono.tendsto_atTop
  have hRHS : Filter.Tendsto
      (fun m => r.2.2.1 * q (diag m) r.2.2.2 + (1 / ((diag m : ℝ) + 1)) * e r)
      Filter.atTop (𝓝 (r.2.2.1 * g r.2.2.2)) := by
    simpa using ((hgtend r.2.2.2).const_mul r.2.2.1).add (hε.mul_const (e r))
  refine le_of_tendsto_of_tendsto' ((hgtend r.2.1).const_mul r.1) hRHS fun m => ?_
  have hstep := mul_le_mul_of_nonneg_left (hpR (diag m) r hr) (inv_nonneg.mpr (hp1 (diag m)).le)
  simp only [q, Pi.smul_apply, smul_eq_mul]
  linear_combination hstep + (1 / ((diag m : ℝ) + 1) * e r) * inv_mul_cancel₀ (hp1 (diag m)).ne'

/-- **Subadditive Log-Rank Tower Sequential Extraction:**
    For any subadditive log-rank tower `c : ℕ → ℝ` (`c (m + n) ≤ c m + c n`, `0 ≤ c n ≤ B * n`)
    sitting at height `c n ≥ δ * n` (`δ > 0`) above the split-tree cone for all `n ≥ 1`,
    1D Bolzano–Weierstrass extracts a strictly increasing subsequence and asymptotic valuation
    rate `L ≥ δ > 0` (**zero `Ultrafilter`, zero Zorn**). -/
theorem subadditive_log_rank_asymptotic_gap {c : ℕ → ℝ} {δ B : ℝ}
    (hδ : 0 < δ) (hsub : ∀ m n, c (m + n) ≤ c m + c n)
    (hlo : ∀ n : ℕ, 1 ≤ n → δ * (n : ℝ) ≤ c n)
    (hhi : ∀ n : ℕ, c n ≤ B * (n : ℝ)) :
    ∃ (φ : ℕ → ℕ) (L : ℝ),
      StrictMono φ ∧ δ ≤ L ∧ L ≤ B ∧ 0 < L ∧
      (∀ m n, c (m + n) ≤ c m + c n) ∧
      Filter.Tendsto (fun k => c (φ k + 1) / ((φ k : ℝ) + 1)) Filter.atTop (𝓝 L) := by
  have hδB : δ ≤ B := by
    have h1 := hlo 1 le_rfl
    have h2 := hhi 1
    simp at h1 h2
    exact h1.trans h2
  let q : ℕ → ℝ := fun n => c (n + 1) / ((n : ℝ) + 1)
  have hq : ∀ n, δ ≤ q n ∧ q n ≤ B := by
    intro n
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    constructor
    · rw [le_div_iff₀ hpos]
      simpa [hcast] using hlo (n + 1) (Nat.succ_pos n)
    · rw [div_le_iff₀ hpos]
      simpa [hcast] using hhi (n + 1)
  obtain ⟨φ, L, hφ, hδL, hLB, -, htend⟩ := bolzano_weierstrass_Icc hδB q hq
  exact ⟨φ, L, hφ, hδL, hLB, hδ.trans_le hδL, hsub, htend⟩

/-- Sublinear upper-envelope gauge `p : E → ℝ` on a real vector space `E`. -/
structure SublinearGauge {E : Type*} [AddCommGroup E] [Module ℝ E] (p : E → ℝ) : Prop where
  zero : p 0 = 0
  add : ∀ x y : E, p (x + y) ≤ p x + p y
  smul_nonneg : ∀ (t : ℝ) (x : E), 0 ≤ t → p (t • x) = t * p x

theorem SublinearGauge.neg_le {E : Type*} [AddCommGroup E] [Module ℝ E] {p : E → ℝ}
    (hp : SublinearGauge p) (x : E) : -p (-x) ≤ p x := by
  have h0 : 0 ≤ p x + p (-x) := by
    rw [← hp.zero, show (0 : E) = x + (-x) by abel]
    exact hp.add x (-x)
  linarith

/-- Recursive 1-step Riesz / Hahn–Banach coordinate values along a countable catalog `gen : ℕ → E`,
    pinned at `α 0 = -p (-gen 0)` on the target element `gen 0` (`[Cycle_4]`). -/
noncomputable def rieszCoordSeq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : E → ℝ) (gen : ℕ → E) : ∀ k : ℕ, Fin (k + 1) → ℝ
  | 0 => fun _ => -p (-gen 0)
  | k + 1 =>
      let prev := rieszCoordSeq p gen k
      let α_next : ℝ :=
        sSup (Set.range fun u : Fin (k + 1) → ℝ =>
          (∑ i : Fin (k + 1), u i * prev i) -
            p ((∑ i : Fin (k + 1), u i • gen i.1) - gen (k + 1)))
      Fin.snoc prev α_next

private theorem rieszCoordSeq_bound {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : E → ℝ} (hp : SublinearGauge p) (gen : ℕ → E) :
    ∀ (k : ℕ) (u : Fin (k + 1) → ℝ),
      (∑ i : Fin (k + 1), u i * rieszCoordSeq p gen k i) ≤
        p (∑ i : Fin (k + 1), u i • gen i.1) := by
  intro k
  induction k with
  | zero =>
    intro u
    have hL : (∑ i : Fin 1, u i * rieszCoordSeq p gen 0 i) = u 0 * (-p (-gen 0)) := by
      simp [rieszCoordSeq]
    have hR : (∑ i : Fin 1, u i • gen i.1) = u 0 • gen 0 := by simp
    change (∑ i : Fin 1, u i * rieszCoordSeq p gen 0 i) ≤ p (∑ i : Fin 1, u i • gen i.1)
    rw [hL, hR]
    rcases le_or_gt 0 (u 0) with hu | hu
    · rw [hp.smul_nonneg (u 0) (gen 0) hu]
      exact mul_le_mul_of_nonneg_left (hp.neg_le (gen 0)) hu
    · have hpos : 0 ≤ -u 0 := by linarith
      have heq : u 0 • gen 0 = (-u 0) • (-gen 0) := by
        rw [smul_neg, neg_smul, neg_neg]
      rw [heq, hp.smul_nonneg (-u 0) (-gen 0) hpos]
      linarith
  | succ k ih =>
    intro u
    let prev := rieszCoordSeq p gen k
    let S : Set ℝ := Set.range fun w : Fin (k + 1) → ℝ =>
      (∑ i : Fin (k + 1), w i * prev i) -
        p ((∑ i : Fin (k + 1), w i • gen i.1) - gen (k + 1))
    let α_next : ℝ := sSup S
    have hS_ne : S.Nonempty := ⟨_, 0, rfl⟩
    have hS_ub : ∀ y : Fin (k + 1) → ℝ,
        ∀ r ∈ S, r ≤ p ((∑ i : Fin (k + 1), y i • gen i.1) + gen (k + 1)) -
          (∑ i : Fin (k + 1), y i * prev i) := by
      rintro y _ ⟨w, rfl⟩
      have hsum := ih (w + y)
      have hlin1 : (∑ i : Fin (k + 1), (w + y) i * prev i) =
          (∑ i : Fin (k + 1), w i * prev i) + ∑ i : Fin (k + 1), y i * prev i := by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      have hlin2 : (∑ i : Fin (k + 1), (w + y) i • gen i.1) =
          ((∑ i : Fin (k + 1), w i • gen i.1) - gen (k + 1)) +
            ((∑ i : Fin (k + 1), y i • gen i.1) + gen (k + 1)) := by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      have hp_add := hp.add ((∑ i : Fin (k + 1), w i • gen i.1) - gen (k + 1))
        ((∑ i : Fin (k + 1), y i • gen i.1) + gen (k + 1))
      rw [hlin1, hlin2] at hsum
      linarith
    have hS_bdd : BddAbove S := ⟨_, hS_ub 0⟩
    have hsplitL : (∑ i : Fin (k + 2), u i * rieszCoordSeq p gen (k + 1) i) =
        (∑ i : Fin (k + 1), u (Fin.castSucc i) * prev i) + u (Fin.last (k + 1)) * α_next := by
      rw [Fin.sum_univ_castSucc]
      simp [rieszCoordSeq, prev, α_next, S]
    have hsplitR : (∑ i : Fin (k + 2), u i • gen i.1) =
        (∑ i : Fin (k + 1), u (Fin.castSucc i) • gen i.1) +
          u (Fin.last (k + 1)) • gen (k + 1) := by
      rw [Fin.sum_univ_castSucc]
      simp
    rw [hsplitL, hsplitR]
    set t := u (Fin.last (k + 1))
    let u₀ : Fin (k + 1) → ℝ := fun i => u (Fin.castSucc i)
    rcases lt_trichotomy t 0 with ht | ht0 | ht
    · set s := -t
      have hs : 0 < s := neg_pos.mpr ht
      have hle_α : (∑ i : Fin (k + 1), (s⁻¹ * u₀ i) * prev i) -
          p ((∑ i : Fin (k + 1), (s⁻¹ * u₀ i) • gen i.1) - gen (k + 1)) ≤ α_next :=
        le_csSup hS_bdd ⟨fun i => s⁻¹ * u₀ i, rfl⟩
      have hmul := mul_le_mul_of_nonneg_left
        (show (∑ i : Fin (k + 1), (s⁻¹ * u₀ i) * prev i) - α_next ≤
          p ((∑ i : Fin (k + 1), (s⁻¹ * u₀ i) • gen i.1) - gen (k + 1)) by linarith) hs.le
      rw [← hp.smul_nonneg s _ hs.le] at hmul
      have hvec : s • ((∑ i : Fin (k + 1), (s⁻¹ * u₀ i) • gen i.1) - gen (k + 1)) =
          (∑ i : Fin (k + 1), u₀ i • gen i.1) + t • gen (k + 1) := by
        rw [smul_sub, Finset.smul_sum]
        have h1 : ∀ i : Fin (k + 1), s • ((s⁻¹ * u₀ i) • gen i.1) = u₀ i • gen i.1 := by
          intro i
          rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
        simp only [h1, s, neg_smul, sub_neg_eq_add]
      have hsc : s * ((∑ i : Fin (k + 1), (s⁻¹ * u₀ i) * prev i) - α_next) =
          (∑ i : Fin (k + 1), u₀ i * prev i) + t * α_next := by
        rw [mul_sub, Finset.mul_sum]
        have h1 : ∀ i : Fin (k + 1), s * ((s⁻¹ * u₀ i) * prev i) = u₀ i * prev i := by
          intro i
          rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
        simp only [h1, s]
        ring
      rwa [hvec, hsc] at hmul
    · rw [ht0]
      simp only [zero_mul, add_zero, zero_smul]
      exact ih u₀
    · have hα_le : α_next ≤ p ((∑ i : Fin (k + 1), (t⁻¹ * u₀ i) • gen i.1) + gen (k + 1)) -
          (∑ i : Fin (k + 1), (t⁻¹ * u₀ i) * prev i) :=
        csSup_le hS_ne (hS_ub fun i => t⁻¹ * u₀ i)
      have hmul := mul_le_mul_of_nonneg_left
        (show (∑ i : Fin (k + 1), (t⁻¹ * u₀ i) * prev i) + α_next ≤
          p ((∑ i : Fin (k + 1), (t⁻¹ * u₀ i) • gen i.1) + gen (k + 1)) by linarith) ht.le
      rw [← hp.smul_nonneg t _ ht.le] at hmul
      have hvec : t • ((∑ i : Fin (k + 1), (t⁻¹ * u₀ i) • gen i.1) + gen (k + 1)) =
          (∑ i : Fin (k + 1), u₀ i • gen i.1) + t • gen (k + 1) := by
        rw [smul_add, Finset.smul_sum]
        have h1 : ∀ i : Fin (k + 1), t • ((t⁻¹ * u₀ i) • gen i.1) = u₀ i • gen i.1 := by
          intro i
          rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
        simp only [h1]
      have hsc : t * ((∑ i : Fin (k + 1), (t⁻¹ * u₀ i) * prev i) + α_next) =
          (∑ i : Fin (k + 1), u₀ i * prev i) + t * α_next := by
        rw [mul_add, Finset.mul_sum]
        have h1 : ∀ i : Fin (k + 1), t * ((t⁻¹ * u₀ i) * prev i) = u₀ i * prev i := by
          intro i
          rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
        simp only [h1]
      rwa [hvec, hsc] at hmul

private theorem rieszCoordSeq_consistent {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : E → ℝ) (gen : ℕ → E) :
    ∀ {k m : ℕ} (hkm : k ≤ m) (i : ℕ) (hik : i < k + 1),
      rieszCoordSeq p gen m ⟨i, by omega⟩ = rieszCoordSeq p gen k ⟨i, hik⟩ := by
  intro k m hkm
  induction hkm with
  | refl => intro i hik; rfl
  | @step m hkm' ih =>
    intro i hik
    have hkm_le : k ≤ m := hkm'
    have hlt : i < m + 1 := by omega
    have hcast : (⟨i, by omega⟩ : Fin (m + 2)) = Fin.castSucc ⟨i, hlt⟩ := rfl
    have hsnoc : rieszCoordSeq p gen (m + 1) ⟨i, by omega⟩ =
        rieszCoordSeq p gen m ⟨i, hlt⟩ := by
      rw [hcast]
      simp only [rieszCoordSeq, Fin.snoc_castSucc]
    rw [hsnoc]
    exact ih i hik

/-- Unified `ℕ → ℝ` coordinate sequence `α n := rieszCoordSeq p gen n (last n)`. -/
noncomputable def rieszAlpha {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : E → ℝ) (gen : ℕ → E) (n : ℕ) : ℝ :=
  rieszCoordSeq p gen n (Fin.last n)

private theorem rieszAlpha_sum_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : E → ℝ} (hp : SublinearGauge p) (gen : ℕ → E) :
    ∀ (N : ℕ) (u : Fin N → ℝ),
      (∑ i : Fin N, u i * rieszAlpha p gen i.1) ≤ p (∑ i : Fin N, u i • gen i.1) := by
  intro N u
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [hp.zero]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    have hα : ∀ i : Fin (k + 1), rieszAlpha p gen i.1 = rieszCoordSeq p gen k i := by
      intro i
      unfold rieszAlpha
      have := rieszCoordSeq_consistent p gen (Nat.le_of_lt_succ i.isLt) i.1 (Nat.lt_succ_self i.1)
      exact this.symm
    simp_rw [hα]
    exact rieszCoordSeq_bound hp gen k u

/-- **Zorn-Free `Nat`-Inductive Riesz / Cone Separation Theorem (Replacing `P/M00329` & `P/M51174`):**
    On the full subspace/algebra `Submodule.span ℝ (Set.range gen)` generated by ANY countable
    catalog `gen : ℕ → E` (with `target = gen 0`, e.g. `[Cycle_4]`), if the tower `n • target`
    has gap `-p (-(n : ℝ) • target) ≥ δ * n` (`δ > 0`) above the split-tree subcone
    `C_split ⊆ {s | p s ≤ 0}` with respect to a sublinear gauge `p` (and monotone cone
    `C_pos ⊆ {u | p (-u) ≤ 0}`), explicit `Nat`-induction constructs BOTH an additive linear
    functional `Φ` with `Φ ⟨target, _⟩ ≥ δ > 0` AND a normalized functional `Φ_norm` with
    `Φ_norm ⟨target, _⟩ = 1`, nonnegative on `C_pos` and nonpositive on `C_split` — with
    **ZERO `Ultrafilter` and ZERO Zorn's Lemma**! -/
theorem zorn_free_riesz_countable_cone_separation
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : E → ℝ) (hp : SublinearGauge p) (gen : ℕ → E)
    (C_pos C_split : Set E)
    (hpos : ∀ u ∈ C_pos, p (-u) ≤ 0)
    (hsplit : ∀ s ∈ C_split, p s ≤ 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hTowerGap : ∀ n : ℕ, 1 ≤ n → δ * (n : ℝ) ≤ -p (-(n : ℝ) • gen 0)) :
    ∃ (Φ Φ_norm : Submodule.span ℝ (Set.range gen) →ₗ[ℝ] ℝ),
      (∀ x : Submodule.span ℝ (Set.range gen), Φ x ≤ p x.1) ∧
      (∀ x : Submodule.span ℝ (Set.range gen), x.1 ∈ C_pos → 0 ≤ Φ x ∧ 0 ≤ Φ_norm x) ∧
      (∀ x : Submodule.span ℝ (Set.range gen), x.1 ∈ C_split → Φ x ≤ 0 ∧ Φ_norm x ≤ 0) ∧
      δ ≤ Φ ⟨gen 0, Submodule.subset_span ⟨0, rfl⟩⟩ ∧
      Φ_norm ⟨gen 0, Submodule.subset_span ⟨0, rfl⟩⟩ = 1 := by
  let W_fin : Submodule ℝ E :=
    { carrier := { x : E | ∃ (N : ℕ) (u : Fin N → ℝ), x = ∑ i : Fin N, u i • gen i.1 }
      zero_mem' := ⟨0, Fin.elim0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨N₁, u₁, rfl⟩ ⟨N₂, u₂, rfl⟩
        let N := max N₁ N₂
        let u : Fin N → ℝ := fun i =>
          (if h₁ : i.1 < N₁ then u₁ ⟨i.1, h₁⟩ else 0) +
            (if h₂ : i.1 < N₂ then u₂ ⟨i.1, h₂⟩ else 0)
        refine ⟨N, u, ?_⟩
        have hpad : ∀ (M : ℕ) (hM : M ≤ N) (w : Fin M → ℝ),
            (∑ i : Fin N, (if h : i.1 < M then w ⟨i.1, h⟩ else 0) • gen i.1) =
              ∑ j : Fin M, w j • gen j.1 := by
          intro M hM w
          let emb : Fin M ↪ Fin N := Fin.castLEEmb hM
          rw [← Finset.sum_subset (subset_univ (univ.map emb))]
          · rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun j _ => by simp [emb, j.isLt]
          · intro i _ hinot
            have hge : ¬ i.1 < M := fun hlt =>
              hinot (Finset.mem_map.mpr ⟨⟨i.1, hlt⟩, mem_univ _, Fin.ext rfl⟩)
            simp [hge]
        simp only [u, add_smul, Finset.sum_add_distrib]
        rw [hpad N₁ (le_max_left _ _) u₁, hpad N₂ (le_max_right _ _) u₂]
      smul_mem' := by
        rintro r _ ⟨N, u, rfl⟩
        refine ⟨N, fun i => r * u i, ?_⟩
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => (mul_smul r (u i) (gen i.1)).symm }
  have hSpan_eq : Submodule.span ℝ (Set.range gen) = W_fin := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      refine ⟨k + 1, fun i => if i.1 = k then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single (Fin.last k)]
      · simp
      · intro i _ hi
        have hne : i.1 ≠ k := fun h => hi (Fin.ext h)
        simp [hne]
      · intro h; exact (h (mem_univ _)).elim
    · rintro _ ⟨N, u, rfl⟩
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, rfl⟩)
  let α := rieszAlpha p gen
  have hwd : ∀ {N₁ N₂ : ℕ} (u₁ : Fin N₁ → ℝ) (u₂ : Fin N₂ → ℝ),
      (∑ i : Fin N₁, u₁ i • gen i.1) = (∑ j : Fin N₂, u₂ j • gen j.1) →
      (∑ i : Fin N₁, u₁ i * α i.1) = (∑ j : Fin N₂, u₂ j * α j.1) := by
    intro N₁ N₂ u₁ u₂ heq
    let N := max N₁ N₂
    let v₁ : Fin N → ℝ := fun i => if h₁ : i.1 < N₁ then u₁ ⟨i.1, h₁⟩ else 0
    let v₂ : Fin N → ℝ := fun i => if h₂ : i.1 < N₂ then u₂ ⟨i.1, h₂⟩ else 0
    have hpadV : ∀ (M : ℕ) (hM : M ≤ N) (w : Fin M → ℝ),
        (∑ i : Fin N, (if h : i.1 < M then w ⟨i.1, h⟩ else 0) • gen i.1) =
          ∑ j : Fin M, w j • gen j.1 ∧
        (∑ i : Fin N, (if h : i.1 < M then w ⟨i.1, h⟩ else 0) * α i.1) =
          ∑ j : Fin M, w j * α j.1 := by
      intro M hM w
      let emb : Fin M ↪ Fin N := Fin.castLEEmb hM
      constructor
      · rw [← Finset.sum_subset (subset_univ (univ.map emb))]
        · rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun j _ => by simp [emb, j.isLt]
        · intro i _ hinot
          have hge : ¬ i.1 < M := fun hlt =>
            hinot (Finset.mem_map.mpr ⟨⟨i.1, hlt⟩, mem_univ _, Fin.ext rfl⟩)
          simp [hge]
      · rw [← Finset.sum_subset (subset_univ (univ.map emb))]
        · rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun j _ => by simp [emb, j.isLt]
        · intro i _ hinot
          have hge : ¬ i.1 < M := fun hlt =>
            hinot (Finset.mem_map.mpr ⟨⟨i.1, hlt⟩, mem_univ _, Fin.ext rfl⟩)
          simp [hge]
    have hv1 := hpadV N₁ (le_max_left _ _) u₁
    have hv2 := hpadV N₂ (le_max_right _ _) u₂
    have hdiff0 : (∑ i : Fin N, (v₁ i - v₂ i) • gen i.1) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, v₁, v₂]
      rw [hv1.1, hv2.1, heq, sub_self]
    have hdiff0' : (∑ i : Fin N, (v₂ i - v₁ i) • gen i.1) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, v₁, v₂]
      rw [hv1.1, hv2.1, heq, sub_self]
    have hb1 := rieszAlpha_sum_le hp gen N (fun i => v₁ i - v₂ i)
    have hb2 := rieszAlpha_sum_le hp gen N (fun i => v₂ i - v₁ i)
    rw [hdiff0, hp.zero] at hb1
    rw [hdiff0', hp.zero] at hb2
    simp only [sub_mul, Finset.sum_sub_distrib, v₁, v₂] at hb1 hb2
    rw [hv1.2, hv2.2] at hb1 hb2
    linarith
  have hmem : ∀ x : Submodule.span ℝ (Set.range gen),
      ∃ (N : ℕ) (u : Fin N → ℝ), x.1 = ∑ i : Fin N, u i • gen i.1 := by
    intro x
    have hx : x.1 ∈ W_fin := hSpan_eq ▸ x.2
    exact hx
  let evalVal : Submodule.span ℝ (Set.range gen) → ℝ := fun x =>
    let N := Classical.choose (hmem x)
    let u := Classical.choose (Classical.choose_spec (hmem x))
    ∑ i : Fin N, u i * α i.1
  have heval_spec : ∀ (x : Submodule.span ℝ (Set.range gen)) {N : ℕ} (u : Fin N → ℝ),
      x.1 = (∑ i : Fin N, u i • gen i.1) → evalVal x = ∑ i : Fin N, u i * α i.1 := by
    intro x N u hxu
    have hch := Classical.choose_spec (Classical.choose_spec (hmem x))
    exact hwd _ u (hch.symm.trans hxu)
  let Φ : Submodule.span ℝ (Set.range gen) →ₗ[ℝ] ℝ :=
    { toFun := evalVal
      map_add' := fun x y => by
        obtain ⟨N₁, u₁, hx⟩ := hmem x
        obtain ⟨N₂, u₂, hy⟩ := hmem y
        let N := max N₁ N₂
        let u : Fin N → ℝ := fun i =>
          (if h₁ : i.1 < N₁ then u₁ ⟨i.1, h₁⟩ else 0) +
            (if h₂ : i.1 < N₂ then u₂ ⟨i.1, h₂⟩ else 0)
        have hpad : ∀ (M : ℕ) (hM : M ≤ N) (w : Fin M → ℝ),
            (∑ i : Fin N, (if h : i.1 < M then w ⟨i.1, h⟩ else 0) • gen i.1) =
              ∑ j : Fin M, w j • gen j.1 ∧
            (∑ i : Fin N, (if h : i.1 < M then w ⟨i.1, h⟩ else 0) * α i.1) =
              ∑ j : Fin M, w j * α j.1 := by
          intro M hM w
          let emb : Fin M ↪ Fin N := Fin.castLEEmb hM
          constructor
          · rw [← Finset.sum_subset (subset_univ (univ.map emb))]
            · rw [Finset.sum_map]; exact Finset.sum_congr rfl fun j _ => by simp [emb, j.isLt]
            · intro i _ hinot
              have hge : ¬ i.1 < M := fun hlt =>
                hinot (Finset.mem_map.mpr ⟨⟨i.1, hlt⟩, mem_univ _, Fin.ext rfl⟩)
              simp [hge]
          · rw [← Finset.sum_subset (subset_univ (univ.map emb))]
            · rw [Finset.sum_map]; exact Finset.sum_congr rfl fun j _ => by simp [emb, j.isLt]
            · intro i _ hinot
              have hge : ¬ i.1 < M := fun hlt =>
                hinot (Finset.mem_map.mpr ⟨⟨i.1, hlt⟩, mem_univ _, Fin.ext rfl⟩)
              simp [hge]
        have hxy : (x + y).1 = ∑ i : Fin N, u i • gen i.1 := by
          change x.1 + y.1 = _
          simp only [u, add_smul, Finset.sum_add_distrib]
          rw [(hpad N₁ (le_max_left _ _) u₁).1, (hpad N₂ (le_max_right _ _) u₂).1, hx, hy]
        rw [heval_spec (x + y) u hxy, heval_spec x u₁ hx, heval_spec y u₂ hy]
        simp only [u, add_mul, Finset.sum_add_distrib]
        rw [(hpad N₁ (le_max_left _ _) u₁).2, (hpad N₂ (le_max_right _ _) u₂).2]
      map_smul' := fun r x => by
        obtain ⟨N, u, hx⟩ := hmem x
        have hrx : (r • x).1 = ∑ i : Fin N, (r * u i) • gen i.1 := by
          change r • x.1 = _
          rw [hx, Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ => (mul_smul r (u i) (gen i.1)).symm
        rw [heval_spec (r • x) (fun i => r * u i) hrx, heval_spec x u hx]
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] }
  have hΦ_le : ∀ x : Submodule.span ℝ (Set.range gen), Φ x ≤ p x.1 := by
    intro x
    obtain ⟨N, u, hx⟩ := hmem x
    change evalVal x ≤ p x.1
    rw [heval_spec x u hx, hx]
    exact rieszAlpha_sum_le hp gen N u
  let g₀ : Submodule.span ℝ (Set.range gen) := ⟨gen 0, Submodule.subset_span ⟨0, rfl⟩⟩
  have hΦ_g0 : Φ g₀ = -p (-gen 0) := by
    change evalVal g₀ = -p (-gen 0)
    rw [heval_spec g₀ (N := 1) (fun _ => 1) (by simp [g₀])]
    simp [α, rieszAlpha, rieszCoordSeq]
  have hδ_le_g0 : δ ≤ Φ g₀ := by
    rw [hΦ_g0]
    have h1 := hTowerGap 1 le_rfl
    simpa using h1
  have hg0_pos : 0 < Φ g₀ := hδ.trans_le hδ_le_g0
  let Φ_norm : Submodule.span ℝ (Set.range gen) →ₗ[ℝ] ℝ := (Φ g₀)⁻¹ • Φ
  refine ⟨Φ, Φ_norm, hΦ_le, fun x hx => ?_, fun x hx => ?_, hδ_le_g0, ?_⟩
  · have h1 : 0 ≤ Φ x := by
      have hneg := hΦ_le (-x)
      rw [map_neg, Submodule.coe_neg] at hneg
      have hpneg := hpos x.1 hx
      linarith
    exact ⟨h1, mul_nonneg (inv_nonneg.mpr hg0_pos.le) h1⟩
  · have h1 : Φ x ≤ 0 := (hΦ_le x).trans (hsplit x.1 hx)
    exact ⟨h1, mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hg0_pos.le) h1⟩
  · change (Φ g₀)⁻¹ * Φ g₀ = 1
    exact inv_mul_cancel₀ hg0_pos.ne'

/-- Explicit 4-point `C_4` shortest-path metric on `Fin 4` (`0 - 1 - 2 - 3 - 0`). -/
def c4GraphMetric (u v : Fin 4) : ℝ :=
  if u = v then 0
  else if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) then 2
  else 1

/-- **Concrete 4-Point `C_4` Metric & Split-Cycle Capacity Separation Theorem:**
    `c4GraphMetric` is a genuine metric on `Fin 4` that strictly violates the 4-point tree
    inequality (`c4GraphMetric 0 2 + c4GraphMetric 1 3 = 4 > 2 = max (...)`) and separates
    `N`-bit `Cycle_4` (`4 * N`) strictly above every `SplitCycleTerm N` edge-capacity load
    (`2 * N`, gap `= 2 * N`) for all `0 ≤ p ≤ N` — with **zero ultrafilters and zero Zorn**. -/
theorem four_point_cycle4_split_cone_separation :
    (∀ u : Fin 4, c4GraphMetric u u = 0) ∧
    (∀ u v : Fin 4, c4GraphMetric u v = c4GraphMetric v u) ∧
    (∀ u v w : Fin 4, c4GraphMetric u w ≤ c4GraphMetric u v + c4GraphMetric v w) ∧
    max (c4GraphMetric 0 1 + c4GraphMetric 2 3) (c4GraphMetric 0 3 + c4GraphMetric 1 2) <
      c4GraphMetric 0 2 + c4GraphMetric 1 3 ∧
    ∀ (N p : ℕ), p ≤ N →
      (p : ℝ) * (c4GraphMetric 0 1 + c4GraphMetric 2 3) +
        ((N - p : ℕ) : ℝ) * (c4GraphMetric 0 3 + c4GraphMetric 1 2) + 2 * (N : ℝ) =
      (N : ℝ) * (c4GraphMetric 0 2 + c4GraphMetric 1 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u; fin_cases u <;> norm_num [c4GraphMetric]
  · intro u v; fin_cases u <;> fin_cases v <;> norm_num [c4GraphMetric]
  · intro u v w; fin_cases u <;> fin_cases v <;> fin_cases w <;> norm_num [c4GraphMetric]
  · norm_num [c4GraphMetric]
  · intro N p hp
    have hsub : ((N - p : ℕ) : ℝ) = (N : ℝ) - (p : ℝ) := Nat.cast_sub hp
    rw [hsub]
    norm_num [c4GraphMetric]
    ring

end C4_4

/-!
## Referee Axiom Audit (`#print axioms` on Every Major Theorem)
All theorems depend solely on standard foundational axioms `{propext, Classical.choice, Quot.sound}`
(or subsets thereof), with **0 `sorryAx`**, **0 custom axioms**, **0 `Ultrafilter`**, and **0 Zorn**.
-/
#print axioms ApproxCycle4ModZ.add
#print axioms ApproxCycle4ModZ.int_shift
#print axioms ApproxCycle4ModZ.dyadic_scale_exact
#print axioms ApproxCycle4ModZ.dyadic_double
#print axioms ApproxCycle4ModZ.dyadic_pow
#print axioms odd_dyadic_phase_lower_bound_of_half
#print axioms asymptotic_dyadic_lower_bound_of_half
#print axioms bijection_outer_product_approx_card_le
#print axioms SplitCycleTerm.vertFlattening_eq_outer_sum
#print axioms SplitCycleTerm.horzFlattening_eq_outer_sum
#print axioms real_vertical_regime_exp_lower_bound
#print axioms real_horizontal_regime_exp_lower_bound
#print axioms real_mixed_dual_cut_exp_lower_bound
#print axioms real_bipartite_split_cone_exp_lower_bound
#print axioms forced_zero_wrap_of_linf_bound
#print axioms no_half_phase_modZ_of_zero_shifts
#print axioms half_phase_even_wrap_decomposition
#print axioms even_wrap_tensor_power_mod_two_pow
#print axioms dyadic_window_level_split
#print axioms SplitCycleTerm.tensor_eval
#print axioms cycle4Target_exact_two_pow_terms
#print axioms ApproxCycle4ModZ.pad_remainder
#print axioms block_tensor_amplification_modZ
#print axioms block_tensor_noncompression_of_exp_lower_bound
#print axioms bolzano_weierstrass_Icc
#print axioms cantor_diagonal_subseq
#print axioms SeqCone.limit_of_approx_ineq
#print axioms subadditive_log_rank_asymptotic_gap
#print axioms zorn_free_riesz_countable_cone_separation
#print axioms four_point_cycle4_split_cone_separation

/-!
## Section `TransitiveDAGAudit`: Machine-Certified 0-Ultrafilter / 0-Zorn Transitive Kernel DAG Audit
Walks the full transitive closure of `Lean.Environment` constants (`info.type.getUsedConstants` +
`.thmInfo` / `.defnInfo` / `.opaqueInfo` proof/definition bodies) seeded with all 30 `#print axioms`
theorems above, throwing a compile-time error if ANY visited constant name contains `"ultrafilter"`
or `"zorn"` case-insensitively (stripping `"zorn_free"` / `"zornfree"` only on local declarations
inside `ShtarkiCycle4Rigidity`).
-/
section TransitiveDAGAudit

open Lean Elab Command in
run_cmd do
  let charToLowerASCII (c : Char) : Char :=
    if 65 ≤ c.toNat ∧ c.toNat ≤ 90 then Char.ofNat (c.toNat + 32) else c
  let rec stripZornFree : List Char → List Char
    | 'z' :: 'o' :: 'r' :: 'n' :: '_' :: 'f' :: 'r' :: 'e' :: 'e' :: rest =>
        stripZornFree rest
    | 'z' :: 'o' :: 'r' :: 'n' :: 'f' :: 'r' :: 'e' :: 'e' :: rest =>
        stripZornFree rest
    | c :: rest => c :: stripZornFree rest
    | [] => []
  let rec containsForbidden : List Char → Bool
    | 'z' :: 'o' :: 'r' :: 'n' :: _ => true
    | 'u' :: 'l' :: 't' :: 'r' :: 'a' :: 'f' :: 'i' :: 'l' :: 't' :: 'e' :: 'r' :: _ => true
    | _ :: rest => containsForbidden rest
    | [] => false
  let env ← getEnv
  let roots : Array Name := #[
    ``ApproxCycle4ModZ.add,
    ``ApproxCycle4ModZ.int_shift,
    ``ApproxCycle4ModZ.dyadic_scale_exact,
    ``ApproxCycle4ModZ.dyadic_double,
    ``ApproxCycle4ModZ.dyadic_pow,
    ``odd_dyadic_phase_lower_bound_of_half,
    ``asymptotic_dyadic_lower_bound_of_half,
    ``bijection_outer_product_approx_card_le,
    ``SplitCycleTerm.vertFlattening_eq_outer_sum,
    ``SplitCycleTerm.horzFlattening_eq_outer_sum,
    ``real_vertical_regime_exp_lower_bound,
    ``real_horizontal_regime_exp_lower_bound,
    ``real_mixed_dual_cut_exp_lower_bound,
    ``real_bipartite_split_cone_exp_lower_bound,
    ``forced_zero_wrap_of_linf_bound,
    ``no_half_phase_modZ_of_zero_shifts,
    ``half_phase_even_wrap_decomposition,
    ``even_wrap_tensor_power_mod_two_pow,
    ``dyadic_window_level_split,
    ``SplitCycleTerm.tensor_eval,
    ``cycle4Target_exact_two_pow_terms,
    ``ApproxCycle4ModZ.pad_remainder,
    ``block_tensor_amplification_modZ,
    ``block_tensor_noncompression_of_exp_lower_bound,
    ``bolzano_weierstrass_Icc,
    ``cantor_diagonal_subseq,
    ``SeqCone.limit_of_approx_ineq,
    ``subadditive_log_rank_asymptotic_gap,
    ``zorn_free_riesz_countable_cone_separation,
    ``four_point_cycle4_split_cone_separation
  ]
  let mut visited : NameSet := NameSet.empty
  let mut queue : Array Name := #[]
  for r in roots do
    if (env.find? r).isNone then
      throwError m!"TransitiveDAGAudit: missing root theorem {r}"
    if !visited.contains r then
      visited := visited.insert r
      queue := queue.push r
  let mut qIdx : Nat := 0
  let mut hits : Array Name := #[]
  while qIdx < queue.size do
    let curr := queue[qIdx]!
    qIdx := qIdx + 1
    let lowerChars := curr.toString.toList.map charToLowerASCII
    let cleanedChars :=
      if curr.getRoot == `ShtarkiCycle4Rigidity then stripZornFree lowerChars
      else lowerChars
    if containsForbidden cleanedChars then
      hits := hits.push curr
    match env.find? curr with
    | none => throwError m!"TransitiveDAGAudit: missing kernel constant {curr}"
    | some info =>
        for dep in info.type.getUsedConstants do
          if !visited.contains dep then
            visited := visited.insert dep
            queue := queue.push dep
        let valDeps : Array Name := match info with
          | .thmInfo v => v.value.getUsedConstants
          | .defnInfo v => v.value.getUsedConstants
          | .opaqueInfo v => v.value.getUsedConstants
          | _ => #[]
        for dep in valDeps do
          if !visited.contains dep then
            visited := visited.insert dep
            queue := queue.push dep
  if !hits.isEmpty then
    throwError m!"TransitiveDAGAudit FAILED: {hits.size} Ultrafilter/Zorn constants in DAG: {hits.toList}"
  logInfo m!"TransitiveDAGAudit PASSED: {queue.size} transitive kernel constants audited across {roots.size} root theorems; 0 Ultrafilter hits, 0 Zorn hits."

end TransitiveDAGAudit

end ShtarkiCycle4Rigidity
