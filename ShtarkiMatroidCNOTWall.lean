import Mathlib

/-!
# Row 4 Breakthrough: Explicit Valuated-Matroid `w887255` Candidate & The 2-Bit CNOT Wall (#10)

This standalone module formalizes the four core mathematical theorems discovered in the Row 4
build-and-falsify stress test of the explicit Valuated-Matroid / Tropical-Plücker Gaussian
functional candidate `(J_mat, Δ_ℓ_mat)` against the 14 axioms of `w887255` (`P/M64137.lean:186-197`):

1. **Theorem M1 (`sinkhorn_gershgorin_star_entropy_bound`)** and its unconditional companion
   **`sinkhorn_doubly_stochastic_star_entropy_bound`**:
   Proves the exact `ε = 0` Sinkhorn-Gershgorin entropy inequality behind Killer Test 2 (`star`,
   `P/M64137.lean:179-182`). Given positive Sinkhorn row/column multipliers `x, y : Fin m → ℝ`
   scaling `|A|` to a doubly-stochastic weight matrix `w j i = x j * |A j i| * y i` (`w492976`
   `row` + `col` on a winning basis `sh = 1`), the `w082968` entropy functional satisfies
   `Real.log |A.det| ≤ ∑ j, ∑ i, (if w j i = 0 then 0 else w j i * Real.log |A j i| - w j i * Real.log (w j i))`.
   We also prove the Leibniz/Gershgorin row-`L¹` determinant bound `|B.det| ≤ ∏ j, ∑ i, |B j i|`
   from first principles, showing `|(Matrix.diagonal x * A * Matrix.diagonal y).det| ≤ 1` follows
   automatically from `∀ j, ∑ i, w j i = 1`.
   *(Note: Both `hrow : ∀ j, ∑ i, w j i = 1` and `hcol : ∀ i, ∑ j, w j i = 1` from `w492976` are
   mathematically essential: without `hcol`, `A = !![1/100, 0; 1/200, 50]`, `x = ![1, 1]`,
   `y = ![100, 1/100]` has row sums `1`, scaled `det = 1/2 ≤ 1`, `log |A.det| = -log 2`, and
   entropy RHS `= -log 100 < -log 2`.)*

2. **Theorem M2 (`cnot_gram_matrix_det_eq_neg_one`)**:
   Defines the normalized `4 × 4` integer Gram matrix
   `cnotGramMatrix := !![2, 1, 1, 1; 1, 1, 0, 0; 1, 0, 1, 0; 1, 0, 0, 1]`
   forced on `{v, a, b, d}` (scaled by `1 / log 2`) by `pair` + `context` + `move` on 2-bit CNOT,
   and proves `cnotGramMatrix.det = -1` (together with the negative quadratic-form witness
   `uᵀ G u = -6 < 0` at `u = ![-3, 2, 2, 2]`).

3. **Theorem M3 (`w887255_classical_hilbert_cnot_nogo` — Wall #10)**:
   Over **any** real inner product space `H` (in particular `L²(Ω, P_G)` for **every** classical
   centered Gaussian process `{G_x}`), proves there do **not** exist four vectors `v a b d : H`
   satisfying the 2-bit `pair` norms/inner products, the `context` translation norm identity
   `‖(v + a) - ((2 : ℝ) • b - v)‖ ^ 2 = 9` (which forces `inner ℝ a b = 0`), and `move`
   invariance under CNOT/SWAP (`inner ℝ b d = inner ℝ a b`, `inner ℝ a d = inner ℝ a b`),
   because `0 ≤ ‖(2 : ℝ) • a + (2 : ℝ) • b + (2 : ℝ) • d - (3 : ℝ) • v‖ ^ 2 = -6` yields `False`.

4. **Theorem M4 (`noncommutative_2d_fano_lines_escape_cnot_wall`)**:
   Over **any** field `K` (`ℚ` and `ZMod p` simultaneously, including characteristic 2!), defines
   the three 1D projective / Fano lines `L₀ = span {![1, 0]}`, `L₁ = span {![0, 1]}`,
   `L₂ = span {![1, 1]}` inside `Fin 2 → K` and proves all six pairwise complementarity laws:
   `L₀ ⊓ L₁ = ⊥`, `L₁ ⊓ L₂ = ⊥`, `L₀ ⊓ L₂ = ⊥` and
   `L₀ ⊔ L₁ = ⊤`, `L₁ ⊔ L₂ = ⊤`, `L₀ ⊔ L₂ = ⊤`.
   This demonstrates at kernel level why non-commutative subspace lattices (`rank ≥ 2`) realize
   three pairwise-complementary half-rank elements invariant under `GL₂(𝔽₂) ≅ S₃` where every
   classical `L²(Ω)` Gaussian model hits `det = -1 < 0`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace ShtarkiMatroidCNOTWall

/-!
## Section 1: Killer Test 2 — Sinkhorn-Gershgorin `star` Entropy Bound (`ε = 0`)
-/

/-- Pointwise Sinkhorn entropy Cancellation Identity:
for `w = x₀ * |a| * y₀` with `0 < x₀` and `0 < y₀`, the `w082968` summand
`if w = 0 then 0 else w * log |a| - w * log w` simplifies identically (including at `a = 0`)
to `-(w * log x₀ + w * log y₀)`. -/
lemma sinkhorn_entry_entropy_eq {x₀ a y₀ : ℝ} (hx : 0 < x₀) (hy : 0 < y₀) :
    (if x₀ * |a| * y₀ = 0 then 0
     else (x₀ * |a| * y₀) * Real.log |a| - (x₀ * |a| * y₀) * Real.log (x₀ * |a| * y₀)) =
    -((x₀ * |a| * y₀) * Real.log x₀ + (x₀ * |a| * y₀) * Real.log y₀) := by
  split_ifs with hw
  · rw [hw, zero_mul, zero_mul, add_zero, neg_zero]
  · have hxa : x₀ * |a| ≠ 0 := fun h => hw (by rw [h, zero_mul])
    have ha : |a| ≠ 0 := fun h => hxa (by rw [h, mul_zero])
    have hlog : Real.log (x₀ * |a| * y₀) = Real.log x₀ + Real.log |a| + Real.log y₀ := by
      rw [Real.log_mul hxa hy.ne', Real.log_mul hx.ne' ha]
    rw [hlog]
    ring

/-- General row/column-marginal Sinkhorn identity for `w082968` prior to specializing row and
column sums to `1`. -/
lemma sinkhorn_weighted_entropy_identity {m : ℕ}
    (x y : Fin m → ℝ) (hx : ∀ j, 0 < x j) (hy : ∀ i, 0 < y i)
    (A : Matrix (Fin m) (Fin m) ℝ) :
    (∑ j : Fin m, ∑ i : Fin m,
      (if x j * |A j i| * y i = 0 then 0
       else (x j * |A j i| * y i) * Real.log |A j i| -
            (x j * |A j i| * y i) * Real.log (x j * |A j i| * y i))) =
    -(∑ j : Fin m, (∑ i : Fin m, x j * |A j i| * y i) * Real.log (x j)) -
     (∑ i : Fin m, (∑ j : Fin m, x j * |A j i| * y i) * Real.log (y i)) := by
  have hpoint :
      (∑ j : Fin m, ∑ i : Fin m,
        (if x j * |A j i| * y i = 0 then 0
         else (x j * |A j i| * y i) * Real.log |A j i| -
              (x j * |A j i| * y i) * Real.log (x j * |A j i| * y i))) =
      ∑ j : Fin m, ∑ i : Fin m,
        (-((x j * |A j i| * y i) * Real.log (x j) +
           (x j * |A j i| * y i) * Real.log (y i))) := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    exact sinkhorn_entry_entropy_eq (hx j) (hy i)
  rw [hpoint]
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib]
  have hx_sum :
      (∑ j : Fin m, ∑ i : Fin m, (x j * |A j i| * y i) * Real.log (x j)) =
      ∑ j : Fin m, (∑ i : Fin m, x j * |A j i| * y i) * Real.log (x j) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul]
  have hy_sum :
      (∑ j : Fin m, ∑ i : Fin m, (x j * |A j i| * y i) * Real.log (y i)) =
      ∑ i : Fin m, (∑ j : Fin m, x j * |A j i| * y i) * Real.log (y i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul]
  rw [hx_sum, hy_sum]
  ring

/-- Absolute determinant factorization under positive diagonal row/column Sinkhorn scaling. -/
lemma sinkhorn_scaled_det_abs_eq {m : ℕ}
    (x y : Fin m → ℝ) (hx : ∀ j, 0 < x j) (hy : ∀ i, 0 < y i)
    (A : Matrix (Fin m) (Fin m) ℝ) :
    |(Matrix.diagonal x * A * Matrix.diagonal y).det| =
    (∏ j : Fin m, x j) * |A.det| * (∏ i : Fin m, y i) := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  have hpx : 0 < ∏ j : Fin m, x j := Finset.prod_pos fun j _ => hx j
  have hpy : 0 < ∏ i : Fin m, y i := Finset.prod_pos fun i _ => hy i
  rw [abs_mul, abs_mul, abs_of_pos hpx, abs_of_pos hpy]

/-- **Theorem M1 (`sinkhorn_gershgorin_star_entropy_bound`):**
Given positive Sinkhorn row/column multipliers `x, y : Fin m → ℝ` and `A : Matrix (Fin m) (Fin m) ℝ`
(`A.det ≠ 0`) such that `w j i := x j * |A j i| * y i` is doubly stochastic (`w492976` `row` and
`col` with `sh = 1`) and `|(Matrix.diagonal x * A * Matrix.diagonal y).det| ≤ 1`, the `w082968`
entropy functional bounds `Real.log |A.det|` from above with zero `ε` slack. -/
theorem sinkhorn_gershgorin_star_entropy_bound {m : ℕ}
    (x y : Fin m → ℝ) (hx : ∀ j, 0 < x j) (hy : ∀ i, 0 < y i)
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.det ≠ 0)
    (hrow : ∀ j : Fin m, ∑ i : Fin m, x j * |A j i| * y i = 1)
    (hcol : ∀ i : Fin m, ∑ j : Fin m, x j * |A j i| * y i = 1)
    (hdet : |(Matrix.diagonal x * A * Matrix.diagonal y).det| ≤ 1) :
    let w : Fin m → Fin m → ℝ := fun j i => x j * |A j i| * y i
    Real.log |A.det| ≤
      ∑ j : Fin m, ∑ i : Fin m,
        (if w j i = 0 then 0 else w j i * Real.log |A j i| - w j i * Real.log (w j i)) := by
  intro w
  have hw_eq :
      (∑ j : Fin m, ∑ i : Fin m,
        (if w j i = 0 then 0 else w j i * Real.log |A j i| - w j i * Real.log (w j i))) =
      -(∑ j : Fin m, Real.log (x j)) - (∑ i : Fin m, Real.log (y i)) := by
    change (∑ j : Fin m, ∑ i : Fin m,
      (if x j * |A j i| * y i = 0 then 0
       else (x j * |A j i| * y i) * Real.log |A j i| -
            (x j * |A j i| * y i) * Real.log (x j * |A j i| * y i))) = _
    rw [sinkhorn_weighted_entropy_identity x y hx hy A]
    simp only [hrow, hcol, one_mul]
  rw [hw_eq]
  have hpx : 0 < ∏ j : Fin m, x j := Finset.prod_pos fun j _ => hx j
  have hpy : 0 < ∏ i : Fin m, y i := Finset.prod_pos fun i _ => hy i
  have hAdet_pos : 0 < |A.det| := abs_pos.mpr hA
  have hprod_pos : 0 < (∏ j : Fin m, x j) * |A.det| * (∏ i : Fin m, y i) :=
    mul_pos (mul_pos hpx hAdet_pos) hpy
  have hprod_le_one : (∏ j : Fin m, x j) * |A.det| * (∏ i : Fin m, y i) ≤ 1 := by
    rw [← sinkhorn_scaled_det_abs_eq x y hx hy A]
    exact hdet
  have hlog_nonpos : Real.log ((∏ j : Fin m, x j) * |A.det| * (∏ i : Fin m, y i)) ≤ 0 :=
    Real.log_nonpos hprod_pos.le hprod_le_one
  have hlog_expand :
      Real.log ((∏ j : Fin m, x j) * |A.det| * (∏ i : Fin m, y i)) =
      (∑ j : Fin m, Real.log (x j)) + Real.log |A.det| + (∑ i : Fin m, Real.log (y i)) := by
    rw [Real.log_mul (mul_pos hpx hAdet_pos).ne' hpy.ne',
        Real.log_mul hpx.ne' hAdet_pos.ne',
        Real.log_prod (fun j _ => (hx j).ne'),
        Real.log_prod (fun i _ => (hy i).ne')]
  linarith

/-- Every unit of `ℤ` has underlying integer value `1` or `-1`. -/
lemma int_unit_eq_one_or_neg_one (u : ℤˣ) : (u : ℤ) = 1 ∨ (u : ℤ) = -1 := by
  let a : ℤ := u.val
  let b : ℤ := (u⁻¹).val
  have hab : a * b = 1 := u.val_inv
  change a = 1 ∨ a = -1
  rcases (by omega : a ≤ -1 ∨ a = 0 ∨ 1 ≤ a) with ha | ha | ha <;>
    rcases (by omega : b ≤ -1 ∨ b = 0 ∨ 1 ≤ b) with hb | hb | hb
  · have hprod : 0 ≤ (-1 - a) * (-1 - b) := mul_nonneg (by omega) (by omega)
    have hring : (-1 - a) * (-1 - b) = 1 + a + b + a * b := by ring
    rw [hring, hab] at hprod
    right; omega
  · rw [hb, mul_zero] at hab; omega
  · have hprod : 0 ≤ (-a) * b := mul_nonneg (by omega) (by omega)
    rw [neg_mul, hab] at hprod; omega
  · rw [ha, zero_mul] at hab; omega
  · rw [ha, zero_mul] at hab; omega
  · rw [ha, zero_mul] at hab; omega
  · have hprod : 0 ≤ a * (-b) := mul_nonneg (by omega) (by omega)
    rw [mul_neg, hab] at hprod; omega
  · rw [hb, mul_zero] at hab; omega
  · have hprod : 0 ≤ (a - 1) * (b - 1) := mul_nonneg (by omega) (by omega)
    have hring : (a - 1) * (b - 1) = 1 - a - b + a * b := by ring
    rw [hring, hab] at hprod
    left; omega

/-- The real cast of a permutation sign has absolute value `1`. -/
lemma abs_perm_sign_real {n : Type*} [DecidableEq n] [Fintype n] (σ : Equiv.Perm n) :
    |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
  rcases int_unit_eq_one_or_neg_one (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- Leibniz / Gershgorin row-`L¹` determinant inequality:
`|B.det|` is bounded by the product of the row `L¹` norms of `B`. -/
lemma abs_det_le_prod_row_l1 {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    |B.det| ≤ ∏ j : Fin m, ∑ i : Fin m, |B j i| := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  have h1 :
      |∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin m, Bᵀ (σ j) j| ≤
      ∑ σ : Equiv.Perm (Fin m), |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin m, Bᵀ (σ j) j| :=
    Finset.le_sum_of_subadditive (fun z : ℝ => |z|) abs_zero.le abs_add_le Finset.univ _
  have h2 :
      (∑ σ : Equiv.Perm (Fin m), |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : Fin m, Bᵀ (σ j) j|) =
      ∑ σ : Equiv.Perm (Fin m), ∏ j : Fin m, |B j (σ j)| := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [abs_mul, abs_perm_sign_real, one_mul, Finset.abs_prod]
    rfl
  have h3 :
      (∑ σ : Equiv.Perm (Fin m), ∏ j : Fin m, |B j (σ j)|) ≤
      ∑ f : Fin m → Fin m, ∏ j : Fin m, |B j (f j)| := by
    refine Finset.sum_le_sum_of_injOn (fun σ : Equiv.Perm (Fin m) => (σ : Fin m → Fin m))
      (fun _ _ _ _ h => DFunLike.coe_injective h)
      (Finset.subset_univ _)
      (fun _ _ => le_rfl)
      (fun _ _ _ => Finset.prod_nonneg fun _ _ => abs_nonneg _)
  have h4 :
      (∏ j : Fin m, ∑ i : Fin m, |B j i|) =
      ∑ f : Fin m → Fin m, ∏ j : Fin m, |B j (f j)| := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  linarith

/-- Unconditional Corollary to Theorem M1: the scaled determinant hypothesis
`|(Matrix.diagonal x * A * Matrix.diagonal y).det| ≤ 1` follows automatically from
`hrow : ∀ j, ∑ i, x j * |A j i| * y i = 1` via `abs_det_le_prod_row_l1`. -/
theorem sinkhorn_doubly_stochastic_star_entropy_bound {m : ℕ}
    (x y : Fin m → ℝ) (hx : ∀ j, 0 < x j) (hy : ∀ i, 0 < y i)
    (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.det ≠ 0)
    (hrow : ∀ j : Fin m, ∑ i : Fin m, x j * |A j i| * y i = 1)
    (hcol : ∀ i : Fin m, ∑ j : Fin m, x j * |A j i| * y i = 1) :
    let w : Fin m → Fin m → ℝ := fun j i => x j * |A j i| * y i
    Real.log |A.det| ≤
      ∑ j : Fin m, ∑ i : Fin m,
        (if w j i = 0 then 0 else w j i * Real.log |A j i| - w j i * Real.log (w j i)) := by
  let B : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal x * A * Matrix.diagonal y
  have hB_entry : ∀ j i : Fin m, |B j i| = x j * |A j i| * y i := by
    intro j i
    simp only [B, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [abs_mul, abs_mul, abs_of_pos (hx j), abs_of_pos (hy i)]
  have hdet : |B.det| ≤ 1 := by
    calc |B.det|
        ≤ ∏ j : Fin m, ∑ i : Fin m, |B j i| := abs_det_le_prod_row_l1 B
      _ = ∏ _j : Fin m, (1 : ℝ) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          simp only [hB_entry, hrow]
      _ = 1 := Finset.prod_const_one
  exact sinkhorn_gershgorin_star_entropy_bound x y hx hy A hA hrow hcol hdet

/-!
## Section 2: The 2-Bit CNOT Gram Matrix (`det = -1 < 0`)
-/

/-- The normalized `4 × 4` integer Gram matrix `(1 / log 2) * Cov(G_v, G_a, G_b, G_d)` forced on
any classical Gaussian `w887255` model by 2-bit `pair` + `context` + `move` (CNOT & SWAP). -/
def cnotGramMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, 1, 1, 1;
     1, 1, 0, 0;
     1, 0, 1, 0;
     1, 0, 0, 1]

/-- **Theorem M2 (`cnot_gram_matrix_det_eq_neg_one`):**
The 2-bit CNOT Gram matrix has strictly negative determinant `-1`, violating positive
semidefiniteness of any Hilbert-space / classical-Gaussian covariance realization. -/
theorem cnot_gram_matrix_det_eq_neg_one : cnotGramMatrix.det = -1 := by
  dsimp only [cnotGramMatrix]
  eval_det

/-- Integer coefficient vector `u = (-3, 2, 2, 2)` witnessing `uᵀ cnotGramMatrix u = -6 < 0`. -/
def cnotNullspaceWitness : Fin 4 → ℤ := ![-3, 2, 2, 2]

/-- Direct quadratic-form witness of non-PSDness: `uᵀ G u = -6`. -/
theorem cnot_gram_quadratic_form_eq_neg_six :
    cnotNullspaceWitness ⬝ᵥ (cnotGramMatrix *ᵥ cnotNullspaceWitness) = -6 := by
  decide

/-!
## Section 3: Wall #10 — Universal Hilbert / Classical-Gaussian No-Go Theorem for `w887255`
-/

/-- Step 1 of Wall #10: On independent bit coordinates, the `context` translation identity
`‖(v + a) - ((2 : ℝ) • b - v)‖ ^ 2 = 9` together with `‖v‖ ^ 2 = 2`, `‖a‖ ^ 2 = ‖b‖ ^ 2 = 1`,
and `inner ℝ v a = inner ℝ v b = 1` uniquely forces `inner ℝ a b = 0`. -/
lemma cnot_context_forces_orthogonal
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v a b : H)
    (hv : ‖v‖ ^ 2 = 2) (ha : ‖a‖ ^ 2 = 1) (hb : ‖b‖ ^ 2 = 1)
    (hva : inner ℝ v a = 1) (hvb : inner ℝ v b = 1)
    (hctx : ‖(v + a) - ((2 : ℝ) • b - v)‖ ^ 2 = 9) :
    inner ℝ a b = 0 := by
  have hexp : ‖(v + a) - ((2 : ℝ) • b - v)‖ ^ 2 = 9 - 4 * inner ℝ a b := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    simp only [real_inner_self_eq_norm_sq,
      real_inner_comm v a, real_inner_comm v b, real_inner_comm a b,
      hv, ha, hb, hva, hvb]
    ring
  linarith

/-- Step 2 of Wall #10: Once `inner ℝ a b = inner ℝ b d = inner ℝ a d = 0`, the linear
combination `(2 : ℝ) • a + (2 : ℝ) • b + (2 : ℝ) • d - (3 : ℝ) • v` would have squared norm `-6`. -/
lemma cnot_combination_norm_sq_eq_neg_six
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v a b d : H)
    (hv : ‖v‖ ^ 2 = 2) (ha : ‖a‖ ^ 2 = 1) (hb : ‖b‖ ^ 2 = 1) (hd : ‖d‖ ^ 2 = 1)
    (hva : inner ℝ v a = 1) (hvb : inner ℝ v b = 1) (hvd : inner ℝ v d = 1)
    (hab : inner ℝ a b = 0) (hbd : inner ℝ b d = 0) (had : inner ℝ a d = 0) :
    ‖(2 : ℝ) • a + (2 : ℝ) • b + (2 : ℝ) • d - (3 : ℝ) • v‖ ^ 2 = -6 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  simp only [real_inner_self_eq_norm_sq,
    real_inner_comm v a, real_inner_comm v b, real_inner_comm v d,
    real_inner_comm a b, real_inner_comm a d, real_inner_comm b d,
    hv, ha, hb, hd, hva, hvb, hvd, hab, hbd, had]
  norm_num

/-- **Theorem M3 (`w887255_classical_hilbert_cnot_nogo` — Wall #10):**
Over **any** real inner product space `H`, there do **not** exist four vectors `v a b d : H`
satisfying the 2-bit `pair`, `context`, and CNOT/SWAP `move` covariance constraints of `w887255`.
In particular, no classical centered Gaussian family `{G_x} ⊂ L²(Ω, P_G)` can satisfy
`Cov(G_x, G_{x'}) = ⟨x, x'⟩` together with `context` and `move` simultaneously on 2 bits. -/
theorem w887255_classical_hilbert_cnot_nogo
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    ¬ ∃ (v a b d : H),
      ‖v‖ ^ 2 = 2 ∧
      ‖a‖ ^ 2 = 1 ∧
      ‖b‖ ^ 2 = 1 ∧
      ‖d‖ ^ 2 = 1 ∧
      inner ℝ v a = 1 ∧
      inner ℝ v b = 1 ∧
      inner ℝ v d = 1 ∧
      ‖(v + a) - ((2 : ℝ) • b - v)‖ ^ 2 = 9 ∧
      inner ℝ b d = inner ℝ a b ∧
      inner ℝ a d = inner ℝ a b := by
  rintro ⟨v, a, b, d, hv, ha, hb, hd, hva, hvb, hvd, hctx, hbd_eq, had_eq⟩
  have hab : inner ℝ a b = 0 :=
    cnot_context_forces_orthogonal v a b hv ha hb hva hvb hctx
  have hbd : inner ℝ b d = 0 := by rw [hbd_eq, hab]
  have had : inner ℝ a d = 0 := by rw [had_eq, hab]
  have hneg : ‖(2 : ℝ) • a + (2 : ℝ) • b + (2 : ℝ) • d - (3 : ℝ) • v‖ ^ 2 = -6 :=
    cnot_combination_norm_sq_eq_neg_six v a b d hv ha hb hd hva hvb hvd hab hbd had
  have hnonneg : 0 ≤ ‖(2 : ℝ) • a + (2 : ℝ) • b + (2 : ℝ) • d - (3 : ℝ) • v‖ ^ 2 :=
    sq_nonneg _
  linarith

/-!
## Section 4: Non-Commutative `K²` Projective / Fano Lines Escape Wall #10
-/

/-- Two-component function extensionality on `Fin 2 → α`. -/
lemma fin2_ext {α : Type*} {u v : Fin 2 → α} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  funext i
  by_cases hi : i = 0
  · rw [hi]; exact h0
  · rw [Fin.eq_one_of_ne_zero i hi]; exact h1

/-- Generator `(1, 0)` of the first projective line `L₀ ⊂ K²`. -/
def fanoVec₀ (K : Type*) [Field K] : Fin 2 → K := ![(1 : K), 0]

/-- Generator `(0, 1)` of the second projective line `L₁ ⊂ K²`. -/
def fanoVec₁ (K : Type*) [Field K] : Fin 2 → K := ![(0 : K), 1]

/-- Generator `(1, 1)` of the diagonal / XOR projective line `L₂ ⊂ K²`. -/
def fanoVec₂ (K : Type*) [Field K] : Fin 2 → K := ![(1 : K), 1]

/-- First 1D subspace `L₀ = span {(1, 0)}` of `Fin 2 → K`. -/
def fanoLine₀ (K : Type*) [Field K] : Submodule K (Fin 2 → K) :=
  Submodule.span K {fanoVec₀ K}

/-- Second 1D subspace `L₁ = span {(0, 1)}` of `Fin 2 → K`. -/
def fanoLine₁ (K : Type*) [Field K] : Submodule K (Fin 2 → K) :=
  Submodule.span K {fanoVec₁ K}

/-- Third (diagonal / CNOT-image) 1D subspace `L₂ = span {(1, 1)}` of `Fin 2 → K`. -/
def fanoLine₂ (K : Type*) [Field K] : Submodule K (Fin 2 → K) :=
  Submodule.span K {fanoVec₂ K}

lemma fanoLine₀_inf_fanoLine₁_eq_bot (K : Type*) [Field K] :
    fanoLine₀ K ⊓ fanoLine₁ K = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w hw
  rw [Submodule.mem_inf, fanoLine₀, fanoLine₁,
    Submodule.mem_span_singleton, Submodule.mem_span_singleton] at hw
  rcases hw with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have h0 : a = w 0 := by
    have := congr_fun ha 0
    simpa [fanoVec₀] using this
  have h0' : (0 : K) = w 0 := by
    have := congr_fun hb 0
    simpa [fanoVec₁] using this
  have ha0 : a = 0 := h0.trans h0'.symm
  rw [← ha, ha0, zero_smul]

lemma fanoLine₁_inf_fanoLine₂_eq_bot (K : Type*) [Field K] :
    fanoLine₁ K ⊓ fanoLine₂ K = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w hw
  rw [Submodule.mem_inf, fanoLine₁, fanoLine₂,
    Submodule.mem_span_singleton, Submodule.mem_span_singleton] at hw
  rcases hw with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have h0 : (0 : K) = w 0 := by
    have := congr_fun ha 0
    simpa [fanoVec₁] using this
  have h0' : b = w 0 := by
    have := congr_fun hb 0
    simpa [fanoVec₂] using this
  have hb0 : b = 0 := h0'.trans h0.symm
  rw [← hb, hb0, zero_smul]

lemma fanoLine₀_inf_fanoLine₂_eq_bot (K : Type*) [Field K] :
    fanoLine₀ K ⊓ fanoLine₂ K = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w hw
  rw [Submodule.mem_inf, fanoLine₀, fanoLine₂,
    Submodule.mem_span_singleton, Submodule.mem_span_singleton] at hw
  rcases hw with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  have h1 : (0 : K) = w 1 := by
    have := congr_fun ha 1
    simpa [fanoVec₀] using this
  have h1' : b = w 1 := by
    have := congr_fun hb 1
    simpa [fanoVec₂] using this
  have hb0 : b = 0 := h1'.trans h1.symm
  rw [← hb, hb0, zero_smul]

lemma fanoLine₀_sup_fanoLine₁_eq_top (K : Type*) [Field K] :
    fanoLine₀ K ⊔ fanoLine₁ K = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro w
  rw [Submodule.mem_sup]
  refine ⟨w 0 • fanoVec₀ K, ?_, w 1 • fanoVec₁ K, ?_, ?_⟩
  · rw [fanoLine₀, Submodule.mem_span_singleton]
    exact ⟨w 0, rfl⟩
  · rw [fanoLine₁, Submodule.mem_span_singleton]
    exact ⟨w 1, rfl⟩
  · refine fin2_ext ?_ ?_
    · simp [fanoVec₀, fanoVec₁]
    · simp [fanoVec₀, fanoVec₁]

lemma fanoLine₁_sup_fanoLine₂_eq_top (K : Type*) [Field K] :
    fanoLine₁ K ⊔ fanoLine₂ K = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro w
  rw [Submodule.mem_sup]
  refine ⟨(w 1 - w 0) • fanoVec₁ K, ?_, w 0 • fanoVec₂ K, ?_, ?_⟩
  · rw [fanoLine₁, Submodule.mem_span_singleton]
    exact ⟨w 1 - w 0, rfl⟩
  · rw [fanoLine₂, Submodule.mem_span_singleton]
    exact ⟨w 0, rfl⟩
  · refine fin2_ext ?_ ?_
    · simp [fanoVec₁, fanoVec₂]
    · simp [fanoVec₁, fanoVec₂]

lemma fanoLine₀_sup_fanoLine₂_eq_top (K : Type*) [Field K] :
    fanoLine₀ K ⊔ fanoLine₂ K = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro w
  rw [Submodule.mem_sup]
  refine ⟨(w 0 - w 1) • fanoVec₀ K, ?_, w 1 • fanoVec₂ K, ?_, ?_⟩
  · rw [fanoLine₀, Submodule.mem_span_singleton]
    exact ⟨w 0 - w 1, rfl⟩
  · rw [fanoLine₂, Submodule.mem_span_singleton]
    exact ⟨w 1, rfl⟩
  · refine fin2_ext ?_ ?_
    · simp [fanoVec₀, fanoVec₂]
    · simp [fanoVec₀, fanoVec₂]

/-- **Theorem M4 (`noncommutative_2d_fano_lines_escape_cnot_wall`):**
Over **any** field `K` (including `ℚ` and `ZMod p` for every prime `p`, even `p = 2`),
the three 1D subspaces `L₀ = span {![1, 0]}`, `L₁ = span {![0, 1]}`, `L₂ = span {![1, 1]}`
of `Fin 2 → K` are pairwise complementary: every pair intersects trivially (`⊥`, rank `0`)
and spans the full 2D ambient space (`⊤`, rank `2`). -/
theorem noncommutative_2d_fano_lines_escape_cnot_wall
    (K : Type*) [Field K] :
    let L₀ : Submodule K (Fin 2 → K) := Submodule.span K {![(1 : K), 0]}
    let L₁ : Submodule K (Fin 2 → K) := Submodule.span K {![(0 : K), 1]}
    let L₂ : Submodule K (Fin 2 → K) := Submodule.span K {![(1 : K), 1]}
    (L₀ ⊓ L₁ = ⊥ ∧ L₁ ⊓ L₂ = ⊥ ∧ L₀ ⊓ L₂ = ⊥) ∧
    (L₀ ⊔ L₁ = ⊤ ∧ L₁ ⊔ L₂ = ⊤ ∧ L₀ ⊔ L₂ = ⊤) :=
  ⟨⟨fanoLine₀_inf_fanoLine₁_eq_bot K,
    fanoLine₁_inf_fanoLine₂_eq_bot K,
    fanoLine₀_inf_fanoLine₂_eq_bot K⟩,
   ⟨fanoLine₀_sup_fanoLine₁_eq_top K,
    fanoLine₁_sup_fanoLine₂_eq_top K,
    fanoLine₀_sup_fanoLine₂_eq_top K⟩⟩

/-- Explicit `GL₂(𝔽₂) ≅ S₃` CNOT & SWAP action on `Fin 2 → ZMod 2` permuting the three Fano
generators `![1, 0]`, `![0, 1]`, `![1, 1]` transitively as an `S₃`-symmetric triple. -/
def swapMap (R : Type*) [CommRing R] : (Fin 2 → R) →ₗ[R] (Fin 2 → R) where
  toFun w := ![w 1, w 0]
  map_add' u v := fin2_ext (by simp) (by simp)
  map_smul' c u := fin2_ext (by simp) (by simp)

def cnotMap (R : Type*) [CommRing R] : (Fin 2 → R) →ₗ[R] (Fin 2 → R) where
  toFun w := ![w 0, w 0 + w 1]
  map_add' u v := fin2_ext (by simp) (by simp; ring)
  map_smul' c u := fin2_ext (by simp) (by simp [mul_add])

@[simp]
lemma swapMap_apply {R : Type*} [CommRing R] (w : Fin 2 → R) :
    swapMap R w = ![w 1, w 0] := rfl

@[simp]
lemma cnotMap_apply {R : Type*} [CommRing R] (w : Fin 2 → R) :
    cnotMap R w = ![w 0, w 0 + w 1] := rfl

/-- Over `ZMod 2`, `swapMap` exchanges `(1,0) ↔ (0,1)` fixing `(1,1)`, while `cnotMap` exchanges
`(1,0) ↔ (1,1)` fixing `(0,1)`, generating the full `GL₂(𝔽₂) ≅ S₃` symmetry on `{L₀, L₁, L₂}`. -/
theorem gl2_f2_swap_cnot_permutes_fano_generators :
    swapMap (ZMod 2) ![(1 : ZMod 2), 0] = ![(0 : ZMod 2), 1] ∧
    swapMap (ZMod 2) ![(0 : ZMod 2), 1] = ![(1 : ZMod 2), 0] ∧
    swapMap (ZMod 2) ![(1 : ZMod 2), 1] = ![(1 : ZMod 2), 1] ∧
    cnotMap (ZMod 2) ![(0 : ZMod 2), 1] = ![(0 : ZMod 2), 1] ∧
    cnotMap (ZMod 2) ![(1 : ZMod 2), 0] = ![(1 : ZMod 2), 1] ∧
    cnotMap (ZMod 2) ![(1 : ZMod 2), 1] = ![(1 : ZMod 2), 0] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine fin2_ext ?_ ?_ <;>
    (dsimp only [swapMap_apply, cnotMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; try decide)

end ShtarkiMatroidCNOTWall

/-!
## Axiom Audit (`#print axioms` on M1–M4)
-/

#print axioms ShtarkiMatroidCNOTWall.sinkhorn_gershgorin_star_entropy_bound
#print axioms ShtarkiMatroidCNOTWall.sinkhorn_doubly_stochastic_star_entropy_bound
#print axioms ShtarkiMatroidCNOTWall.cnot_gram_matrix_det_eq_neg_one
#print axioms ShtarkiMatroidCNOTWall.w887255_classical_hilbert_cnot_nogo
#print axioms ShtarkiMatroidCNOTWall.noncommutative_2d_fano_lines_escape_cnot_wall
