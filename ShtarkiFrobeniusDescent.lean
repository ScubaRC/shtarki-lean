import ShtarkiCarrierAndLocalPrimeAlgebra
import Mathlib.Algebra.CharP.Frobenius

/-!
# `ShtarkiFrobeniusDescent` — Universal Frobenius Matrix-Twist Descent vs. Inert Mirror Obstruction

Clean-room `0`-`zorn`, `0`-`AlgebraicClosure`, `0`-`Ultrafilter` `Lean 4.34.1` formalization of
`CHARLIE`'s Ulam-benchmark Frobenius descent analysis on top of `ShtarkiCarrierAndLocalPrimeAlgebra`:

1. **Universal Frobenius Matrix-Twist Sufficiency from Subspace Descent (`frob_matrix_image_equiv_of_invariant`):**
   Over any commutative ring `R` equipped with a ring automorphism `σ : R ≃+* R` (such as
   `p`-Frobenius `x ↦ x^p` on any finite field `𝔽_{p^k}`), if `V : Set (Fin n → R)` is
   `σ`-invariant (`∀ v, mapVec σ v ∈ V ↔ v ∈ V`, i.e., `V` descends to `R^σ`), then for **every**
   `m × n` matrix `A`, twisting `A` entrywise by `σ` produces an isomorphic image
   `w ∈ matVec A '' V ↔ mapVec σ w ∈ matVec (mapMat σ A) '' V`.
2. **Exact 2D Converse Over Any Field (`two_dim_line_frob_twist_iff_invariant`):**
   For a 1D graph line `L_α = {(z, α * z) | z ∈ K}` in `K^2` over any field `K` with ring
   endomorphism `σ : K →+* K`:
   - `L_α` is closed under `mapVec σ` **if and only if** `σ α = α` (`α ∈ K^σ`);
   - Whenever `σ α ≠ α`, the `1 × 2` row `A = (-α, 1)` annihilates `L_α` identically (`image = {0}`),
     whereas its `σ`-twisted row `A^σ = (-σ α, 1)` maps `L_α` **surjectively onto `K`** (rank jump `0 → 1`).
3. **`CHARLIE`'s Inert `p = 7` (`𝔽_{49}`) & General `p ≡ 3 (mod 4)` Obstruction
   (`inert_mod4_eq_3_single_line_breaks_frobenius_twist`, `inert_p7_single_line_breaks_frobenius_twist`):**
   For **every** inert prime `p ≡ 3 (mod 4)`, `p`-Frobenius swaps `L_+ ↔ L_-` (`(1, i) ↦ (1, -i)`),
   `A = (-i, 1)` annihilates `L_+` identically, and `A^(p) = (+i, 1)` maps `(1, i) ∈ L_+` to
   `2i ≠ 0` and maps `L_+` surjectively onto `GaussianMod p ≅ 𝔽_{p^2}`.
4. **Split Prime Single-Line Survival vs. All-Prime Integral `{0, ±1}` `J`-Operator Descent
   (`split_mod4_eq_1_oriented_lines_frob_invariant`, `integral_J_block_frob_descent_and_sheet_recovery`):**
   At split primes `p ≡ 1 (mod 4)`, both `𝔽_p`-rational oriented lines `L_±` are fixed by
   `p`-Frobenius. Across **all** primes (split, inert, and ramified `p = 2`), the `{0, ±1}` integral
   operators `J(x, y) = (-y, x)` (`J^2 = -I_2`) and `J_ω(x, y) = (-y, x - y)` (`J_ω^2 + J_ω + I_2 = 0`)
   commute identically with `p`-Frobenius, keeping the 2D `𝔽_p`-rational `{0, ±1}` descent block
   Frobenius-invariant across every prime while recovering both disjoint mirror eigensheets `L_+`
   (`J v = -i • v`) and `L_-` (`J v = +i • v`) uniquely inside `(GaussianMod p)^2` at every odd
   prime `p ≠ 2` (descending individually to `𝔽_p^2` at split primes `p ≡ 1 (mod 4)` and living
   over `𝔽_{p^2}^2` with Frobenius swap `L_+ ↔ L_-` at inert primes `p ≡ 3 (mod 4)`).
-/

set_option autoImplicit false
noncomputable section

namespace ShtarkiFrobeniusDescent

open ShtarkiCarrierAndLocalPrimeAlgebra ShtarkiCarrierAndLocalPrimeAlgebra.GaussianMod

/-! ## Section 1: Abstract Matrix-Twist Image Equivalence Under `σ`-Descent -/

/-- Entrywise application of `f : R → R` to a vector `v : Fin n → R`. -/
def mapVec {R : Type*} {n : ℕ} (f : R → R) (v : Fin n → R) : Fin n → R :=
  fun j => f (v j)

/-- Entrywise application of `f : R → R` to an `m × n` matrix `A : Fin m → Fin n → R`. -/
def mapMat {R : Type*} {m n : ℕ} (f : R → R) (A : Fin m → Fin n → R) : Fin m → Fin n → R :=
  fun i j => f (A i j)

/-- Matrix-vector product `(A *ᵥ v)_i = ∑ j, A i j * v j`. -/
def matVec {R : Type*} [CommRing R] {m n : ℕ}
    (A : Fin m → Fin n → R) (v : Fin n → R) : Fin m → R :=
  fun i => ∑ j : Fin n, A i j * v j

theorem mapVec_matVec {R : Type*} [CommRing R] {m n : ℕ}
    (σ : R →+* R) (A : Fin m → Fin n → R) (v : Fin n → R) :
    mapVec σ (matVec A v) = matVec (mapMat σ A) (mapVec σ v) := by
  funext i
  simp only [mapVec, matVec, mapMat, map_sum, map_mul]

/-- **Universal Frobenius Matrix-Twist Sufficiency (`frob_matrix_image_equiv_of_invariant`):**
    If `σ : R ≃+* R` is a ring automorphism and `V : Set (Fin n → R)` is `σ`-invariant
    (`∀ v, mapVec σ v ∈ V ↔ v ∈ V`, i.e., `V` descends to `R^σ`), then for **every** `m × n`
    matrix `A`, `w ∈ matVec A '' V ↔ mapVec σ w ∈ matVec (mapMat σ A) '' V`. -/
theorem frob_matrix_image_equiv_of_invariant {R : Type*} [CommRing R] {m n : ℕ}
    (σ : R ≃+* R) (V : Set (Fin n → R))
    (hinv : ∀ v : Fin n → R, mapVec σ v ∈ V ↔ v ∈ V)
    (A : Fin m → Fin n → R) :
    ∀ w : Fin m → R,
      (mapVec σ w ∈ matVec (mapMat σ A) '' V) ↔ (w ∈ matVec A '' V) := by
  intro w
  have hinv_symm : ∀ u : Fin n → R, mapVec σ.symm u ∈ V ↔ u ∈ V := by
    intro u
    rw [← hinv (mapVec σ.symm u)]
    have hcomp : mapVec σ (mapVec σ.symm u) = u := by
      funext j; simp [mapVec]
    rw [hcomp]
  constructor
  · rintro ⟨u, huV, hu_eq⟩
    refine ⟨mapVec σ.symm u, (hinv_symm u).mpr huV, ?_⟩
    have h1 := congrArg (mapVec σ.symm) hu_eq
    have h2 : mapVec σ.symm (matVec (mapMat σ A) u) = matVec A (mapVec σ.symm u) := by
      have hm := mapVec_matVec σ.symm.toRingHom (mapMat σ A) u
      have hA : mapMat σ.symm (mapMat σ A) = A := by
        funext i j; simp [mapMat]
      simpa [hA] using hm
    have hw : mapVec σ.symm (mapVec σ w) = w := by
      funext i; simp [mapVec]
    exact h2.symm.trans (h1.trans hw)
  · rintro ⟨v, hvV, rfl⟩
    refine ⟨mapVec σ v, (hinv v).mpr hvV, ?_⟩
    exact (mapVec_matVec σ.toRingHom A v).symm

/-- **Exact 2D Converse Over Any Field (`two_dim_line_frob_twist_iff_invariant`):**
    For a 1D graph line `L_α = {(z, α * z) | z ∈ K}` in `K^2` over any field `K` with ring
    endomorphism `σ : K →+* K`:
    1. `L_α` is closed under `mapVec σ` **if and only if** `σ α = α`;
    2. Whenever `σ α ≠ α`, the `1 × 2` row `A = (-α, 1)` annihilates `L_α` identically,
       whereas its `σ`-twisted row `A^σ = (-σ α, 1)` maps `L_α` **surjectively onto `K`**. -/
theorem two_dim_line_frob_twist_iff_invariant {K : Type*} [Field K]
    (σ : K →+* K) (α : K) :
    let L : Set (Fin 2 → K) := {v | v 1 = α * v 0}
    let row (r0 r1 : K) (v : Fin 2 → K) : K := r0 * v 0 + r1 * v 1
    ((∀ v ∈ L, mapVec σ v ∈ L) ↔ σ α = α) ∧
    (σ α ≠ α →
      (∀ v ∈ L, row (-α) 1 v = 0) ∧
      (∀ y : K, ∃ v ∈ L, row (σ (-α)) (σ 1) v = y)) := by
  intro L row
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨⟨fun hclosed => ?_, fun hfix v hv => ?_⟩, fun hne => ⟨fun v hv => ?_, fun y => ?_⟩⟩
  · let v1 : Fin 2 → K := fun j => if j = 0 then 1 else α
    have h1 : v1 ∈ L := by
      show v1 1 = α * v1 0
      simp only [v1, h01, ↓reduceIte, mul_one]
    have h2 := hclosed v1 h1
    change σ (v1 1) = α * σ (v1 0) at h2
    simp only [v1, h01, ↓reduceIte, map_one, mul_one] at h2
    exact h2
  · change σ (v 1) = α * σ (v 0)
    have hv' : v 1 = α * v 0 := hv
    rw [hv', map_mul, hfix]
  · have hv' : v 1 = α * v 0 := hv
    dsimp [row]
    rw [hv']
    ring
  · have hdiff : α - σ α ≠ 0 := sub_ne_zero.mpr hne.symm
    let z : K := y / (α - σ α)
    let vz : Fin 2 → K := fun j => if j = 0 then z else α * z
    refine ⟨vz, ?_, ?_⟩
    · show vz 1 = α * vz 0
      simp only [vz, h01, ↓reduceIte]
    · show σ (-α) * vz 0 + σ 1 * vz 1 = y
      simp only [vz, h01, ↓reduceIte, map_neg, map_one]
      calc -σ α * z + 1 * (α * z)
          = (α - σ α) * z := by ring
        _ = y := mul_div_cancel₀ y hdiff

/-! ## Section 2: `CHARLIE`'s Inert `p = 7` (`𝔽_{49}`) & General `p ≡ 3 (mod 4)` Obstruction -/

def frobVec2 (p : ℕ) (v : GaussianMod p × GaussianMod p) :
    GaussianMod p × GaussianMod p :=
  (v.1 ^ p, v.2 ^ p)

def orientedLinePos (p : ℕ) : Set (GaussianMod p × GaussianMod p) :=
  {v | v.2 = iUnit p * v.1}

def orientedLineNeg (p : ℕ) : Set (GaussianMod p × GaussianMod p) :=
  {v | v.2 = -(iUnit p) * v.1}

def evalRow2 {p : ℕ} (r : GaussianMod p × GaussianMod p)
    (v : GaussianMod p × GaussianMod p) : GaussianMod p :=
  r.1 * v.1 + r.2 * v.2

def invInert {p : ℕ} (w : GaussianMod p) : GaussianMod p :=
  let n : ZMod p := w.re ^ 2 + w.im ^ 2
  ⟨w.re * n⁻¹, -(w.im * n⁻¹)⟩

theorem mul_invInert_of_ne_zero {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3)
    {w : GaussianMod p} (hw : w ≠ 0) :
    w * invInert w = 1 := by
  have hnorm_ne : w.re ^ 2 + w.im ^ 2 ≠ 0 := by
    intro h0
    exact hw ((inert_regime_mod4_eq_3 hp4).2.1 w h0)
  ext
  · change w.re * (w.re * (w.re ^ 2 + w.im ^ 2)⁻¹) -
      w.im * -(w.im * (w.re ^ 2 + w.im ^ 2)⁻¹) = 1
    have hcalc : w.re * (w.re * (w.re ^ 2 + w.im ^ 2)⁻¹) -
        w.im * -(w.im * (w.re ^ 2 + w.im ^ 2)⁻¹) =
        (w.re ^ 2 + w.im ^ 2) * (w.re ^ 2 + w.im ^ 2)⁻¹ := by ring
    rw [hcalc, mul_inv_cancel₀ hnorm_ne]
  · change w.re * -(w.im * (w.re ^ 2 + w.im ^ 2)⁻¹) +
      w.im * (w.re * (w.re ^ 2 + w.im ^ 2)⁻¹) = 0
    ring

theorem inert_mod4_eq_3_single_line_breaks_frobenius_twist
    {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 3) :
    let A : GaussianMod p × GaussianMod p := (-(iUnit p), 1)
    let Ap : GaussianMod p × GaussianMod p := frobVec2 p A
    (∀ v, v ∈ orientedLinePos p → frobVec2 p v ∈ orientedLineNeg p) ∧
    ((1, iUnit p) ∈ orientedLinePos p ∧ frobVec2 p (1, iUnit p) ∉ orientedLinePos p) ∧
    (∀ v ∈ orientedLinePos p, evalRow2 A v = 0) ∧
    (evalRow2 Ap (1, iUnit p) ≠ 0) ∧
    (∀ y : GaussianMod p, ∃ v ∈ orientedLinePos p, evalRow2 Ap v = y) := by
  have hp2 : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  have hfrob := (inert_regime_mod4_eq_3 (p := p) hp4).2.2.2
  have hi_p : (iUnit p) ^ p = -(iUnit p) := by
    rw [hfrob (iUnit p)]
    ext
    · change (0 : ZMod p) = -0; ring
    · rfl
  have hnegi_p : (-(iUnit p)) ^ p = iUnit p := by
    rw [hfrob (-(iUnit p))]
    ext
    · change -(0 : ZMod p) = 0; ring
    · change -(-(1 : ZMod p)) = 1; ring
  have h2_eq : (2 : GaussianMod p) = constHom p 2 :=
    (map_natCast (constHom p) 2).symm
  intro A Ap
  have hAp : Ap = (iUnit p, 1) := by
    dsimp [Ap, A, frobVec2]
    rw [hnegi_p, one_pow]
  have h2i_ne : (2 : GaussianMod p) * iUnit p ≠ 0 := by
    intro h0
    rw [h2_eq] at h0
    have him := congrArg GaussianMod.im h0
    change (2 : ZMod p) * 1 + 0 * 0 = 0 at him
    exact hp2 (by linear_combination him)
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro v hv
    change v.2 ^ p = -(iUnit p) * v.1 ^ p
    change v.2 = iUnit p * v.1 at hv
    rw [hv, mul_pow, hi_p]
  · change iUnit p = iUnit p * 1
    rw [mul_one]
  · intro hbad
    change (iUnit p) ^ p = iUnit p * (1 : GaussianMod p) ^ p at hbad
    rw [hi_p, one_pow, mul_one] at hbad
    have him := congrArg GaussianMod.im hbad
    change (-1 : ZMod p) = 1 at him
    exact hp2 (by linear_combination -him)
  · intro v hv
    change -(iUnit p) * v.1 + 1 * v.2 = 0
    change v.2 = iUnit p * v.1 at hv
    rw [hv]; ring
  · rw [hAp]
    change iUnit p * 1 + 1 * iUnit p ≠ 0
    have heq : iUnit p * 1 + 1 * iUnit p = (2 : GaussianMod p) * iUnit p := by ring
    rw [heq]; exact h2i_ne
  · intro y
    rw [hAp]
    let z : GaussianMod p := invInert ((2 : GaussianMod p) * iUnit p) * y
    refine ⟨(z, iUnit p * z), rfl, ?_⟩
    change iUnit p * z + 1 * (iUnit p * z) = y
    calc iUnit p * z + 1 * (iUnit p * z)
        = ((2 : GaussianMod p) * iUnit p) * (invInert ((2 : GaussianMod p) * iUnit p) * y) := by ring
      _ = (((2 : GaussianMod p) * iUnit p) * invInert ((2 : GaussianMod p) * iUnit p)) * y := by ring
      _ = 1 * y := by rw [mul_invInert_of_ne_zero hp4 h2i_ne]
      _ = y := one_mul y

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem inert_p7_single_line_breaks_frobenius_twist :
    let A : GaussianMod 7 × GaussianMod 7 := (-(iUnit 7), 1)
    let A7 : GaussianMod 7 × GaussianMod 7 := frobVec2 7 A
    (∀ v ∈ orientedLinePos 7, evalRow2 A v = 0) ∧
    evalRow2 A7 (1, iUnit 7) = ⟨0, 2⟩ ∧
    (⟨0, 2⟩ : GaussianMod 7) ≠ 0 ∧
    (∀ y : GaussianMod 7, ∃ v ∈ orientedLinePos 7, evalRow2 A7 v = y) := by
  have h := inert_mod4_eq_3_single_line_breaks_frobenius_twist (p := 7) (by decide)
  refine ⟨h.2.2.1, by decide, by decide, h.2.2.2.2⟩

/-! ## Section 3: Split-Prime Single-Line Survival vs. All-Prime Integral `J`-Block Descent -/

private theorem zmod_pow_prime_inductive {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    x ^ p = x := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hnat : ∀ n : ℕ, ((n : ZMod p)) ^ p = (n : ZMod p) := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero, zero_pow hp.ne_zero]
    | succ k ih =>
      rw [Nat.cast_add, Nat.cast_one, ← frobenius_def, map_add, map_one, frobenius_def, ih]
  calc x ^ p = ((x.val : ZMod p)) ^ p := by rw [ZMod.natCast_zmod_val]
    _ = (x.val : ZMod p) := hnat x.val
    _ = x := ZMod.natCast_zmod_val x

theorem split_mod4_eq_1_oriented_lines_frob_invariant
    {p : ℕ} [Fact p.Prime] {t : ZMod p} (_ht : t ^ 2 = -1) :
    let Lpos : Set (ZMod p × ZMod p) := {v | v.2 = t * v.1}
    let Lneg : Set (ZMod p × ZMod p) := {v | v.2 = -t * v.1}
    (∀ v ∈ Lpos, (v.1 ^ p, v.2 ^ p) ∈ Lpos) ∧
    (∀ v ∈ Lneg, (v.1 ^ p, v.2 ^ p) ∈ Lneg) := by
  have hneg_t : (-t) ^ p = -t := by
    rw [← frobenius_def, map_neg, frobenius_def, zmod_pow_prime_inductive]
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · change v.2 ^ p = t * v.1 ^ p
    change v.2 = t * v.1 at hv
    rw [hv, mul_pow, zmod_pow_prime_inductive, zmod_pow_prime_inductive]
  · change v.2 ^ p = -t * v.1 ^ p
    change v.2 = -t * v.1 at hv
    rw [hv, mul_pow, hneg_t, zmod_pow_prime_inductive]

def opJ {R : Type*} [Ring R] (v : R × R) : R × R := (-v.2, v.1)

def opJOmega {R : Type*} [Ring R] (v : R × R) : R × R := (-v.2, v.1 - v.2)

theorem integral_J_block_frob_descent_and_sheet_recovery
    {p : ℕ} [Fact p.Prime] :
    (∀ v : GaussianMod p × GaussianMod p, opJ (opJ v) = (-v.1, -v.2)) ∧
    (∀ v : GaussianMod p × GaussianMod p,
      let j1 := opJOmega v
      let j2 := opJOmega j1
      (j2.1 + j1.1 + v.1, j2.2 + j1.2 + v.2) = (0, 0)) ∧
    (∀ v : GaussianMod p × GaussianMod p,
      frobVec2 p (opJ v) = opJ (frobVec2 p v) ∧
      frobVec2 p (opJOmega v) = opJOmega (frobVec2 p v)) ∧
    (p ≠ 2 →
      (∀ v : GaussianMod p × GaussianMod p,
        (opJ v = (-(iUnit p) * v.1, -(iUnit p) * v.2) ↔ v ∈ orientedLinePos p) ∧
        (opJ v = (iUnit p * v.1, iUnit p * v.2) ↔ v ∈ orientedLineNeg p)) ∧
      (∀ v, v ∈ orientedLinePos p → v ∈ orientedLineNeg p → v = (0, 0)) ∧
      (∀ v : GaussianMod p × GaussianMod p,
        ∃ vp vn : GaussianMod p × GaussianMod p,
          vp ∈ orientedLinePos p ∧ vn ∈ orientedLineNeg p ∧
          (vp.1 + vn.1, vp.2 + vn.2) = v)) := by
  have hp : p.Prime := Fact.out
  have h_neg_pow (x : GaussianMod p) : (-x) ^ p = -(x ^ p) := by
    rw [← frobenius_def, map_neg, frobenius_def]
  have h_sub_pow (x y : GaussianMod p) : (x - y) ^ p = x ^ p - y ^ p := by
    rw [← frobenius_def, map_sub, frobenius_def, frobenius_def]
  refine ⟨fun v => by simp [opJ], fun v => ?_, fun v => ⟨?_, ?_⟩, fun hp2 => ?_⟩
  · dsimp only [opJOmega]
    apply Prod.ext <;> ring
  · simp only [frobVec2, opJ, h_neg_pow]
  · simp only [frobVec2, opJOmega, h_neg_pow, h_sub_pow]
  · have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h2
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
      exact hp2 (le_antisymm (Nat.le_of_dvd (by decide) hdvd) hp.two_le)
    let inv2 : GaussianMod p := constHom p (2 : ZMod p)⁻¹
    have h2_inv2 : (2 : GaussianMod p) * inv2 = 1 := by
      have h2_eq : (2 : GaussianMod p) = constHom p 2 := (map_natCast (constHom p) 2).symm
      rw [h2_eq]
      dsimp [inv2]
      rw [← map_mul, mul_inv_cancel₀ h2ne, map_one]
    have hi_sq : iUnit p * iUnit p = -1 := by
      simpa [sq] using iUnit_sq p
    refine ⟨fun v => ⟨⟨fun h => ?_, fun hv => ?_⟩, ⟨fun h => ?_, fun hv => ?_⟩⟩,
      fun v hpos hneg => ?_, fun v => ?_⟩
    · have h1 := congrArg Prod.fst h
      change -v.2 = -(iUnit p) * v.1 at h1
      change v.2 = iUnit p * v.1
      linear_combination -h1
    · change (-v.2, v.1) = (-(iUnit p) * v.1, -(iUnit p) * v.2)
      change v.2 = iUnit p * v.1 at hv
      apply Prod.ext
      · change -v.2 = -(iUnit p) * v.1; rw [hv]; ring
      · change v.1 = -(iUnit p) * v.2
        rw [hv]
        calc v.1 = -(-1) * v.1 := by ring
          _ = -(iUnit p * iUnit p) * v.1 := by rw [hi_sq]
          _ = -(iUnit p) * (iUnit p * v.1) := by ring
    · have h1 := congrArg Prod.fst h
      change -v.2 = iUnit p * v.1 at h1
      change v.2 = -(iUnit p) * v.1
      linear_combination -h1
    · change (-v.2, v.1) = (iUnit p * v.1, iUnit p * v.2)
      change v.2 = -(iUnit p) * v.1 at hv
      apply Prod.ext
      · change -v.2 = iUnit p * v.1; rw [hv]; ring
      · change v.1 = iUnit p * v.2
        rw [hv]
        calc v.1 = -(-1) * v.1 := by ring
          _ = -(iUnit p * iUnit p) * v.1 := by rw [hi_sq]
          _ = iUnit p * (-(iUnit p) * v.1) := by ring
    · change v.2 = iUnit p * v.1 at hpos
      change v.2 = -(iUnit p) * v.1 at hneg
      have hsum : (2 : GaussianMod p) * v.2 = 0 := by
        linear_combination hpos + hneg
      have hv2 : v.2 = 0 := by
        calc v.2 = 1 * v.2 := (one_mul _).symm
          _ = (inv2 * (2 : GaussianMod p)) * v.2 := by rw [mul_comm inv2, h2_inv2]
          _ = inv2 * ((2 : GaussianMod p) * v.2) := by ring
          _ = 0 := by rw [hsum, mul_zero]
      have hv1 : v.1 = 0 := by
        have h_iv1 : iUnit p * v.1 = 0 := by rw [← hpos, hv2]
        calc v.1 = -(-1) * v.1 := by ring
          _ = -(iUnit p * iUnit p) * v.1 := by rw [hi_sq]
          _ = -(iUnit p) * (iUnit p * v.1) := by ring
          _ = 0 := by rw [h_iv1, mul_zero]
      exact Prod.ext hv1 hv2
    · let zp : GaussianMod p := inv2 * (v.1 - iUnit p * v.2)
      let zn : GaussianMod p := inv2 * (v.1 + iUnit p * v.2)
      refine ⟨(zp, iUnit p * zp), (zn, -(iUnit p) * zn), rfl, rfl, ?_⟩
      apply Prod.ext
      · dsimp [zp, zn]
        calc inv2 * (v.1 - iUnit p * v.2) + inv2 * (v.1 + iUnit p * v.2)
            = ((2 : GaussianMod p) * inv2) * v.1 := by ring
          _ = 1 * v.1 := by rw [h2_inv2]
          _ = v.1 := one_mul _
      · dsimp [zp, zn]
        calc iUnit p * (inv2 * (v.1 - iUnit p * v.2)) +
              -(iUnit p) * (inv2 * (v.1 + iUnit p * v.2))
            = -((iUnit p * iUnit p) * ((2 : GaussianMod p) * inv2) * v.2) := by ring
          _ = -((-1 : GaussianMod p) * 1 * v.2) := by rw [hi_sq, h2_inv2]
          _ = v.2 := by ring

end ShtarkiFrobeniusDescent
end
