import ShtarkiTwoLegExtensions

/-!
# `ShtarkiThreePrimeBigWittCube` (Module 28 — `Mark XII` Optional 3-Prime Big-Witt Cube)

Clean-room `0`-`zorn`, `0`-`AlgebraicClosure`, `0`-`Ultrafilter` `Lean 4.34.1` formalization of
the 8-slot truncated 3-prime big-Witt ring `W_{1, p, q, r, pq, pr, qr, pqr}(R)` (cf. Lars
Hesselholt, *The big de Rham–Witt complex*, Acta Math. 214 (2015); James Borger, *The basic
geometry of Witt vectors, I: The affine case*, Algebra Number Theory 5 (2011)):

1. **Iterated Length-2 Integral Cube (`ThreePrimeWitt R p q r := Short r (BiPrimeWitt R p q)`):**
   Builds the commutative ring `W_{1,p,q,r,pq,pr,qr,pqr}(R)` over **every** `CommRing R` without
   divisions in `R`, together with its three truncation-shifting Frobenius ring homomorphisms
   `Fp_cube`, `Fq_cube`, `Fr_cube` and a positive commutativity regression (`cube_frobenius_commute`:
   `F_q ∘ F_p = F_p ∘ F_q`, `F_r ∘ F_p = F_p ∘ F_r`, `F_r ∘ F_q = F_q ∘ F_r`).
2. **Division-Free Integral Polynomial 8-Coordinate Equivalence (`cubeCoordinates` & `ghostCube_spec`):**
   Constructs an explicit integral triangular bijection `cubeCoordinates p q r R : ThreePrimeWitt R p q r ≃ (Fin 8 → R)`
   whose composition with `ghostCube p q r : ThreePrimeWitt R p q r →+* (Fin 8 → R)` reproduces all
   8 standard big-Witt ghost polynomials `[Φ₁, Φ_p, Φ_q, Φ_r, Φ_{pq}, Φ_{pr}, Φ_{qr}, Φ_{pqr}]`.
3. **Local Splitting Isomorphisms vs. Global `ℤ`-Connectedness:**
   Proves `ThreePrimeWitt R p q r` splits as a product of two 4-slot bi-prime Witt rings whenever
   any one of `p`, `q`, `r` is invertible in `R` (`threePrimeWitt_splitEquiv_of_isUnit_p/q/r`),
   whereas `ThreePrimeWitt ℤ p q r` has only the trivial idempotents `0` and `1`
   (`threePrimeWitt_int_idempotent_trivial`).
4. **`CHARLIE` `(2, 3, 5)` `x_{pq} = 1` `(3, 16, 0)` Directional Top-Carry Translation Witness:**
   Proves that on the `(2, 3, 5)` cube at `w = ![0, 0, 0, 0, 1, 0, 0, w7]` (`w_{pq} = 1`),
   straightening the top coordinate of `F₂`, `F₃`, `F₅` requires incompatible top-slot shifts
   `(+3, +16, +0)` (`cube_2_3_5_top_carry_directional_obstruction`, scoped strictly as a
   coordinate-straightening obstruction, while `Fp_cube`, `Fq_cube`, `Fr_cube` commute identically).
-/

set_option autoImplicit false
noncomputable section

namespace ShtarkiThreePrimeBigWittCube

open Finset MvPolynomial ShtarkiBiPrimeBigWitt ShtarkiTwoLegExtensions MarkXI.Witt

/-- 8-slot truncated 3-prime big-Witt cube `W_{1,p,q,r,pq,pr,qr,pqr}(R)` realized integrally as
    `Short r (BiPrimeWitt R p q) = Short r (Short q (Short p R))`. -/
abbrev ThreePrimeWitt (R : Type) (p q r : ℕ) := Short r (BiPrimeWitt R p q)

abbrev CubeVec (R : Type) := Fin 8 → R

section FrobeniusAndGhosts

variable {R : Type} [CommRing R] {p q r : ℕ} [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]

/-- Truncated `p`-Frobenius `W_{1,p,q,r,pq,pr,qr,pqr}(R) →+* W_{1,q,r,qr}(R)`. -/
def Fp_cube (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] :
    ThreePrimeWitt R p q r →+* BiPrimeWitt R q r :=
  Short.map (Fp p q)

/-- Truncated `q`-Frobenius `W_{1,p,q,r,pq,pr,qr,pqr}(R) →+* W_{1,p,r,pr}(R)`. -/
def Fq_cube (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] :
    ThreePrimeWitt R p q r →+* BiPrimeWitt R p r :=
  Short.map (Fq p q)

/-- Truncated `r`-Frobenius `W_{1,p,q,r,pq,pr,qr,pqr}(R) →+* W_{1,p,q,pq}(R)`. -/
def Fr_cube (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] :
    ThreePrimeWitt R p q r →+* BiPrimeWitt R p q :=
  Short.ghost

/-- **Positive Regression (`cube_frobenius_commute`):**
    All three pairwise compositions of the truncated Frobenius ring homomorphisms on the 3-prime
    cube commute onto their common single-prime target truncations (`Short r R`, `Short q R`,
    `Short p R`), and all triple compositions to `R` coincide. -/
theorem cube_frobenius_commute (x : ThreePrimeWitt R p q r) :
    Fp q r (Fp_cube p q r x) = Fp p r (Fq_cube p q r x) ∧
    Fq q r (Fp_cube p q r x) = Fp p q (Fr_cube p q r x) ∧
    Fq p r (Fq_cube p q r x) = Fq p q (Fr_cube p q r x) ∧
    Short.ghost (Fp q r (Fp_cube p q r x)) = Short.ghost (Fp p q (Fr_cube p q r x)) := by
  have h1 : Fp q r (Fp_cube p q r x) = Fp p r (Fq_cube p q r x) := by
    apply Short.ext
    · exact ShtarkiBiPrimeBigWitt.commute x.a
    · exact ShtarkiBiPrimeBigWitt.commute x.b
  have h2 : Fq q r (Fp_cube p q r x) = Fp p q (Fr_cube p q r x) :=
    Short.natural (Fp p q) x
  have h3 : Fq p r (Fq_cube p q r x) = Fq p q (Fr_cube p q r x) :=
    Short.natural (Fq p q) x
  have h4 : Short.ghost (Fp q r (Fp_cube p q r x)) = Short.ghost (Fp p q (Fr_cube p q r x)) := by
    rw [← h2]
    exact ShtarkiBiPrimeBigWitt.commute (Fp_cube p q r x)
  exact ⟨h1, h2, h3, h4⟩

/-- The 8-component ghost ring homomorphism on slots `(1, p, q, r, pq, pr, qr, pqr)`. -/
def ghostCube (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] :
    ThreePrimeWitt R p q r →+* CubeVec R :=
  RingHom.pi
    ![(Pi.evalRingHom (fun _ : Fin 4 => R) 0).comp ((ghosts p q).comp Short.first),
      (Pi.evalRingHom (fun _ : Fin 4 => R) 1).comp ((ghosts p q).comp Short.first),
      (Pi.evalRingHom (fun _ : Fin 4 => R) 2).comp ((ghosts p q).comp Short.first),
      (Pi.evalRingHom (fun _ : Fin 4 => R) 0).comp ((ghosts p q).comp (Fr_cube p q r)),
      (Pi.evalRingHom (fun _ : Fin 4 => R) 3).comp ((ghosts p q).comp Short.first),
      (Pi.evalRingHom (fun _ : Fin 4 => R) 1).comp ((ghosts p q).comp (Fr_cube p q r)),
      (Pi.evalRingHom (fun _ : Fin 4 => R) 2).comp ((ghosts p q).comp (Fr_cube p q r)),
      (Pi.evalRingHom (fun _ : Fin 4 => R) 3).comp ((ghosts p q).comp (Fr_cube p q r))]

/-- Standard 8-slot vector constructor by pattern matching (zero `Matrix.vecCons` WHNF overhead). -/
def vec8 {T : Type*} (w0 w1 w2 w3 w4 w5 w6 w7 : T) : Fin 8 → T
  | ⟨0, _⟩ => w0
  | ⟨1, _⟩ => w1
  | ⟨2, _⟩ => w2
  | ⟨3, _⟩ => w3
  | ⟨4, _⟩ => w4
  | ⟨5, _⟩ => w5
  | ⟨6, _⟩ => w6
  | ⟨_, _⟩ => w7

@[simp] theorem vec8_0 {T : Type*} (w0 w1 w2 w3 w4 w5 w6 w7 : T) :
    vec8 w0 w1 w2 w3 w4 w5 w6 w7 0 = w0 := rfl
@[simp] theorem vec8_1 {T : Type*} (w0 w1 w2 w3 w4 w5 w6 w7 : T) :
    vec8 w0 w1 w2 w3 w4 w5 w6 w7 1 = w1 := rfl
@[simp] theorem vec8_2 {T : Type*} (w0 w1 w2 w3 w4 w5 w6 w7 : T) :
    vec8 w0 w1 w2 w3 w4 w5 w6 w7 2 = w2 := rfl
@[simp] theorem vec8_3 {T : Type*} (w0 w1 w2 w3 w4 w5 w6 w7 : T) :
    vec8 w0 w1 w2 w3 w4 w5 w6 w7 3 = w3 := rfl
@[simp] theorem vec8_4 {T : Type*} (w0 w1 w2 w3 w4 w5 w6 w7 : T) :
    vec8 w0 w1 w2 w3 w4 w5 w6 w7 4 = w4 := rfl
@[simp] theorem vec8_5 {T : Type*} (w0 w1 w2 w3 w4 w5 w6 w7 : T) :
    vec8 w0 w1 w2 w3 w4 w5 w6 w7 5 = w5 := rfl
@[simp] theorem vec8_6 {T : Type*} (w0 w1 w2 w3 w4 w5 w6 w7 : T) :
    vec8 w0 w1 w2 w3 w4 w5 w6 w7 6 = w6 := rfl
@[simp] theorem vec8_7 {T : Type*} (w0 w1 w2 w3 w4 w5 w6 w7 : T) :
    vec8 w0 w1 w2 w3 w4 w5 w6 w7 7 = w7 := rfl

/-- Standard 8-slot big-Witt ghost vector `[Φ₁, Φ_p, Φ_q, Φ_r, Φ_{pq}, Φ_{pr}, Φ_{qr}, Φ_{pqr}]`
    associated to `w : Fin 8 → R` indexed as `(w₁, w_p, w_q, w_r, w_{pq}, w_{pr}, w_{qr}, w_{pqr})`. -/
def standardCubeGhosts (p q r : ℕ) (w : CubeVec R) : CubeVec R :=
  vec8
    (w 0)
    (w 0 ^ p + (p : R) * w 1)
    (w 0 ^ q + (q : R) * w 2)
    (w 0 ^ r + (r : R) * w 3)
    (w 0 ^ (p * q) + (p : R) * w 1 ^ q + (q : R) * w 2 ^ p + (p : R) * (q : R) * w 4)
    (w 0 ^ (p * r) + (p : R) * w 1 ^ r + (r : R) * w 3 ^ p + (p : R) * (r : R) * w 5)
    (w 0 ^ (q * r) + (q : R) * w 2 ^ r + (r : R) * w 3 ^ q + (q : R) * (r : R) * w 6)
    (w 0 ^ (p * q * r) + (p : R) * w 1 ^ (q * r) + (q : R) * w 2 ^ (p * r) +
      (r : R) * w 3 ^ (p * q) + (p : R) * (q : R) * w 4 ^ r +
      (p : R) * (r : R) * w 5 ^ q + (q : R) * (r : R) * w 6 ^ p +
      (p : R) * (q : R) * (r : R) * w 7)

end FrobeniusAndGhosts

/-! ## Universal Division-Free Top-Corner Shift Polynomial over `ℤ` -/

section TopCornerPolynomial

private abbrev P7 := MvPolynomial (Fin 7) ℤ

private def topDeltaPoly (p q r : ℕ) : P7 :=
  let x0 : P7 := X 0
  let x1 : P7 := X 1
  let x2 : P7 := X 2
  let x3 : P7 := X 3
  let y0 : P7 := X 4
  let y1 : P7 := X 5
  let y2 : P7 := X 6
  let wp_r : P7 := y1 + ShtarkiBiPrimeBigWitt.shift p r x0 x1
  let wq_r : P7 := y2 + ShtarkiBiPrimeBigWitt.shift q r x0 x2
  (x0 ^ (p * q) + (p : P7) * x1 ^ q + (q : P7) * x2 ^ p + (p : P7) * (q : P7) * x3) ^ r +
    (r : P7) * (y0 ^ (p * q) + (p : P7) * y1 ^ q + (q : P7) * y2 ^ p) -
    (x0 ^ (p * q * r) + (p : P7) * x1 ^ (q * r) + (q : P7) * x2 ^ (p * r) +
      (r : P7) * y0 ^ (p * q) + (p : P7) * (q : P7) * x3 ^ r +
      (p : P7) * (r : P7) * wp_r ^ q + (q : P7) * (r : P7) * wq_r ^ p)

private theorem dvd_mvpoly_of_map_zmod_eq_zero {ℓ : ℕ} (P : P7)
    (h0 : MvPolynomial.map (Int.castRingHom (ZMod ℓ)) P = 0) :
    (ℓ : P7) ∣ P := by
  let Q : P7 := ∑ m ∈ P.support, monomial m (P.coeff m / (ℓ : ℤ))
  refine ⟨Q, ?_⟩
  rw [← map_natCast (C : ℤ →+* P7) ℓ]
  ext m : 1
  rw [coeff_C_mul]
  dsimp [Q]
  rw [coeff_sum]
  by_cases hm : m ∈ P.support
  · rw [Finset.sum_eq_single m
      (fun b _ hbm => by rw [coeff_monomial]; simp [hbm])
      (fun hnot => (hnot hm).elim)]
    rw [coeff_monomial]
    simp only [↓reduceIte]
    have hm0 : (P.coeff m : ZMod ℓ) = 0 := by
      have hc := congrArg (fun f => f.coeff m) h0
      simpa [coeff_map] using hc
    have hdvd : (ℓ : ℤ) ∣ P.coeff m := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm0
    exact (Int.mul_ediv_cancel' hdvd).symm
  · rw [Finset.sum_eq_zero (fun b hb => by
      have hbm : b ≠ m := fun he => hm (he ▸ hb)
      rw [coeff_monomial]; simp [hbm])]
    rw [mul_zero, notMem_support_iff.mp hm]

private theorem two_prime_shift_identity {T : Type} [CommRing T] {a b : ℕ}
    [Fact a.Prime] [Fact b.Prime] (hab : a ≠ b) (x y z : T) :
    (x ^ a + (a : T) * y) ^ b + (b : T) * (z ^ a + (a : T) * 0) =
      x ^ (a * b) + (a : T) * y ^ b + (b : T) * z ^ a +
        (a : T) * (b : T) * ShtarkiBiPrimeBigWitt.shift a b x y := by
  let w : Square T := ![x, y, z, 0]
  have hg := ghost_frobenius hab w
  have hs := shift_spec a b w
  have hw0 : w 0 = x := rfl
  have hw1 : w 1 = y := rfl
  have hw2 : w 2 = z := rfl
  have hw3 : w 3 = 0 := rfl
  unfold lower upper offDiagonal at hg
  rw [hw0, hw1, hw2, hw3] at hg
  rw [hw0, hw1] at hs
  linear_combination hg - (b : T) * hs

private theorem frob_add_zmod_poly {ℓ : ℕ} [Fact ℓ.Prime]
    (A B : MvPolynomial (Fin 7) (ZMod ℓ)) :
    (A + B) ^ ℓ = A ^ ℓ + B ^ ℓ := by
  have h1 := crossTerm_spec ℓ A B
  have h0 : (ℓ : MvPolynomial (Fin 7) (ZMod ℓ)) = 0 := by
    rw [← map_natCast (C : ZMod ℓ →+* MvPolynomial (Fin 7) (ZMod ℓ)) ℓ,
        ZMod.natCast_self, map_zero]
  rw [h1, h0, zero_mul, add_zero]

private theorem nat_pow_frob_zmod_poly {ℓ : ℕ} [Fact ℓ.Prime] (n : ℕ) :
    ((n : MvPolynomial (Fin 7) (ZMod ℓ)) ^ ℓ) = (n : MvPolynomial (Fin 7) (ZMod ℓ)) := by
  rw [← map_natCast (C : ZMod ℓ →+* MvPolynomial (Fin 7) (ZMod ℓ)) n, ← map_pow,
      MarkXI.Witt.frobenius_fixed (n : ZMod ℓ)]

private theorem topDeltaPoly_dvd_pqr {p q r : ℕ}
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ((p * q * r : ℕ) : P7) ∣ topDeltaPoly p q r := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hr : r.Prime := Fact.out
  have hdvd_p : (p : P7) ∣ topDeltaPoly p q r := by
    apply dvd_mvpoly_of_map_zmod_eq_zero
    let φ : P7 →+* MvPolynomial (Fin 7) (ZMod p) := MvPolynomial.map (Int.castRingHom (ZMod p))
    change φ (topDeltaPoly p q r) = 0
    have hp0 : (p : MvPolynomial (Fin 7) (ZMod p)) = 0 := by
      rw [← map_natCast (C : ZMod p →+* MvPolynomial (Fin 7) (ZMod p)) p,
          ZMod.natCast_self, map_zero]
    unfold topDeltaPoly
    simp only [φ, ShtarkiBiPrimeBigWitt.shift, map_sub, map_add, map_mul, map_pow,
      map_natCast, map_sum, map_X, hp0, zero_mul, add_zero]
    let X0 : MvPolynomial (Fin 7) (ZMod p) := X 0
    let X2 : MvPolynomial (Fin 7) (ZMod p) := X 2
    let X4 : MvPolynomial (Fin 7) (ZMod p) := X 4
    let X6 : MvPolynomial (Fin 7) (ZMod p) := X 6
    let Sqr : MvPolynomial (Fin 7) (ZMod p) :=
      ShtarkiBiPrimeBigWitt.shift q r X0 X2
    have hrew1 : X0 ^ (p * q) + (q : MvPolynomial (Fin 7) (ZMod p)) * X2 ^ p =
        (X0 ^ q + (q : MvPolynomial (Fin 7) (ZMod p)) * X2) ^ p := by
      rw [frob_add_zmod_poly, mul_pow, nat_pow_frob_zmod_poly q, ← pow_mul, Nat.mul_comm q p]
    have hrew2 : ((X0 ^ q + (q : MvPolynomial (Fin 7) (ZMod p)) * X2) ^ p) ^ r =
        ((X0 ^ q + (q : MvPolynomial (Fin 7) (ZMod p)) * X2) ^ r) ^ p := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm p r]
    have hid := congrArg (fun u => u ^ p) (two_prime_shift_identity hqr X0 X2 X4)
    simp only [mul_zero, add_zero] at hid
    rw [frob_add_zmod_poly, frob_add_zmod_poly, frob_add_zmod_poly, frob_add_zmod_poly,
        mul_pow, mul_pow, mul_pow, mul_pow, nat_pow_frob_zmod_poly q, nat_pow_frob_zmod_poly r,
        ← pow_mul, ← pow_mul, ← pow_mul] at hid
    change (X0 ^ (p * q) + (q : MvPolynomial (Fin 7) (ZMod p)) * X2 ^ p) ^ r +
        (r : MvPolynomial (Fin 7) (ZMod p)) *
          (X4 ^ (p * q) + (q : MvPolynomial (Fin 7) (ZMod p)) * X6 ^ p) -
        (X0 ^ (p * q * r) + (q : MvPolynomial (Fin 7) (ZMod p)) * X2 ^ (p * r) +
          (r : MvPolynomial (Fin 7) (ZMod p)) * X4 ^ (p * q) +
          (q : MvPolynomial (Fin 7) (ZMod p)) * (r : MvPolynomial (Fin 7) (ZMod p)) *
            (X6 + Sqr) ^ p) = 0
    rw [hrew1, hrew2, frob_add_zmod_poly X6 Sqr]
    have he1 : q * r * p = p * q * r := by ring
    have he2 : r * p = p * r := by ring
    have he3 : q * p = p * q := by ring
    rw [he1, he2, he3] at hid
    linear_combination hid
  have hdvd_q : (q : P7) ∣ topDeltaPoly p q r := by
    apply dvd_mvpoly_of_map_zmod_eq_zero
    let φ : P7 →+* MvPolynomial (Fin 7) (ZMod q) := MvPolynomial.map (Int.castRingHom (ZMod q))
    change φ (topDeltaPoly p q r) = 0
    have hq0 : (q : MvPolynomial (Fin 7) (ZMod q)) = 0 := by
      rw [← map_natCast (C : ZMod q →+* MvPolynomial (Fin 7) (ZMod q)) q,
          ZMod.natCast_self, map_zero]
    unfold topDeltaPoly
    simp only [φ, ShtarkiBiPrimeBigWitt.shift, map_sub, map_add, map_mul, map_pow,
      map_natCast, map_sum, map_X, hq0, mul_zero, zero_mul, add_zero]
    let X0 : MvPolynomial (Fin 7) (ZMod q) := X 0
    let X1 : MvPolynomial (Fin 7) (ZMod q) := X 1
    let X4 : MvPolynomial (Fin 7) (ZMod q) := X 4
    let X5 : MvPolynomial (Fin 7) (ZMod q) := X 5
    let Spr : MvPolynomial (Fin 7) (ZMod q) :=
      ShtarkiBiPrimeBigWitt.shift p r X0 X1
    have hrew1 : X0 ^ (p * q) + (p : MvPolynomial (Fin 7) (ZMod q)) * X1 ^ q =
        (X0 ^ p + (p : MvPolynomial (Fin 7) (ZMod q)) * X1) ^ q := by
      rw [frob_add_zmod_poly, mul_pow, nat_pow_frob_zmod_poly p, ← pow_mul]
    have hrew2 : ((X0 ^ p + (p : MvPolynomial (Fin 7) (ZMod q)) * X1) ^ q) ^ r =
        ((X0 ^ p + (p : MvPolynomial (Fin 7) (ZMod q)) * X1) ^ r) ^ q := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm q r]
    have hid := congrArg (fun u => u ^ q) (two_prime_shift_identity hpr X0 X1 X4)
    simp only [mul_zero, add_zero] at hid
    rw [frob_add_zmod_poly, frob_add_zmod_poly, frob_add_zmod_poly, frob_add_zmod_poly,
        mul_pow, mul_pow, mul_pow, mul_pow, nat_pow_frob_zmod_poly p, nat_pow_frob_zmod_poly r,
        ← pow_mul, ← pow_mul, ← pow_mul] at hid
    change (X0 ^ (p * q) + (p : MvPolynomial (Fin 7) (ZMod q)) * X1 ^ q) ^ r +
        (r : MvPolynomial (Fin 7) (ZMod q)) *
          (X4 ^ (p * q) + (p : MvPolynomial (Fin 7) (ZMod q)) * X5 ^ q) -
        (X0 ^ (p * q * r) + (p : MvPolynomial (Fin 7) (ZMod q)) * X1 ^ (q * r) +
          (r : MvPolynomial (Fin 7) (ZMod q)) * X4 ^ (p * q) +
          (p : MvPolynomial (Fin 7) (ZMod q)) * (r : MvPolynomial (Fin 7) (ZMod q)) *
            (X5 + Spr) ^ q) = 0
    rw [hrew1, hrew2, frob_add_zmod_poly X5 Spr]
    have he1 : p * r * q = p * q * r := by ring
    have he2 : r * q = q * r := by ring
    rw [he1, he2] at hid
    linear_combination hid
  have hdvd_r : (r : P7) ∣ topDeltaPoly p q r := by
    apply dvd_mvpoly_of_map_zmod_eq_zero
    let φ : P7 →+* MvPolynomial (Fin 7) (ZMod r) := MvPolynomial.map (Int.castRingHom (ZMod r))
    change φ (topDeltaPoly p q r) = 0
    have hr0 : (r : MvPolynomial (Fin 7) (ZMod r)) = 0 := by
      rw [← map_natCast (C : ZMod r →+* MvPolynomial (Fin 7) (ZMod r)) r,
          ZMod.natCast_self, map_zero]
    unfold topDeltaPoly
    simp only [φ, map_sub, map_add, map_mul, map_pow, map_natCast, map_X,
      hr0, mul_zero, zero_mul, add_zero]
    rw [frob_add_zmod_poly, frob_add_zmod_poly, frob_add_zmod_poly,
        mul_pow, mul_pow, mul_pow, mul_pow,
        nat_pow_frob_zmod_poly p, nat_pow_frob_zmod_poly q,
        ← pow_mul, ← pow_mul, ← pow_mul]
    ring
  have hcop_pq : IsCoprime (p : P7) (q : P7) :=
    ((Nat.coprime_primes hp hq).mpr hpq).cast
  have hdvd_pq : ((p * q : ℕ) : P7) ∣ topDeltaPoly p q r := by
    rw [Nat.cast_mul]
    exact hcop_pq.mul_dvd hdvd_p hdvd_q
  have hcop_pqr_nat : (p * q).Coprime r :=
    Nat.Coprime.mul_left ((Nat.coprime_primes hp hr).mpr hpr) ((Nat.coprime_primes hq hr).mpr hqr)
  have hcop_pqr : IsCoprime ((p * q : ℕ) : P7) (r : P7) := hcop_pqr_nat.cast
  rw [Nat.cast_mul]
  exact hcop_pqr.mul_dvd hdvd_pq hdvd_r

def vec7 {T : Type*} (x0 x1 x2 x3 y0 y1 y2 : T) : Fin 7 → T
  | ⟨0, _⟩ => x0
  | ⟨1, _⟩ => x1
  | ⟨2, _⟩ => x2
  | ⟨3, _⟩ => x3
  | ⟨4, _⟩ => y0
  | ⟨5, _⟩ => y1
  | ⟨_, _⟩ => y2

/-- Universal integer-coefficient top-corner Witt shift polynomial evaluated over any `CommRing R`. -/
irreducible_def topCubeShift {R : Type} [CommRing R] (p q r : ℕ)
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (v : Fin 7 → R) : R :=
  MvPolynomial.eval₂ (Int.castRingHom R) v (Classical.choose (topDeltaPoly_dvd_pqr hpq hpr hqr))

theorem topCubeShift_spec {R : Type} [CommRing R] {p q r : ℕ}
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (x0 x1 x2 x3 y0 y1 y2 : R) :
    let wp_r := y1 + ShtarkiBiPrimeBigWitt.shift p r x0 x1
    let wq_r := y2 + ShtarkiBiPrimeBigWitt.shift q r x0 x2
    (x0 ^ (p * q) + (p : R) * x1 ^ q + (q : R) * x2 ^ p + (p : R) * (q : R) * x3) ^ r +
      (r : R) * (y0 ^ (p * q) + (p : R) * y1 ^ q + (q : R) * y2 ^ p) =
      x0 ^ (p * q * r) + (p : R) * x1 ^ (q * r) + (q : R) * x2 ^ (p * r) +
        (r : R) * y0 ^ (p * q) + (p : R) * (q : R) * x3 ^ r +
        (p : R) * (r : R) * wp_r ^ q + (q : R) * (r : R) * wq_r ^ p +
        (p : R) * (q : R) * (r : R) *
          topCubeShift p q r hpq hpr hqr (vec7 x0 x1 x2 x3 y0 y1 y2) := by
  let v : Fin 7 → R := vec7 x0 x1 x2 x3 y0 y1 y2
  let φ : P7 →+* R := eval₂Hom (Int.castRingHom R) v
  let Q : P7 := Classical.choose (topDeltaPoly_dvd_pqr hpq hpr hqr)
  have hQ : topDeltaPoly p q r = ((p * q * r : ℕ) : P7) * Q :=
    Classical.choose_spec (topDeltaPoly_dvd_pqr hpq hpr hqr)
  have heval := congrArg φ hQ
  have hφ_rhs : φ (((p * q * r : ℕ) : P7) * Q) =
      (p : R) * (q : R) * (r : R) * topCubeShift p q r hpq hpr hqr v := by
    rw [map_mul, map_natCast, Nat.cast_mul, Nat.cast_mul, topCubeShift_def]
    rfl
  rw [hφ_rhs] at heval
  have hX (i : Fin 7) : φ (X i) = v i := eval₂Hom_X' _ _ i
  have hshift_pr : φ (ShtarkiBiPrimeBigWitt.shift p r (X 0) (X 1)) =
      ShtarkiBiPrimeBigWitt.shift p r x0 x1 := by
    simp only [ShtarkiBiPrimeBigWitt.shift, map_add, map_mul, map_natCast, map_pow, map_sum, hX]
    rfl
  have hshift_qr : φ (ShtarkiBiPrimeBigWitt.shift q r (X 0) (X 2)) =
      ShtarkiBiPrimeBigWitt.shift q r x0 x2 := by
    simp only [ShtarkiBiPrimeBigWitt.shift, map_add, map_mul, map_natCast, map_pow, map_sum, hX]
    rfl
  unfold topDeltaPoly at heval
  simp only [map_sub, map_add, map_mul, map_pow, map_natCast] at heval
  rw [hshift_pr, hshift_qr] at heval
  simp only [hX] at heval
  have hv0 : v 0 = x0 := rfl
  have hv1 : v 1 = x1 := rfl
  have hv2 : v 2 = x2 := rfl
  have hv3 : v 3 = x3 := rfl
  have hv4 : v 4 = y0 := rfl
  have hv5 : v 5 = y1 := rfl
  have hv6 : v 6 = y2 := rfl
  rw [hv0, hv1, hv2, hv3, hv4, hv5, hv6] at heval
  dsimp only
  linear_combination heval

/-- **Division-Free Integral 8-Slot Big-Witt Coordinate Equivalence (`cubeCoordinates`):**
    Identifies `ThreePrimeWitt R p q r` with `(w₁, w_p, w_q, w_r, w_{pq}, w_{pr}, w_{qr}, w_{pqr})`
    over **every** commutative ring `R` using only unit-diagonal triangular polynomial shifts. -/
def cubeCoordinates (p q r : ℕ) [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (R : Type) [CommRing R] :
    ThreePrimeWitt R p q r ≃ CubeVec R where
  toFun x :=
    let u := coordinates p q R x.a
    let v := coordinates p q R x.b
    vec8 (u 0) (u 1) (u 2) (v 0) (u 3)
      (v 1 + ShtarkiBiPrimeBigWitt.shift p r (u 0) (u 1))
      (v 2 + ShtarkiBiPrimeBigWitt.shift q r (u 0) (u 2))
      (v 3 + topCubeShift p q r hpq hpr hqr (vec7 (u 0) (u 1) (u 2) (u 3) (v 0) (v 1) (v 2)))
  invFun w :=
    let u0 := w 0
    let u1 := w 1
    let u2 := w 2
    let u3 := w 4
    let v0 := w 3
    let v1 := w 5 - ShtarkiBiPrimeBigWitt.shift p r u0 u1
    let v2 := w 6 - ShtarkiBiPrimeBigWitt.shift q r u0 u2
    let v3 := w 7 - topCubeShift p q r hpq hpr hqr (vec7 u0 u1 u2 u3 v0 v1 v2)
    ⟨(coordinates p q R).symm ![u0, u1, u2, u3],
     (coordinates p q R).symm ![v0, v1, v2, v3]⟩
  left_inv x := by
    let u := coordinates p q R x.a
    let v := coordinates p q R x.b
    have hu : (![u 0, u 1, u 2, u 3] : Square R) = u := by
      funext i; fin_cases i <;> rfl
    have hvec : vec7 (u 0) (u 1) (u 2) (u 3) (v 0)
        (v 1 + ShtarkiBiPrimeBigWitt.shift p r (u 0) (u 1) -
          ShtarkiBiPrimeBigWitt.shift p r (u 0) (u 1))
        (v 2 + ShtarkiBiPrimeBigWitt.shift q r (u 0) (u 2) -
          ShtarkiBiPrimeBigWitt.shift q r (u 0) (u 2)) =
        vec7 (u 0) (u 1) (u 2) (u 3) (v 0) (v 1) (v 2) := by
      funext i
      fin_cases i <;> simp [vec7]
    have hv : (![v 0,
        v 1 + ShtarkiBiPrimeBigWitt.shift p r (u 0) (u 1) -
          ShtarkiBiPrimeBigWitt.shift p r (u 0) (u 1),
        v 2 + ShtarkiBiPrimeBigWitt.shift q r (u 0) (u 2) -
          ShtarkiBiPrimeBigWitt.shift q r (u 0) (u 2),
        v 3 + topCubeShift p q r hpq hpr hqr (vec7 (u 0) (u 1) (u 2) (u 3) (v 0) (v 1) (v 2)) -
          topCubeShift p q r hpq hpr hqr (vec7 (u 0) (u 1) (u 2) (u 3) (v 0)
            (v 1 + ShtarkiBiPrimeBigWitt.shift p r (u 0) (u 1) -
              ShtarkiBiPrimeBigWitt.shift p r (u 0) (u 1))
            (v 2 + ShtarkiBiPrimeBigWitt.shift q r (u 0) (u 2) -
              ShtarkiBiPrimeBigWitt.shift q r (u 0) (u 2)))] : Square R) = v := by
      rw [hvec]
      funext i; fin_cases i <;> simp
    apply Short.ext
    · simp only [vec8_0, vec8_1, vec8_2, vec8_4]
      rw [hu, Equiv.symm_apply_apply]
    · simp only [vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7]
      rw [hv, Equiv.symm_apply_apply]
  right_inv w := by
    funext i
    simp only [Equiv.apply_symm_apply]
    fin_cases i <;> dsimp [vec8]
    all_goals ring

/-- **Exact 8-Slot Big-Witt Ghost Theorem (`ghostCube_spec`):**
    Under `cubeCoordinates p q r hpq hpr hqr R`, the ring homomorphism `ghostCube p q r` agrees
    identically with all 8 standard big-Witt ghost polynomials `standardCubeGhosts p q r`. -/
theorem ghostCube_spec {R : Type} [CommRing R] {p q r : ℕ}
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (x : ThreePrimeWitt R p q r) :
    ghostCube p q r x = standardCubeGhosts p q r (cubeCoordinates p q r hpq hpr hqr R x) := by
  let u := coordinates p q R x.a
  let v := coordinates p q R x.b
  have hga := ghost_spec hpq x.a
  have hgb := ghost_spec hpq x.b
  have hga1 : ghosts p q x.a 1 = u 0 ^ p + (p : R) * u 1 := by rw [hga]; rfl
  have hga2 : ghosts p q x.a 2 = u 0 ^ q + (q : R) * u 2 := by rw [hga]; rfl
  have hga3 : ghosts p q x.a 3 =
      u 0 ^ (p * q) + (p : R) * u 1 ^ q + (q : R) * u 2 ^ p + (p : R) * (q : R) * u 3 := by
    rw [hga]; rfl
  have hgb1 : ghosts p q x.b 1 = v 0 ^ p + (p : R) * v 1 := by rw [hgb]; rfl
  have hgb2 : ghosts p q x.b 2 = v 0 ^ q + (q : R) * v 2 := by rw [hgb]; rfl
  have hgb3 : ghosts p q x.b 3 =
      v 0 ^ (p * q) + (p : R) * v 1 ^ q + (q : R) * v 2 ^ p + (p : R) * (q : R) * v 3 := by
    rw [hgb]; rfl
  have hgh_r : ghosts p q (Fr_cube p q r x) = (ghosts p q x.a) ^ r + (r : Fin 4 → R) * (ghosts p q x.b) := by
    change ghosts p q (x.a ^ r + (r : BiPrimeWitt R p q) * x.b) = _
    rw [map_add, map_pow, map_mul, map_natCast]
  funext i
  fin_cases i
  · change ghosts p q x.a 0 = u 0
    rw [hga]; rfl
  · change ghosts p q x.a 1 = u 0 ^ p + (p : R) * u 1
    exact hga1
  · change ghosts p q x.a 2 = u 0 ^ q + (q : R) * u 2
    exact hga2
  · change ghosts p q (Fr_cube p q r x) 0 = u 0 ^ r + (r : R) * v 0
    rw [hgh_r, hga, hgb]; rfl
  · change ghosts p q x.a 3 = _
    exact hga3
  · change ghosts p q (Fr_cube p q r x) 1 = _
    rw [hgh_r]
    change (ghosts p q x.a 1) ^ r + (r : R) * (ghosts p q x.b 1) = _
    rw [hga1, hgb1]
    change (u 0 ^ p + (p : R) * u 1) ^ r + (r : R) * (v 0 ^ p + (p : R) * v 1) =
      u 0 ^ (p * r) + (p : R) * u 1 ^ r + (r : R) * v 0 ^ p +
        (p : R) * (r : R) * (v 1 + ShtarkiBiPrimeBigWitt.shift p r (u 0) (u 1))
    have h2 := two_prime_shift_identity hpr (u 0) (u 1) (v 0)
    linear_combination h2
  · change ghosts p q (Fr_cube p q r x) 2 = _
    rw [hgh_r]
    change (ghosts p q x.a 2) ^ r + (r : R) * (ghosts p q x.b 2) = _
    rw [hga2, hgb2]
    change (u 0 ^ q + (q : R) * u 2) ^ r + (r : R) * (v 0 ^ q + (q : R) * v 2) =
      u 0 ^ (q * r) + (q : R) * u 2 ^ r + (r : R) * v 0 ^ q +
        (q : R) * (r : R) * (v 2 + ShtarkiBiPrimeBigWitt.shift q r (u 0) (u 2))
    have h2 := two_prime_shift_identity hqr (u 0) (u 2) (v 0)
    linear_combination h2
  · change ghosts p q (Fr_cube p q r x) 3 = _
    rw [hgh_r]
    change (ghosts p q x.a 3) ^ r + (r : R) * (ghosts p q x.b 3) = _
    rw [hga3, hgb3]
    change (u 0 ^ (p * q) + (p : R) * u 1 ^ q + (q : R) * u 2 ^ p + (p : R) * (q : R) * u 3) ^ r +
        (r : R) * (v 0 ^ (p * q) + (p : R) * v 1 ^ q + (q : R) * v 2 ^ p + (p : R) * (q : R) * v 3) =
      u 0 ^ (p * q * r) + (p : R) * u 1 ^ (q * r) + (q : R) * u 2 ^ (p * r) +
        (r : R) * v 0 ^ (p * q) + (p : R) * (q : R) * u 3 ^ r +
        (p : R) * (r : R) * (v 1 + ShtarkiBiPrimeBigWitt.shift p r (u 0) (u 1)) ^ q +
        (q : R) * (r : R) * (v 2 + ShtarkiBiPrimeBigWitt.shift q r (u 0) (u 2)) ^ p +
        (p : R) * (q : R) * (r : R) *
          (v 3 + topCubeShift p q r hpq hpr hqr (vec7 (u 0) (u 1) (u 2) (u 3) (v 0) (v 1) (v 2)))
    have htop := topCubeShift_spec hpq hpr hqr (u 0) (u 1) (u 2) (u 3) (v 0) (v 1) (v 2)
    linear_combination htop

end TopCornerPolynomial

/-! ## Local Ring Splittings vs. Global `ℤ`-Connectedness & `(2, 3, 5)` Top-Carry Obstruction -/

section LocalVsGlobalCube

/-- Whenever `(p : R)` is invertible, `ThreePrimeWitt R p q r ≃+* BiPrimeWitt R q r × BiPrimeWitt R q r`. -/
def threePrimeWitt_splitEquiv_of_isUnit_p {R : Type} [CommRing R] {p q r : ℕ}
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] (hpU : IsUnit (p : R)) :
    ThreePrimeWitt R p q r ≃+* BiPrimeWitt R q r × BiPrimeWitt R q r :=
  (shortMapEquiv r (biPrimeWitt_splitEquiv_of_isUnit_p (q := q) hpU)).trans
    (shortProdEquiv r (Short q R) (Short q R))

/-- Whenever `(q : R)` is invertible, `ThreePrimeWitt R p q r ≃+* BiPrimeWitt R p r × BiPrimeWitt R p r`. -/
def threePrimeWitt_splitEquiv_of_isUnit_q {R : Type} [CommRing R] {p q r : ℕ}
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] (hqU : IsUnit (q : R)) :
    ThreePrimeWitt R p q r ≃+* BiPrimeWitt R p r × BiPrimeWitt R p r :=
  (shortMapEquiv r (biPrimeWitt_splitEquiv_of_isUnit_q (p := p) hqU)).trans
    (shortProdEquiv r (Short p R) (Short p R))

/-- Whenever `(r : R)` is invertible, `ThreePrimeWitt R p q r ≃+* BiPrimeWitt R p q × BiPrimeWitt R p q`. -/
def threePrimeWitt_splitEquiv_of_isUnit_r {R : Type} [CommRing R] {p q r : ℕ}
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] (hrU : IsUnit (r : R)) :
    ThreePrimeWitt R p q r ≃+* BiPrimeWitt R p q × BiPrimeWitt R p q :=
  shortSplitEquiv (isUnit_natCast_short (isUnit_natCast_short hrU))

private theorem ghosts_int_injective {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    {x y : BiPrimeWitt ℤ p q} (h : ghosts p q x = ghosts p q y) : x = y := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have hpq0 : (p : ℤ) * (q : ℤ) ≠ 0 := mul_ne_zero hp0 hq0
  have hx := ghost_spec hpq x
  have hy := ghost_spec hpq y
  let ux := coordinates p q ℤ x
  let uy := coordinates p q ℤ y
  have h0 : ux 0 = uy 0 := by
    have c := congrFun h 0; rwa [hx, hy] at c
  have h1 : ux 1 = uy 1 := by
    have c := congrFun h 1; rw [hx, hy] at c
    change ux 0 ^ p + (p : ℤ) * ux 1 = uy 0 ^ p + (p : ℤ) * uy 1 at c
    rw [h0] at c
    exact mul_left_cancel₀ hp0 (add_left_cancel c)
  have h2 : ux 2 = uy 2 := by
    have c := congrFun h 2; rw [hx, hy] at c
    change ux 0 ^ q + (q : ℤ) * ux 2 = uy 0 ^ q + (q : ℤ) * uy 2 at c
    rw [h0] at c
    exact mul_left_cancel₀ hq0 (add_left_cancel c)
  have h3 : ux 3 = uy 3 := by
    have c := congrFun h 3; rw [hx, hy] at c
    change ux 0 ^ (p * q) + (p : ℤ) * ux 1 ^ q + (q : ℤ) * ux 2 ^ p + (p : ℤ) * (q : ℤ) * ux 3 =
      uy 0 ^ (p * q) + (p : ℤ) * uy 1 ^ q + (q : ℤ) * uy 2 ^ p + (p : ℤ) * (q : ℤ) * uy 3 at c
    rw [h0, h1, h2] at c
    exact mul_left_cancel₀ hpq0 (add_left_cancel c)
  apply (coordinates p q ℤ).injective
  funext i; fin_cases i <;> [exact h0; exact h1; exact h2; exact h3]

/-- **Global `ℤ`-Connectedness of the 3-Prime Cube (`threePrimeWitt_int_idempotent_trivial`):**
    Over `ℤ`, `ThreePrimeWitt ℤ p q r` has no nontrivial idempotents (`e * e = e → e = 0 ∨ e = 1`),
    whereas inverting any one of `p`, `q`, `r` splits the cube into a nontrivial direct product. -/
theorem threePrimeWitt_int_idempotent_trivial {p q r : ℕ}
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] (hpq : p ≠ q)
    (e : ThreePrimeWitt ℤ p q r) (he : e * e = e) :
    e = 0 ∨ e = 1 := by
  have hr : r.Prime := Fact.out
  have hr2 : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr.two_le
  have hmul_ne1 (z : ℤ) : (r : ℤ) * z ≠ 1 := by
    intro h
    rcases le_or_gt z 0 with hz | hz
    · nlinarith
    · have : 1 ≤ z := by omega
      nlinarith
  have ha_idem : e.a * e.a = e.a := congrArg (Short.first (p := r)) he
  have hgh_idem : Short.ghost e * Short.ghost e = Short.ghost e := by
    rw [← map_mul, he]
  rcases biPrimeWitt_int_idempotent_trivial hpq e.a ha_idem with ha0 | ha1
  · left
    have hrb : (r : BiPrimeWitt ℤ p q) * e.b = 0 := by
      have hgh_eq : Short.ghost e = (r : BiPrimeWitt ℤ p q) * e.b := by
        change e.a ^ r + (r : BiPrimeWitt ℤ p q) * e.b = _
        rw [ha0, zero_pow hr.ne_zero, zero_add]
      rcases biPrimeWitt_int_idempotent_trivial hpq (Short.ghost e) hgh_idem with hg0 | hg1
      · exact hgh_eq.symm.trans hg0
      · exfalso
        have hc := congrFun (congrArg (ghosts p q) (hgh_eq.symm.trans hg1)) 0
        rw [map_mul, map_natCast, map_one] at hc
        simp only [Pi.mul_apply, Pi.natCast_apply, Pi.one_apply] at hc
        exact hmul_ne1 (ghosts p q e.b 0) hc
    have hb0 : e.b = 0 := by
      apply ghosts_int_injective hpq
      rw [map_zero]
      funext i
      have hc := congrFun (congrArg (ghosts p q) hrb) i
      rw [map_mul, map_natCast, map_zero] at hc
      simp only [Pi.mul_apply, Pi.natCast_apply, Pi.zero_apply] at hc
      exact (mul_eq_zero.mp hc).resolve_left (by exact_mod_cast hr.ne_zero)
    exact Short.ext ha0 hb0
  · right
    have hrb : (r : BiPrimeWitt ℤ p q) * e.b = 0 := by
      have hgh_eq : Short.ghost e = 1 + (r : BiPrimeWitt ℤ p q) * e.b := by
        change e.a ^ r + (r : BiPrimeWitt ℤ p q) * e.b = _
        rw [ha1, one_pow]
      rcases biPrimeWitt_int_idempotent_trivial hpq (Short.ghost e) hgh_idem with hg0 | hg1
      · exfalso
        have hc := congrFun (congrArg (ghosts p q) (hgh_eq.symm.trans hg0)) 0
        rw [map_add, map_one, map_mul, map_natCast, map_zero] at hc
        simp only [Pi.add_apply, Pi.one_apply, Pi.mul_apply, Pi.natCast_apply, Pi.zero_apply] at hc
        exact hmul_ne1 (-ghosts p q e.b 0) (by linarith)
      · have hc : 1 + (r : BiPrimeWitt ℤ p q) * e.b = 1 + 0 := by
          rw [add_zero]; exact hgh_eq.symm.trans hg1
        exact add_left_cancel hc
    have hb0 : e.b = 0 := by
      apply ghosts_int_injective hpq
      rw [map_zero]
      funext i
      have hc := congrFun (congrArg (ghosts p q) hrb) i
      rw [map_mul, map_natCast, map_zero] at hc
      simp only [Pi.mul_apply, Pi.natCast_apply, Pi.zero_apply] at hc
      exact (mul_eq_zero.mp hc).resolve_left (by exact_mod_cast hr.ne_zero)
    exact Short.ext ha1 hb0

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- **`CHARLIE` `(2, 3, 5)` `x_{pq} = 1` `(3, 16, 0)` Directional Top-Carry Translation Obstruction:**
    On the `(2, 3, 5)` 3-prime cube along the slice `w(x₆, w₇) = ![0, 0, 0, 0, x₆, 0, 0, w₇]`
    (`w_{2·3} = x₆`, `w_{2·3·5} = w₇`):
    - The top (`qr = 15`) Witt coordinate of `F₂(w)` is `2 * w₇ - 6 * x₆^5 = 2 * (w₇ - 3 * x₆^5)`
      (requiring top translation `w₇ ↦ w₇ + 3` at `x₆ = 1` to cancel the carry);
    - The top (`pr = 10`) Witt coordinate of `F₃(w)` is `3 * w₇ - 48 * x₆^5 = 3 * (w₇ - 16 * x₆^5)`
      (requiring top translation `w₇ ↦ w₇ + 16` at `x₆ = 1`);
    - The top (`pq = 6`) Witt coordinate of `F₅(w)` is `x₆^5 + 5 * w₇`
      (requiring top translation `w₇ ↦ w₇ + 0` at `x₆ = 1`);
    - Consequently, no single top-coordinate shift `t : ℤ` simultaneously straightens any two of
      `F₂`, `F₃`, `F₅` at `x₆ = 1` (`3 ≠ 16`, `3 ≠ 0`, `16 ≠ 0`), even though `Fp_cube`, `Fq_cube`,
      `Fr_cube` commute identically (`cube_frobenius_commute`). -/
theorem cube_2_3_5_top_carry_directional_obstruction :
    let slice (x6 w7 : ℤ) : ThreePrimeWitt ℤ 2 3 5 :=
      (cubeCoordinates 2 3 5 (by decide) (by decide) (by decide) ℤ).symm
        (vec8 0 0 0 0 x6 0 0 w7)
    (∀ x6 w7 : ℤ,
      coordinates 3 5 ℤ (Fp_cube 2 3 5 (slice x6 w7)) 3 = 2 * (w7 - 3 * x6 ^ 5) ∧
      coordinates 2 5 ℤ (Fq_cube 2 3 5 (slice x6 w7)) 3 = 3 * (w7 - 16 * x6 ^ 5) ∧
      coordinates 2 3 ℤ (Fr_cube 2 3 5 (slice x6 w7)) 3 = x6 ^ 5 + 5 * w7) ∧
    (¬ ∃ t : ℤ, ∀ w7 : ℤ,
      coordinates 3 5 ℤ (Fp_cube 2 3 5 (slice 1 (w7 + t))) 3 = 2 * w7 ∧
      coordinates 2 5 ℤ (Fq_cube 2 3 5 (slice 1 (w7 + t))) 3 = 3 * w7) ∧
    (¬ ∃ t : ℤ, ∀ w7 : ℤ,
      coordinates 3 5 ℤ (Fp_cube 2 3 5 (slice 1 (w7 + t))) 3 = 2 * w7 ∧
      coordinates 2 3 ℤ (Fr_cube 2 3 5 (slice 1 (w7 + t))) 3 = 1 + 5 * w7) := by
  intro slice
  have hfor_any : ∀ (x : ThreePrimeWitt ℤ 2 3 5) (x6 w7 : ℤ),
      cubeCoordinates 2 3 5 (by decide) (by decide) (by decide) ℤ x = vec8 0 0 0 0 x6 0 0 w7 →
      coordinates 3 5 ℤ (Fp_cube 2 3 5 x) 3 = 2 * (w7 - 3 * x6 ^ 5) ∧
      coordinates 2 5 ℤ (Fq_cube 2 3 5 x) 3 = 3 * (w7 - 16 * x6 ^ 5) ∧
      coordinates 2 3 ℤ (Fr_cube 2 3 5 x) 3 = x6 ^ 5 + 5 * w7 := by
    intro x x6 w7 happly
    have hcube := ghostCube_spec (p := 2) (q := 3) (r := 5)
      (by decide) (by decide) (by decide) x
    rw [happly] at hcube
    have hg0 : ghosts 2 3 x.a 0 = 0 := congrFun hcube 0
    have hg1 : ghosts 2 3 x.a 1 = 0 := by
      have c := congrFun hcube 1
      change ghosts 2 3 x.a 1 = (0 : ℤ) ^ 2 + 2 * 0 at c
      linarith
    have hg2 : ghosts 2 3 x.a 2 = 0 := by
      have c := congrFun hcube 2
      change ghosts 2 3 x.a 2 = (0 : ℤ) ^ 3 + 3 * 0 at c
      linarith
    have hg3 : ghosts 2 3 (Fr_cube 2 3 5 x) 0 = 0 := by
      have c := congrFun hcube 3
      change ghosts 2 3 (Fr_cube 2 3 5 x) 0 = (0 : ℤ) ^ 5 + 5 * 0 at c
      linarith
    have hg4 : ghosts 2 3 x.a 3 = 6 * x6 := by
      have c := congrFun hcube 4
      change ghosts 2 3 x.a 3 = (0 : ℤ) ^ (2 * 3) + 2 * 0 ^ 3 + 3 * 0 ^ 2 + 2 * 3 * x6 at c
      linear_combination c
    have hg5 : ghosts 2 3 (Fr_cube 2 3 5 x) 1 = 0 := by
      have c := congrFun hcube 5
      change ghosts 2 3 (Fr_cube 2 3 5 x) 1 = (0 : ℤ) ^ (2 * 5) + 2 * 0 ^ 5 + 5 * 0 ^ 2 + 2 * 5 * 0 at c
      linear_combination c
    have hg6 : ghosts 2 3 (Fr_cube 2 3 5 x) 2 = 0 := by
      have c := congrFun hcube 6
      change ghosts 2 3 (Fr_cube 2 3 5 x) 2 = (0 : ℤ) ^ (3 * 5) + 3 * 0 ^ 5 + 5 * 0 ^ 3 + 3 * 5 * 0 at c
      linear_combination c
    have hg7 : ghosts 2 3 (Fr_cube 2 3 5 x) 3 = 6 * x6 ^ 5 + 30 * w7 := by
      have c := congrFun hcube 7
      change ghosts 2 3 (Fr_cube 2 3 5 x) 3 =
        (0 : ℤ) ^ (2 * 3 * 5) + 2 * 0 ^ (3 * 5) + 3 * 0 ^ (2 * 5) + 5 * 0 ^ (2 * 3) +
          2 * 3 * x6 ^ 5 + 2 * 5 * 0 ^ 3 + 3 * 5 * 0 ^ 2 + 2 * 3 * 5 * w7 at c
      linear_combination c
    -- 1. Top coordinate of `Fp_cube 2 3 5 x : BiPrimeWitt ℤ 3 5` via its 4 ghosts
    have hfp_spec := ghost_spec (p := 3) (q := 5) (by decide) (Fp_cube 2 3 5 x)
    let u2 := coordinates 3 5 ℤ (Fp_cube 2 3 5 x)
    have hfp0 : u2 0 = 0 := by
      have c := congrFun hfp_spec 0
      have eq : ghosts 3 5 (Fp_cube 2 3 5 x) 0 = ghosts 2 3 x.a 1 := rfl
      rw [eq, hg1] at c; exact c.symm
    have hfp1 : u2 1 = 2 * x6 := by
      have c := congrFun hfp_spec 1
      have eq : ghosts 3 5 (Fp_cube 2 3 5 x) 1 = ghosts 2 3 x.a 3 := rfl
      change ghosts 3 5 (Fp_cube 2 3 5 x) 1 = u2 0 ^ 3 + 3 * u2 1 at c
      rw [eq, hg4, hfp0] at c; omega
    have hfp2 : u2 2 = 0 := by
      have c := congrFun hfp_spec 2
      have hcom := (cube_frobenius_commute x).2.1
      have eq : ghosts 3 5 (Fp_cube 2 3 5 x) 2 = ghosts 2 3 (Fr_cube 2 3 5 x) 1 := by
        change (Fq 3 5 (Fp_cube 2 3 5 x)).a = (Fp 2 3 (Fr_cube 2 3 5 x)).a
        rw [hcom]
      change ghosts 3 5 (Fp_cube 2 3 5 x) 2 = u2 0 ^ 5 + 5 * u2 2 at c
      rw [eq, hg5, hfp0] at c; omega
    have hfp3 : u2 3 = 2 * (w7 - 3 * x6 ^ 5) := by
      have c := congrFun hfp_spec 3
      have hcom := (cube_frobenius_commute x).2.2.2
      have eq : ghosts 3 5 (Fp_cube 2 3 5 x) 3 = ghosts 2 3 (Fr_cube 2 3 5 x) 3 := hcom
      change ghosts 3 5 (Fp_cube 2 3 5 x) 3 =
        u2 0 ^ 15 + 3 * u2 1 ^ 5 + 5 * u2 2 ^ 3 + 3 * 5 * u2 3 at c
      rw [eq, hg7, hfp0, hfp1, hfp2] at c
      linarith [show (2 * x6) ^ 5 = 32 * x6 ^ 5 by ring]
    -- 2. Top coordinate of `Fq_cube 2 3 5 x : BiPrimeWitt ℤ 2 5` via its 4 ghosts
    have hfq_spec := ghost_spec (p := 2) (q := 5) (by decide) (Fq_cube 2 3 5 x)
    let u3 := coordinates 2 5 ℤ (Fq_cube 2 3 5 x)
    have hfq0 : u3 0 = 0 := by
      have c := congrFun hfq_spec 0
      have eq : ghosts 2 5 (Fq_cube 2 3 5 x) 0 = ghosts 2 3 x.a 2 := rfl
      rw [eq, hg2] at c; exact c.symm
    have hfq1 : u3 1 = 3 * x6 := by
      have c := congrFun hfq_spec 1
      have eq : ghosts 2 5 (Fq_cube 2 3 5 x) 1 = ghosts 2 3 x.a 3 := by
        change Short.ghost (Fq 2 3 x.a) = Short.ghost (Fp 2 3 x.a)
        exact (ShtarkiBiPrimeBigWitt.commute x.a).symm
      change ghosts 2 5 (Fq_cube 2 3 5 x) 1 = u3 0 ^ 2 + 2 * u3 1 at c
      rw [eq, hg4, hfq0] at c; omega
    have hfq2 : u3 2 = 0 := by
      have c := congrFun hfq_spec 2
      have hcom := (cube_frobenius_commute x).2.2.1
      have eq : ghosts 2 5 (Fq_cube 2 3 5 x) 2 = ghosts 2 3 (Fr_cube 2 3 5 x) 2 := by
        change (Fq 2 5 (Fq_cube 2 3 5 x)).a = (Fq 2 3 (Fr_cube 2 3 5 x)).a
        rw [hcom]
      change ghosts 2 5 (Fq_cube 2 3 5 x) 2 = u3 0 ^ 5 + 5 * u3 2 at c
      rw [eq, hg6, hfq0] at c; omega
    have hfq3 : u3 3 = 3 * (w7 - 16 * x6 ^ 5) := by
      have c := congrFun hfq_spec 3
      have hcom1 := (cube_frobenius_commute x).1
      have hcom4 := (cube_frobenius_commute x).2.2.2
      have eq : ghosts 2 5 (Fq_cube 2 3 5 x) 3 = ghosts 2 3 (Fr_cube 2 3 5 x) 3 := by
        change Short.ghost (Fp 2 5 (Fq_cube 2 3 5 x)) = _
        rw [← hcom1]; exact hcom4
      change ghosts 2 5 (Fq_cube 2 3 5 x) 3 =
        u3 0 ^ 10 + 2 * u3 1 ^ 5 + 5 * u3 2 ^ 2 + 2 * 5 * u3 3 at c
      rw [eq, hg7, hfq0, hfq1, hfq2] at c
      linarith [show (3 * x6) ^ 5 = 243 * x6 ^ 5 by ring]
    -- 3. Top coordinate of `Fr_cube 2 3 5 x : BiPrimeWitt ℤ 2 3` via its 4 ghosts
    have hfr_spec := ghost_spec (p := 2) (q := 3) (by decide) (Fr_cube 2 3 5 x)
    let u5 := coordinates 2 3 ℤ (Fr_cube 2 3 5 x)
    have hfr0 : u5 0 = 0 := by
      have c := congrFun hfr_spec 0; rw [hg3] at c; exact c.symm
    have hfr1 : u5 1 = 0 := by
      have c := congrFun hfr_spec 1
      change ghosts 2 3 (Fr_cube 2 3 5 x) 1 = u5 0 ^ 2 + 2 * u5 1 at c
      rw [hg5, hfr0] at c; omega
    have hfr2 : u5 2 = 0 := by
      have c := congrFun hfr_spec 2
      change ghosts 2 3 (Fr_cube 2 3 5 x) 2 = u5 0 ^ 3 + 3 * u5 2 at c
      rw [hg6, hfr0] at c; omega
    have hfr3 : u5 3 = x6 ^ 5 + 5 * w7 := by
      have c := congrFun hfr_spec 3
      change ghosts 2 3 (Fr_cube 2 3 5 x) 3 =
        u5 0 ^ 6 + 2 * u5 1 ^ 3 + 3 * u5 2 ^ 2 + 2 * 3 * u5 3 at c
      rw [hg7, hfr0, hfr1, hfr2] at c; omega
    exact ⟨hfp3, hfq3, hfr3⟩
  have hmain : ∀ x6 w7 : ℤ,
      coordinates 3 5 ℤ (Fp_cube 2 3 5 (slice x6 w7)) 3 = 2 * (w7 - 3 * x6 ^ 5) ∧
      coordinates 2 5 ℤ (Fq_cube 2 3 5 (slice x6 w7)) 3 = 3 * (w7 - 16 * x6 ^ 5) ∧
      coordinates 2 3 ℤ (Fr_cube 2 3 5 (slice x6 w7)) 3 = x6 ^ 5 + 5 * w7 :=
    fun x6 w7 => hfor_any (slice x6 w7) x6 w7 (Equiv.apply_symm_apply _ _)
  refine ⟨hmain, ?_, ?_⟩
  · rintro ⟨t, ht⟩
    obtain ⟨h1, h2⟩ := ht 0
    rw [(hmain 1 (0 + t)).1] at h1
    rw [(hmain 1 (0 + t)).2.1] at h2
    omega
  · rintro ⟨t, ht⟩
    obtain ⟨h1, h3⟩ := ht 0
    rw [(hmain 1 (0 + t)).1] at h1
    rw [(hmain 1 (0 + t)).2.2] at h3
    omega

end LocalVsGlobalCube

end ShtarkiThreePrimeBigWittCube
end
