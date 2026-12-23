/-
Copyright (c) 2026 Timothy E. Herbin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Timothy E. Herbin
-/
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Rational Biquadratic Reciprocity and Nonsquare Cycle Holonomy

Let `p` and `q` be distinct primes congruent to `1` modulo `4`, with Gaussian integer generators
`a, b : GaussianInt` satisfying `a.re ^ 2 + a.im ^ 2 = p`, `b.re ^ 2 + b.im ^ 2 = q`, and
`2 ∣ a.im`, `2 ∣ b.im`. Reduction modulo the Gaussian prime `b` identifies `ℤ[i] / (b) ≃+* ZMod q`
by sending `i ↦ b.splitRoot q = -(b.re : ZMod q) / (b.im : ZMod q)`.

Using Mathlib's `jacobiSym` and `quadraticChar` together with a cyclotomic-free finite group
convolution algebra `GaussianInt.QuarticConvAlg p R` on `ZMod p → R` (avoiding cyclotomic fields
and algebraic closures), this file proves:

1. **Gaussian quadratic reciprocity for even-imaginary-part generators**
   (`GaussianInt.quadratic_reciprocity_of_even_im`): the quadratic characters of `a` modulo `b`
   and of `b` modulo `a` both coincide with the rational Jacobi symbols
   `jacobiSym (a.re * b.re + a.im * b.im) q = jacobiSym (a.re * b.re + a.im * b.im) p`.
2. **Universal split-prime quartic pair law and Burde's rational biquadratic reciprocity law**
   (`GaussianInt.universal_quartic_pair_law`, `Nat.Prime.burde_rational_quartic_reciprocity`):
   inside `QuarticConvAlg p GaussianInt`, the quartic Jacobi sum satisfies
   `(jacobi4Sum p a) ^ 2 = a ^ 2`, yielding the universal split-prime pair law
   `liftMod htq (quarticChar p a (q : ZMod p)) * (p : ZMod q) ^ ((q - 1) / 4) *
     (a.evalMod (b.splitRoot q)) ^ ((q - 1) / 2) = 1`.
   When `(p : ZMod q) ^ ((q - 1) / 2) = 1`, the rational quartic residue signs
   `quarticSign (p : ℤ) q` and `quarticSign (q : ℤ) p` representing `(p : ZMod q) ^ ((q - 1) / 4)`
   and `(q : ZMod p) ^ ((p - 1) / 4)` multiply to `jacobiSym (a.re * b.re + a.im * b.im) q`.
   When `(p : ZMod q) ^ ((q - 1) / 2) = -1`, the quadratic place-matching sign factors as
   `-(quarticRootSign p a q * quarticRootSign q b p)` (`GaussianInt.nonsquare_quartic_pair_law`).
3. **Closed nonsquare-cycle rational quartic holonomy**
   (`Nat.Prime.nonsquare_cycle_quartic_holonomy`,
   `Nat.Prime.nonsquare_triangle_quartic_holonomy`): around any closed cycle
   `P : ZMod (n + 1) → ℕ` of primes `≡ 1 (mod 4)` whose cyclic edges are quadratic nonresidues
   `(P i : ZMod (P (i + 1))) ^ ((P (i + 1) - 1) / 2) = -1` (the pairwise-nonresidue regime
   complementary to Rédei's trilinear symbol), the cyclic product of the quadratic place-matching
   signs is independent of the generator orientations and equals the product of rational vertex
   quartic symbols `∏ i, quarticSign ((P (i - 1) * P (i + 1) : ℕ) : ℤ) (P i)`.

## Main definitions

* `GaussianInt.splitRoot`: the square root `-(b.re : ZMod q) / (b.im : ZMod q)` of `-1` in `ZMod q`
  attached to a split Gaussian prime generator `b` of norm `q`.
* `GaussianInt.evalMod`: evaluation `(z.re : ZMod q) + t * (z.im : ZMod q)` of `z : GaussianInt` at
  `t : ZMod q` (agreeing with the ring homomorphism `GaussianInt.liftMod` when `t ^ 2 = -1`).
* `quarticSign`: the rational quartic residue sign `(x / r)₄ ∈ {-1, 0, 1}` modulo `r`.

## Main statements

* `GaussianInt.quadratic_reciprocity_of_even_im`
* `GaussianInt.universal_quartic_pair_law`
* `GaussianInt.nonsquare_quartic_pair_law`
* `Nat.Prime.burde_rational_quartic_reciprocity`
* `Nat.Prime.nonsquare_cycle_quartic_holonomy`
* `Nat.Prime.nonsquare_triangle_quartic_holonomy`

## References

* [A. Fröhlich, *The restricted biquadratic residue symbol*][frohlich1959],
  Proc. London Math. Soc. (3) **9** (1959), 189–207.
* [K. Burde, *Ein rationales biquadratisches Reziprozitätsgesetz*][burde1969],
  J. Reine Angew. Math. **235** (1969), 175–184.
* [K. S. Williams, *Note on Burde's rational biquadratic reciprocity law*][williams1977],
  Canad. Math. Bull. **20** (1977), no. 1, 145–146.
* [K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*][ireland1990],
  2nd ed., Graduate Texts in Mathematics 84, Springer, 1990.
* [F. Lemmermeyer, *Reciprocity Laws: From Euler to Eisenstein*][lemmermeyer2000],
  Springer Monographs in Mathematics, Springer, 2000.

## Tags

Gaussian integers, quadratic reciprocity, biquadratic reciprocity, quartic reciprocity,
Jacobi sum, holonomy
-/

set_option autoImplicit false

open Finset

/-- Rational quartic residue sign `(x / r)₄ ∈ {-1, 0, 1}` modulo `r`: equals `0` when
`(x : ZMod r) = 0`, `1` when `(x : ZMod r) ^ ((r - 1) / 4) = 1`, and `-1` otherwise.
Whenever `r` is a prime congruent to `1` modulo `4` and `(x : ZMod r) ^ ((r - 1) / 2) = 1`,
`quarticSign x r ∈ {1, -1}` satisfies `(x : ZMod r) ^ ((r - 1) / 4) = quarticSign x r`. -/
def quarticSign (x : ℤ) (r : ℕ) : ℤ :=
  if (x : ZMod r) = 0 then 0
  else if (x : ZMod r) ^ ((r - 1) / 4) = 1 then 1 else -1

namespace GaussianInt

/-! ### Place evaluation and Gaussian quadratic reciprocity -/

/-- Evaluation of a Gaussian integer `z` in `ZMod q` sending `i ↦ t`. -/
def evalMod {q : ℕ} (z : GaussianInt) (t : ZMod q) : ZMod q :=
  (z.re : ZMod q) + t * (z.im : ZMod q)

/-- Ring homomorphism `GaussianInt →+* ZMod q` sending `i` to a root `t` of `t ^ 2 = -1`. -/
def liftMod {q : ℕ} {t : ZMod q} (ht : t ^ 2 = -1) : GaussianInt →+* ZMod q :=
  Zsqrtd.lift ⟨t, by simpa [sq] using ht⟩

@[simp]
theorem liftMod_apply {q : ℕ} {t : ZMod q} (ht : t ^ 2 = -1) (z : GaussianInt) :
    liftMod ht z = z.evalMod t := by
  simp [liftMod, evalMod, mul_comm]

/-- Canonical square root `-(b.re : ZMod q) / (b.im : ZMod q)` of `-1` in `ZMod q` determined by
the kernel of reduction modulo a split Gaussian generator `b` of norm `q`. -/
def splitRoot (q : ℕ) [Fact q.Prime] (b : GaussianInt) : ZMod q :=
  -(b.re : ZMod q) / (b.im : ZMod q)

/-- Euclidean dot product `Re(conj a * b) = a.re * b.re + a.im * b.im` on `GaussianInt`. -/
def dotInt (a b : GaussianInt) : ℤ :=
  a.re * b.re + a.im * b.im

/-- Euclidean cross product `Im(conj a * b) = a.re * b.im - a.im * b.re` on `GaussianInt`. -/
def crossInt (a b : GaussianInt) : ℤ :=
  a.re * b.im - a.im * b.re

theorem dotInt_comm (a b : GaussianInt) : dotInt a b = dotInt b a := by
  unfold dotInt; ring

theorem dotInt_sq_add_crossInt_sq (a b : GaussianInt) :
    dotInt a b ^ 2 + crossInt a b ^ 2 =
      (a.re ^ 2 + a.im ^ 2) * (b.re ^ 2 + b.im ^ 2) := by
  unfold dotInt crossInt; ring

private theorem two_ne_zero_zmod {q : ℕ} [Fact q.Prime] (hq2 : q ≠ 2) : (2 : ZMod q) ≠ 0 := by
  have h : ((2 : ℕ) : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff,
      Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) Nat.prime_two]
    exact hq2
  simpa using h

private theorem pm_one_eq_of_cast_zmod {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    {s₁ s₂ : ℤ} (h₁ : s₁ = 1 ∨ s₁ = -1) (h₂ : s₂ = 1 ∨ s₂ = -1)
    (heq : (s₁ : ZMod ℓ) = (s₂ : ZMod ℓ)) : s₁ = s₂ := by
  have h1m1 : (1 : ZMod ℓ) ≠ -1 := fun h => two_ne_zero_zmod hℓ2 (by linear_combination h)
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · rfl
  · exfalso; apply h1m1; simpa using heq
  · exfalso; apply h1m1; simpa using heq.symm
  · rfl

private theorem quadraticChar_cast_zmod {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (u : ZMod ℓ) :
    (quadraticChar (ZMod ℓ) u : ZMod ℓ) = u ^ ((ℓ - 1) / 2) := by
  have hchar : ringChar (ZMod ℓ) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  have hodd : Odd ℓ := (Fact.out : ℓ.Prime).eq_two_or_odd'.resolve_left hℓ2
  have hdiv : Fintype.card (ZMod ℓ) / 2 = (ℓ - 1) / 2 := by
    rw [ZMod.card]
    obtain ⟨k, rfl⟩ := hodd
    omega
  rw [quadraticChar_eq_pow_of_char_ne_two' hchar u, hdiv]

private theorem pow_half_symm_of_mod_four {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp4 : p % 4 = 1) (hq2 : q ≠ 2) (hpq : p ≠ q) :
    ((p : ZMod q) ^ ((q - 1) / 2) = 1 ↔ (q : ZMod p) ^ ((p - 1) / 2) = 1) ∧
    ((p : ZMod q) ^ ((q - 1) / 2) = -1 ↔ (q : ZMod p) ^ ((p - 1) / 2) = -1) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hp_nz : ((p : ℤ) : ZMod q) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hq hp]
    exact hpq.symm
  have hq_nz : ((q : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hp hq]
    exact hpq
  have hrec : legendreSym q p = legendreSym p q :=
    legendreSym.quadratic_reciprocity_one_mod_four hp4 hq2
  have hcast_pq : (legendreSym q p : ZMod q) = (p : ZMod q) ^ ((q - 1) / 2) := by
    simpa [legendreSym] using quadraticChar_cast_zmod hq2 (p : ZMod q)
  have hcast_qp : (legendreSym p q : ZMod p) = (q : ZMod p) ^ ((p - 1) / 2) := by
    simpa [legendreSym] using quadraticChar_cast_zmod hp2 (q : ZMod p)
  have h1q : (-1 : ZMod q) ≠ 1 := fun h => two_ne_zero_zmod hq2 (by linear_combination -h)
  have h1p : (-1 : ZMod p) ≠ 1 := fun h => two_ne_zero_zmod hp2 (by linear_combination -h)
  rcases legendreSym.eq_one_or_neg_one q hp_nz with h1 | hm1
  · have h2 : legendreSym p q = 1 := hrec.symm.trans h1
    rw [← hcast_pq, ← hcast_qp, h1, h2]
    simp [h1q.symm, h1p.symm]
  · have h2 : legendreSym p q = -1 := hrec.symm.trans hm1
    rw [← hcast_pq, ← hcast_qp, hm1, h2]
    simp [h1q, h1p]

/-- If `z.re ^ 2 + z.im ^ 2 = p` for a prime `p % 4 = 1` and `2 ∣ z.im`, then `z.re` is odd,
`z.im ≠ 0`, and `(z.im : ZMod p) ≠ 0`. -/
theorem odd_re_and_im_ne_zero_of_even_im {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {z : GaussianInt} (hnorm : z.re ^ 2 + z.im ^ 2 = p) (heven : 2 ∣ z.im) :
    Odd z.re.natAbs ∧ z.im ≠ 0 ∧ (z.im : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨ki, hki⟩ := heven
  have hre_odd_int : z.re % 2 ≠ 0 := by
    intro hre_ev
    obtain ⟨kr, hkr⟩ : ∃ k, z.re = 2 * k := ⟨z.re / 2, by omega⟩
    have h4 : (z.re ^ 2 + z.im ^ 2) % 4 = 0 := by rw [hkr, hki]; ring_nf; omega
    have hp_int : (p : ℤ) % 4 = 1 := by exact_mod_cast hp4
    rw [hnorm] at h4; omega
  have hre_odd : Odd z.re.natAbs := by
    rw [Nat.odd_iff]
    rcases Int.natAbs_eq z.re with h | h <;> omega
  have him_ne : z.im ≠ 0 := by
    intro him0
    have hsq : (p : ℤ) = (z.re.natAbs : ℤ) ^ 2 := by
      rw [← hnorm, him0, Int.natAbs_sq]; ring
    have hnat : p = z.re.natAbs * z.re.natAbs := by
      have : p = z.re.natAbs ^ 2 := by exact_mod_cast hsq
      linarith [sq z.re.natAbs]
    rcases hp.eq_one_or_self_of_dvd z.re.natAbs ⟨z.re.natAbs, hnat⟩ with h1 | hself
    · rw [h1, mul_one] at hnat; exact hp.ne_one hnat
    · have := hp.two_le; nlinarith
  have him_zmod : (z.im : ZMod p) ≠ 0 := by
    intro hz0
    obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.im p).mp hz0
    have hy0 : y = 0 := by
      by_contra hynz
      have hy2 : (1 : ℤ) ≤ y ^ 2 := by
        have h1 : 1 ≤ y.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hynz)
        have h1i : (1 : ℤ) ≤ (y.natAbs : ℤ) := by exact_mod_cast h1
        nlinarith [Int.natAbs_sq y]
      have hp5 : (5 : ℤ) ≤ (p : ℤ) := by
        have := hp.two_le; exact_mod_cast (show 5 ≤ p by omega)
      have him_ge : (p : ℤ) ^ 2 ≤ z.im ^ 2 := by rw [hy]; nlinarith
      nlinarith [sq_nonneg z.re]
    exact him_ne (by rw [hy, hy0, mul_zero])
  exact ⟨hre_odd, him_ne, him_zmod⟩

theorem splitRoot_spec_of_even_im {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {a : GaussianInt} (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : 2 ∣ a.im) :
    (a.splitRoot p) ^ 2 = -1 ∧ a.evalMod (a.splitRoot p) = 0 ∧
      a.splitRoot p ≠ -(a.splitRoot p) := by
  obtain ⟨_, _, him⟩ := odd_re_and_im_ne_zero_of_even_im hp4 ha_norm ha_even
  have hp2 : p ≠ 2 := by omega
  have e : (a.re : ZMod p) ^ 2 + (a.im : ZMod p) ^ 2 = 0 := by
    have he := congrArg (Int.cast : ℤ → ZMod p) ha_norm
    simpa using he
  have hs : (a.splitRoot p) ^ 2 = -1 := by
    rw [splitRoot, div_pow, neg_sq, div_eq_iff (pow_ne_zero 2 him)]
    linear_combination e
  have hz : a.evalMod (a.splitRoot p) = 0 := by
    rw [evalMod, splitRoot, div_mul_cancel₀ _ him, add_neg_cancel]
  have hne : a.splitRoot p ≠ -(a.splitRoot p) := by
    intro h0
    have ht0 : (2 : ZMod p) * a.splitRoot p = 0 := by linear_combination h0
    rcases mul_eq_zero.mp ht0 with h2 | hr0
    · exact two_ne_zero_zmod hp2 h2
    · rw [hr0, zero_pow (by decide : 2 ≠ 0)] at hs
      exact (neg_ne_zero.mpr one_ne_zero) hs.symm
  exact ⟨hs, hz, hne⟩

private theorem dotInt_evalMod_eq {q : ℕ} (a b : GaussianInt) {t : ZMod q}
    (ht : t ^ 2 = -1) (hb0 : b.evalMod t = 0) :
    (b.re : ZMod q) * a.evalMod t = (dotInt a b : ZMod q) := by
  unfold evalMod at hb0 ⊢
  unfold dotInt
  have hpoly : (b.re : ZMod q) * ((a.re : ZMod q) + t * (a.im : ZMod q)) -
      ((a.re * b.re + a.im * b.im : ℤ) : ZMod q) =
      (a.im : ZMod q) * t * ((b.re : ZMod q) + t * (b.im : ZMod q)) -
        (a.im : ZMod q) * (b.im : ZMod q) * (t ^ 2 + 1) := by
    push_cast; ring
  rw [← sub_eq_zero, hpoly, hb0, mul_zero, zero_sub,
    show t ^ 2 + 1 = (0 : ZMod q) by linear_combination ht, mul_zero, neg_zero]

private theorem jacobiSym_eq_natAbs_of_mod_four {q : ℕ} (hq4 : q % 4 = 1) (x : ℤ) :
    jacobiSym x q = jacobiSym (x.natAbs : ℤ) q := by
  have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
  rcases Int.natAbs_eq x with h | h
  · conv_lhs => rw [h]
  · conv_lhs => rw [h]
    rw [jacobiSym.neg _ hq_odd, ZMod.χ₄_nat_one_mod_four hq4, one_mul]

/-- For a prime `q ≡ 1 (mod 4)` and `b : GaussianInt` with `b.re ^ 2 + b.im ^ 2 = q` and
`2 ∣ b.im`, the real part satisfies `jacobiSym b.re q = 1`. -/
theorem jacobiSym_re_eq_one {q : ℕ} [Fact q.Prime] (hq4 : q % 4 = 1)
    {b : GaussianInt} (hnorm : b.re ^ 2 + b.im ^ 2 = q) (heven : 2 ∣ b.im) :
    jacobiSym b.re q = 1 := by
  have hq : q.Prime := Fact.out
  obtain ⟨hre_odd, _, _⟩ := odd_re_and_im_ne_zero_of_even_im hq4 hnorm heven
  have hcop : b.im.gcd b.re.natAbs = 1 := by
    rw [Int.gcd_eq_natAbs]
    by_contra hnc
    obtain ⟨ℓ, hℓp, hℓ_im, hℓ_re⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hd_im : (ℓ : ℤ) ∣ b.im := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hℓ_im)
    have hd_re : (ℓ : ℤ) ∣ b.re := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hℓ_re)
    obtain ⟨ui, hui⟩ := hd_im
    obtain ⟨ur, hur⟩ := hd_re
    have hdiv : (ℓ * ℓ : ℕ) ∣ q := by
      have hdiv_int : ((ℓ * ℓ : ℕ) : ℤ) ∣ (q : ℤ) :=
        ⟨ur ^ 2 + ui ^ 2, by push_cast; rw [← hnorm, hur, hui]; ring⟩
      exact Int.ofNat_dvd.mp hdiv_int
    have hℓq : ℓ = q :=
      (Nat.prime_dvd_prime_iff_eq hℓp hq).mp (dvd_of_mul_left_dvd hdiv)
    subst hℓq
    have hle := Nat.le_of_dvd hℓp.pos hdiv
    have := hℓp.two_le
    nlinarith
  have hmod : (q : ℤ) % (b.re.natAbs : ℤ) = (b.im ^ 2) % (b.re.natAbs : ℤ) := by
    rw [← hnorm, add_comm, ← Int.natAbs_sq b.re, sq (b.re.natAbs : ℤ),
      Int.add_mul_emod_self_left]
  rw [jacobiSym_eq_natAbs_of_mod_four hq4,
    ← jacobiSym.quadratic_reciprocity_one_mod_four hq4 hre_odd,
    jacobiSym.mod_left' hmod, jacobiSym.sq_one' hcop]

private theorem jacobiSym_dotInt_comm {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) (hpq : p ≠ q)
    {a b : GaussianInt} (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : 2 ∣ a.im)
    (hb_norm : b.re ^ 2 + b.im ^ 2 = q) (hb_even : 2 ∣ b.im) :
    jacobiSym (dotInt a b) p = jacobiSym (dotInt a b) q ∧
      (jacobiSym (dotInt a b) q = 1 ∨ jacobiSym (dotInt a b) q = -1) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  obtain ⟨ha_odd, _, _⟩ := odd_re_and_im_ne_zero_of_even_im hp4 ha_norm ha_even
  obtain ⟨hb_odd, _, _⟩ := odd_re_and_im_ne_zero_of_even_im hq4 hb_norm hb_even
  let S := dotInt a b
  let D := crossInt a b
  have hSD : S ^ 2 + D ^ 2 = (p : ℤ) * (q : ℤ) := by
    have h := dotInt_sq_add_crossInt_sq a b
    rwa [ha_norm, hb_norm] at h
  have hSa_odd : Odd S.natAbs := by
    obtain ⟨ka, hka⟩ := ha_odd
    obtain ⟨kb, hkb⟩ := hb_odd
    obtain ⟨la, hla⟩ := ha_even
    obtain ⟨lb, hlb⟩ := hb_even
    have ha_re2 : a.re % 2 ≠ 0 := by rcases Int.natAbs_eq a.re with h | h <;> omega
    have hb_re2 : b.re % 2 ≠ 0 := by rcases Int.natAbs_eq b.re with h | h <;> omega
    obtain ⟨ra, hra⟩ : ∃ r, a.re = 2 * r + 1 := ⟨a.re / 2, by omega⟩
    obtain ⟨rb, hrb⟩ : ∃ r, b.re = 2 * r + 1 := ⟨b.re / 2, by omega⟩
    have hS2 : S % 2 ≠ 0 := by
      change (a.re * b.re + a.im * b.im) % 2 ≠ 0
      rw [hra, hrb, hla, hlb]; ring_nf; omega
    rw [Nat.odd_iff]
    rcases Int.natAbs_eq S with h | h <;> omega
  have hcop_DS : Nat.Coprime D.natAbs S.natAbs := by
    by_contra hnc
    obtain ⟨ℓ, hℓp, hℓD, hℓS⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    obtain ⟨uD, huD⟩ : (ℓ : ℤ) ∣ D := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hℓD)
    obtain ⟨uS, huS⟩ : (ℓ : ℤ) ∣ S := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hℓS)
    have hdiv : (ℓ * ℓ : ℕ) ∣ p * q := by
      have hdiv_int : ((ℓ * ℓ : ℕ) : ℤ) ∣ ((p * q : ℕ) : ℤ) :=
        ⟨uS ^ 2 + uD ^ 2, by push_cast; rw [← hSD, huS, huD]; ring⟩
      exact Int.ofNat_dvd.mp hdiv_int
    rcases hℓp.dvd_mul.mp (dvd_of_mul_left_dvd hdiv) with hℓ_p | hℓ_q
    · have hℓ_eq : ℓ = p := (Nat.prime_dvd_prime_iff_eq hℓp hp).mp hℓ_p
      subst hℓ_eq
      have hp_dvd_q : ℓ ∣ q := Nat.dvd_of_mul_dvd_mul_left hℓp.pos hdiv
      exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hp_dvd_q)
    · have hℓ_eq : ℓ = q := (Nat.prime_dvd_prime_iff_eq hℓp hq).mp hℓ_q
      subst hℓ_eq
      have hq_dvd_p : ℓ ∣ p :=
        Nat.dvd_of_mul_dvd_mul_left hℓp.pos (by rwa [mul_comm p ℓ] at hdiv)
      exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hq_dvd_p).symm
  have hnot_q : ¬ (q ∣ S.natAbs) := by
    intro hqS
    have hS0 : (S : ZMod q) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd S q).mpr
        (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hqS))
    have hD2 : (D : ZMod q) ^ 2 = 0 := by
      have hcast := congrArg (Int.cast : ℤ → ZMod q) hSD
      simpa [hS0] using hcast
    have hqD : q ∣ D.natAbs :=
      Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr
        ((ZMod.intCast_zmod_eq_zero_iff_dvd D q).mp (eq_zero_of_pow_eq_zero hD2)))
    exact hq.not_dvd_one (hcop_DS.gcd_eq_one ▸ Nat.dvd_gcd hqD hqS)
  have hcop_Sq : S.gcd q = 1 := by
    rw [Int.gcd_eq_natAbs]
    exact (hq.coprime_iff_not_dvd.mpr hnot_q).symm
  have hcop_qS : (q : ℤ).gcd S.natAbs = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact hq.coprime_iff_not_dvd.mpr hnot_q
  refine ⟨?_, jacobiSym.eq_one_or_neg_one hcop_Sq⟩
  have hmod : ((p : ℤ) * (q : ℤ)) % (S.natAbs : ℤ) = (D ^ 2) % (S.natAbs : ℤ) := by
    rw [← hSD, add_comm, ← Int.natAbs_sq S, sq (S.natAbs : ℤ), Int.add_mul_emod_self_left]
  have hD_gcd : D.gcd S.natAbs = 1 := by
    rw [Int.gcd_eq_natAbs]; exact hcop_DS
  have hprod1 : jacobiSym (p : ℤ) S.natAbs * jacobiSym (q : ℤ) S.natAbs = 1 := by
    rw [← jacobiSym.mul_left, jacobiSym.mod_left' hmod, jacobiSym.sq_one' hD_gcd]
  have hq_sq : jacobiSym (q : ℤ) S.natAbs ^ 2 = 1 := jacobiSym.sq_one hcop_qS
  have hp_eq_q : jacobiSym (p : ℤ) S.natAbs = jacobiSym (q : ℤ) S.natAbs := by
    calc jacobiSym (p : ℤ) S.natAbs
        = (jacobiSym (p : ℤ) S.natAbs * jacobiSym (q : ℤ) S.natAbs) *
            jacobiSym (q : ℤ) S.natAbs := by
          rw [mul_assoc, ← sq, hq_sq, mul_one]
      _ = jacobiSym (q : ℤ) S.natAbs := by rw [hprod1, one_mul]
  change jacobiSym S p = jacobiSym S q
  rw [jacobiSym_eq_natAbs_of_mod_four hp4, jacobiSym_eq_natAbs_of_mod_four hq4,
    ← jacobiSym.quadratic_reciprocity_one_mod_four hp4 hSa_odd,
    ← jacobiSym.quadratic_reciprocity_one_mod_four hq4 hSa_odd, hp_eq_q]

/-- **Gaussian quadratic reciprocity for even-imaginary-part generators**
(Gauss, Dirichlet; [Ireland–Rosen][ireland1990], [Lemmermeyer][lemmermeyer2000]):
for distinct primes `p, q` with `p % 4 = 1`, `q % 4 = 1` and `a, b : GaussianInt` satisfying
`a.re ^ 2 + a.im ^ 2 = p`, `b.re ^ 2 + b.im ^ 2 = q`, `2 ∣ a.im`, `2 ∣ b.im`, the quadratic
characters of `a` modulo `b` and `b` modulo `a` both equal
`jacobiSym (a.re * b.re + a.im * b.im) q = jacobiSym (a.re * b.re + a.im * b.im) p`. -/
theorem quadratic_reciprocity_of_even_im {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) (hpq : p ≠ q)
    {a b : GaussianInt} (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : 2 ∣ a.im)
    (hb_norm : b.re ^ 2 + b.im ^ 2 = q) (hb_even : 2 ∣ b.im) :
    quadraticChar (ZMod q) (a.evalMod (b.splitRoot q)) =
        jacobiSym (a.re * b.re + a.im * b.im) q ∧
      jacobiSym (a.re * b.re + a.im * b.im) q =
        jacobiSym (a.re * b.re + a.im * b.im) p ∧
      quadraticChar (ZMod p) (b.evalMod (a.splitRoot p)) =
        jacobiSym (a.re * b.re + a.im * b.im) p ∧
      quadraticChar (ZMod q) (a.evalMod (b.splitRoot q)) =
        quadraticChar (ZMod p) (b.evalMod (a.splitRoot p)) := by
  obtain ⟨htq, hzb, _⟩ := splitRoot_spec_of_even_im hq4 hb_norm hb_even
  obtain ⟨htp, hza, _⟩ := splitRoot_spec_of_even_im hp4 ha_norm ha_even
  have heval_q := dotInt_evalMod_eq a b htq hzb
  have heval_p : (a.re : ZMod p) * b.evalMod (a.splitRoot p) = (dotInt a b : ZMod p) := by
    rw [dotInt_comm]; exact dotInt_evalMod_eq b a htp hza
  have hre_q : quadraticChar (ZMod q) (b.re : ZMod q) = 1 := by
    rw [← legendreSym, jacobiSym.legendreSym.to_jacobiSym]
    exact jacobiSym_re_eq_one hq4 hb_norm hb_even
  have hre_p : quadraticChar (ZMod p) (a.re : ZMod p) = 1 := by
    rw [← legendreSym, jacobiSym.legendreSym.to_jacobiSym]
    exact jacobiSym_re_eq_one hp4 ha_norm ha_even
  have hdot := jacobiSym_dotInt_comm hp4 hq4 hpq ha_norm ha_even hb_norm hb_even
  have h1 : quadraticChar (ZMod q) (a.evalMod (b.splitRoot q)) =
      jacobiSym (a.re * b.re + a.im * b.im) q := by
    have hm := map_mul (quadraticChar (ZMod q)) (b.re : ZMod q) (a.evalMod (b.splitRoot q))
    rw [heval_q, hre_q, one_mul, ← legendreSym, jacobiSym.legendreSym.to_jacobiSym] at hm
    exact hm.symm
  have h2 : quadraticChar (ZMod p) (b.evalMod (a.splitRoot p)) =
      jacobiSym (a.re * b.re + a.im * b.im) p := by
    have hm := map_mul (quadraticChar (ZMod p)) (a.re : ZMod p) (b.evalMod (a.splitRoot p))
    rw [heval_p, hre_p, one_mul, ← legendreSym, jacobiSym.legendreSym.to_jacobiSym] at hm
    exact hm.symm
  change _ ∧ jacobiSym (dotInt a b) q = jacobiSym (dotInt a b) p ∧ _ ∧ _
  exact ⟨h1, hdot.1.symm, h2, h1.trans (hdot.1.symm.trans h2.symm)⟩

/-! ### Cyclotomic-free finite convolution Gauss–Jacobi engine -/

/-- Fourth roots of unity `{1, -1, i, -i}` inside `GaussianInt`. -/
def IsFourthUnit (u : GaussianInt) : Prop :=
  u = 1 ∨ u = -1 ∨ u = ⟨0, 1⟩ ∨ u = ⟨0, -1⟩

/-- `{0, 1, -1, i, -i}` inside `GaussianInt`. -/
def IsFourthOrZero (u : GaussianInt) : Prop :=
  u = 0 ∨ IsFourthUnit u

private theorem isFourthUnit_mul_star {u : GaussianInt} (hu : IsFourthUnit u) :
    u * star u = 1 := by
  rcases hu with rfl | rfl | rfl | rfl <;> decide

private theorem isFourthOrZero_mul {u v : GaussianInt}
    (hu : IsFourthOrZero u) (hv : IsFourthOrZero v) : IsFourthOrZero (u * v) := by
  rcases hu with rfl | rfl | rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl | rfl | rfl <;>
    [left; left; left; left; left;
     left; (right; left); (right; right; left); (right; right; right; left);
       (right; right; right; right);
     left; (right; right; left); (right; left); (right; right; right; right);
       (right; right; right; left);
     left; (right; right; right; left); (right; right; right; right); (right; right; left);
       (right; left);
     left; (right; right; right; right); (right; right; right; left); (right; left);
       (right; right; left)] <;>
    decide

private theorem isFourthOrZero_pow_mod_four {u : GaussianInt} (hu : IsFourthOrZero u) {q : ℕ}
    (hq1 : 1 ≤ q) (hq4 : q % 4 = 1) : u ^ q = u := by
  have hexp : q = 4 * ((q - 1) / 4) + 1 := by omega
  rcases hu with rfl | hu4
  · exact zero_pow (by omega)
  · have h4 : u ^ 4 = 1 := by rcases hu4 with rfl | rfl | rfl | rfl <;> decide
    rw [hexp, pow_add, pow_mul, h4, one_pow, pow_one, one_mul]

/-- Directed normalized quartic root sign `λ_p(q) ∈ {1, -1}` at an oriented split prime `(p, a)`:
equals `1` if `(q : ZMod p) ^ ((p - 1) / 4) = a.splitRoot p` and `-1` otherwise. -/
def quarticRootSign (p : ℕ) [Fact p.Prime] (a : GaussianInt) (q : ℕ) : ℤ :=
  if (q : ZMod p) ^ ((p - 1) / 4) = a.splitRoot p then 1 else -1

/-- `GaussianInt`-valued quartic residue character `ZMod p → GaussianInt` attached to `(p, a)`,
characterized by `liftMod htp (quarticChar p a x) = x ^ ((p - 1) / 4)`. -/
def quarticChar (p : ℕ) [Fact p.Prime] (a : GaussianInt) (x : ZMod p) : GaussianInt :=
  if x = 0 then 0
  else
    let u := x ^ ((p - 1) / 4)
    if u = 1 then 1
    else if u = -1 then -1
    else if u = a.splitRoot p then ⟨0, 1⟩
    else ⟨0, -1⟩

/-- Quartic Jacobi sum `∑ x : ZMod p, quarticChar p a x * quarticChar p a (1 - x)`. -/
def jacobi4Sum (p : ℕ) [Fact p.Prime] (a : GaussianInt) : GaussianInt :=
  ∑ x : ZMod p, quarticChar p a x * quarticChar p a (1 - x)

private theorem quartic_pow_four_cases {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {t : ZMod p} (ht : t ^ 2 = -1) {x : ZMod p} (hx : x ≠ 0) :
    let u := x ^ ((p - 1) / 4)
    u = 1 ∨ u = -1 ∨ u = t ∨ u = -t := by
  let u := x ^ ((p - 1) / 4)
  have hdiv : p / 2 = (p - 1) / 2 := by omega
  have hu2 : u ^ 2 = x ^ (p / 2) := by
    dsimp [u]; rw [← pow_mul, hdiv, show ((p - 1) / 4) * 2 = (p - 1) / 2 by omega]
  rcases ZMod.pow_div_two_eq_neg_one_or_one p hx with h1 | hm1
  · have hsq : u ^ 2 = 1 ^ 2 := by rw [hu2, h1, one_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with ha | hb
    · exact Or.inl ha
    · exact Or.inr (Or.inl hb)
  · have hsq : u ^ 2 = t ^ 2 := by rw [hu2, hm1, ht]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with ha | hb
    · exact Or.inr (Or.inr (Or.inl ha))
    · exact Or.inr (Or.inr (Or.inr hb))

theorem quarticRootSign_spec {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {a : GaussianInt} (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : 2 ∣ a.im)
    {q : ℕ} (hχ : (q : ZMod p) ^ ((p - 1) / 2) = -1) :
    (quarticRootSign p a q = 1 ∨ quarticRootSign p a q = -1) ∧
      (q : ZMod p) ^ ((p - 1) / 4) = (quarticRootSign p a q : ZMod p) * a.splitRoot p := by
  obtain ⟨ht, _, _⟩ := splitRoot_spec_of_even_im hp4 ha_norm ha_even
  have hu2 : ((q : ZMod p) ^ ((p - 1) / 4)) ^ 2 = (a.splitRoot p) ^ 2 := by
    rw [← pow_mul, show ((p - 1) / 4) * 2 = (p - 1) / 2 by omega, hχ, ht]
  unfold quarticRootSign
  by_cases hpos : (q : ZMod p) ^ ((p - 1) / 4) = a.splitRoot p
  · simp [hpos]
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu2 with ha | hb
    · exact (hpos ha).elim
    · simp only [hpos, ↓reduceIte]
      exact ⟨by decide, by rw [hb]; ring⟩

private theorem quarticChar_isFourthOrZero (p : ℕ) [Fact p.Prime]
    (a : GaussianInt) (x : ZMod p) : IsFourthOrZero (quarticChar p a x) := by
  unfold quarticChar; dsimp only
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

private theorem quarticChar_isFourthUnit {p : ℕ} [Fact p.Prime]
    {a : GaussianInt} {x : ZMod p} (hx : x ≠ 0) : IsFourthUnit (quarticChar p a x) := by
  unfold quarticChar; simp only [hx, ↓reduceIte]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private theorem liftMod_quarticChar {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {a : GaussianInt} (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : 2 ∣ a.im) (x : ZMod p) :
    liftMod (splitRoot_spec_of_even_im hp4 ha_norm ha_even).1 (quarticChar p a x) =
      x ^ ((p - 1) / 4) := by
  let htp := (splitRoot_spec_of_even_im hp4 ha_norm ha_even).1
  have hp5 : 5 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  by_cases hx : x = 0
  · subst hx; simp [quarticChar, evalMod, zero_pow (show (p - 1) / 4 ≠ 0 by omega)]
  · have hcases := quartic_pow_four_cases hp4 htp hx
    unfold quarticChar; simp only [hx, ↓reduceIte]
    split_ifs with h1 hm1 ht
    · rw [h1, map_one]
    · rw [hm1, map_neg, map_one]
    · rw [ht, liftMod_apply]; simp [evalMod]
    · rcases hcases with c1 | cm1 | ct | cmt
      · exact (h1 c1).elim
      · exact (hm1 cm1).elim
      · exact (ht ct).elim
      · rw [cmt, liftMod_apply]; simp [evalMod]

private theorem liftMod_inj_on_fourthOrZero {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {t : ZMod p} (ht : t ^ 2 = -1) {u v : GaussianInt}
    (hu : IsFourthOrZero u) (hv : IsFourthOrZero v)
    (heq : liftMod ht u = liftMod ht v) : u = v := by
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  have h1m1 : (1 : ZMod p) ≠ -1 := fun h => h2 (by linear_combination h)
  have ht0 : t ≠ 0 := fun h => by
    rw [h, zero_pow (by decide : 2 ≠ 0)] at ht
    exact (neg_ne_zero.mpr one_ne_zero) ht.symm
  have ht1 : t ≠ 1 := fun h => by rw [h, one_pow] at ht; exact h1m1 ht
  have htm1 : t ≠ -1 := fun h => by rw [h, neg_sq, one_pow] at ht; exact h1m1 ht
  have htmt : t ≠ -t := fun h => (mul_ne_zero h2 ht0) (by linear_combination h)
  have ev0 : liftMod ht (0 : GaussianInt) = 0 := map_zero _
  have ev1 : liftMod ht (1 : GaussianInt) = 1 := map_one _
  have evm1 : liftMod ht (-1 : GaussianInt) = -1 := by rw [map_neg, map_one]
  have evi : liftMod ht (⟨0, 1⟩ : GaussianInt) = t := by simp [evalMod]
  have evmi : liftMod ht (⟨0, -1⟩ : GaussianInt) = -t := by simp [evalMod]
  rcases hu with rfl | rfl | rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl | rfl | rfl
  all_goals (try rfl)
  all_goals (exfalso; simp only [ev0, ev1, evm1, evi, evmi] at heq)
  · exact one_ne_zero heq.symm
  · exact (neg_ne_zero.mpr one_ne_zero) heq.symm
  · exact ht0 heq.symm
  · exact (neg_ne_zero.mpr ht0) heq.symm
  · exact one_ne_zero heq
  · exact h1m1 heq
  · exact ht1 heq.symm
  · exact htm1 (by linear_combination heq)
  · exact (neg_ne_zero.mpr one_ne_zero) heq
  · exact h1m1 heq.symm
  · exact htm1 heq.symm
  · exact ht1 (by linear_combination heq)
  · exact ht0 heq
  · exact ht1 heq
  · exact htm1 heq
  · exact htmt heq
  · exact (neg_ne_zero.mpr ht0) heq
  · exact htm1 (by linear_combination -heq)
  · exact ht1 (by linear_combination -heq)
  · exact htmt heq.symm

private theorem quarticChar_mul {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {a : GaussianInt} (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : 2 ∣ a.im)
    (x y : ZMod p) :
    quarticChar p a (x * y) = quarticChar p a x * quarticChar p a y := by
  have htp := (splitRoot_spec_of_even_im hp4 ha_norm ha_even).1
  apply liftMod_inj_on_fourthOrZero hp4 htp (quarticChar_isFourthOrZero p a (x * y))
    (isFourthOrZero_mul (quarticChar_isFourthOrZero p a x) (quarticChar_isFourthOrZero p a y))
  rw [map_mul, liftMod_quarticChar hp4 ha_norm ha_even, liftMod_quarticChar hp4 ha_norm ha_even,
    liftMod_quarticChar hp4 ha_norm ha_even, mul_pow]

private theorem quarticChar_sq_eq_quadraticChar {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {a : GaussianInt} (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : 2 ∣ a.im) (x : ZMod p) :
    (quarticChar p a x) ^ 2 = (quadraticChar (ZMod p) x : GaussianInt) := by
  have hp2 : p ≠ 2 := by omega
  have htp := (splitRoot_spec_of_even_im hp4 ha_norm ha_even).1
  have hrhs_fourth : IsFourthOrZero (quadraticChar (ZMod p) x : GaussianInt) := by
    by_cases hx : x = 0
    · left; simp [hx]
    · rcases quadraticChar_dichotomy (F := ZMod p) hx with h1 | hm1
      · right; left; simp [h1]
      · right; right; left; simp [hm1]
  have hsq_fourth : IsFourthOrZero ((quarticChar p a x) ^ 2) := by
    rw [sq]
    exact isFourthOrZero_mul (quarticChar_isFourthOrZero p a x) (quarticChar_isFourthOrZero p a x)
  apply liftMod_inj_on_fourthOrZero hp4 htp hsq_fourth hrhs_fourth
  rw [map_pow, liftMod_quarticChar hp4 ha_norm ha_even, ← pow_mul,
    show ((p - 1) / 4) * 2 = (p - 1) / 2 by omega, map_intCast, quadraticChar_cast_zmod hp2]

private theorem quarticChar_one {p : ℕ} [Fact p.Prime] (a : GaussianInt) :
    quarticChar p a 1 = 1 := by
  unfold quarticChar; simp

private theorem quarticChar_inv_eq_star {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {a : GaussianInt} (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : 2 ∣ a.im)
    {x : ZMod p} (hx : x ≠ 0) :
    quarticChar p a x⁻¹ = star (quarticChar p a x) := by
  have hprod : quarticChar p a x * quarticChar p a x⁻¹ = 1 := by
    rw [← quarticChar_mul hp4 ha_norm ha_even, mul_inv_cancel₀ hx, quarticChar_one]
  have hstar : star (quarticChar p a x) * quarticChar p a x = 1 := by
    rw [mul_comm]; exact isFourthUnit_mul_star (quarticChar_isFourthUnit hx)
  calc quarticChar p a x⁻¹
      = (star (quarticChar p a x) * quarticChar p a x) * quarticChar p a x⁻¹ := by
          rw [hstar, one_mul]
    _ = star (quarticChar p a x) * (quarticChar p a x * quarticChar p a x⁻¹) := by ring
    _ = star (quarticChar p a x) := by rw [hprod, mul_one]

private theorem exists_non_mth_power_zmod {p m : ℕ} [Fact p.Prime]
    (hm1 : 1 ≤ m) (hmlt : m < p - 1) :
    ∃ c : ZMod p, c ≠ 0 ∧ c ^ m ≠ 1 := by
  let P : Polynomial (ZMod p) := Polynomial.X ^ m - 1
  have hm0 : m ≠ 0 := by omega
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : Polynomial (ZMod p) => f.coeff m) h0
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ↓reduceIte,
      Polynomial.coeff_one, hm0, sub_zero, Polynomial.coeff_zero] at hc
    exact one_ne_zero hc
  have hdeg : P.natDegree ≤ m := by
    calc P.natDegree
        ≤ max (Polynomial.X ^ m : Polynomial (ZMod p)).natDegree
            (1 : Polynomial (ZMod p)).natDegree := Polynomial.natDegree_sub_le _ _
      _ = m := by simp
  let R : Finset (ZMod p) := P.roots.toFinset
  let U : Finset (ZMod p) := (univ : Finset (ZMod p)).erase 0
  have hR_card : R.card ≤ m :=
    (Multiset.toFinset_card_le P.roots).trans ((Polynomial.card_roots' P).trans hdeg)
  have hU_card : U.card = p - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  have hnot_sub : ¬ (U ⊆ R) := fun hsub => by
    have := card_le_card hsub; omega
  obtain ⟨c, hcU, hcR⟩ := not_subset.mp hnot_sub
  refine ⟨c, (mem_erase.mp hcU).1, fun hcm => hcR ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
  change Polynomial.eval c (Polynomial.X ^ m - 1) = 0
  simp [hcm]

private theorem sum_pow_zmod_eq_zero {p m : ℕ} [Fact p.Prime]
    (hm1 : 1 ≤ m) (hmlt : m < p - 1) :
    (∑ x : ZMod p, x ^ m) = 0 := by
  obtain ⟨c, hc0, hcm⟩ := exists_non_mth_power_zmod hm1 hmlt
  have hbij : (∑ x : ZMod p, (c * x) ^ m) = ∑ x : ZMod p, x ^ m :=
    Fintype.sum_equiv (Equiv.mulLeft₀ c hc0) _ _ (fun _ => rfl)
  have hpull : (∑ x : ZMod p, (c * x) ^ m) = c ^ m * (∑ x : ZMod p, x ^ m) := by
    simp only [mul_pow, ← mul_sum]
  have hzero : (c ^ m - 1) * (∑ x : ZMod p, x ^ m) = 0 := by
    linear_combination hpull.symm.trans hbij
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hcm)

private theorem sum_quarticChar_and_quadraticChar_eq_zero {p : ℕ} [Fact p.Prime]
    (hp4 : p % 4 = 1) {a : GaussianInt}
    (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : 2 ∣ a.im) :
    (∑ x : ZMod p, quarticChar p a x) = 0 ∧
      (∑ x : ZMod p, (quadraticChar (ZMod p) x : GaussianInt)) = 0 := by
  have hp2 : p ≠ 2 := by omega
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' (F := ZMod p) hchar
  let c : ZMod p := u
  have hc0 : c ≠ 0 := u.ne_zero
  have hsign_c : quadraticChar (ZMod p) c = -1 := hu
  have hchi_sq : (quarticChar p a c) ^ 2 = -1 := by
    rw [quarticChar_sq_eq_quadraticChar hp4 ha_norm ha_even, hsign_c]; rfl
  have hchi_i : quarticChar p a c = ⟨0, 1⟩ ∨ quarticChar p a c = ⟨0, -1⟩ := by
    rcases quarticChar_isFourthUnit (a := a) hc0 with h1 | hm1 | hi | hmi
    · exact ((by decide : (1 : GaussianInt) ^ 2 ≠ -1) (h1 ▸ hchi_sq)).elim
    · exact ((by decide : (-1 : GaussianInt) ^ 2 ≠ -1) (hm1 ▸ hchi_sq)).elim
    · exact Or.inl hi
    · exact Or.inr hmi
  let S1 := ∑ x : ZMod p, quarticChar p a x
  have hS1_eq : quarticChar p a c * S1 = S1 := by
    dsimp [S1]; rw [mul_sum]
    simp_rw [← quarticChar_mul hp4 ha_norm ha_even]
    exact Fintype.sum_equiv (Equiv.mulLeft₀ c hc0) _ _ (fun _ => rfl)
  have hS1 : S1 = 0 := by
    have hkill : (quarticChar p a c - 1) * S1 = 0 := by linear_combination hS1_eq
    rcases hchi_i with hi | hmi
    · rw [hi] at hkill
      have hre : ((0 : ℤ) - 1) * S1.re + (-1) * ((1 : ℤ) - 0) * S1.im = 0 :=
        congrArg Zsqrtd.re hkill
      have him : ((0 : ℤ) - 1) * S1.im + ((1 : ℤ) - 0) * S1.re = 0 :=
        congrArg Zsqrtd.im hkill
      exact Zsqrtd.ext (show S1.re = 0 by linarith) (show S1.im = 0 by linarith)
    · rw [hmi] at hkill
      have hre : ((0 : ℤ) - 1) * S1.re + (-1) * ((-1 : ℤ) - 0) * S1.im = 0 :=
        congrArg Zsqrtd.re hkill
      have him : ((0 : ℤ) - 1) * S1.im + ((-1 : ℤ) - 0) * S1.re = 0 :=
        congrArg Zsqrtd.im hkill
      exact Zsqrtd.ext (show S1.re = 0 by linarith) (show S1.im = 0 by linarith)
  have hS2 : (∑ x : ZMod p, (quadraticChar (ZMod p) x : GaussianInt)) = 0 := by
    rw [← Int.cast_sum, quadraticChar_sum_zero hchar, Int.cast_zero]
  exact ⟨hS1, hS2⟩

/-- Finite additive group convolution algebra on `ZMod p → R`, used to evaluate fourth powers and
`q`-Frobenius powers of quartic Gauss/Jacobi elements without cyclotomic extensions. -/
@[ext]
structure QuarticConvAlg (p : ℕ) (R : Type) where
  /-- Coefficient function on `ZMod p`. -/
  coeff : ZMod p → R

namespace QuarticConvAlg

variable {p : ℕ} {R S : Type} [CommRing R] [CommRing S]

instance : Zero (QuarticConvAlg p R) := ⟨⟨fun _ => 0⟩⟩
instance : One (QuarticConvAlg p R) := ⟨⟨fun z => if z = 0 then 1 else 0⟩⟩
instance : Add (QuarticConvAlg p R) := ⟨fun f g => ⟨fun z => f.coeff z + g.coeff z⟩⟩
instance : Neg (QuarticConvAlg p R) := ⟨fun f => ⟨fun z => -f.coeff z⟩⟩
instance [NeZero p] : Mul (QuarticConvAlg p R) :=
  ⟨fun f g => ⟨fun z => ∑ x : ZMod p, f.coeff x * g.coeff (z - x)⟩⟩

instance [NeZero p] : CommRing (QuarticConvAlg p R) :=
  CommRing.ofMinimalAxioms
    (fun f g h => by ext z; exact add_assoc (f.coeff z) (g.coeff z) (h.coeff z))
    (fun f => by ext z; exact zero_add (f.coeff z))
    (fun f => by ext z; exact neg_add_cancel (f.coeff z))
    (fun f g h => by
      ext z
      change (∑ x : ZMod p, (∑ u : ZMod p, f.coeff u * g.coeff (x - u)) * h.coeff (z - x)) =
        ∑ u : ZMod p, f.coeff u * (∑ y : ZMod p, g.coeff y * h.coeff (z - u - y))
      simp_rw [sum_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      refine Fintype.sum_equiv (Equiv.subRight u) _ _ fun x => ?_
      change _ = f.coeff u * (g.coeff (x - u) * h.coeff (z - u - (x - u)))
      rw [show z - u - (x - u) = z - x by ring]; ring)
    (fun f g => by
      ext z
      change (∑ x : ZMod p, f.coeff x * g.coeff (z - x)) =
        ∑ y : ZMod p, g.coeff y * f.coeff (z - y)
      refine Fintype.sum_equiv (Equiv.subLeft z) _ _ fun x => ?_
      change _ = g.coeff (z - x) * f.coeff (z - (z - x))
      rw [show z - (z - x) = x by ring, mul_comm])
    (fun f => by
      ext z
      change (∑ x : ZMod p, (if x = 0 then (1 : R) else 0) * f.coeff (z - x)) = f.coeff z
      rw [sum_eq_single 0 (fun b _ hb => by simp [hb]) (fun h => (h (mem_univ 0)).elim)]
      simp)
    (fun f g h => by
      ext z
      change (∑ x : ZMod p, f.coeff x * (g.coeff (z - x) + h.coeff (z - x))) =
        (∑ x : ZMod p, f.coeff x * g.coeff (z - x)) +
          (∑ x : ZMod p, f.coeff x * h.coeff (z - x))
      simp_rw [mul_add]; exact sum_add_distrib)

@[simp] theorem zero_coeff (z : ZMod p) : (0 : QuarticConvAlg p R).coeff z = 0 := rfl
@[simp] theorem one_coeff (z : ZMod p) :
    (1 : QuarticConvAlg p R).coeff z = if z = 0 then 1 else 0 := rfl
@[simp] theorem add_coeff (f g : QuarticConvAlg p R) (z : ZMod p) :
    (f + g).coeff z = f.coeff z + g.coeff z := rfl
@[simp] theorem neg_coeff (f : QuarticConvAlg p R) (z : ZMod p) : (-f).coeff z = -f.coeff z := rfl
@[simp] theorem sub_coeff [NeZero p] (f g : QuarticConvAlg p R) (z : ZMod p) :
    (f - g).coeff z = f.coeff z - g.coeff z := by
  change f.coeff z + -g.coeff z = f.coeff z - g.coeff z; ring
@[simp] theorem mul_coeff [NeZero p] (f g : QuarticConvAlg p R) (z : ZMod p) :
    (f * g).coeff z = ∑ x : ZMod p, f.coeff x * g.coeff (z - x) := rfl

/-- Scalar embedding `R →+* QuarticConvAlg p R` supported at `0 : ZMod p`. -/
def scalar [NeZero p] : R →+* QuarticConvAlg p R where
  toFun r := ⟨fun z => if z = 0 then r else 0⟩
  map_one' := rfl
  map_zero' := by ext z; change (if z = 0 then (0 : R) else 0) = 0; simp
  map_add' r s := by
    ext z
    change (if z = 0 then r + s else 0) = (if z = 0 then r else 0) + (if z = 0 then s else 0)
    by_cases hz : z = 0 <;> simp [hz]
  map_mul' r s := by
    ext z
    change (if z = 0 then r * s else 0) =
      ∑ x : ZMod p, (if x = 0 then r else 0) * (if z - x = 0 then s else 0)
    rw [sum_eq_single 0 (fun b _ hb => by simp [hb]) (fun h => (h (mem_univ 0)).elim)]
    by_cases hz : z = 0 <;> simp [hz]

@[simp]
theorem scalar_coeff [NeZero p] (r : R) (z : ZMod p) :
    (scalar r).coeff z = if z = 0 then r else 0 := rfl

theorem scalar_mul_coeff [NeZero p] (r : R) (f : QuarticConvAlg p R) (z : ZMod p) :
    (scalar r * f).coeff z = r * f.coeff z := by
  change (∑ x : ZMod p, (if x = 0 then r else 0) * f.coeff (z - x)) = r * f.coeff z
  rw [sum_eq_single 0 (fun b _ hb => by simp [hb]) (fun h => (h (mem_univ 0)).elim)]
  simp

/-- Delta-function basis element at `x : ZMod p`. -/
def basis (x : ZMod p) : QuarticConvAlg p R :=
  ⟨fun z => if z = x then 1 else 0⟩

theorem basis_mul [NeZero p] (x y : ZMod p) :
    (basis x : QuarticConvAlg p R) * basis y = basis (x + y) := by
  ext z
  change (∑ u : ZMod p, (if u = x then (1 : R) else 0) * (if z - u = y then 1 else 0)) =
    if z = x + y then 1 else 0
  rw [sum_eq_single x (fun u _ hu => by simp [hu]) (fun h => (h (mem_univ x)).elim)]
  simp only [↓reduceIte, one_mul]
  by_cases h : z - x = y
  · have hz : z = x + y := by linear_combination h
    simp [hz]
  · have hz : z ≠ x + y := fun he => h (by linear_combination he)
    simp [h, hz]

theorem basis_pow [NeZero p] (x : ZMod p) (n : ℕ) :
    (basis x : QuarticConvAlg p R) ^ n = basis ((n : ZMod p) * x) := by
  induction n with
  | zero => rw [pow_zero]; ext z; simp [basis]
  | succ m ih => rw [pow_succ, ih, basis_mul, Nat.cast_succ]; congr 1; ring

theorem eq_sum_scalar_basis [NeZero p] (f : QuarticConvAlg p R) :
    f = ∑ x : ZMod p, scalar (f.coeff x) * basis x := by
  ext z
  have hcoeff (F : ZMod p → QuarticConvAlg p R) :
      (∑ x : ZMod p, F x).coeff z = ∑ x : ZMod p, (F x).coeff z := by
    let evZ : QuarticConvAlg p R →+ R :=
      { toFun := fun g => g.coeff z, map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact map_sum evZ F univ
  rw [hcoeff]
  simp_rw [scalar_mul_coeff]
  change f.coeff z = ∑ x : ZMod p, f.coeff x * (if z = x then 1 else 0)
  rw [sum_eq_single z (fun x _ hx => by simp [hx.symm]) (fun h => (h (mem_univ z)).elim)]
  simp

/-- Coefficientwise ring homomorphism induced by `φ : R →+* S`. -/
def map [NeZero p] (φ : R →+* S) : QuarticConvAlg p R →+* QuarticConvAlg p S where
  toFun f := ⟨fun z => φ (f.coeff z)⟩
  map_one' := by
    ext z
    change φ (if z = 0 then 1 else 0) = if z = 0 then 1 else 0
    by_cases hz : z = 0 <;> simp [hz]
  map_zero' := by ext z; exact map_zero φ
  map_add' f g := by ext z; exact map_add φ _ _
  map_mul' f g := by
    ext z
    change φ (∑ x : ZMod p, f.coeff x * g.coeff (z - x)) =
      ∑ x : ZMod p, φ (f.coeff x) * φ (g.coeff (z - x))
    simp [map_sum, map_mul]

instance instCharP [NeZero p] (q : ℕ) [CharP R q] : CharP (QuarticConvAlg p R) q := by
  refine ⟨fun n => ?_⟩
  rw [← map_natCast (scalar (p := p) (R := R)) n]
  constructor
  · intro h0
    have hc : (n : R) = 0 := by
      have h := congrFun (congrArg QuarticConvAlg.coeff h0) 0
      simp only [scalar_coeff, zero_coeff, ↓reduceIte] at h
      exact h
    exact (CharP.cast_eq_zero_iff R q n).mp hc
  · intro hdvd
    rw [(CharP.cast_eq_zero_iff R q n).mpr hdvd, map_zero]

end QuarticConvAlg

section GaussJacobiEngine

variable {p : ℕ} [Fact p.Prime]

private def g1Elem (p : ℕ) [Fact p.Prime] (a : GaussianInt) : QuarticConvAlg p GaussianInt :=
  ⟨fun x => quarticChar p a x⟩

private def gBarElem (p : ℕ) [Fact p.Prime] (a : GaussianInt) : QuarticConvAlg p GaussianInt :=
  ⟨fun x => star (quarticChar p a x)⟩

private def g2Elem (p : ℕ) [Fact p.Prime] : QuarticConvAlg p GaussianInt :=
  ⟨fun x => (quadraticChar (ZMod p) x : GaussianInt)⟩

private def unifElem (p : ℕ) : QuarticConvAlg p GaussianInt :=
  ⟨fun _ => 1⟩

private theorem unif_mul_g1 (hp4 : p % 4 = 1) {a : GaussianInt}
    (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : 2 ∣ a.im) :
    unifElem p * g1Elem p a = 0 := by
  apply QuarticConvAlg.ext; funext z
  simp only [QuarticConvAlg.mul_coeff, QuarticConvAlg.zero_coeff, unifElem, g1Elem, one_mul]
  have hbij : (∑ x : ZMod p, quarticChar p a (z - x)) = ∑ y : ZMod p, quarticChar p a y :=
    Fintype.sum_equiv (Equiv.subLeft z) _ _ (fun _ => rfl)
  rw [hbij, (sum_quarticChar_and_quadraticChar_eq_zero hp4 ha_norm ha_even).1]

private theorem g1_sq_eq (hp4 : p % 4 = 1) {a : GaussianInt}
    (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : 2 ∣ a.im) :
    g1Elem p a * g1Elem p a = QuarticConvAlg.scalar (jacobi4Sum p a) * g2Elem p := by
  apply QuarticConvAlg.ext; funext z
  rw [QuarticConvAlg.scalar_mul_coeff, QuarticConvAlg.mul_coeff]
  dsimp only [g1Elem, g2Elem]
  by_cases hz : z = 0
  · subst hz
    rw [quadraticChar_zero, Int.cast_zero, mul_zero]
    have hrew : (∑ x : ZMod p, quarticChar p a x * quarticChar p a (0 - x)) =
        quarticChar p a (-1) *
          (∑ x : ZMod p, (quadraticChar (ZMod p) x : GaussianInt)) := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [show (0 : ZMod p) - x = (-1) * x by ring, quarticChar_mul hp4 ha_norm ha_even,
        ← quarticChar_sq_eq_quadraticChar hp4 ha_norm ha_even]
      ring
    rw [hrew, (sum_quarticChar_and_quadraticChar_eq_zero hp4 ha_norm ha_even).2, mul_zero]
  · have hbij : (∑ x : ZMod p, quarticChar p a x * quarticChar p a (z - x)) =
        ∑ u : ZMod p, quarticChar p a (z * u) * quarticChar p a (z - z * u) :=
      (Fintype.sum_equiv (Equiv.mulLeft₀ z hz) _ _ (fun _ => rfl)).symm
    rw [hbij]
    have hpull : (∑ u : ZMod p, quarticChar p a (z * u) * quarticChar p a (z - z * u)) =
        (quarticChar p a z) ^ 2 * jacobi4Sum p a := by
      unfold jacobi4Sum; rw [mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [show z - z * u = z * (1 - u) by ring, quarticChar_mul hp4 ha_norm ha_even,
        quarticChar_mul hp4 ha_norm ha_even]
      ring
    rw [hpull, quarticChar_sq_eq_quadraticChar hp4 ha_norm ha_even, mul_comm]

private theorem inv_sub_one_sum_eq {f : ZMod p → GaussianInt}
    (hsum0 : (∑ x : ZMod p, f x) = 0) :
    (∑ u : ZMod p, if u = 0 then (0 : GaussianInt) else f (u⁻¹ - 1)) = -f (-1) := by
  let U0 := (univ : Finset (ZMod p)).erase 0
  let Um1 := (univ : Finset (ZMod p)).erase (-1)
  have h1 : (∑ u : ZMod p, if u = 0 then (0 : GaussianInt) else f (u⁻¹ - 1)) =
      ∑ u ∈ U0, f (u⁻¹ - 1) := by
    rw [← Finset.sum_erase_add univ _ (mem_univ (0 : ZMod p))]
    simp only [↓reduceIte, add_zero]
    exact Finset.sum_congr rfl fun u hu => by simp [(mem_erase.mp hu).1]
  have hbij : (∑ u ∈ U0, f (u⁻¹ - 1)) = ∑ v ∈ Um1, f v := by
    refine Finset.sum_bij (s := U0) (t := Um1) (f := fun u => f (u⁻¹ - 1)) (g := f)
      (fun u _ => u⁻¹ - 1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro u hu
      rw [mem_erase] at hu ⊢
      exact ⟨fun h => inv_ne_zero hu.1 (by linear_combination h), mem_univ _⟩
    · intro u₁ _ u₂ _ heq
      exact inv_injective (by linear_combination heq)
    · intro v hv
      have hv1 : v + 1 ≠ 0 := fun h => (mem_erase.mp hv).1 (by linear_combination h)
      exact ⟨(v + 1)⁻¹, mem_erase.mpr ⟨inv_ne_zero hv1, mem_univ _⟩, by rw [inv_inv]; ring⟩
  have h2 : (∑ v ∈ Um1, f v) + f (-1) = 0 := by
    rw [sum_erase_add univ _ (mem_univ (-1 : ZMod p))]; exact hsum0
  rw [h1, hbij]; linear_combination h2

private theorem quadraticChar_neg_one_of_mod_four (hp4 : p % 4 = 1) :
    quadraticChar (ZMod p) (-1 : ZMod p) = 1 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; omega
  rw [quadraticChar_neg_one hchar, ZMod.card, ZMod.χ₄_nat_one_mod_four hp4]

private theorem g2_sq_eq (hp4 : p % 4 = 1) {a : GaussianInt}
    (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : 2 ∣ a.im) :
    g2Elem p * g2Elem p = QuarticConvAlg.scalar (p : GaussianInt) - unifElem p := by
  have hm1 : quadraticChar (ZMod p) (-1 : ZMod p) = 1 := quadraticChar_neg_one_of_mod_four hp4
  apply QuarticConvAlg.ext; funext z
  simp only [QuarticConvAlg.mul_coeff, QuarticConvAlg.sub_coeff,
    QuarticConvAlg.scalar_coeff, g2Elem, unifElem]
  by_cases hz : z = 0
  · subst hz; simp only [↓reduceIte]
    have hrew : (∑ x : ZMod p, (quadraticChar (ZMod p) x : GaussianInt) *
          (quadraticChar (ZMod p) (0 - x) : GaussianInt)) =
        ∑ x : ZMod p, if x = 0 then (0 : GaussianInt) else 1 := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x = 0
      · simp [hx]
      · simp only [hx, ↓reduceIte]
        rw [show (0 : ZMod p) - x = (-1) * x by ring, map_mul, hm1, one_mul,
          ← Int.cast_mul, ← sq, quadraticChar_sq_one hx, Int.cast_one]
    rw [hrew, ← sum_erase_add univ _ (mem_univ (0 : ZMod p))]
    simp only [↓reduceIte, add_zero]
    have hcon : (∑ x ∈ univ.erase (0 : ZMod p), if x = 0 then (0 : GaussianInt) else 1) =
        ∑ _x ∈ univ.erase (0 : ZMod p), (1 : GaussianInt) :=
      sum_congr rfl fun x hx => by simp [(mem_erase.mp hx).1]
    rw [hcon, sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, nsmul_eq_mul,
      mul_one, Nat.cast_sub (Fact.out : p.Prime).pos, Nat.cast_one]
  · simp only [hz, ↓reduceIte, zero_sub]
    have hbij : (∑ x : ZMod p, (quadraticChar (ZMod p) x : GaussianInt) *
          (quadraticChar (ZMod p) (z - x) : GaussianInt)) =
        ∑ u : ZMod p, (quadraticChar (ZMod p) (z * u) : GaussianInt) *
          (quadraticChar (ZMod p) (z - z * u) : GaussianInt) :=
      (Fintype.sum_equiv (Equiv.mulLeft₀ z hz) _ _ (fun _ => rfl)).symm
    rw [hbij]
    have hsq1 : (quadraticChar (ZMod p) z : GaussianInt) *
        (quadraticChar (ZMod p) z : GaussianInt) = 1 := by
      rw [← Int.cast_mul, ← sq, quadraticChar_sq_one hz, Int.cast_one]
    have hrew : (∑ u : ZMod p, (quadraticChar (ZMod p) (z * u) : GaussianInt) *
          (quadraticChar (ZMod p) (z - z * u) : GaussianInt)) =
        ∑ u : ZMod p, if u = 0 then (0 : GaussianInt) else
          (quadraticChar (ZMod p) (u⁻¹ - 1) : GaussianInt) := by
      refine sum_congr rfl fun u _ => ?_
      by_cases hu : u = 0
      · simp [hu]
      · simp only [hu, ↓reduceIte]
        rw [show z - z * u = z * (1 - u) by ring, map_mul, map_mul, Int.cast_mul, Int.cast_mul]
        have hu_inv : (quadraticChar (ZMod p) u : GaussianInt) =
            (quadraticChar (ZMod p) u⁻¹ : GaussianInt) := by
          have hmul1 : quadraticChar (ZMod p) u * quadraticChar (ZMod p) u⁻¹ = 1 := by
            rw [← map_mul, mul_inv_cancel₀ hu, map_one]
          have hsq_inv : quadraticChar (ZMod p) u⁻¹ ^ 2 = 1 :=
            quadraticChar_sq_one (inv_ne_zero hu)
          congr 1
          calc quadraticChar (ZMod p) u
              = (quadraticChar (ZMod p) u * quadraticChar (ZMod p) u⁻¹) *
                  quadraticChar (ZMod p) u⁻¹ := by
                rw [mul_assoc, ← sq, hsq_inv, mul_one]
            _ = quadraticChar (ZMod p) u⁻¹ := by rw [hmul1, one_mul]
        have hstep : ((quadraticChar (ZMod p) z : GaussianInt) *
              (quadraticChar (ZMod p) u : GaussianInt)) *
            ((quadraticChar (ZMod p) z : GaussianInt) *
              (quadraticChar (ZMod p) (1 - u) : GaussianInt)) =
            ((quadraticChar (ZMod p) z : GaussianInt) *
              (quadraticChar (ZMod p) z : GaussianInt)) *
              ((quadraticChar (ZMod p) u : GaussianInt) *
                (quadraticChar (ZMod p) (1 - u) : GaussianInt)) := by ring
        rw [hstep, hsq1, one_mul, hu_inv, ← Int.cast_mul, ← map_mul,
          show u⁻¹ * (1 - u) = u⁻¹ - 1 by rw [mul_sub, mul_one, inv_mul_cancel₀ hu]]
    rw [hrew, inv_sub_one_sum_eq (sum_quarticChar_and_quadraticChar_eq_zero hp4 ha_norm ha_even).2,
      hm1, Int.cast_one]

private theorem g1_mul_gBar_eq (hp4 : p % 4 = 1) {a : GaussianInt}
    (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : 2 ∣ a.im) :
    g1Elem p a * gBarElem p a =
      QuarticConvAlg.scalar (star (quarticChar p a (-1))) *
        (QuarticConvAlg.scalar (p : GaussianInt) - unifElem p) := by
  apply QuarticConvAlg.ext; funext z
  rw [QuarticConvAlg.scalar_mul_coeff]
  simp only [QuarticConvAlg.mul_coeff, QuarticConvAlg.sub_coeff,
    QuarticConvAlg.scalar_coeff, g1Elem, gBarElem, unifElem]
  by_cases hz : z = 0
  · subst hz; simp only [↓reduceIte]
    have hrew : (∑ x : ZMod p, quarticChar p a x * star (quarticChar p a (0 - x))) =
        star (quarticChar p a (-1)) *
          (∑ x : ZMod p, if x = 0 then (0 : GaussianInt) else 1) := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x = 0
      · simp [quarticChar, hx]
      · simp only [hx, ↓reduceIte]
        rw [show (0 : ZMod p) - x = (-1) * x by ring,
          quarticChar_mul hp4 ha_norm ha_even, star_mul,
          show quarticChar p a x * (star (quarticChar p a x) * star (quarticChar p a (-1))) =
            star (quarticChar p a (-1)) * (quarticChar p a x * star (quarticChar p a x)) by ring,
          isFourthUnit_mul_star (quarticChar_isFourthUnit hx)]
    rw [hrew, ← sum_erase_add univ _ (mem_univ (0 : ZMod p))]
    simp only [↓reduceIte, add_zero]
    have hcon : (∑ x ∈ univ.erase (0 : ZMod p), if x = 0 then (0 : GaussianInt) else 1) =
        ∑ _x ∈ univ.erase (0 : ZMod p), (1 : GaussianInt) :=
      sum_congr rfl fun x hx => by simp [(mem_erase.mp hx).1]
    rw [hcon, sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, nsmul_eq_mul,
      mul_one, Nat.cast_sub (Fact.out : p.Prime).pos, Nat.cast_one]
  · simp only [hz, ↓reduceIte, zero_sub, mul_neg, mul_one]
    have hbij : (∑ x : ZMod p, quarticChar p a x * star (quarticChar p a (z - x))) =
        ∑ u : ZMod p, quarticChar p a (z * u) * star (quarticChar p a (z - z * u)) :=
      (Fintype.sum_equiv (Equiv.mulLeft₀ z hz) _ _ (fun _ => rfl)).symm
    rw [hbij]
    have hz1 : quarticChar p a z * star (quarticChar p a z) = 1 :=
      isFourthUnit_mul_star (quarticChar_isFourthUnit hz)
    have hrew : (∑ u : ZMod p, quarticChar p a (z * u) * star (quarticChar p a (z - z * u))) =
        ∑ u : ZMod p, if u = 0 then (0 : GaussianInt) else star (quarticChar p a (u⁻¹ - 1)) := by
      refine sum_congr rfl fun u _ => ?_
      by_cases hu : u = 0
      · simp [quarticChar, hu]
      · simp only [hu, ↓reduceIte]
        rw [show z - z * u = z * (1 - u) by ring,
          quarticChar_mul hp4 ha_norm ha_even, quarticChar_mul hp4 ha_norm ha_even, star_mul,
          show (quarticChar p a z * quarticChar p a u) *
              (star (quarticChar p a (1 - u)) * star (quarticChar p a z)) =
            (quarticChar p a z * star (quarticChar p a z)) *
              (quarticChar p a u * star (quarticChar p a (1 - u))) by ring,
          hz1, one_mul]
        have hu_inv : quarticChar p a u = star (quarticChar p a u⁻¹) := by
          simpa using congrArg star (quarticChar_inv_eq_star hp4 ha_norm ha_even hu).symm
        rw [hu_inv, mul_comm (star (quarticChar p a u⁻¹)), ← star_mul,
          ← quarticChar_mul hp4 ha_norm ha_even,
          show u⁻¹ * (1 - u) = u⁻¹ - 1 by rw [mul_sub, mul_one, inv_mul_cancel₀ hu]]
    have hsum_star : (∑ x : ZMod p, star (quarticChar p a x)) = 0 := by
      have hc := congrArg (starRingEnd GaussianInt)
        (sum_quarticChar_and_quadraticChar_eq_zero hp4 ha_norm ha_even).1
      simpa only [map_sum, map_zero, starRingEnd_apply] using hc
    rw [hrew, inv_sub_one_sum_eq hsum_star]

private theorem mul_star_eq_norm_cast (w : GaussianInt) :
    w * star w = ((w.re ^ 2 + w.im ^ 2 : ℤ) : GaussianInt) := by
  apply Zsqrtd.ext
  · change w.re * w.re + (-1) * w.im * (-w.im) = w.re ^ 2 + w.im ^ 2; ring
  · change w.re * (-w.im) + w.im * w.re = 0; ring

private theorem split_dvd_of_evalMod_zero {q : ℕ} [Fact q.Prime] {t : ZMod q} (hne : t ≠ -t)
    {z : GaussianInt} (hz : z.evalMod t = 0) (ho : z.evalMod (-t) = 0) :
    (q : GaussianInt) ∣ z := by
  unfold evalMod at hz ho
  have hi : (z.im : ZMod q) = 0 :=
    (mul_eq_zero.mp (show (t - -t) * z.im = 0 by linear_combination hz - ho)).resolve_left
      (sub_ne_zero.mpr hne)
  have hr : (z.re : ZMod q) = 0 := by simpa only [hi, mul_zero, add_zero] using hz
  obtain ⟨x, hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hr
  obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hi
  refine ⟨⟨x, y⟩, ?_⟩
  apply Zsqrtd.ext <;> simp [hx, hy]

private theorem jacobi4Sum_norm_eq_p (hp4 : p % 4 = 1) {a : GaussianInt}
    (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : 2 ∣ a.im) :
    jacobi4Sum p a * star (jacobi4Sum p a) = (p : GaussianInt) ∧
      (jacobi4Sum p a).re ^ 2 + (jacobi4Sum p a).im ^ 2 = p := by
  have hp5 : 5 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  let J := jacobi4Sum p a
  have hBar_map : gBarElem p a = QuarticConvAlg.map (starRingEnd GaussianInt) (g1Elem p a) := rfl
  have hg2_map : QuarticConvAlg.map (starRingEnd GaussianInt) (g2Elem p) = g2Elem p := by
    apply QuarticConvAlg.ext; funext z
    change star (quadraticChar (ZMod p) z : GaussianInt) = (quadraticChar (ZMod p) z : GaussianInt)
    exact Zsqrtd.ext (by simp) (by simp)
  have hgBar_sq : gBarElem p a * gBarElem p a = QuarticConvAlg.scalar (star J) * g2Elem p := by
    rw [hBar_map, ← map_mul, g1_sq_eq hp4 ha_norm ha_even, map_mul, hg2_map]
    congr 1; apply QuarticConvAlg.ext; funext z
    change star (if z = 0 then J else 0) = if z = 0 then star J else 0
    by_cases hz : z = 0 <;> simp [hz]
  have hway1 : ((g1Elem p a * g1Elem p a) * (gBarElem p a * gBarElem p a)).coeff 0 =
      (J * star J) * ((p : GaussianInt) - 1) := by
    rw [g1_sq_eq hp4 ha_norm ha_even, hgBar_sq,
      show (QuarticConvAlg.scalar J * g2Elem p) * (QuarticConvAlg.scalar (star J) * g2Elem p) =
        QuarticConvAlg.scalar (J * star J) * (g2Elem p * g2Elem p) by rw [map_mul]; ring,
      g2_sq_eq hp4 ha_norm ha_even, QuarticConvAlg.scalar_mul_coeff]
    simp only [QuarticConvAlg.sub_coeff, QuarticConvAlg.scalar_coeff, unifElem, ↓reduceIte]
  have hcm1_pm : quarticChar p a (-1) = 1 ∨ quarticChar p a (-1) = -1 := by
    have hm1_sign : quadraticChar (ZMod p) (-1 : ZMod p) = 1 :=
      quadraticChar_neg_one_of_mod_four hp4
    have hsq1 : (quarticChar p a (-1)) ^ 2 = 1 := by
      rw [quarticChar_sq_eq_quadraticChar hp4 ha_norm ha_even, hm1_sign]; rfl
    rcases quarticChar_isFourthUnit (a := a) (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod p) ≠ 0))
      with h1 | hm1 | hi | hmi
    · exact Or.inl h1
    · exact Or.inr hm1
    · exact ((by decide : (⟨0, 1⟩ : GaussianInt) ^ 2 ≠ 1) (hi ▸ hsq1)).elim
    · exact ((by decide : (⟨0, -1⟩ : GaussianInt) ^ 2 ≠ 1) (hmi ▸ hsq1)).elim
  have hcm1_star_sq : star (quarticChar p a (-1)) * star (quarticChar p a (-1)) = 1 := by
    rcases hcm1_pm with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> decide
  have hunif_sq : unifElem p * unifElem p = QuarticConvAlg.scalar (p : GaussianInt) * unifElem p :=
    by
      apply QuarticConvAlg.ext; funext z
      rw [QuarticConvAlg.scalar_mul_coeff, QuarticConvAlg.mul_coeff]
      simp [unifElem, ZMod.card]
  have hway2 : ((g1Elem p a * gBarElem p a) * (g1Elem p a * gBarElem p a)).coeff 0 =
      (p : GaussianInt) * ((p : GaussianInt) - 1) := by
    rw [g1_mul_gBar_eq hp4 ha_norm ha_even]
    have hring : (QuarticConvAlg.scalar (star (quarticChar p a (-1))) *
          (QuarticConvAlg.scalar (p : GaussianInt) - unifElem p)) *
        (QuarticConvAlg.scalar (star (quarticChar p a (-1))) *
          (QuarticConvAlg.scalar (p : GaussianInt) - unifElem p)) =
        QuarticConvAlg.scalar (star (quarticChar p a (-1)) * star (quarticChar p a (-1))) *
          ((QuarticConvAlg.scalar (p : GaussianInt) - unifElem p) *
            (QuarticConvAlg.scalar (p : GaussianInt) - unifElem p)) := by
      rw [map_mul]; ring
    rw [hring, hcm1_star_sq, map_one, one_mul]
    have hsub_sq : (QuarticConvAlg.scalar (p : GaussianInt) - unifElem p) *
          (QuarticConvAlg.scalar (p : GaussianInt) - unifElem p) =
        QuarticConvAlg.scalar (p : GaussianInt) *
          (QuarticConvAlg.scalar (p : GaussianInt) - unifElem p) := by
      calc (QuarticConvAlg.scalar (p : GaussianInt) - unifElem p) *
            (QuarticConvAlg.scalar (p : GaussianInt) - unifElem p)
          = QuarticConvAlg.scalar (p : GaussianInt) * QuarticConvAlg.scalar (p : GaussianInt) -
              2 * QuarticConvAlg.scalar (p : GaussianInt) * unifElem p +
              unifElem p * unifElem p := by ring
        _ = _ := by rw [hunif_sq]; ring
    rw [hsub_sq, QuarticConvAlg.scalar_mul_coeff]
    simp only [QuarticConvAlg.sub_coeff, QuarticConvAlg.scalar_coeff, unifElem, ↓reduceIte]
  have heq : (J * star J) * ((p : GaussianInt) - 1) =
      (p : GaussianInt) * ((p : GaussianInt) - 1) := by
    rw [← hway1, ← hway2]; congr 1; ring
  have hnorm_re : (J.re ^ 2 + J.im ^ 2) * ((p : ℤ) - 1) = (p : ℤ) * ((p : ℤ) - 1) := by
    have heq_cast : ((((J.re ^ 2 + J.im ^ 2) * ((p : ℤ) - 1) : ℤ)) : GaussianInt) =
        (((p : ℤ) * ((p : ℤ) - 1) : ℤ) : GaussianInt) := by
      rw [mul_star_eq_norm_cast J] at heq; push_cast at heq ⊢; exact heq
    exact congrArg Zsqrtd.re heq_cast
  have hnorm : J.re ^ 2 + J.im ^ 2 = p :=
    mul_right_cancel₀ (by omega : (p : ℤ) - 1 ≠ 0) hnorm_re
  exact ⟨by rw [mul_star_eq_norm_cast J, hnorm, Int.cast_natCast], hnorm⟩

private theorem jacobi4Sum_evalMod_zero (hp4 : p % 4 = 1) {a : GaussianInt}
    (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : 2 ∣ a.im) :
    (jacobi4Sum p a).evalMod (a.splitRoot p) = 0 := by
  have hp5 : 5 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have htp := (splitRoot_spec_of_even_im hp4 ha_norm ha_even).1
  rw [← liftMod_apply htp]; unfold jacobi4Sum; rw [map_sum]
  let k := (p - 1) / 4
  have h1 : (∑ x : ZMod p, liftMod htp (quarticChar p a x * quarticChar p a (1 - x))) =
      ∑ x : ZMod p, x ^ k * (1 - x) ^ k :=
    sum_congr rfl fun x _ => by
      rw [map_mul, liftMod_quarticChar hp4 ha_norm ha_even, liftMod_quarticChar hp4 ha_norm ha_even]
  rw [h1]
  have hbin : (∑ x : ZMod p, x ^ k * (1 - x) ^ k) =
      ∑ j ∈ range (k + 1), ((-1 : ZMod p) ^ j * (k.choose j : ZMod p)) *
        (∑ x : ZMod p, x ^ (k + j)) := by
    calc (∑ x : ZMod p, x ^ k * (1 - x) ^ k)
        = ∑ x : ZMod p, ∑ j ∈ range (k + 1),
            ((-1 : ZMod p) ^ j * (k.choose j : ZMod p)) * x ^ (k + j) := by
          refine sum_congr rfl fun x _ => ?_
          rw [show (1 : ZMod p) - x = (-x) + 1 by ring, add_pow, mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [one_pow, mul_one,
            show (-x) ^ j = (-1 : ZMod p) ^ j * x ^ j by rw [← mul_pow]; congr 1; ring, pow_add]
          ring
      _ = _ := by rw [sum_comm]; exact sum_congr rfl fun j _ => by rw [← mul_sum]
  rw [hbin]
  refine sum_eq_zero fun j hj => ?_
  have hj_le : j ≤ k := by have := mem_range.mp hj; omega
  rw [sum_pow_zmod_eq_zero (p := p) (m := k + j) (by dsimp [k]; omega)
    (by dsimp [k] at hj_le ⊢; omega), mul_zero]

private theorem jacobi4Sum_im_even (hp4 : p % 4 = 1) {a : GaussianInt} :
    2 ∣ (jacobi4Sum p a).im := by
  have hp2 : p ≠ 2 := by omega
  let f : ZMod p → GaussianInt := fun x => quarticChar p a x * quarticChar p a (1 - x)
  have hf_sym (x : ZMod p) : f (1 - x) = f x := by
    dsimp [f]; rw [show 1 - (1 - x) = x by ring, mul_comm]
  let x0 : ZMod p := (2 : ZMod p)⁻¹
  have hx0_fix : 1 - x0 = x0 := by
    have h2 : (2 : ZMod p) * x0 = 1 := mul_inv_cancel₀ (two_ne_zero_zmod hp2)
    linear_combination -h2
  have hne_fix {x : ZMod p} (hx : x ≠ x0) : x ≠ 1 - x := fun heq => hx <| by
    have h2x : (2 : ZMod p) * x = 1 := by linear_combination heq
    calc x = x0 * ((2 : ZMod p) * x) := by
          dsimp [x0]; rw [← mul_assoc, inv_mul_cancel₀ (two_ne_zero_zmod hp2), one_mul]
      _ = x0 := by rw [h2x, mul_one]
  let U' := (univ : Finset (ZMod p)).erase x0
  let Half := U'.filter (fun x => x.val < (1 - x).val)
  let Other := U'.filter (fun x => ¬ (x.val < (1 - x).val))
  have hdisj : Disjoint Half Other := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
  have hunion : Half ∪ Other = U' := by
    ext y; simp only [mem_union, mem_filter, Half, Other]; tauto
  have himg : Half.image (fun x => 1 - x) = Other := by
    ext y
    simp only [mem_image, mem_filter, mem_erase, mem_univ, and_true, Half, Other, U']
    constructor
    · rintro ⟨x, ⟨hx, hlt⟩, rfl⟩
      have h11 : 1 - (1 - x) = x := by ring
      refine ⟨fun h => hx (by linear_combination hx0_fix - h), ?_⟩
      rw [h11]; omega
    · rintro ⟨hy, hnot⟩
      have hne_val : y.val ≠ (1 - y).val := fun hv => hne_fix hy (ZMod.val_injective p hv)
      have h11 : 1 - (1 - y) = y := by ring
      refine ⟨1 - y, ⟨fun h => hy (by linear_combination hx0_fix - h), ?_⟩, h11⟩
      rw [h11]; omega
  have hinj : Function.Injective (fun x : ZMod p => 1 - x) := fun _ _ h => by
    linear_combination -h
  have hsplit : jacobi4Sum p a = f x0 + 2 * (∑ x ∈ Half, f x) := by
    unfold jacobi4Sum
    change (∑ x : ZMod p, f x) = _
    rw [← sum_erase_add univ _ (mem_univ x0)]
    change (∑ x ∈ U', f x) + f x0 = _
    rw [← hunion, sum_union hdisj, ← himg, sum_image (fun _ _ _ _ h => hinj h),
      show (∑ x ∈ Half, f (1 - x)) = ∑ x ∈ Half, f x from sum_congr rfl fun x _ => hf_sym x]
    ring
  have hfx0_im : (f x0).im = 0 := by
    have hsq : f x0 = (quarticChar p a x0) ^ 2 := by dsimp [f]; rw [hx0_fix, sq]
    rw [hsq]
    by_cases h0 : x0 = 0
    · rw [show quarticChar p a x0 = 0 by simp [quarticChar, h0]]; rfl
    · rcases quarticChar_isFourthUnit (a := a) h0 with h1 | hm1 | hi | hmi <;>
        [rw [h1]; rw [hm1]; rw [hi]; rw [hmi]] <;> decide
  have him_add : (f x0 + 2 * (∑ x ∈ Half, f x)).im =
      (f x0).im + 2 * (∑ x ∈ Half, f x).im := by
    change (f x0).im + (2 * (∑ x ∈ Half, f x).im + 0 * (∑ x ∈ Half, f x).re) = _; ring
  exact ⟨(∑ x ∈ Half, f x).im, by rw [hsplit, him_add, hfx0_im, zero_add]⟩

/-- For every prime `p ≡ 1 (mod 4)` and `a : GaussianInt` with `a.re ^ 2 + a.im ^ 2 = p` and
`2 ∣ a.im`, the quartic Jacobi sum satisfies `jacobi4Sum p a = ±a` and
`(jacobi4Sum p a) ^ 2 = a ^ 2`. -/
theorem jacobi4Sum_sq_eq_sq (hp4 : p % 4 = 1) {a : GaussianInt}
    (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : 2 ∣ a.im) :
    (jacobi4Sum p a = a ∨ jacobi4Sum p a = -a) ∧ (jacobi4Sum p a) ^ 2 = a ^ 2 := by
  have hp : p.Prime := Fact.out
  obtain ⟨ha_odd, _, _⟩ := odd_re_and_im_ne_zero_of_even_im hp4 ha_norm ha_even
  obtain ⟨htp, ha_zero, htp_ne⟩ := splitRoot_spec_of_even_im hp4 ha_norm ha_even
  let J := jacobi4Sum p a
  have hJ_zero : J.evalMod (a.splitRoot p) = 0 := jacobi4Sum_evalMod_zero hp4 ha_norm ha_even
  obtain ⟨_, hJ_norm⟩ := jacobi4Sum_norm_eq_p hp4 ha_norm ha_even
  have hdvd : (p : GaussianInt) ∣ J * star a := by
    apply split_dvd_of_evalMod_zero htp_ne
    · rw [← liftMod_apply htp, map_mul, liftMod_apply, hJ_zero, zero_mul]
    · have hmt : (-a.splitRoot p) ^ 2 = -1 := by rw [neg_sq, htp]
      rw [← liftMod_apply hmt, map_mul, liftMod_apply, liftMod_apply]
      have hstar_a : (star a).evalMod (-a.splitRoot p) = a.evalMod (a.splitRoot p) := by
        change (a.re : ZMod p) + (-a.splitRoot p) * ((-a.im : ℤ) : ZMod p) =
          (a.re : ZMod p) + a.splitRoot p * (a.im : ZMod p)
        push_cast; ring
      rw [hstar_a, ha_zero, mul_zero]
  obtain ⟨u, hu⟩ := hdvd
  have ha_prod : a * star a = (p : GaussianInt) := by
    rw [mul_star_eq_norm_cast a, ha_norm, Int.cast_natCast]
  have hpJ : (p : GaussianInt) * J = (p : GaussianInt) * (u * a) := by
    calc (p : GaussianInt) * J = J * (a * star a) := by rw [ha_prod, mul_comm]
      _ = (J * star a) * a := by ring
      _ = ((p : GaussianInt) * u) * a := by rw [hu]
      _ = (p : GaussianInt) * (u * a) := by ring
  have hJ_ua : J = u * a := by
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hre : (p : ℤ) * J.re = (p : ℤ) * (u * a).re := by simpa using congrArg Zsqrtd.re hpJ
    have him : (p : ℤ) * J.im = (p : ℤ) * (u * a).im := by simpa using congrArg Zsqrtd.im hpJ
    exact Zsqrtd.ext (mul_left_cancel₀ hp0 hre) (mul_left_cancel₀ hp0 him)
  have hu_norm1 : u.re ^ 2 + u.im ^ 2 = 1 := by
    have hmul_norm : J.re ^ 2 + J.im ^ 2 = (u.re ^ 2 + u.im ^ 2) * (a.re ^ 2 + a.im ^ 2) := by
      rw [hJ_ua]; simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
    rw [hJ_norm, ha_norm] at hmul_norm
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact mul_right_cancel₀ hp0 (by linarith)
  have hu_im0 : u.im = 0 := by
    obtain ⟨kJ, hJ_ev⟩ := jacobi4Sum_im_even hp4 (a := a)
    change J.im = 2 * kJ at hJ_ev
    rw [hJ_ua] at hJ_ev; simp only [Zsqrtd.im_mul] at hJ_ev
    by_contra hu_im_ne
    have him2_ge : (1 : ℤ) ≤ u.im ^ 2 := sq_pos_of_ne_zero hu_im_ne
    have hu_re0 : u.re = 0 := by
      by_contra hre_ne
      have : (1 : ℤ) ≤ u.re ^ 2 := sq_pos_of_ne_zero hre_ne
      linarith
    have him_pm : u.im = 1 ∨ u.im = -1 := by
      rw [hu_re0] at hu_norm1
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (show u.im ^ 2 = 1 ^ 2 by linarith)
    rw [hu_re0, zero_mul, zero_add] at hJ_ev
    have ha_re_odd : a.re % 2 ≠ 0 := by
      have hodd_nat := Nat.odd_iff.mp ha_odd
      rcases Int.natAbs_eq a.re with h | h <;> omega
    rcases him_pm with h1 | hm1
    · rw [h1, one_mul] at hJ_ev; omega
    · rw [hm1, neg_one_mul] at hJ_ev; omega
  rw [hu_im0] at hu_norm1
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show u.re ^ 2 = 1 ^ 2 by linarith) with h1 | hm1
  · have hu1 : u = 1 := Zsqrtd.ext h1 hu_im0
    dsimp [J] at hJ_ua; rw [hu1, one_mul] at hJ_ua
    exact ⟨Or.inl hJ_ua, by rw [hJ_ua]⟩
  · have hum1 : u = -1 := Zsqrtd.ext hm1 hu_im0
    dsimp [J] at hJ_ua; rw [hum1, neg_one_mul] at hJ_ua
    exact ⟨Or.inr hJ_ua, by rw [hJ_ua, neg_sq]⟩

/-- **Universal split-prime quartic pair law**:
for all distinct primes `p ≠ q` with `p % 4 = 1`, `q % 4 = 1` and even-imaginary-part Gaussian
generators `a, b : GaussianInt` (`a.re ^ 2 + a.im ^ 2 = p`, `b.re ^ 2 + b.im ^ 2 = q`),
`liftMod htq (quarticChar p a (q : ZMod p)) * (p : ZMod q) ^ ((q - 1) / 4) *
  (a.evalMod (b.splitRoot q)) ^ ((q - 1) / 2) = 1`. -/
theorem universal_quartic_pair_law {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) (hpq : p ≠ q)
    {a b : GaussianInt} (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : 2 ∣ a.im)
    (hb_norm : b.re ^ 2 + b.im ^ 2 = q) (hb_even : 2 ∣ b.im) :
    liftMod (splitRoot_spec_of_even_im hq4 hb_norm hb_even).1 (quarticChar p a (q : ZMod p)) *
      (p : ZMod q) ^ ((q - 1) / 4) *
      (a.evalMod (b.splitRoot q)) ^ ((q - 1) / 2) = 1 := by
  let htq := (splitRoot_spec_of_even_im hq4 hb_norm hb_even).1
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hJ2 : (jacobi4Sum p a) ^ 2 = a ^ 2 := (jacobi4Sum_sq_eq_sq hp4 ha_norm ha_even).2
  have hg1_4 : (g1Elem p a) ^ 4 =
      QuarticConvAlg.scalar (a ^ 2) *
        (QuarticConvAlg.scalar (p : GaussianInt) - unifElem p) := by
    calc (g1Elem p a) ^ 4
        = (g1Elem p a * g1Elem p a) * (g1Elem p a * g1Elem p a) := by ring
      _ = (QuarticConvAlg.scalar (jacobi4Sum p a) * g2Elem p) *
            (QuarticConvAlg.scalar (jacobi4Sum p a) * g2Elem p) := by
          rw [g1_sq_eq hp4 ha_norm ha_even]
      _ = QuarticConvAlg.scalar ((jacobi4Sum p a) ^ 2) * (g2Elem p * g2Elem p) := by
          rw [sq, map_mul]; ring
      _ = _ := by rw [hJ2, g2_sq_eq hp4 ha_norm ha_even]
  have hg1_5 : (g1Elem p a) ^ 4 * g1Elem p a =
      QuarticConvAlg.scalar ((p : GaussianInt) * a ^ 2) * g1Elem p a := by
    rw [hg1_4, mul_assoc, sub_mul, unif_mul_g1 hp4 ha_norm ha_even, sub_zero,
      ← mul_assoc, ← map_mul, mul_comm (a ^ 2) (p : GaussianInt)]
  have hg1_4m1 : ∀ m : ℕ, (g1Elem p a) ^ (4 * m + 1) =
      QuarticConvAlg.scalar (((p : GaussianInt) * a ^ 2) ^ m) * g1Elem p a := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 4 * (m + 1) + 1 = (4 * m + 1) + 4 by omega, pow_add, ih,
        show (QuarticConvAlg.scalar (((p : GaussianInt) * a ^ 2) ^ m) * g1Elem p a) *
            (g1Elem p a) ^ 4 =
          QuarticConvAlg.scalar (((p : GaussianInt) * a ^ 2) ^ m) *
            ((g1Elem p a) ^ 4 * g1Elem p a) by ring,
        hg1_5, ← mul_assoc, ← map_mul, ← pow_succ]
  have hg1_q_G : (g1Elem p a) ^ q =
      QuarticConvAlg.scalar (((p : GaussianInt) * a ^ 2) ^ ((q - 1) / 4)) * g1Elem p a := by
    have hg := hg1_4m1 ((q - 1) / 4)
    rwa [show 4 * ((q - 1) / 4) + 1 = q by omega] at hg
  let φq : GaussianInt →+* ZMod q := liftMod htq
  let gq : QuarticConvAlg p (ZMod q) := QuarticConvAlg.map φq (g1Elem p a)
  have hrhs_1 : (gq ^ q).coeff 1 =
      (p : ZMod q) ^ ((q - 1) / 4) * (a.evalMod (b.splitRoot q)) ^ ((q - 1) / 2) := by
    have hmap := congrArg (QuarticConvAlg.map φq) hg1_q_G
    rw [map_pow, map_mul] at hmap
    have hc1 := congrFun (congrArg QuarticConvAlg.coeff hmap) (1 : ZMod p)
    have hsc_map :
        QuarticConvAlg.map φq
          (QuarticConvAlg.scalar (p := p) (((p : GaussianInt) * a ^ 2) ^ ((q - 1) / 4))) =
        QuarticConvAlg.scalar (p := p)
          (φq (((p : GaussianInt) * a ^ 2) ^ ((q - 1) / 4))) := by
      apply QuarticConvAlg.ext; funext z
      change φq (if z = 0 then _ else 0) = if z = 0 then φq _ else 0
      by_cases hz : z = 0 <;> simp [hz]
    change (gq ^ q).coeff 1 = _ at hc1
    rw [hsc_map, QuarticConvAlg.scalar_mul_coeff] at hc1
    have hgq1 : gq.coeff 1 = 1 := by
      change φq (quarticChar p a 1) = 1; rw [quarticChar_one, map_one]
    rw [hgq1, mul_one, map_pow, map_mul, map_natCast, map_pow, mul_pow, ← pow_mul,
      show 2 * ((q - 1) / 4) = (q - 1) / 2 by omega, liftMod_apply] at hc1
    exact hc1
  have hq_nz_p : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hp hq]; exact hpq
  have hlhs_1 : (gq ^ q).coeff 1 = φq (quarticChar p a ((q : ZMod p)⁻¹)) := by
    have : CharP (QuarticConvAlg p (ZMod q)) q := QuarticConvAlg.instCharP q
    conv_lhs => rw [QuarticConvAlg.eq_sum_scalar_basis gq]
    rw [sum_pow_char]
    have hcoeff (F : ZMod p → QuarticConvAlg p (ZMod q)) :
        (∑ x : ZMod p, F x).coeff 1 = ∑ x : ZMod p, (F x).coeff 1 := by
      let ev1 : QuarticConvAlg p (ZMod q) →+ ZMod q :=
        { toFun := fun f => f.coeff 1, map_zero' := rfl, map_add' := fun _ _ => rfl }
      exact map_sum ev1 F univ
    rw [hcoeff]
    have hterm (x : ZMod p) :
        ((QuarticConvAlg.scalar (gq.coeff x) * QuarticConvAlg.basis x) ^ q).coeff 1 =
          if (1 : ZMod p) = (q : ZMod p) * x then φq (quarticChar p a x) else 0 := by
      rw [mul_pow, ← map_pow, QuarticConvAlg.basis_pow, QuarticConvAlg.scalar_mul_coeff]
      have hpow_x : (gq.coeff x) ^ q = φq (quarticChar p a x) := by
        change (φq (quarticChar p a x)) ^ q = φq (quarticChar p a x)
        rw [← map_pow, isFourthOrZero_pow_mod_four (quarticChar_isFourthOrZero p a x) hq.pos hq4]
      rw [hpow_x]
      change φq (quarticChar p a x) * (if (1 : ZMod p) = (q : ZMod p) * x then 1 else 0) = _
      by_cases h1x : (1 : ZMod p) = (q : ZMod p) * x <;> simp [h1x]
    simp_rw [hterm]
    rw [sum_eq_single ((q : ZMod p)⁻¹)
      (fun x _ hx => by
        have hnot : (1 : ZMod p) ≠ (q : ZMod p) * x := fun h => hx <| by
          calc x = (q : ZMod p)⁻¹ * ((q : ZMod p) * x) := by
                rw [← mul_assoc, inv_mul_cancel₀ hq_nz_p, one_mul]
            _ = (q : ZMod p)⁻¹ := by rw [← h, mul_one]
        simp [hnot])
      (fun h => (h (mem_univ _)).elim)]
    simp [mul_inv_cancel₀ hq_nz_p]
  have hinv_mul : φq (quarticChar p a (q : ZMod p)) * φq (quarticChar p a ((q : ZMod p)⁻¹)) = 1 :=
    by rw [← map_mul, ← quarticChar_mul hp4 ha_norm ha_even, mul_inv_cancel₀ hq_nz_p,
        quarticChar_one, map_one]
  calc φq (quarticChar p a (q : ZMod p)) * (p : ZMod q) ^ ((q - 1) / 4) *
        (a.evalMod (b.splitRoot q)) ^ ((q - 1) / 2)
      = φq (quarticChar p a (q : ZMod p)) *
          ((p : ZMod q) ^ ((q - 1) / 4) * (a.evalMod (b.splitRoot q)) ^ ((q - 1) / 2)) := by ring
    _ = φq (quarticChar p a (q : ZMod p)) * (gq ^ q).coeff 1 := by rw [← hrhs_1]
    _ = φq (quarticChar p a (q : ZMod p)) * φq (quarticChar p a ((q : ZMod p)⁻¹)) := by
          rw [hlhs_1]
    _ = 1 := hinv_mul

/-- **Nonsquare split-prime quartic pair law**:
when `(p : ZMod q) ^ ((q - 1) / 2) = -1`, the quadratic place-matching character factors into
oriented quartic root signs as `quadraticChar (ZMod q) (a.evalMod (b.splitRoot q)) =
  -(quarticRootSign p a q * quarticRootSign q b p)`. -/
theorem nonsquare_quartic_pair_law {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) (hpq : p ≠ q)
    {a b : GaussianInt} (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : 2 ∣ a.im)
    (hb_norm : b.re ^ 2 + b.im ^ 2 = q) (hb_even : 2 ∣ b.im)
    (hχ_pq : (p : ZMod q) ^ ((q - 1) / 2) = -1) :
    quadraticChar (ZMod q) (a.evalMod (b.splitRoot q)) =
      -(quarticRootSign p a q * quarticRootSign q b p) := by
  have hq2 : q ≠ 2 := by omega
  have hχ_qp : (q : ZMod p) ^ ((p - 1) / 2) = -1 :=
    (pow_half_symm_of_mod_four hp4 hq2 hpq).2.mp hχ_pq
  obtain ⟨hlp_pm, hlp_eq⟩ := quarticRootSign_spec hp4 ha_norm ha_even hχ_qp
  obtain ⟨hlq_pm, hlq_eq⟩ := quarticRootSign_spec hq4 hb_norm hb_even hχ_pq
  have htp := (splitRoot_spec_of_even_im hp4 ha_norm ha_even).1
  have htq := (splitRoot_spec_of_even_im hq4 hb_norm hb_even).1
  have hchi_qp : quarticChar p a (q : ZMod p) = (quarticRootSign p a q : GaussianInt) * ⟨0, 1⟩ := by
    have hrhs_4 : IsFourthOrZero ((quarticRootSign p a q : GaussianInt) * ⟨0, 1⟩) := by
      rcases hlp_pm with h1 | hm1
      · right; right; right; left; rw [h1]; decide
      · right; right; right; right; rw [hm1]; decide
    apply liftMod_inj_on_fourthOrZero hp4 htp (quarticChar_isFourthOrZero p a (q : ZMod p)) hrhs_4
    rw [liftMod_quarticChar hp4 ha_norm ha_even, hlp_eq, map_mul, map_intCast, liftMod_apply]
    simp [evalMod]
  have huniv := universal_quartic_pair_law hp4 hq4 hpq ha_norm ha_even hb_norm hb_even
  have hat_i : liftMod htq (⟨0, 1⟩ : GaussianInt) = b.splitRoot q := by simp [evalMod]
  rw [hchi_qp, map_mul, map_intCast, hlq_eq, hat_i,
    ← quadraticChar_cast_zmod hq2 (a.evalMod (b.splitRoot q))] at huniv
  have hva_nz : a.evalMod (b.splitRoot q) ≠ 0 := fun h0 => by
    rw [h0, quadraticChar_zero, Int.cast_zero, mul_zero] at huniv
    exact zero_ne_one huniv
  have hm_pm := quadraticChar_dichotomy (F := ZMod q) hva_nz
  have hprod_pm : -(quarticRootSign p a q * quarticRootSign q b p) = 1 ∨
      -(quarticRootSign p a q * quarticRootSign q b p) = -1 := by
    rcases hlp_pm with h1 | h1 <;> rcases hlq_pm with h2 | h2 <;> (rw [h1, h2]; decide)
  have hprod_sq : ((-(quarticRootSign p a q * quarticRootSign q b p) : ℤ) : ZMod q) *
      ((-(quarticRootSign p a q * quarticRootSign q b p) : ℤ) : ZMod q) = 1 := by
    rcases hprod_pm with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> norm_num
  apply pm_one_eq_of_cast_zmod hq2 hm_pm hprod_pm
  have hstep : ((-(quarticRootSign p a q * quarticRootSign q b p) : ℤ) : ZMod q) *
      (quadraticChar (ZMod q) (a.evalMod (b.splitRoot q)) : ZMod q) = 1 := by
    calc ((-(quarticRootSign p a q * quarticRootSign q b p) : ℤ) : ZMod q) *
          (quadraticChar (ZMod q) (a.evalMod (b.splitRoot q)) : ZMod q)
        = ((quarticRootSign p a q : ZMod q) * b.splitRoot q) *
            ((quarticRootSign q b p : ZMod q) * b.splitRoot q) *
            (quadraticChar (ZMod q) (a.evalMod (b.splitRoot q)) : ZMod q) := by
          push_cast
          linear_combination -(quarticRootSign p a q : ZMod q) *
            (quarticRootSign q b p : ZMod q) *
            (quadraticChar (ZMod q) (a.evalMod (b.splitRoot q)) : ZMod q) * htq
      _ = 1 := huniv
  calc (quadraticChar (ZMod q) (a.evalMod (b.splitRoot q)) : ZMod q)
      = ((-(quarticRootSign p a q * quarticRootSign q b p) : ℤ) : ZMod q) *
          (((-(quarticRootSign p a q * quarticRootSign q b p) : ℤ) : ZMod q) *
            (quadraticChar (ZMod q) (a.evalMod (b.splitRoot q)) : ZMod q)) := by
        calc (quadraticChar (ZMod q) (a.evalMod (b.splitRoot q)) : ZMod q)
            = 1 * (quadraticChar (ZMod q) (a.evalMod (b.splitRoot q)) : ZMod q) := (one_mul _).symm
          _ = _ := by rw [← hprod_sq]; ring
    _ = ((-(quarticRootSign p a q * quarticRootSign q b p) : ℤ) : ZMod q) := by rw [hstep, mul_one]

end GaussJacobiEngine

end GaussianInt

theorem quarticSign_spec_of_sq {x : ℤ} {r : ℕ} [Fact r.Prime] (hr4 : r % 4 = 1)
    (hx_sq : (x : ZMod r) ^ ((r - 1) / 2) = 1) :
    (quarticSign x r = 1 ∨ quarticSign x r = -1) ∧
      (x : ZMod r) ^ ((r - 1) / 4) = (quarticSign x r : ZMod r) := by
  have hr5 : 5 ≤ r := by have := (Fact.out : r.Prime).two_le; omega
  have hx_nz : (x : ZMod r) ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by omega : (r - 1) / 2 ≠ 0)] at hx_sq
    exact one_ne_zero hx_sq.symm
  have hu2 : ((x : ZMod r) ^ ((r - 1) / 4)) ^ 2 = 1 ^ 2 := by
    rw [← pow_mul, show ((r - 1) / 4) * 2 = (r - 1) / 2 by omega, hx_sq, one_pow]
  unfold quarticSign
  simp only [hx_nz, ↓reduceIte]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu2 with h1 | hm1
  · simp [h1]
  · have hr2 : r ≠ 2 := by omega
    have h1m1 : (-1 : ZMod r) ≠ 1 := fun h => by
      have h20 : ((2 : ℕ) : ZMod r) = 0 := by linear_combination -h
      exact hr2 ((Nat.prime_dvd_prime_iff_eq (Fact.out : r.Prime) Nat.prime_two).mp
        ((ZMod.natCast_eq_zero_iff 2 r).mp h20))
    simp [hm1, h1m1]

namespace Nat.Prime

open GaussianInt

/-- **Burde's rational biquadratic reciprocity law** ([Fröhlich 1959][frohlich1959],
[Burde 1969][burde1969], [Williams 1977][williams1977], [Lemmermeyer 2000][lemmermeyer2000]):
for distinct primes `p, q` with `p % 4 = 1`, `q % 4 = 1`, `(p : ZMod q) ^ ((q - 1) / 2) = 1`,
and even-imaginary-part Gaussian generators `a, b : GaussianInt` (`a.re ^ 2 + a.im ^ 2 = p`,
`b.re ^ 2 + b.im ^ 2 = q`), the rational quartic residue signs `quarticSign (p : ℤ) q` and
`quarticSign (q : ℤ) p` representing `(p : ZMod q) ^ ((q - 1) / 4)` and
`(q : ZMod p) ^ ((p - 1) / 4)` satisfy
`quarticSign (p : ℤ) q * quarticSign (q : ℤ) p = jacobiSym (a.re * b.re + a.im * b.im) q`. -/
theorem burde_rational_quartic_reciprocity {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) (hpq : p ≠ q)
    {a b : GaussianInt} (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : 2 ∣ a.im)
    (hb_norm : b.re ^ 2 + b.im ^ 2 = q) (hb_even : 2 ∣ b.im)
    (hsq : (p : ZMod q) ^ ((q - 1) / 2) = 1) :
    (p : ZMod q) ^ ((q - 1) / 4) = (quarticSign (p : ℤ) q : ZMod q) ∧
      (q : ZMod p) ^ ((p - 1) / 4) = (quarticSign (q : ℤ) p : ZMod p) ∧
      quarticSign (p : ℤ) q * quarticSign (q : ℤ) p =
        quadraticChar (ZMod q) (a.evalMod (b.splitRoot q)) ∧
      quarticSign (p : ℤ) q * quarticSign (q : ℤ) p =
        jacobiSym (a.re * b.re + a.im * b.im) q := by
  have hq2 : q ≠ 2 := by omega
  have hχ_qp : (q : ZMod p) ^ ((p - 1) / 2) = 1 :=
    (GaussianInt.pow_half_symm_of_mod_four hp4 hq2 hpq).1.mp hsq
  have hχ_qp_int : (((q : ℤ) : ZMod p)) ^ ((p - 1) / 2) = 1 := by simpa using hχ_qp
  have hχ_pq_int : (((p : ℤ) : ZMod q)) ^ ((q - 1) / 2) = 1 := by simpa using hsq
  obtain ⟨hqp_pm, hqp_eq⟩ := quarticSign_spec_of_sq hp4 hχ_qp_int
  obtain ⟨hpq_pm, hpq_eq⟩ := quarticSign_spec_of_sq hq4 hχ_pq_int
  have htp := (splitRoot_spec_of_even_im hp4 ha_norm ha_even).1
  have hchi_qp : quarticChar p a (q : ZMod p) = (quarticSign (q : ℤ) p : GaussianInt) := by
    have hrhs_4 : IsFourthOrZero (quarticSign (q : ℤ) p : GaussianInt) := by
      rcases hqp_pm with h1 | hm1
      · right; left; rw [h1]; rfl
      · right; right; left; rw [hm1]; rfl
    apply GaussianInt.liftMod_inj_on_fourthOrZero hp4 htp
      (GaussianInt.quarticChar_isFourthOrZero p a (q : ZMod p)) hrhs_4
    rw [GaussianInt.liftMod_quarticChar hp4 ha_norm ha_even, map_intCast]
    simpa using hqp_eq
  have huniv := universal_quartic_pair_law hp4 hq4 hpq ha_norm ha_even hb_norm hb_even
  rw [hchi_qp, map_intCast,
    show (p : ZMod q) ^ ((q - 1) / 4) = (quarticSign (p : ℤ) q : ZMod q) by simpa using hpq_eq,
    ← GaussianInt.quadraticChar_cast_zmod hq2 (a.evalMod (b.splitRoot q))] at huniv
  have hrec := quadratic_reciprocity_of_even_im hp4 hq4 hpq ha_norm ha_even hb_norm hb_even
  have hva_nz : a.evalMod (b.splitRoot q) ≠ 0 := fun h0 => by
    rw [h0, quadraticChar_zero, Int.cast_zero, mul_zero] at huniv
    exact zero_ne_one huniv
  have hm_pm := quadraticChar_dichotomy (F := ZMod q) hva_nz
  have hprod_pm : quarticSign (p : ℤ) q * quarticSign (q : ℤ) p = 1 ∨
      quarticSign (p : ℤ) q * quarticSign (q : ℤ) p = -1 := by
    rcases hpq_pm with h1 | h1 <;> rcases hqp_pm with h2 | h2 <;> (rw [h1, h2]; decide)
  have hm_sq : (quadraticChar (ZMod q) (a.evalMod (b.splitRoot q)) : ZMod q) *
      (quadraticChar (ZMod q) (a.evalMod (b.splitRoot q)) : ZMod q) = 1 := by
    rcases hm_pm with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> norm_num
  have heq : quarticSign (p : ℤ) q * quarticSign (q : ℤ) p =
      quadraticChar (ZMod q) (a.evalMod (b.splitRoot q)) := by
    apply GaussianInt.pm_one_eq_of_cast_zmod hq2 hprod_pm hm_pm
    calc ((quarticSign (p : ℤ) q * quarticSign (q : ℤ) p : ℤ) : ZMod q)
        = (((quarticSign (q : ℤ) p : ZMod q) * (quarticSign (p : ℤ) q : ZMod q) *
            (quadraticChar (ZMod q) (a.evalMod (b.splitRoot q)) : ZMod q))) *
            (quadraticChar (ZMod q) (a.evalMod (b.splitRoot q)) : ZMod q) := by
          push_cast
          calc (quarticSign (p : ℤ) q : ZMod q) * (quarticSign (q : ℤ) p : ZMod q)
              = (quarticSign (p : ℤ) q : ZMod q) * (quarticSign (q : ℤ) p : ZMod q) * 1 :=
                  (mul_one _).symm
            _ = _ := by rw [← hm_sq]; ring
      _ = (quadraticChar (ZMod q) (a.evalMod (b.splitRoot q)) : ZMod q) := by rw [huniv, one_mul]
  exact ⟨by simpa using hpq_eq, by simpa using hqp_eq, heq, heq.trans hrec.1⟩

private theorem vertex_quartic_regroup {r p_prev p_next : ℕ} [Fact r.Prime]
    (hr4 : r % 4 = 1) {c : GaussianInt}
    (hc_norm : c.re ^ 2 + c.im ^ 2 = r) (hc_even : 2 ∣ c.im)
    (hχ1 : (p_prev : ZMod r) ^ ((r - 1) / 2) = -1)
    (hχ2 : (p_next : ZMod r) ^ ((r - 1) / 2) = -1) :
    -(quarticRootSign r c p_prev * quarticRootSign r c p_next) =
      quarticSign ((p_prev * p_next : ℕ) : ℤ) r := by
  have hr2 : r ≠ 2 := by omega
  obtain ⟨h1_pm, h1_eq⟩ := quarticRootSign_spec hr4 hc_norm hc_even hχ1
  obtain ⟨h2_pm, h2_eq⟩ := quarticRootSign_spec hr4 hc_norm hc_even hχ2
  have htr := (splitRoot_spec_of_even_im hr4 hc_norm hc_even).1
  have hprod_sq : (((p_prev * p_next : ℕ) : ℤ) : ZMod r) ^ ((r - 1) / 2) = 1 := by
    rw [Int.cast_natCast, Nat.cast_mul, mul_pow, hχ1, hχ2]; ring
  obtain ⟨hq_pm, hq_eq⟩ := quarticSign_spec_of_sq hr4 hprod_sq
  have hlhs_pm : -(quarticRootSign r c p_prev * quarticRootSign r c p_next) = 1 ∨
      -(quarticRootSign r c p_prev * quarticRootSign r c p_next) = -1 := by
    rcases h1_pm with a1 | a1 <;> rcases h2_pm with a2 | a2 <;> (rw [a1, a2]; decide)
  apply GaussianInt.pm_one_eq_of_cast_zmod hr2 hlhs_pm hq_pm
  rw [← hq_eq, Int.cast_natCast, Nat.cast_mul, mul_pow, h1_eq, h2_eq]
  push_cast
  linear_combination -(quarticRootSign r c p_prev : ZMod r) *
    (quarticRootSign r c p_next : ZMod r) * htr

/-- **Closed nonsquare-cycle rational quartic holonomy theorem**:
for any closed cycle `P : ZMod (n + 1) → ℕ` of primes congruent to `1` modulo `4` whose cyclic
edges are quadratic nonresidues `(P i : ZMod (P (i + 1))) ^ ((P (i + 1) - 1) / 2) = -1` and any
even-imaginary-part Gaussian generators `gen : ZMod (n + 1) → GaussianInt` of norms `P i`, the
cyclic product of the quadratic place-matching characters equals the cyclic product of rational
vertex quartic residue symbols `∏ i, quarticSign ((P (i - 1) * P (i + 1) : ℕ) : ℤ) (P i)`. -/
theorem nonsquare_cycle_quartic_holonomy {n : ℕ}
    (P : ZMod (n + 1) → ℕ) [∀ i, Fact (P i).Prime]
    (gen : ZMod (n + 1) → GaussianInt)
    (hmod4 : ∀ i, P i % 4 = 1)
    (hne : ∀ i, P i ≠ P (i + 1))
    (hnorm : ∀ i, (gen i).re ^ 2 + (gen i).im ^ 2 = P i)
    (heven : ∀ i, 2 ∣ (gen i).im)
    (hnonsq : ∀ i, (P i : ZMod (P (i + 1))) ^ ((P (i + 1) - 1) / 2) = -1) :
    (∏ i : ZMod (n + 1),
      quadraticChar (ZMod (P (i + 1)))
        ((gen i).evalMod ((gen (i + 1)).splitRoot (P (i + 1))))) =
    ∏ i : ZMod (n + 1),
      quarticSign ((P (i - 1) * P (i + 1) : ℕ) : ℤ) (P i) := by
  have hedge (i : ZMod (n + 1)) :
      quadraticChar (ZMod (P (i + 1)))
        ((gen i).evalMod ((gen (i + 1)).splitRoot (P (i + 1)))) =
        (-1 : ℤ) * quarticRootSign (P i) (gen i) (P (i + 1)) *
          quarticRootSign (P (i + 1)) (gen (i + 1)) (P i) := by
    rw [nonsquare_quartic_pair_law (hmod4 i) (hmod4 (i + 1)) (hne i)
      (hnorm i) (heven i) (hnorm (i + 1)) (heven (i + 1)) (hnonsq i)]
    ring
  simp_rw [hedge]
  rw [prod_mul_distrib, prod_mul_distrib]
  have hshift : (∏ i : ZMod (n + 1), quarticRootSign (P (i + 1)) (gen (i + 1)) (P i)) =
      ∏ i : ZMod (n + 1), quarticRootSign (P i) (gen i) (P (i - 1)) := by
    refine Fintype.prod_equiv (Equiv.addRight (1 : ZMod (n + 1))) _ _ fun i => ?_
    change _ = quarticRootSign (P (i + 1)) (gen (i + 1)) (P (i + 1 - 1))
    rw [add_sub_cancel_right]
  rw [hshift, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hχ_prev : (P (i - 1) : ZMod (P i)) ^ ((P i - 1) / 2) = -1 := by
    have h := hnonsq (i - 1)
    rwa [sub_add_cancel] at h
  have hχ_next : (P (i + 1) : ZMod (P i)) ^ ((P i - 1) / 2) = -1 := by
    have hq2 : P (i + 1) ≠ 2 := by have := hmod4 (i + 1); omega
    exact (GaussianInt.pow_half_symm_of_mod_four (hmod4 i) hq2 (hne i)).2.mp (hnonsq i)
  rw [← vertex_quartic_regroup (hmod4 i) (hnorm i) (heven i) hχ_prev hχ_next]
  ring

/-- **Triangle specialization of nonsquare rational quartic holonomy**:
for pairwise-nonsquare distinct primes `p, q, r` congruent to `1` modulo `4` and even-imaginary
Gaussian generators `a, b, c`, the product of the three quadratic place-matching characters equals
`quarticSign (p * q) r * quarticSign (q * r) p * quarticSign (p * r) q`. -/
theorem nonsquare_triangle_quartic_holonomy {p q r : ℕ}
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime]
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) (hr4 : r % 4 = 1)
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r)
    {a b c : GaussianInt}
    (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : 2 ∣ a.im)
    (hb_norm : b.re ^ 2 + b.im ^ 2 = q) (hb_even : 2 ∣ b.im)
    (hc_norm : c.re ^ 2 + c.im ^ 2 = r) (hc_even : 2 ∣ c.im)
    (hχ_pq : (p : ZMod q) ^ ((q - 1) / 2) = -1)
    (hχ_qr : (q : ZMod r) ^ ((r - 1) / 2) = -1)
    (hχ_rp : (r : ZMod p) ^ ((p - 1) / 2) = -1) :
    quadraticChar (ZMod q) (a.evalMod (b.splitRoot q)) *
        quadraticChar (ZMod r) (b.evalMod (c.splitRoot r)) *
        quadraticChar (ZMod r) (a.evalMod (c.splitRoot r)) =
      quarticSign ((p * q : ℕ) : ℤ) r *
        quarticSign ((q * r : ℕ) : ℤ) p *
        quarticSign ((p * r : ℕ) : ℤ) q := by
  let P : ZMod 3 → ℕ := ![p, q, r]
  let gen : ZMod 3 → GaussianInt := ![a, b, c]
  have : ∀ i : ZMod 3, Fact (P i).Prime := fun i => by
    fin_cases i <;> (dsimp [P]; infer_instance)
  have hcyc := nonsquare_cycle_quartic_holonomy (n := 2) P gen
    (fun i => by fin_cases i <;> [exact hp4; exact hq4; exact hr4])
    (fun i => by fin_cases i <;> [exact hpq; exact hqr; exact hpr.symm])
    (fun i => by fin_cases i <;> [exact ha_norm; exact hb_norm; exact hc_norm])
    (fun i => by fin_cases i <;> [exact ha_even; exact hb_even; exact hc_even])
    (fun i => by fin_cases i <;> [exact hχ_pq; exact hχ_qr; exact hχ_rp])
  have hsym_rp :
      quadraticChar (ZMod p) (c.evalMod (a.splitRoot p)) =
        quadraticChar (ZMod r) (a.evalMod (c.splitRoot r)) :=
    (quadratic_reciprocity_of_even_im hr4 hp4 hpr.symm hc_norm hc_even ha_norm ha_even).2.2.2
  have hlhs :
      (∏ i : ZMod 3,
        quadraticChar (ZMod (P (i + 1)))
          ((gen i).evalMod ((gen (i + 1)).splitRoot (P (i + 1))))) =
      quadraticChar (ZMod q) (a.evalMod (b.splitRoot q)) *
        quadraticChar (ZMod r) (b.evalMod (c.splitRoot r)) *
        quadraticChar (ZMod p) (c.evalMod (a.splitRoot p)) :=
    Fin.prod_univ_three _
  have hrhs :
      (∏ i : ZMod 3, quarticSign ((P (i - 1) * P (i + 1) : ℕ) : ℤ) (P i)) =
      quarticSign ((r * q : ℕ) : ℤ) p *
        quarticSign ((p * r : ℕ) : ℤ) q *
        quarticSign ((q * p : ℕ) : ℤ) r :=
    Fin.prod_univ_three _
  rw [hlhs, hsym_rp, hrhs, Nat.mul_comm r q, Nat.mul_comm q p] at hcyc
  linarith [show quarticSign ((q * r : ℕ) : ℤ) p * quarticSign ((p * r : ℕ) : ℤ) q *
      quarticSign ((p * q : ℕ) : ℤ) r =
    quarticSign ((p * q : ℕ) : ℤ) r * quarticSign ((q * r : ℕ) : ℤ) p *
      quarticSign ((p * r : ℕ) : ℤ) q by ring]

end Nat.Prime
