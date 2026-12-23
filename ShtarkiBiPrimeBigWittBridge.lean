import Mathlib

/-! Bridge 20. Coordinates have order (1,p,q,pq). The algebraic interface
only requests ghost laws at p and pq from multiplication and Frobenius. -/

set_option autoImplicit false
noncomputable section
namespace MarkXI.Witt
open Finset

/-- Finite-product proof in the residue field, using only an explicit permutation. -/
theorem fermat {q : ℕ} [Fact q.Prime] {x : ZMod q} (hx : x ≠ 0) :
    x ^ (q - 1) = 1 := by
  let S := (univ : Finset (ZMod q)).erase 0
  have mem (y : ZMod q) : y ∈ S ↔ y ≠ 0 := by simp [S]
  have hprod : (∏ y ∈ S, x * y) = ∏ y ∈ S, y := by
    apply prod_bij (fun y _ => x * y)
    · exact fun y hy => (mem _).mpr (mul_ne_zero hx ((mem y).mp hy))
    · exact fun _ _ _ _ he => mul_left_cancel₀ hx he
    · intro y hy
      exact ⟨y / x, (mem _).mpr (div_ne_zero ((mem y).mp hy) hx), mul_div_cancel₀ _ hx⟩
    · exact fun _ _ => rfl
  have hne : (∏ y ∈ S, y) ≠ 0 := prod_ne_zero_iff.mpr fun y => (mem y).mp
  have hcard : S.card = q-1 := by
    rw [show S = univ.erase (0 : ZMod q) from rfl, card_erase_of_mem (mem_univ _),
      card_univ, ZMod.card]
  rw [prod_mul_distrib,prod_const,hcard] at hprod
  exact mul_right_cancel₀ hne (hprod.trans (one_mul _).symm)

theorem frobenius_fixed {q : ℕ} [Fact q.Prime] (x : ZMod q) : x^q = x := by
  have hq := (Fact.out : q.Prime).pos
  by_cases h : x = 0
  · rw [h,zero_pow hq.ne']
  calc
    x^q = x^(q-1+1) := by rw [Nat.sub_add_cancel hq]
    _ = x := by rw [pow_succ,fermat h,one_mul]

theorem quotient_exact {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) :
    q * ((p^(q-1)-1) / q) = p^(q-1)-1 := by
  have hp := (Fact.out : p.Prime)
  have hq := (Fact.out : q.Prime)
  have hn : (p : ZMod q) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq hq hp]
    exact Ne.symm hpq
  apply Nat.mul_div_cancel'
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hp.pos),
    Nat.cast_pow, Nat.cast_one, fermat hn, sub_self]

abbrev Square (R : Type) := Fin 4 → R
variable {R : Type} [CommRing R]

def lower (p : ℕ) (w : Square R) := w 0 ^ p + (p : R) * w 1
def side (q : ℕ) (w : Square R) := w 0 ^ q + (q : R) * w 2
def upper (p q : ℕ) (w : Square R) :=
  w 0 ^ (p*q) + (p : R) * w 1 ^ q + (q : R) * w 2 ^ p + (p : R)*q*w 3

def mixed (p q : ℕ) (w : Square R) :=
  ∑ j ∈ range (q-1), (↑(q.choose (j+1) / q * p^(j+1)) : R) *
    w 0 ^ (p * (q-(j+1))) * w 1 ^ (j+1)

def offDiagonal (p q : ℕ) (w : Square R) :=
  w 2 ^ p - (↑(p * ((p^(q-1)-1)/q)) : R) * w 1 ^ q - mixed p q w + (p : R) * w 3

private theorem expand {p q : ℕ} [Fact q.Prime] (w : Square R) :
    lower p w ^ q = w 0 ^ (p*q) + (p : R)^q * w 1^q + (q : R) * mixed p q w := by
  let f (k : ℕ) := ((p : R)*w 1)^k * (w 0 ^ p)^(q-k) * (q.choose k : R)
  have hq := (Fact.out : q.Prime)
  have hsum : ∑ k ∈ range q, f k = (q : R) * mixed p q w + w 0^(p*q) := by
    calc
      _ = (∑ j ∈ range (q-1), f (j+1)) + f 0 := by
        simpa only [Nat.sub_add_cancel hq.pos] using sum_range_succ' f (q-1)
      _ = _ := by
        congr 1
        · rw [mixed, Finset.mul_sum]
          refine sum_congr rfl ?_
          intro j hj
          have hd := hq.dvd_choose_self (Nat.succ_ne_zero j)
            (show j + 1 < q by have := mem_range.mp hj; omega)
          have hcast : (q : R) * (↑(q.choose (j+1) / q) : R) = (q.choose (j+1) : R) := by
            rw [← Nat.cast_mul, Nat.mul_div_cancel' hd]
          unfold f
          rw [Nat.cast_mul, Nat.cast_pow, mul_pow, ← pow_mul, ← hcast]
          ring
        · simp [f, pow_mul]
  rw [lower,add_comm,add_pow]
  change (∑ k ∈ range (q+1), f k) = _
  rw [sum_range_succ,hsum]
  simp only [f, Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_pow]
  ring

/-- Universal ghost equation, before passing to the target residue ring. -/
theorem ghost_frobenius {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hne : p ≠ q)
    (w : Square R) :
    lower p w ^ q + (q : R) * offDiagonal p q w = upper p q w := by
  have hnat : q * (p * ((p^(q-1)-1)/q)) + p = p^q := by
    rw [mul_left_comm, quotient_exact hne, ← mul_add_one, Nat.sub_add_cancel
      (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos), ← pow_succ', Nat.sub_add_cancel
      (Fact.out : q.Prime).pos]
  have hc : (q : R) * (↑(p * ((p^(q-1)-1)/q)) : R) + p = (p : R)^q := by
    rw [← Nat.cast_mul, ← Nat.cast_add, hnat, Nat.cast_pow]
  rw [expand,offDiagonal,upper,← hc]
  ring

/-- Only the two components used by the p-Frobenius are needed here. -/
structure GhostProduct (p q : ℕ) (c w z : Square R) : Prop where
  atP : lower p z = lower p c * lower p w
  atPQ : upper p q z = upper p q c * upper p q w

structure GhostFrob (p q : ℕ) (z : Square R) (A B : R) : Prop where
  atOne : A = lower p z
  atQ : A^q + (q : R)*B = upper p q z

structure Constant (p q : ℕ) (a : R) (c : Square R) : Prop where
  one : c 0 = a
  atP : lower p c = a
  atQ : side q c = a
  atPQ : upper p q c = a

def readout (p q : ℕ) (a d : R) (w : Square R) :=
  a * offDiagonal p q w + d * lower p w ^ q

theorem readout_ghost {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hne : p ≠ q)
    {a d : R} (hd : a^q + (q : R)*d = a) (w : Square R) :
    (a * lower p w)^q + (q : R)*readout p q a d w = a * upper p q w := by
  rw [readout,mul_pow,← ghost_frobenius hne]
  linear_combination lower p w ^ q * hd

/-- Extract the component of Fp(c(a) * w) from the two upstream ghost laws.
    Cancellation is an explicit hypothesis on the integral coefficient ring. -/
theorem component {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hne : p ≠ q)
    (cancel : ∀ x y : R, (q : R)*x = q*y → x = y)
    {a : R} {c w z : Square R} {A B : R} (hc : Constant p q a c)
    (hm : GhostProduct p q c w z) (hf : GhostFrob p q z A B) :
    A = a * lower p w ∧ B = readout p q a (c 2) w := by
  have hA := hf.atOne.trans (hm.atP.trans (by rw [hc.atP]))
  have hd : a^q + (q : R)*c 2 = a := by simpa only [side,hc.one] using hc.atQ
  refine ⟨hA,cancel _ _ (add_left_cancel (a := (a * lower p w)^q) ?_)⟩
  rw [readout_ghost hne hd,← hA,hf.atQ,hm.atPQ,hc.atPQ]
/-- The two split Frobenius congruences supply the entire constant-ghost
    square, with the caller's exact q-carry in the third slot. -/
theorem constant_exists {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hne : p ≠ q)
    (hp : ∀ x : R, (p : R) ∣ x - x^p) (hq : ∀ x : R, (q : R) ∣ x - x^q)
    {a d : R} (hd : a^q + (q : R)*d = a) :
    ∃ c : Square R, Constant p q a c ∧ c 2 = d := by
  obtain ⟨e,he⟩ := hp a
  let n : R := a - a^(p*q) - p*e^q - q*d^p
  have hp' : (p : R) ∣ n := by
    have h : n = (a^q - (a^q)^p) + q*(d - d^p) - p*e^q := by
      unfold n
      rw [← pow_mul, Nat.mul_comm q p]
      linear_combination -hd
    rw [h]
    exact dvd_sub (dvd_add (hp _) (dvd_mul_of_dvd_right (hp _) _)) (dvd_mul_right _ _)
  have hq' : (q : R) ∣ n := by
    have h : n = (a^p - (a^p)^q) + p*(e - e^q) - q*d^p := by
      unfold n
      rw [← pow_mul]
      linear_combination he
    rw [h]
    exact dvd_sub (dvd_add (hq _) (dvd_mul_of_dvd_right (hq _) _)) (dvd_mul_right _ _)
  have hcop : IsCoprime (p : R) (q : R) :=
    ((Nat.coprime_primes Fact.out Fact.out).mpr hne).cast
  obtain ⟨k,hk⟩ := hcop.mul_dvd hp' hq'
  refine ⟨![a,e,d,k],⟨rfl,?_,hd,?_⟩,rfl⟩
  · change a^p + (p : R)*e = a
    linear_combination -he
  · change a^(p*q) + (p : R)*e^q + (q : R)*d^p + (p : R)*q*k = a
    unfold n at hk
    linear_combination -hk

theorem Constant.map {p q : ℕ} {a : R} {c : Square R} (hc : Constant p q a c)
    {S : Type} [CommRing S] (φ : R →+* S) :
    Constant p q (φ a) (φ ∘ c) := by
  refine ⟨congrArg φ hc.one, ?_, ?_, ?_⟩
  · simpa [lower] using congrArg φ hc.atP
  · simpa [side] using congrArg φ hc.atQ
  · simpa [upper] using congrArg φ hc.atPQ

/-- A component can also be characterized without exposing an upstream
    product implementation. This is the unique integral solution. -/
theorem readout_unique {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hne : p ≠ q)
    (cancel : ∀ x y : R, (q : R)*x = q*y → x = y)
    {a d : R} (hd : a^q + (q : R)*d = a) (w : Square R) :
    ∃! B, (a * lower p w)^q + (q : R)*B = a * upper p q w := by
  refine ⟨readout p q a d w, readout_ghost hne hd w, ?_⟩
  intro B hB
  exact cancel _ _ (add_left_cancel (hB.trans (readout_ghost hne hd w).symm))

/-- The mixed part of a prime binomial divided over the integers. -/
def crossTerm (q : ℕ) (x y : R) : R :=
  ∑ j ∈ range (q-1), x^(j+1) * y^(q-(j+1)) * (↑(q.choose (j+1)/q) : R)

theorem crossTerm_spec (q : ℕ) [Fact q.Prime] (x y : R) :
    (x+y)^q = x^q + y^q + (q : R) * crossTerm q x y := by
  let f (k : ℕ) := x^k * y^(q-k) * (q.choose k : R)
  have hq := (Fact.out : q.Prime)
  have hsum : ∑ k ∈ range q, f k = (q : R) * crossTerm q x y + y^q := by
    calc
      _ = (∑ j ∈ range (q-1), f (j+1)) + f 0 := by
        simpa only [Nat.sub_add_cancel hq.pos] using sum_range_succ' f (q-1)
      _ = _ := by
        congr 1
        · rw [crossTerm, Finset.mul_sum]
          refine sum_congr rfl ?_
          intro j hj
          have hd := hq.dvd_choose_self (Nat.succ_ne_zero j)
            (show j + 1 < q by have := mem_range.mp hj; omega)
          unfold f
          rw [mul_left_comm (q : R),← Nat.cast_mul,Nat.mul_div_cancel' hd]
        · simp [f]
  rw [add_pow]
  change (∑ k ∈ range (q+1), f k) = _
  rw [sum_range_succ,hsum]
  simp only [f,Nat.sub_self,pow_zero,Nat.choose_self,Nat.cast_one]
  ring

/-- An explicit witness for multiplication by a constant-ghost square.
    This avoids assuming an unspecified product exists over the integral ring. -/
def timesConstant (p q : ℕ) (c w : Square R) : Square R :=
  ![c 0 * w 0,
    c 0 * w 1 + c 1 * w 0^p,
    c 0 * w 2 + c 2 * w 0^q,
    c 0 * w 3 + c 3 * w 0^(p*q) + c 2 * w 1^q + c 1 * w 2^p -
      crossTerm q (c 0*w 1) (c 1*w 0^p) - crossTerm p (c 0*w 2) (c 2*w 0^q)]

theorem product_witness {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {a : R}
    {c : Square R} (hc : Constant p q a c) (w : Square R) :
    let z := timesConstant p q c w
    z 0 = a * w 0 ∧ side q z = a * side q w ∧ GhostProduct p q c w z := by
  have he : c 0 ^ p + (p : R) * c 1 = a := hc.atP
  have hd : c 0 ^ q + (q : R) * c 2 = a := hc.atQ
  have hk : c 0^(p*q) + (p : R)*c 1^q + (q : R)*c 2^p + (p : R)*q*c 3 = a := hc.atPQ
  refine ⟨congrArg (· * w 0) hc.one,?_,⟨?_,?_⟩⟩
  · change (c 0 * w 0)^q + (q : R) * (c 0*w 2 + c 2*w 0^q) = _
    rw [side,mul_pow]
    linear_combination w 0 ^ q * hd + (q : R)*w 2 * hc.one
  · rw [hc.atP]
    change (c 0 * w 0)^p + (p : R) * (c 0*w 1 + c 1*w 0^p) = _
    rw [lower,mul_pow]
    linear_combination w 0 ^ p * he + (p : R)*w 1 * hc.one
  · rw [hc.atPQ]
    change (c 0*w 0)^(p*q) + (p : R)*(c 0*w 1+c 1*w 0^p)^q +
      (q : R)*(c 0*w 2+c 2*w 0^q)^p + (p : R)*q*
      (c 0*w 3 + c 3*w 0^(p*q) + c 2*w 1^q + c 1*w 2^p -
        crossTerm q (c 0*w 1) (c 1*w 0^p) - crossTerm p (c 0*w 2) (c 2*w 0^q)) = _
    rw [upper]
    rw [crossTerm_spec q,crossTerm_spec p]
    simp only [mul_pow, ← pow_mul, Nat.mul_comm q p]
    linear_combination w 0^(p*q) * hk + (p : R)*w 1^q * hd +
      (q : R)*w 2^p * he + (p : R)*q*w 3 * hc.one

end MarkXI.Witt
end
