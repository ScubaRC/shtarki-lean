import ShtarkiBiPrimeBigWittBridge
import ShtarkiCrossLegWittWronskianBridge

/-! Module 21. A prime iterate is a derivation. The invariant opposite
Frobenius coordinate determines its action on the last generator. -/

set_option autoImplicit false
noncomputable section
namespace ShtarkiCrossLegWittWronskian
open MvPolynomial MarkXI MarkXI.Witt
open MarkXI.Cross (Four)
variable {R : Type} [CommRing R] {p q : ℕ}

-- Restricted Leibniz proof adapted from the private calculation in the
-- frozen ShtarkiAbcUpperWaistAndWitt, lines 1232–1311.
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

abbrev Operator (R : Type) [CommRing R] := Derivation R (Four R) (Four R)

def restricted (p : ℕ) [Fact p.Prime] [CharP R p] (D : Operator R) : Operator R :=
  Derivation.mk' (D.toLinearMap ^ p) fun x y => by
    simp only [Module.End.pow_apply,smul_eq_mul]
    exact (derivation_iterate_prime_leibniz D x y (p := p)).trans (by rw [mul_comm _ y]; rfl)

theorem restricted_apply [Fact p.Prime] [CharP R p] (L : Operator R) (f : Four R) :
    restricted p L f = (L : Four R → Four R)^[p] f :=
  Module.End.pow_apply L.toLinearMap p f

private theorem pow_rule (L : Operator R) (f : Four R) (n : ℕ) :
    L (f^n) = (n : Four R)*f^(n-1)*L f := by
  rw [L.leibniz_pow,nsmul_eq_mul,smul_eq_mul,mul_assoc]
private theorem prod_rule (L : Operator R) (f g : Four R) :
    L (f*g) = L f * g + f * L g := by
  rw [L.leibniz,smul_eq_mul,smul_eq_mul,add_comm,mul_comm g]
private theorem nat_rule (L : Operator R) (n : ℕ) : L n = 0 := by
  rw [← map_natCast (C : R →+* Four R)]
  exact L.map_algebraMap _

def D (p q : ℕ) : Operator R :=
  pderiv (0 : Fin 4) -
    (X (0 : Fin 4) ^ (p-1) : Four R) • pderiv 1 -
    (X (0 : Fin 4) ^ (q-1) : Four R) • pderiv 2 -
    (X (0 : Fin 4) ^ (p*q-1) - X (0 : Fin 4) ^ (p-1)*X (1 : Fin 4) ^ (q-1)
      - X (0 : Fin 4) ^ (q-1)*X (2 : Fin 4) ^ (p-1) : Four R) • pderiv 3

def E (q : ℕ) : Operator R :=
  pderiv (1 : Fin 4) - (X (1 : Fin 4) ^ (q-1) : Four R) • pderiv 3

def Eother (p : ℕ) : Operator R :=
  pderiv (2 : Fin 4) - (X (2 : Fin 4) ^ (p-1) : Four R) • pderiv 3

theorem E_apply (q : ℕ) (f : Four R) : E q f = Cross.E q f := by
  simp [E,Cross.E]

theorem on_variables (p q : ℕ) :
    let L := D (R := R) p q
    L (X 0) = 1 ∧ L (X 1) = -(X 0 ^ (p-1)) ∧ L (X 2) = -(X 0 ^ (q-1)) ∧
    L (X 3) = -(X 0 ^ (p*q-1) - X 0 ^ (p-1)*X 1 ^ (q-1)
        - X 0 ^ (q-1)*X 2 ^ (p-1)) := by
  simp [D]

theorem ghosts (p q : ℕ) :
    let L := D (R := R) p q
    L (X 0) = 1 ∧ L (lower p X) = 0 ∧ L (side q X) = 0 ∧ L (upper p q X) = 0 := by
  obtain ⟨hz,hi,hj,hk⟩ := on_variables (R := R) p q
  refine ⟨hz,?_,?_,?_⟩ <;>
    simp only [lower,side,upper,map_add,prod_rule,nat_rule,pow_rule,hz,hi,hj,hk,Nat.cast_mul] <;> ring

/-- The coefficient of X₃ is q, a unit after reduction modulo p. -/
def invariant (p q : ℕ) : Four R :=
  offDiagonal q p ![X 0,X 2,X 1,X 3]

private theorem inv_ghost [Fact p.Prime] [Fact q.Prime] (hne : p ≠ q) :
    (side q (R := Four R) X)^p + (p : Four R)*invariant p q = upper p q X := by
  have h := ghost_frobenius (R := Four R) hne.symm ![X 0,X 2,X 1,X 3]
  refine h.trans ?_
  change (X 0 : Four R)^(q*p) + (q : Four R)*X 2^p + (p : Four R)*X 1^q + (q : Four R)*(p : Four R)*X 3 = _
  rw [upper,Nat.mul_comm q p]
  ring

private theorem inv_int [Fact p.Prime] [Fact q.Prime] (hne : p ≠ q) :
    D p q (invariant (R := ℤ) p q) = 0 := by
  have h := congrArg (D p q (R := ℤ)) (inv_ghost (R := ℤ) hne)
  obtain ⟨_,_,hq,hpq⟩ := ghosts (R := ℤ) p q
  rw [map_add,pow_rule,hq,prod_rule,nat_rule,hpq,mul_zero,zero_mul,zero_add,zero_add,
    ← map_natCast (C : ℤ →+* Four ℤ) p] at h
  ext m : 1
  have he := congrArg (fun f : Four ℤ => f.coeff m) h
  rw [coeff_C_mul] at he
  change (p : ℤ)*_ = (0 : ℤ) at he
  change _ = (0 : ℤ)
  exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

theorem D_map {S : Type} [CommRing S] (p q : ℕ) (φ : R →+* S) (f : Four R) :
    MvPolynomial.map φ (D p q f) = D p q (MvPolynomial.map φ f) := by
  simp only [D, Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul,map_sub,map_mul,
    map_pow,map_X,pderiv_map]

theorem D_invariant [Fact p.Prime] [Fact q.Prime] (hne : p ≠ q) :
    D p q (invariant (R := R) p q) = 0 := by
  let φ := Int.castRingHom R
  have h := congrArg (MvPolynomial.map (σ := Fin 4) φ) (inv_int hne)
  rw [D_map,map_zero] at h
  have he (i : Fin 4) : MvPolynomial.map φ (![X 0,X 2,X 1,X 3] i : Four ℤ) =
      (![X 0,X 2,X 1,X 3] i : Four R) := by
    fin_cases i <;> exact MvPolynomial.map_X φ _
  simpa only [invariant,offDiagonal,mixed,map_add,map_sub,map_pow,map_mul,map_sum,
    map_natCast,he] using h

/-- Derivatives in the last variable are fixed by the invariant, once
    the zeroth and second variables are killed. -/
private theorem inv_rule (p q : ℕ) (L : Operator R)
    (hx : L (X 0) = 0) (hj : L (X 2) = 0) :
    L (invariant p q) = (q : Four R)*((X 1)^(q-1)*L (X 1) + L (X 3)) := by
  let w : Square (Four R) := ![X 0,X 2,X 1,X 3]
  have hm : L (mixed q p w) = 0 := by
    rw [mixed,map_sum]
    apply Finset.sum_eq_zero
    intro j _
    simp only [prod_rule,pow_rule,nat_rule,show w 0 = X 0 by rfl,show w 1 = X 2 by rfl,hx,hj,
      zero_mul,mul_zero,zero_add]
  change L (offDiagonal q p w) = _
  rw [offDiagonal,map_add,map_sub,hm,map_sub,prod_rule,prod_rule]
  simp only [pow_rule,nat_rule,show w 1 = X 2 by rfl,show w 2 = X 1 by rfl,
    show w 3 = X 3 by rfl,hj]
  ring

private theorem iter_zero (L : Operator R) {f : Four R} (h : L f = 0)
    {n : ℕ} (hn : 0 < n) : (L : Four R → Four R)^[n] f = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact h
    | succ n => rw [Function.iterate_succ_apply',ih (Nat.succ_pos _),map_zero]

private theorem restricted_zero [Fact p.Prime] [CharP R p] (L : Operator R)
    {f : Four R} (h : L f = 0) : restricted p L f = 0 := by
  rw [restricted_apply]
  exact iter_zero L h (Fact.out : p.Prime).pos

private theorem second_zero [Fact p.Prime] [CharP R p] (L : Operator R)
    {f : Four R} (h : L f = 1) : restricted p L f = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  rw [restricted_apply]
  have he : p = (p-1)+1 := by omega
  calc
    _ = (L : Four R → Four R)^[(p-1)+1] f := by rw [← he]
    _ = 0 := by
      rw [Function.iterate_succ_apply,h]
      exact iter_zero L L.map_one_eq_zero (by omega)

variable [Fact p.Prime] [Fact q.Prime]

private theorem unit_q (hne : p ≠ q) : IsUnit (q : Four (ZMod p)) := by
  have hu : (q : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq
      (Fact.out : p.Prime) (Fact.out : q.Prime)]
    exact hne
  rw [← map_natCast (C : ZMod p →+* Four (ZMod p))]
  exact (isUnit_iff_ne_zero.mpr hu).map _

omit [Fact q.Prime] in
private theorem wilson_step (q : ℕ) :
    restricted p (D p q (R := ZMod p)) (X 1) = 1 := by
  let L := D (R := ZMod p) p q
  have hp := (Fact.out : p.Prime).one_le
  obtain ⟨hx,hi,_,_⟩ := on_variables (R := ZMod p) p q
  have ha (k : ℕ) : (L : Four (ZMod p) → Four (ZMod p))^[k+1] (X 1) =
      -((Nat.descFactorial (p-1) k : Four (ZMod p)) * X 0^(p-1-k)) := by
    induction k with
    | zero =>
      rw [Function.iterate_succ_apply',Function.iterate_zero_apply,
        Nat.descFactorial_zero,Nat.cast_one,one_mul,Nat.sub_zero]
      exact hi
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih,map_neg,prod_rule,nat_rule,pow_rule,
        show L (X 0) = 1 from hx,Nat.descFactorial_succ,Nat.cast_mul,
        show p-1-k-1 = p-1-(k+1) by omega]
      ring
  have h := ha (p-1)
  have hw := congrArg (C : ZMod p →+* Four (ZMod p)) (ZMod.wilsons_lemma p)
  rw [map_natCast,map_neg,map_one] at hw
  rw [Nat.sub_add_cancel hp,Nat.descFactorial_self,Nat.sub_self,pow_zero,mul_one,hw,neg_neg] at h
  rw [restricted_apply]
  exact h

/-- The p-th iterate of D on the full four-variable algebra. -/
theorem D_power (hne : p ≠ q) (f : Four (ZMod p)) :
    (D p q : Four (ZMod p) → Four (ZMod p))^[p] f = E q f := by
  let L := restricted p (D p q (R := ZMod p))
  obtain ⟨hx,_,hj,_⟩ := ghosts (R := ZMod p) p q
  have h0 : L (X 0) = 0 := second_zero _ hx
  have h1 : L (X 1) = 1 := wilson_step q
  have h2 : L (X 2) = 0 := by
    have h : L (side q X) = 0 := restricted_zero _ hj
    rw [side,map_add,pow_rule,h0,prod_rule,nat_rule,mul_zero,zero_mul,zero_add,zero_add] at h
    exact (unit_q hne).mul_left_cancel (h.trans (mul_zero _).symm)
  have h3 : L (X 3) = -(X 1 ^ (q-1)) := by
    have h : L (invariant p q) = 0 := restricted_zero _ (D_invariant hne)
    rw [inv_rule p q L h0 h2,h1,mul_one] at h
    exact neg_eq_of_add_eq_zero_right ((unit_q hne).mul_left_cancel
      (h.trans (mul_zero _).symm)) |>.symm
  have he : L = E q := by
    ext i : 1
    fin_cases i <;> simp [h0,h1,h2,h3,E]
  rw [← restricted_apply]
  exact DFunLike.congr_fun he f

/-- The same-characteristic iterate loses the last coordinate. -/
theorem blind_E (hne : p ≠ q) (f : Four (ZMod p)) :
    (E q : Four (ZMod p) → Four (ZMod p))^[p] f = 0 := by
  let L := restricted p (E q (R := ZMod p))
  have h0 : L (X 0) = 0 := restricted_zero _ (by simp [E])
  have h1 : L (X 1) = 0 := second_zero _ (by simp [E])
  have h2 : L (X 2) = 0 := restricted_zero _ (by simp [E])
  have h3 : L (X 3) = 0 := by
    have hi : E q (invariant p q (R := ZMod p)) = 0 := by
      rw [inv_rule p q (E q) (by simp [E]) (by simp [E])]
      simp [E]
    have h : L (invariant p q) = 0 := restricted_zero _ hi
    rw [inv_rule p q L h0 h2,h1,mul_zero,zero_add] at h
    exact (unit_q hne).mul_left_cancel (h.trans (mul_zero _).symm)
  have he : L = 0 := by
    ext i : 1
    fin_cases i <;> simp [h0,h1,h2,h3]
  rw [← restricted_apply]
  exact DFunLike.congr_fun he f

theorem blind_D (hne : p ≠ q) (f : Four (ZMod p)) :
    (D p q : Four (ZMod p) → Four (ZMod p))^[p^2] f = 0 := by
  rw [pow_two,Function.iterate_mul,funext (D_power hne)]
  exact blind_E hne f

omit [Fact p.Prime] in
theorem cross_power (q : ℕ) [Fact q.Prime] (f : Four (ZMod q)) :
    (E q : Four (ZMod q) → Four (ZMod q))^[q] f = pderiv 3 f := by
  rw [funext (E_apply (R := ZMod q) q)]
  exact Cross.restricted q f

/-! ## Exchange of the two prime labels -/
def τ : Fin 4 ≃ Fin 4 := Equiv.swap 1 2

theorem exchange_D (p q : ℕ) (f : Four R) :
    rename τ (D p q f) = D q p (rename τ f) := by
  simp only [D,Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul,map_sub,map_mul,
    map_pow,rename_X,← pderiv_rename τ.injective,
    show τ 0 = 0 by decide,show τ 1 = 2 by decide,show τ 2 = 1 by decide,
    show τ 3 = 3 by decide,Nat.mul_comm p q]
  ring

theorem exchange_E (q : ℕ) (f : Four R) :
    rename τ (Eother q f) = E q (rename τ f) := by
  simp only [Eother,E,Derivation.sub_apply,Derivation.smul_apply,smul_eq_mul,map_sub,
    map_mul,map_pow,rename_X,← pderiv_rename τ.injective,
    show τ 2 = 1 by decide,show τ 3 = 3 by decide]

theorem D_power_other (hne : p ≠ q) (f : Four (ZMod q)) :
    (D p q : Four (ZMod q) → Four (ZMod q))^[q] f = Eother p f := by
  have h : Function.Semiconj (rename τ) (D p q (R := ZMod q)) (D q p) := exchange_D p q
  apply rename_injective τ τ.injective
  rw [h.iterate_right q f,exchange_E,D_power hne.symm]

theorem blind_other (hne : p ≠ q) (f : Four (ZMod q)) :
    (D p q : Four (ZMod q) → Four (ZMod q))^[q^2] f = 0 ∧
    (Eother p : Four (ZMod q) → Four (ZMod q))^[q] f = 0 := by
  have h : Function.Semiconj (rename τ) (Eother p (R := ZMod q)) (E p) := exchange_E p
  rw [pow_two,Function.iterate_mul,funext (D_power_other hne)]
  suffices he : (Eother p : Four (ZMod q) → Four (ZMod q))^[q] f = 0 from ⟨he,he⟩
  apply rename_injective τ τ.injective
  rw [h.iterate_right q f,blind_E hne.symm,map_zero]

omit [Fact q.Prime] in
theorem cross_other (p : ℕ) [Fact p.Prime] (f : Four (ZMod p)) :
    (Eother p : Four (ZMod p) → Four (ZMod p))^[p] f = pderiv 3 f := by
  have h : Function.Semiconj (rename τ) (Eother p (R := ZMod p)) (E p) := exchange_E p
  apply rename_injective τ τ.injective
  rw [h.iterate_right p f,cross_power,← pderiv_rename τ.injective,show τ 3 = 3 by decide]

/-- One integral residual, with distinct changes of coefficient ring. -/
theorem lift_certificate (hne : p ≠ q) :
    (∀ f : Four ℤ, MvPolynomial.map (Int.castRingHom (ZMod p)) (E q f) =
      (D p q : Four (ZMod p) → Four (ZMod p))^[p]
        (MvPolynomial.map (Int.castRingHom (ZMod p)) f)) ∧
    (∀ f : Four ℤ, MvPolynomial.map (Int.castRingHom (ZMod q)) (E q f) =
      E q (MvPolynomial.map (Int.castRingHom (ZMod q)) f)) ∧
    (∀ f : Four (ZMod q), (E q : Four (ZMod q) → Four (ZMod q))^[q] f = pderiv 3 f) := by
  refine ⟨?_,?_,cross_power q⟩
  · intro f
    rw [D_power hne,E_apply,E_apply,Cross.coefficient_change]
  · intro f
    rw [E_apply,E_apply,Cross.coefficient_change]

end ShtarkiCrossLegWittWronskian
end
