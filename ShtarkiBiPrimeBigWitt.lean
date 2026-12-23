import ShtarkiBiPrimeBigWittBridge

/-! Module 20. The two length-two functors give an integral model of the
square. An integral triangular change identifies its usual four coordinates. -/

set_option autoImplicit false
noncomputable section
namespace ShtarkiBiPrimeBigWitt
open MarkXI.Witt MvPolynomial
variable {p q : ℕ} {R S : Type} [CommRing R] [CommRing S]

/-- The prime-length truncation with coordinates indexed by 1 and p. -/
@[ext] structure Short (p : ℕ) (R : Type) where
  a : R
  b : R

namespace Short
instance : Zero (Short p R) := ⟨⟨0,0⟩⟩
instance : One (Short p R) := ⟨⟨1,0⟩⟩
instance : Add (Short p R) :=
  ⟨fun x y => ⟨x.a+y.a,x.b+y.b-crossTerm p x.a y.a⟩⟩
instance : Neg (Short p R) :=
  ⟨fun x => ⟨-x.a,-x.b+crossTerm p (-x.a) x.a⟩⟩
instance : Mul (Short p R) :=
  ⟨fun x y => ⟨x.a*y.a,x.a^p*y.b+y.a^p*x.b+(p : R)*x.b*y.b⟩⟩

def gh (x : Short p R) : R := x.a^p+(p : R)*x.b
def change (f : R →+* S) (x : Short p R) : Short p S := ⟨f x.a,f x.b⟩

theorem change_add (f : R →+* S) (x y : Short p R) :
    change f (x+y) = change f x + change f y := by
  apply Short.ext
  · exact map_add f _ _
  · change f (x.b+y.b-crossTerm p x.a y.a) = f x.b + f y.b - crossTerm p (f x.a) (f y.a)
    simp only [crossTerm,map_sub,map_add,map_sum,map_mul,map_pow,map_natCast]
theorem change_mul (f : R →+* S) (x y : Short p R) :
    change f (x*y) = change f x * change f y := by
  apply Short.ext
  · exact map_mul f _ _
  · change f (x.a^p*y.b+y.a^p*x.b+(p : R)*x.b*y.b) =
      (f x.a)^p*f y.b+(f y.a)^p*f x.b+(p : S)*f x.b*f y.b
    simp only [map_add,map_mul,map_pow,map_natCast]
theorem change_one (f : R →+* S) : change f (1 : Short p R) = 1 :=
  Short.ext (map_one f) (map_zero f)
theorem change_zero (f : R →+* S) : change f (0 : Short p R) = 0 :=
  Short.ext (map_zero f) (map_zero f)

theorem gh_add [Fact p.Prime] (x y : Short p R) : gh (x+y) = gh x + gh y := by
  change (x.a+y.a)^p+(p : R)*(x.b+y.b-crossTerm p x.a y.a) = _
  rw [crossTerm_spec p,gh,gh]
  ring
theorem gh_mul (x y : Short p R) : gh (x*y) = gh x * gh y := by
  change (x.a*y.a)^p+(p : R)*(x.a^p*y.b+y.a^p*x.b+(p : R)*x.b*y.b) = _
  rw [mul_pow,gh,gh]
  ring

private abbrev Free (R : Type) := MvPolynomial R ℤ
private def spec (R : Type) [CommRing R] : Free R →+* R := eval₂Hom (Int.castRingHom R) id

private theorem lift_all (x : Short p R) :
    ∃ y : Short p (Free R), change (spec R) y = x := by
  exact ⟨⟨X x.a,X x.b⟩,Short.ext (by simp [change,spec]) (by simp [change,spec])⟩

omit [CommRing R] in
/-- Cancel only over the free ring, coefficient by coefficient. -/
private theorem free_ext [Fact p.Prime] (x y : Short p (Free R)) (ha : x.a = y.a) (hb : gh x = gh y) :
    x = y := by
  apply Short.ext ha
  rw [gh,gh,ha,add_right_inj, ← map_natCast (C : ℤ →+* Free R) p] at hb
  ext m : 1
  have h := congrArg (fun f : Free R => f.coeff m) hb
  rw [coeff_C_mul,coeff_C_mul] at h
  exact mul_left_cancel₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p : ℤ) ≠ 0) h

private theorem first_add (x y : Short p R) : (x+y).a = x.a+y.a := rfl
private theorem first_mul (x y : Short p R) : (x*y).a = x.a*y.a := rfl

variable [Fact p.Prime]

instance ring : CommRing (Short p R) :=
  CommRing.ofMinimalAxioms
    (by
      intro x y z
      obtain ⟨X,rfl⟩ := lift_all x
      obtain ⟨Y,rfl⟩ := lift_all y
      obtain ⟨Z,rfl⟩ := lift_all z
      simp only [← change_add]
      apply congrArg (change (spec R))
      apply free_ext <;> simp only [first_add,gh_add,add_assoc])
    (by
      intro x
      obtain ⟨X,rfl⟩ := lift_all x
      rw [← change_zero (spec R),← change_add]
      apply congrArg (change (spec R))
      apply free_ext
      · exact zero_add _
      · rw [gh_add]
        have hz : gh (0 : Short p (Free R)) = 0 := by
          change (0 : Free R)^p + (p : Free R)*0 = 0
          rw [zero_pow (Fact.out : p.Prime).ne_zero,mul_zero,add_zero]
        rw [hz,zero_add])
    (by
      intro x
      apply Short.ext
      · exact neg_add_cancel _
      · change -x.b + crossTerm p (-x.a) x.a + x.b - crossTerm p (-x.a) x.a = 0
        ring)
    (by
      intro x y z
      obtain ⟨X,rfl⟩ := lift_all x
      obtain ⟨Y,rfl⟩ := lift_all y
      obtain ⟨Z,rfl⟩ := lift_all z
      simp only [← change_mul]
      apply congrArg (change (spec R))
      apply free_ext <;> simp only [first_mul,gh_mul,mul_assoc])
    (by
      intro x y
      obtain ⟨X,rfl⟩ := lift_all x
      obtain ⟨Y,rfl⟩ := lift_all y
      simp only [← change_mul]
      apply congrArg (change (spec R))
      apply free_ext <;> simp only [first_mul,gh_mul,mul_comm])
    (by
      intro x
      apply Short.ext
      · exact one_mul _
      · change (1 : R)^p*x.b + x.a^p*0+(p : R)*0*x.b = x.b
        simp)
    (by
      intro x y z
      obtain ⟨X,rfl⟩ := lift_all x
      obtain ⟨Y,rfl⟩ := lift_all y
      obtain ⟨Z,rfl⟩ := lift_all z
      simp only [← change_mul,← change_add]
      apply congrArg (change (spec R))
      apply free_ext <;> simp only [first_mul,first_add,gh_mul,gh_add,mul_add])

def first : Short p R →+* R where
  toFun := Short.a
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def ghost : Short p R →+* R where
  toFun := gh
  map_one' := by change (1 : R)^p+(p : R)*0 = 1; simp
  map_zero' := by
    change (0 : R)^p+(p : R)*0 = 0
    rw [zero_pow (Fact.out : p.Prime).ne_zero,mul_zero,add_zero]
  map_add' := gh_add
  map_mul' := gh_mul

def map (f : R →+* S) : Short p R →+* Short p S where
  toFun := change f
  map_one' := change_one f
  map_zero' := change_zero f
  map_add' := change_add f
  map_mul' := change_mul f

theorem natural (f : R →+* S) (x : Short p R) :
    ghost (map f x) = f (ghost x) := by
  change (f x.a)^p + (p : S)*f x.b = f (x.a^p + (p : R)*x.b)
  rw [map_add,map_pow,map_mul,map_natCast]
end Short

/-- Inner p, outer q. The coordinate conversion below uses no inverse in R. -/
abbrev BiPrimeWitt (R : Type) (p q : ℕ) := Short q (Short p R)

def shift (p q : ℕ) (x y : R) : R :=
  (↑((p^(q-1)-1)/q) : R)*y^q +
  ∑ j ∈ Finset.range (q-1),
    (↑(q.choose (j+1) / q * p^j) : R) * x^(p*(q-(j+1))) * y^(j+1)

def coordinates (p q : ℕ) (R : Type) [CommRing R] : BiPrimeWitt R p q ≃ Square R where
  toFun x := ![x.a.a,x.a.b,x.b.a,x.b.b+shift p q x.a.a x.a.b]
  invFun w := ⟨⟨w 0,w 1⟩,⟨w 2,w 3 - shift p q (w 0) (w 1)⟩⟩
  left_inv x := by
    apply Short.ext
    · rfl
    apply Short.ext
    · rfl
    exact add_sub_cancel_right _ _
  right_inv w := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact sub_add_cancel _ _

theorem shift_spec (p q : ℕ) (w : Square R) :
    (p : R)*shift p q (w 0) (w 1) =
    (↑(p*((p^(q-1)-1)/q)) : R)*w 1^q + mixed p q w := by
  rw [shift, mul_add, Finset.mul_sum, mixed]
  congr 1
  · rw [Nat.cast_mul,mul_assoc]
  · refine Finset.sum_congr rfl ?_
    intro j _
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,pow_succ]
    ring

variable [Fact p.Prime] [Fact q.Prime]

def Fp (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    BiPrimeWitt R p q →+* Short q R := Short.map Short.ghost
def Fq (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    BiPrimeWitt R p q →+* Short p R := Short.ghost

theorem commute (x : BiPrimeWitt R p q) :
    Short.ghost (Fp p q x) = Short.ghost (Fq p q x) :=
  Short.natural Short.ghost x

theorem fp_formula (w : Square R) :
    Fp p q ((coordinates p q R).symm w) = ⟨lower p w,offDiagonal p q w⟩ := by
  apply Short.ext
  · rfl
  · change w 2^p+(p : R)*(w 3 - shift p q (w 0) (w 1)) = offDiagonal p q w
    rw [mul_sub,shift_spec,offDiagonal]
    ring

theorem fp_for (x : BiPrimeWitt R p q) :
    (Fp p q x).a = lower p (coordinates p q R x) ∧
    (Fp p q x).b = offDiagonal p q (coordinates p q R x) := by
  have he := fp_formula (p := p) (q := q) (coordinates p q R x)
  rw [Equiv.symm_apply_apply] at he
  rw [he]
  exact ⟨rfl,rfl⟩

theorem fq_first (x : BiPrimeWitt R p q) :
    (Fq p q x).a = side q (coordinates p q R x) := by
  have he := Short.natural (Short.first (p := p) (R := R)) x
  exact he.symm

theorem frobenius_laws (hne : p ≠ q) (x : BiPrimeWitt R p q) :
    GhostFrob p q (coordinates p q R x) (Fp p q x).a (Fp p q x).b := by
  refine ⟨(fp_for x).1,?_⟩
  rw [(fp_for x).1,(fp_for x).2,ghost_frobenius hne]

theorem top_ghost (hne : p ≠ q) (x : BiPrimeWitt R p q) :
    Short.ghost (Fp p q x) = upper p q (coordinates p q R x) :=
  (frobenius_laws hne x).atQ

/-- Both prime components and the top component of the ghost map. -/
def ghosts (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    BiPrimeWitt R p q →+* (Fin 4 → R) :=
  RingHom.pi ![Short.first.comp Short.first, Short.first.comp (Fp p q),
    Short.first.comp (Fq p q), Short.ghost.comp (Fp p q)]

theorem ghost_spec (hne : p ≠ q) (x : BiPrimeWitt R p q) :
    let w := coordinates p q R x
    ghosts p q x = ![w 0, lower p w, side q w, upper p q w] := by
  intro w
  funext i
  fin_cases i
  · rfl
  · exact (fp_for x).1
  · exact fq_first x
  · exact top_ghost hne x

theorem product_laws (hne : p ≠ q) (x y : BiPrimeWitt R p q) :
    GhostProduct p q (coordinates p q R x) (coordinates p q R y)
      (coordinates p q R (x*y)) := by
  constructor
  · rw [← (fp_for _).1,← (fp_for _).1,← (fp_for _).1,map_mul]
    rfl
  · rw [← top_ghost hne,← top_ghost hne,← top_ghost hne,map_mul,map_mul]

/-- The actual square multiplication and the actual ring homomorphism
    give both hypotheses of the Module 24 interface. -/
theorem bridge (hne : p ≠ q) (c w : Square R) :
    let e := coordinates p q R
    let x := e.symm c * e.symm w
    GhostProduct p q c w (e x) ∧ GhostFrob p q (e x) (Fp p q x).a (Fp p q x).b := by
  intro e x
  refine ⟨?_,frobenius_laws hne x⟩
  simpa only [Equiv.apply_symm_apply] using
    product_laws hne ((coordinates p q R).symm c) ((coordinates p q R).symm w)

/-- Swapping the middle two coordinates exchanges the directions. -/
def swap (w : Square R) : Square R := ![w 0,w 2,w 1,w 3]

theorem fq_formula (hne : p ≠ q) (w : Square R) :
    Fq p q ((coordinates p q R).symm w) = ⟨side q w,offDiagonal q p (swap w)⟩ := by
  have identity {T : Type} [CommRing T] (x : BiPrimeWitt T p q) :
      ((Fq p q x).a)^p + (p : T)*(Fq p q x).b = upper p q (coordinates p q T x) :=
    (commute x).symm.trans (top_ghost hne x)
  let L := MvPolynomial R ℤ
  let f : L →+* R := eval₂Hom (Int.castRingHom R) id
  let v : Square L := fun i => X (w i)
  let x := (coordinates p q L).symm v
  have hx : coordinates p q L x = v := Equiv.apply_symm_apply _ _
  have hg := identity x
  rw [fq_first,hx] at hg
  have he := ghost_frobenius hne.symm (swap v)
  have ht : upper q p (swap v) = upper p q v := by
    change v 0 ^ (q*p) + (q : L)*v 2^p + p*v 1^q + (q : L)*p*v 3 = _
    rw [upper,Nat.mul_comm q p]
    ring
  have hs : lower q (swap v) = side q v := rfl
  rw [ht,hs] at he
  have eq : (Fq p q x).b = offDiagonal q p (swap v) := by
    have h : (p : L)*(Fq p q x).b = p*offDiagonal q p (swap v) :=
      add_left_cancel (hg.trans he.symm)
    rw [← map_natCast (C : ℤ →+* L) p] at h
    ext m : 1
    have hz := congrArg (fun a : L => a.coeff m) h
    rw [coeff_C_mul,coeff_C_mul] at hz
    exact mul_left_cancel₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero : (p : ℤ) ≠ 0) hz
  have hv (i : Fin 4) : f (v i) = w i := eval₂Hom_X' _ _ _
  have hv' (i : Fin 4) : f (swap v i) = swap w i := by fin_cases i <;> exact hv _
  have hs' : Short.map (Short.map f) x = (coordinates p q R).symm w := by
    apply Short.ext
    · exact Short.ext (hv 0) (hv 1)
    apply Short.ext
    · exact hv 2
    change f (v 3 - shift p q (v 0) (v 1)) = w 3 - shift p q (w 0) (w 1)
    simp only [shift,map_sub,map_add,map_mul,map_natCast,map_sum,map_pow,hv]
  apply Short.ext
  · rw [fq_first,Equiv.apply_symm_apply]
  · rw [← hs']
    have hn : Fq p q (Short.map (Short.map f) x) = Short.map f (Fq p q x) :=
      Short.natural (Short.map f) x
    rw [hn]
    change f (Fq p q x).b = offDiagonal q p (swap w)
    rw [eq]
    simp only [offDiagonal,mixed,map_add,map_sub,map_mul,map_sum,map_pow,map_natCast,hv']

/-! ## Wall 13A -/

open scoped TensorProduct

theorem tensor_zero (hne : p ≠ q) (z : ZMod p ⊗[ℤ] ZMod q) : z = 0 := by
  obtain ⟨u,v,h⟩ := ((Nat.coprime_primes (Fact.out : p.Prime)
    (Fact.out : q.Prime)).mpr hne).isCoprime
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => rw [ha,hb,add_zero]
  | tmul a b =>
    have hp : (p : ℤ) • a = 0 := by rw [zsmul_eq_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul]
    have hq : (q : ℤ) • b = 0 := by rw [zsmul_eq_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul]
    calc
      a ⊗ₜ[ℤ] b = ((u*(p : ℤ)+v*q) • a) ⊗ₜ[ℤ] b := by rw [h,one_smul]
      _ = 0 := by
        rw [add_smul,mul_smul,hp,smul_zero,zero_add,TensorProduct.smul_tmul,
          mul_smul,hq,smul_zero,TensorProduct.tmul_zero]

def crt (hne : p ≠ q) : ZMod (p*q) ≃+* ZMod p × ZMod q :=
  ZMod.chineseRemainder ((Nat.coprime_primes Fact.out Fact.out).mpr hne)

theorem orthogonal (hne : p ≠ q) :
    let e := (crt hne).symm (1,0)
    let f := (crt hne).symm (0,1)
    e*e = e ∧ f*f = f ∧ e*f = 0 ∧ e+f = 1 ∧ e ≠ 0 ∧ f ≠ 0 := by
  dsimp only
  simp only [← map_mul,← map_add, Prod.mk_mul_mk, Prod.mk_add_mk, one_mul, zero_mul,
    add_zero, zero_add, Prod.mk_zero_zero, Prod.mk_one_one, map_zero, map_one]
  simp

/-! ## The Jacobian in the p and pq slots -/

abbrev ZP := MvPolynomial (Fin 4) ℤ
def jac (p q : ℕ) : Matrix (Fin 2) (Fin 2) ZP :=
  let w : Square ZP := X
  !![pderiv (1 : Fin 4) (lower p w), pderiv (3 : Fin 4) (lower p w);
     pderiv (1 : Fin 4) (offDiagonal p q w), pderiv (3 : Fin 4) (offDiagonal p q w)]

private theorem nat_der (i : Fin 4) (n : ℕ) : pderiv i (n : ZP) = 0 := by
  rw [← map_natCast (C : ℤ →+* ZP),pderiv_C]

theorem jacobian (p q : ℕ) : (jac p q).det = (p : ZP)^2 := by
  have e30 := pderiv_X_of_ne (R := ℤ) (show (0 : Fin 4) ≠ 3 by decide)
  have e31 := pderiv_X_of_ne (R := ℤ) (show (1 : Fin 4) ≠ 3 by decide)
  have e32 := pderiv_X_of_ne (R := ℤ) (show (2 : Fin 4) ≠ 3 by decide)
  have e10 := pderiv_X_of_ne (R := ℤ) (show (0 : Fin 4) ≠ 1 by decide)
  have hm : pderiv (3 : Fin 4) (mixed p q (R := ZP) X) = 0 := by
    rw [mixed,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    simp only [pderiv_mul,pderiv_pow,nat_der,e30,e31,mul_zero,zero_mul,add_zero]
  have ho : pderiv (3 : Fin 4) (offDiagonal p q (R := ZP) X) = (p : ZP) := by
    simp only [offDiagonal,map_add,map_sub,pderiv_mul,pderiv_pow,nat_der,e31,e32,hm,
      pderiv_X_self,mul_zero,zero_mul,add_zero,sub_zero,mul_one,zero_add]
  simp only [jac,Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,ho,lower,
    map_add,pderiv_pow,pderiv_mul,nat_der,e10,e30,e31,pderiv_X_self,mul_zero,zero_mul,
    mul_one,zero_add,sub_zero,pow_two]

theorem jacobian_fibers (hne : p ≠ q) (x : Fin 4 → ZMod p) (y : Fin 4 → ZMod q) :
    eval₂Hom (Int.castRingHom (ZMod p)) x (jac p q).det = 0 ∧
    IsUnit (eval₂Hom (Int.castRingHom (ZMod q)) y (jac p q).det) := by
  have hp : (p : ZMod q) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq
      (Fact.out : q.Prime) (Fact.out : p.Prime)]
    exact Ne.symm hne
  rw [jacobian,map_pow,map_pow,map_natCast,map_natCast,ZMod.natCast_self,zero_pow (by decide : 2 ≠ 0)]
  exact ⟨rfl,(isUnit_iff_ne_zero.mpr hp).pow _⟩


/-- Resolve the test value by cancellation in ℤ first. The recurrence
    avoids reducing an entire finite sum in the kernel. -/
private theorem test_ones {q m : ℕ} [Fact q.Prime] (h : 2 ≠ q)
    (hm : 3^q = 3 + q*m) :
    offDiagonal 2 q (R := ZMod q) ![1,1,0,0] = -(m : ZMod q) := by
  let w : Square ℤ := ![1,1,0,0]
  have ht := ghost_frobenius (p := 2) h w
  have ha : lower 2 w = 3 := by decide
  have hb : upper 2 q w = 3 := by
    change (1 : ℤ)^(2*q) + (2 : ℤ)*1^q + (q : ℤ)*0^2 + (2 : ℤ)*q*0 = 3
    ring
  rw [ha,hb] at ht
  have hu : (3 : ℤ)^q = 3 + (q : ℤ)*m := by exact_mod_cast hm
  have he : offDiagonal 2 q w = -(m : ℤ) := by
    apply mul_left_cancel₀ (by exact_mod_cast (Fact.out : q.Prime).ne_zero : (q : ℤ) ≠ 0)
    linear_combination ht - hu
  let f := Int.castRingHom (ZMod q)
  have hv (i : Fin 4) : f (w i) = (![1,1,0,0] : Square (ZMod q)) i := by
    fin_cases i
    · exact map_one f
    · exact map_one f
    · exact map_zero f
    · exact map_zero f
  have he' := congrArg f he
  simpa only [offDiagonal,mixed,map_add,map_sub,map_mul,map_sum,map_pow,map_natCast,hv,
    map_neg] using he'

private theorem test_zero {q : ℕ} [Fact q.Prime]
    (h : (↑((2^(q-1)-1)/q : ℕ) : ZMod q) = 0) (y : ZMod q) :
    offDiagonal 2 q ![0,y,0,0] = 0 := by
  have hz : mixed 2 q (R := ZMod q) ![0,y,0,0] = 0 := by
    rw [mixed]
    apply Finset.sum_eq_zero
    intro j hj
    have hn : 2*(q-(j+1)) ≠ 0 := by have := Finset.mem_range.mp hj; omega
    rw [show (![0,y,0,0] : Square (ZMod q)) 0 = 0 by rfl,zero_pow hn,mul_zero,zero_mul]
  rw [offDiagonal,hz,Nat.cast_mul,h]
  change (0 : ZMod q)^2 - (↑(2 : ℕ) : ZMod q)*0*y^q - 0 + (↑(2 : ℕ) : ZMod q)*0 = 0
  simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,sub_zero,add_zero]

set_option exponentiation.threshold 2200 in
/-- The pure coefficient vanishes while the full second coordinate survives. -/
theorem wieferich_1093 :
    (↑((2^1092-1)/1093 : ℕ) : ZMod 1093) = 0 ∧
    (∀ y : ZMod 1093, offDiagonal 2 1093 ![0,y,0,0] = 0) ∧
    offDiagonal 2 1093 (R := ZMod 1093) ![1,1,0,0] = 157 ∧ (157 : ZMod 1093) ≠ 0 := by
  let _ : Fact (Nat.Prime 1093) := ⟨by norm_num⟩
  have hq : (↑((2^1092-1)/1093 : ℕ) : ZMod 1093) = 0 := by
    rw [← ZMod.natCast_mod, show ((2^1092-1)/1093 : ℕ)%1093 = 0 by decide +kernel, Nat.cast_zero]
  refine ⟨hq,test_zero (q := 1093) hq,?_,by decide⟩
  have hm : (3^1093 : ℕ) = 3 + 1093*((3^1093-3)/1093) := by decide +kernel
  have hn : ((3^1093-3)/1093 : ℕ)%1093 = 936 := by decide +kernel
  exact (test_ones (by decide) hm).trans (by rw [← ZMod.natCast_mod,hn]; decide)

end ShtarkiBiPrimeBigWitt
end
