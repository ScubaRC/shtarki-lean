import ShtarkiBiPrimeBigWittBridge

/-! Bridge 23. Primarity is the divisibility condition in the Gaussian
integers. Place data are derived from a generator of odd prime norm. -/
set_option autoImplicit false
noncomputable section
namespace MarkXI.Orientation
abbrev G := GaussianInt

def IsPrimary (z : G) : Prop := (⟨2,2⟩ : G) ∣ z - 1

theorem primary_iff (z : G) :
    IsPrimary z ↔ z.im % 2 = 0 ∧ (z.re + z.im) % 4 = 1 := by
  constructor
  · rintro ⟨w,hw⟩
    have hx := congrArg Zsqrtd.re hw
    have hy := congrArg Zsqrtd.im hw
    simp only [Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_sub,Zsqrtd.im_sub,
      Zsqrtd.re_one,Zsqrtd.im_one] at hx hy
    omega
  · rintro ⟨hi,hs⟩
    refine ⟨⟨(z.re+z.im-1)/4,(z.im-z.re+1)/4⟩, ?_⟩
    apply Zsqrtd.ext <;>
      simp only [Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_sub,Zsqrtd.im_sub,
        Zsqrtd.re_one,Zsqrtd.im_one] <;> omega

def value {q : ℕ} (z : G) (t : ZMod q) := (z.re : ZMod q) + t * z.im

def atRoot {q : ℕ} {t : ZMod q} (ht : t^2 = -1) : G →+* ZMod q :=
  Zsqrtd.lift ⟨t,by simpa [pow_two] using ht⟩

theorem atRoot_apply {q : ℕ} {t : ZMod q} (ht : t^2 = -1) (z : G) :
    atRoot ht z = value z t := by simp [atRoot,value,mul_comm]

structure Generator (q : ℕ) (b : G) : Prop where
  odd : q ≠ 2
  primary : IsPrimary b
  norm : b.re^2 + b.im^2 = q

variable {q p : ℕ} {a b : G} [Fact q.Prime]

theorem two_ne (ho : q ≠ 2) : (2 : ZMod q) ≠ 0 := by
  have h : (↑(2 : ℕ) : ZMod q) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff,Nat.prime_dvd_prime_iff_eq
      (Fact.out : q.Prime) Nat.prime_two]
    exact ho
  simpa using h

theorem im_ne (hb : Generator q b) : (b.im : ZMod q) ≠ 0 := by
  intro hi
  have e : (b.re : ZMod q)^2 + (b.im : ZMod q)^2 = 0 := by
    have he := congrArg (Int.cast : ℤ → ZMod q) hb.norm
    simpa using he
  rw [hi,zero_pow (by decide : 2 ≠ 0),add_zero] at e
  have hr := eq_zero_of_pow_eq_zero e
  obtain ⟨x,hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hr
  obtain ⟨y,hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hi
  have hz : (q : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have h : (q : ℤ) * (q * (x^2 + y^2)) = (q : ℤ) * 1 := by
    have hn := hb.norm
    rw [hx,hy] at hn
    linear_combination hn
  have hd : (q : ℤ) ∣ 1 := ⟨x^2+y^2, (mul_left_cancel₀ hz h).symm⟩
  have hdn : q ∣ 1 := by exact_mod_cast hd
  exact (Fact.out : q.Prime).not_dvd_one hdn

def root (q : ℕ) [Fact q.Prime] (b : G) : ZMod q := -(b.re : ZMod q) / (b.im : ZMod q)

theorem root_spec (hb : Generator q b) :
    (root q b)^2 = -1 ∧ value b (root q b) = 0 ∧ value b (-(root q b)) ≠ 0 := by
  have h := im_ne hb
  have e : (b.re : ZMod q)^2 + (b.im : ZMod q)^2 = 0 := by
    have he := congrArg (Int.cast : ℤ → ZMod q) hb.norm
    simpa using he
  have hs : root q b ^ 2 = -1 := by
    rw [root,div_pow,neg_sq,div_eq_iff (pow_ne_zero 2 h)]
    linear_combination e
  have hz : value b (root q b) = 0 := by
    rw [value, root, div_mul_cancel₀ _ h, add_neg_cancel]
  refine ⟨hs,hz,?_⟩
  intro ho
  have hn : root q b ≠ 0 := fun he => by
    rw [he,zero_pow (by decide : 2 ≠ 0)] at hs
    exact (neg_ne_zero.mpr one_ne_zero) hs.symm
  apply mul_ne_zero (mul_ne_zero (two_ne hb.odd) hn) h
  unfold value at hz ho
  linear_combination hz - ho

theorem distinct_roots (hb : Generator q b) : root q b ≠ -root q b := by
  obtain ⟨_,hz,ho⟩ := root_spec hb
  exact fun e => ho ((congrArg (value b) e.symm).trans hz)

/-- Componentwise divisibility follows from testing both homomorphisms. -/
theorem split_dvd {t : ZMod q} (hne : t ≠ -t) {z : G}
    (hz : value z t = 0) (ho : value z (-t) = 0) : (q : G) ∣ z := by
  unfold value at hz ho
  have hi : (z.im : ZMod q) = 0 := by
    apply (mul_eq_zero.mp (show (t - -t) * z.im = 0 by
      linear_combination hz - ho)).resolve_left (sub_ne_zero.mpr hne)
  have hr : (z.re : ZMod q) = 0 := by simpa only [hi,mul_zero,add_zero] using hz
  obtain ⟨x,hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hr
  obtain ⟨y,hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hi
  refine ⟨⟨x,y⟩, ?_⟩
  apply Zsqrtd.ext <;> simp [hx,hy]

theorem split_fermat (hb : Generator q b) (z : G) : (q : G) ∣ z - z^q := by
  have h (t : ZMod q) (ht : t^2 = -1) : value (z-z^q) t = 0 := by
    rw [← atRoot_apply ht, map_sub, map_pow, Witt.frobenius_fixed, sub_self]
  exact split_dvd (distinct_roots hb) (h _ (root_spec hb).1)
    (h _ (by rw [neg_sq,(root_spec hb).1]))

/-- Euler signs at the two places multiply to the character of the norm. -/
theorem product_sign (ha : Generator p a) {t : ZMod q} (ht : t^2 = -1) :
    value a t ^ ((q-1)/2) * value a (-t) ^ ((q-1)/2) = (p : ZMod q) ^ ((q-1)/2) := by
  have he : value a t * value a (-t) = (p : ZMod q) := by
    have hn : (a.re : ZMod q)^2 + (a.im : ZMod q)^2 = p := by
      simpa only [Int.cast_add,Int.cast_pow,Int.cast_natCast] using
        congrArg (Int.cast : ℤ → ZMod q) ha.norm
    unfold value
    linear_combination hn - (a.im : ZMod q)^2 * ht
  rw [← mul_pow,he]

theorem sign_separation (ha : Generator p a) (hb : Generator q b)
    (hχ : (p : ZMod q) ^ ((q-1)/2) = -1) :
    let t := root q b
    let e := (q-1)/2
    (value a t ^ e = 1 ∧ value a (-t) ^ e ≠ 1) ∨
    (value a (-t) ^ e = 1 ∧ value a t ^ e ≠ 1) := by
  let t := root q b
  let e := (q-1)/2
  have hm : value a t ^ e * value a (-t) ^ e = -1 :=
    (product_sign ha (root_spec hb).1).trans hχ
  have hodd := (Fact.out : q.Prime).eq_two_or_odd.resolve_left hb.odd
  have he : e * 2 = q-1 := by unfold e; omega
  have hne : (-1 : ZMod q) ≠ 1 := by
    intro h
    exact two_ne hb.odd (by linear_combination -h)
  have hx : value a t ≠ 0 := by
    intro h
    have hp : e ≠ 0 := by have := (Fact.out : q.Prime).one_lt; omega
    rw [h,zero_pow hp,zero_mul] at hm
    exact (neg_ne_zero.mpr one_ne_zero) hm.symm
  have hs : (value a t ^ e)^2 = (1 : ZMod q)^2 := by
    rw [← pow_mul,he,Witt.fermat hx,one_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · rw [h,one_mul] at hm
    exact Or.inl ⟨h,hm ▸ hne⟩
  · rw [h,neg_one_mul,neg_inj] at hm
    exact Or.inr ⟨hm,h ▸ hne⟩

end MarkXI.Orientation
end
