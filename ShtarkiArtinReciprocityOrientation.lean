import ShtarkiArtinReciprocityOrientationBridge

/-! Module 23. A primary associate orients a generator in its own ideal.
    The two target places remain unordered until a score distinguishes them. -/

set_option autoImplicit false
noncomputable section
namespace ShtarkiArtinReciprocityOrientation
open MarkXI.Orientation

def i : G := ⟨0,1⟩

theorem primary_star (z : G) : IsPrimary (star z) ↔ IsPrimary z := by
  rw [primary_iff,primary_iff,Zsqrtd.re_star,Zsqrtd.im_star]
  omega

private theorem unit_cases {u : G} (hu : IsUnit u) :
    u = 1 ∨ u = -1 ∨ u = i ∨ u = -i := by
  have hn := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) u).mpr hu
  rw [Zsqrtd.norm_def] at hn
  have ha : -1 ≤ u.re ∧ u.re ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg u.im]
  have hb : -1 ≤ u.im ∧ u.im ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg u.re]
  rcases u with ⟨x,y⟩
  change -1 ≤ x ∧ x ≤ 1 at ha
  change -1 ≤ y ∧ y ≤ 1 at hb
  obtain ⟨h₁,h₂⟩ := ha
  obtain ⟨h₃,h₄⟩ := hb
  interval_cases x <;> interval_cases y <;> first | decide | norm_num at hn

private theorem primary_eq {a b : G} (ha : IsPrimary a) (hb : IsPrimary b)
    (h : Associated a b) : a = b := by
  obtain ⟨u,rfl⟩ := h
  rcases unit_cases u.isUnit with he | he | he | he
  · rw [he,mul_one]
  all_goals
    rw [he] at hb
    simp [primary_iff,i] at ha hb
    omega

private theorem mul_assoc_unit (z u : G) (h : IsUnit u) : Associated z (z*u) :=
  ⟨h.unit,by rw [h.unit_spec]⟩

private theorem sqparity (x : ℤ) : x^2 % 2 = x % 2 := by
  rw [pow_two,Int.mul_emod]
  have h : x%2 = 0 ∨ x%2 = 1 := by omega
  rcases h with h | h <;> rw [h] <;> decide

theorem primary_associate (z : G) (hodd : (z.re^2 + z.im^2)%2 = 1) :
    ∃! w : G, Associated z w ∧ IsPrimary w := by
  rw [Int.add_emod,sqparity,sqparity] at hodd
  have h : ∃ w, Associated z w ∧ IsPrimary w := by
    by_cases he : z.im % 2 = 0
    · by_cases h : (z.re+z.im)%4 = 1
      · exact ⟨z,Associated.refl _,(primary_iff _).mpr ⟨he,h⟩⟩
      refine ⟨z * -1,mul_assoc_unit _ _ (isUnit_one.neg),?_⟩
      simp [primary_iff]
      omega
    · have hi : IsUnit i := (Zsqrtd.norm_eq_one_iff' (by decide : (-1 : ℤ) ≤ 0) _).mp rfl
      by_cases h : (z.re-z.im)%4 = 1
      · refine ⟨z*i,mul_assoc_unit _ _ hi,?_⟩
        simp [primary_iff,i]
        omega
      refine ⟨z * -i,mul_assoc_unit _ _ hi.neg,?_⟩
      simp [primary_iff,i]
      omega
  obtain ⟨w,hw,hp⟩ := h
  exact ⟨w,⟨hw,hp⟩,fun y hy => primary_eq hy.2 hp (hy.1.symm.trans hw)⟩

variable {p q : ℕ} {a b : G}

theorem generator_star (ha : Generator p a) : Generator p (star a) :=
  ⟨ha.odd,(primary_star a).mpr ha.primary,
    by rw [Zsqrtd.re_star,Zsqrtd.im_star,neg_sq,ha.norm]⟩

theorem value_star (a : G) (t : ZMod q) : value (star a) t = value a (-t) := by
  simp [value]

variable [Fact q.Prime]

theorem conjugate_root (q : ℕ) [Fact q.Prime] (b : G) : root q (star b) = -root q b := by
  simp only [root,Zsqrtd.re_star,Zsqrtd.im_star,Int.cast_neg,div_neg_eq_neg_div]

/-- At a target place the two residue maps are distinguished by the image of i. -/
theorem split_maps (hb : Generator q b) :
    let u := atRoot (root_spec hb).1
    let v := atRoot (root_spec (generator_star hb)).1
    u ≠ v ∧ u b = 0 ∧ v b ≠ 0 ∧ ∀ z, u (star z) = v z := by
  obtain ⟨_,hz,ho⟩ := root_spec hb
  dsimp only
  have h₁ : atRoot (root_spec hb).1 b = 0 := (atRoot_apply _ b).trans hz
  have h₂ : atRoot (root_spec (generator_star hb)).1 b ≠ 0 := by
    rw [atRoot_apply,conjugate_root]
    exact ho
  refine ⟨fun e => h₂ (by rw [← e]; exact h₁),h₁,h₂,?_⟩
  intro z
  rw [atRoot_apply,atRoot_apply,conjugate_root,value_star]

/-- A conjugation-equivariant selector cannot choose a target from a fixed seed. -/
theorem wall14 {α : Type} (σ : α → α) (choose : α → ZMod q)
    (equiv : ∀ x, choose (σ x) = -choose x) (x : α) (hx : σ x = x)
    (hb : Generator q b) : choose x ≠ root q b ∧ choose x ≠ -root q b := by
  have h := equiv x
  rw [hx] at h
  constructor
  · intro e
    rw [e] at h
    exact distinct_roots hb h
  · intro e
    rw [e,neg_neg] at h
    exact distinct_roots hb h.symm

theorem norm_blind {α : Type} (f : ℤ → α) (a : G) :
    f (star a).norm = f a.norm := by rw [Zsqrtd.norm_conj]

def wins (a : G) (k : ℕ) (t : ZMod q) : Prop := t^2 = -1 ∧ value a t^k = 1

theorem mirror_swap (a : G) (k : ℕ) (t : ZMod q) :
    wins (star a) k t ↔ wins a k (-t) := by
  rw [wins,wins,value_star,neg_sq]

theorem unique_at {k : ℕ} {t : ZMod q} (ht : t^2 = -1)
    (hz : value a t^k = 1) (hn : value a (-t)^k ≠ 1) :
    ∃! s : ZMod q, wins a k s := by
  refine ⟨t,⟨ht,hz⟩,?_⟩
  rintro s ⟨hs,he⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans ht.symm) with e | e
  · exact e
  · exact (hn (e ▸ he)).elim

theorem quadratic (ha : Generator p a) (hb : Generator q b)
    (hχ : (p : ZMod q)^((q-1)/2) = -1) :
    ∃! t : ZMod q, wins a ((q-1)/2) t := by
  rcases sign_separation ha hb hχ with h | h
  · exact unique_at (root_spec hb).1 h.1 h.2
  · exact unique_at (show (-root q b)^2 = -1 by rw [neg_sq,(root_spec hb).1])
      h.1 (by rw [neg_neg]; exact h.2)

/-- The Euler score is the multiplier for q-power Frobenius on a
    square root of the evaluated source. Only the local identity is used. -/
theorem frobenius_on_sqrt (hb : Generator q b) {t : ZMod q} (ht : t^2 = -1)
    {R : Type} [CommRing R] (ρ : ZMod q →+* R) {x : R} (hx : x^2 = ρ (atRoot ht a)) :
    x^q = ρ (value a t ^ ((q-1)/2)) * x := by
  have hodd := (Fact.out : q.Prime).eq_two_or_odd.resolve_left hb.odd
  have he : 2 * ((q-1)/2) + 1 = q := by omega
  rw [atRoot_apply] at hx
  rw [map_pow,← hx,← pow_mul,← pow_succ,he]

/-- If one source selects a unique root, conjugating it selects the
    other root and excludes the original winner. -/
theorem strict_swap {k : ℕ} {t : ZMod q} (h : wins a k t)
    (hu : ∃! s : ZMod q, wins a k s) (ho : q ≠ 2) :
    wins (star a) k (-t) ∧ ¬ wins (star a) k t := by
  rw [mirror_swap,neg_neg,mirror_swap]
  refine ⟨h,fun ht => ?_⟩
  have he := hu.unique h ht
  have hn : t ≠ 0 := by
    intro hz
    have hs := h.1
    rw [hz,zero_pow (by decide : 2 ≠ 0)] at hs
    exact (neg_ne_zero.mpr one_ne_zero) hs.symm
  exact two_ne ho ((mul_eq_zero.mp (show (2 : ZMod q)*t = 0 by linear_combination he)).resolve_right hn)

/-! ## Squaring-depth refinement and its limits -/

def depthWins (a : G) (j : ℕ) (t : ZMod q) : Prop :=
  2^j ∣ q-1 ∧ wins a ((q-1)/2^j) t ∧ ¬ wins a ((q-1)/2^j) (-t)

theorem depth_mirror (a : G) (j : ℕ) (t : ZMod q) :
    depthWins (star a) j t ↔ depthWins a j (-t) := by
  simp only [depthWins,mirror_swap]

theorem depth_mono {j k : ℕ} (hjk : j ≤ k) (hk : 2^k ∣ q-1)
    {t : ZMod q} (h : wins a ((q-1)/2^k) t) : wins a ((q-1)/2^j) t := by
  have hd : 2^j ∣ q-1 := dvd_trans (pow_dvd_pow 2 hjk) hk
  have he : (q-1)/2^j = ((q-1)/2^k) * 2^(k-j) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^j by positivity)
    rw [Nat.mul_div_cancel' hd,mul_left_comm,← pow_add,Nat.add_sub_of_le hjk,
      mul_comm,Nat.mul_div_cancel' hk]
  exact ⟨h.1,by rw [he,pow_mul,h.2,one_pow]⟩

/-- Two successful depths can never select different roots. -/
theorem consistent {j k : ℕ} {t u : ZMod q}
    (ht : depthWins a j t) (hu : depthWins a k u) : t = u := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ht.2.1.1.trans hu.2.1.1.symm) with h|h
  · exact h
  subst t
  rcases le_total j k with h|h
  · exact (ht.2.2 (by rw [neg_neg]; exact depth_mono h hu.1 hu.2.1)).elim
  · exact (hu.2.2 (depth_mono h ht.1 ht.2.1)).elim

theorem unique_depth {j : ℕ} {t : ZMod q}
    (h : depthWins a j t) : ∃! u : ZMod q, ∃ k : ℕ, depthWins a k u := by
  refine ⟨t,⟨j,h⟩,?_⟩
  rintro u ⟨k,hk⟩
  exact consistent hk h

local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The square test ties at 5 → 29. Fourth-power membership selects i ↦ 12. -/
theorem depth_5_29 :
    let z : G := ⟨-1,2⟩
    wins z 14 (17 : ZMod 29) ∧ wins z 14 (12 : ZMod 29) ∧
    depthWins z 2 (12 : ZMod 29) ∧ depthWins (star z) 2 (17 : ZMod 29) := by
  dsimp only [depthWins,wins]
  decide

/-- Strict depth comparison is not a general inverse under reversal. -/
theorem depth_return :
    let z : G := ⟨-5,-2⟩
    depthWins z 2 (2 : ZMod 5) ∧ ¬ depthWins z 2 (3 : ZMod 5) := by
  dsimp only [depthWins,wins]
  decide

/-- In the independent cyclic model with 2-part 2^s, the tie count
    sums squares of order-class sizes 1, 1, 2, ..., 2^(s-1). -/
def collisions (s : ℕ) : ℝ := 1 + ∑ j ∈ Finset.range s, ((2 : ℝ)^j)^2
def success (s : ℕ) : ℝ := 1 - collisions s / 4^s

theorem collision_formula (s : ℕ) : 3 * collisions s = 4^s + 2 := by
  induction s with
  | zero => norm_num [collisions]
  | succ s ih =>
    have he : ((2 : ℝ)^s)^2 = 4^s := by rw [← pow_mul,mul_comm, pow_mul]; norm_num
    unfold collisions at *
    rw [Finset.sum_range_succ,he,pow_succ]
    linarith

theorem success_formula (s : ℕ) : success s = (2/3 : ℝ)*(1-(1/4 : ℝ)^s) := by
  have he : collisions s = (4^s+2)/3 := by linarith [collision_formula s]
  rw [success,he,div_pow,one_pow]
  field_simp
  ring

/-- The weighted model calculation only. No equidistribution of primes
    is assumed or concluded. The index n represents s = n + 2. -/
theorem depth_model :
    HasSum (fun n : ℕ => (1/2 : ℝ)^(n+1) * success (n+2)) (9/14 : ℝ) := by
  have h := ((hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) < 1)).mul_left (1/3 : ℝ)).sub
    ((hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/8)
      (by norm_num : (1/8 : ℝ) < 1)).mul_left (1/48 : ℝ))
  convert h using 1
  · funext n
    rw [success_formula,pow_add,pow_add, show (1/8 : ℝ) = 1/2 * (1/4) by norm_num,
      mul_pow]
    ring
  · norm_num

end ShtarkiArtinReciprocityOrientation
end
