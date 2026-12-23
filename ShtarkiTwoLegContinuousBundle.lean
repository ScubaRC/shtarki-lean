import ShtarkiMultiCoinTowerVerdict
import ShtarkiTwoLegContinuousBundleBridge

/-! Module 22. The positive-sum obstruction is stated at the half-drop
hypothesis of TV6b. The continuous degree uses a signed difference. -/

set_option autoImplicit false
noncomputable section
namespace ShtarkiTwoLegContinuousBundle
open MarkXI.Bundle
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

theorem log_pos (p : ℕ) [Fact p.Prime] : 0 < Real.log p :=
  Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem product_bound (hne : p ≠ q) : 6 ≤ p * q := by
  have hp := (Fact.out : p.Prime).two_le
  have hq := (Fact.out : q.Prime).two_le
  rcases lt_or_gt_of_ne hne with h | h
  · exact Nat.mul_le_mul hp (show 3 ≤ q by omega)
  · exact Nat.mul_le_mul (show 3 ≤ p by omega) hq

theorem half_drop_wall (hne : p ≠ q) :
    Real.log 2 < (1/2 : ℝ)*Real.log p + (1/2 : ℝ)*Real.log q := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  have h : (2 : ℝ)^2 < (p : ℝ)*q := by
    exact_mod_cast (show 2^2 < p*q by have := product_bound hne; omega)
  have he := Real.log_lt_log (by norm_num : (0 : ℝ) < 2^2) h
  rw [Real.log_pow,Real.log_mul hp.ne' hq.ne'] at he
  norm_num at he
  linarith

/-- The only input from a two-column slope construction is its two half
    losses and its entropy bound. This also covers all replications. -/
theorem tv6b_consequence (hne : p ≠ q) {H x y : ℝ}
    (hh : H ≤ Real.log 2) (hx : x = 1/2) (hy : y = 1/2) :
    H < x * Real.log p + y * Real.log q := by
  rw [hx,hy]
  exact hh.trans_lt (half_drop_wall hne)

section Slope
open Matrix ShtarkiMultiCoinTowerVerdict

abbrev Index (r : ℕ) := Fin r ⊕ Fin r

/-- The replicated TV6b matrix, reduced only after forming it over ℤ. -/
def slope (r : ℕ) (a b : ℤ) : Matrix (Index r) (Index r) ℤ :=
  let I : Matrix (Fin r) (Fin r) ℤ := 1
  Matrix.fromBlocks I (a • I) (-I) (b • I)

def imageAt (p r : ℕ) (a b : ℤ) :=
  LinearMap.range ((slope r a b).map (Int.castRingHom (ZMod p))).mulVecLin

/-- Projection to the first block identifies the image with r coordinates.
    This finite basis certifies the rank without cardinal dimension. -/
theorem slope_basis (r : ℕ) {a b : ℤ} (hd : (p : ℤ) ∣ a + b) :
    Nonempty (Module.Basis (Fin r) (ZMod p) ↥(imageAt p r a b)) := by
  let φ := Int.castRingHom (ZMod p)
  let M := (slope r a b).map φ
  have hab : φ b = -φ a := by
    apply eq_neg_of_add_eq_zero_left
    rw [add_comm,← map_add]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  have block (x : Index r → ZMod p) :
      M.mulVecLin x = Sum.elim (x ∘ Sum.inl + φ a • (x ∘ Sum.inr))
                                 (-(x ∘ Sum.inl + φ a • (x ∘ Sum.inr))) := by
    have h1 := map_zsmul_one (n := Fin r) φ 1
    rw [one_smul,map_one,one_smul] at h1
    have hn := map_zsmul_one (n := Fin r) φ (-1)
    rw [neg_one_smul,map_neg,map_one,neg_one_smul] at hn
    change M *ᵥ x = _
    simp only [M,slope,fromBlocks_map,h1,hn,map_zsmul_one,hab,fromBlocks_mulVec,
      smul_mulVec,neg_mulVec,one_mulVec,neg_smul,neg_add]
  let proj : imageAt p r a b →ₗ[ZMod p] (Fin r → ZMod p) :=
    { toFun := fun y => y.val ∘ Sum.inl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hbij : Function.Bijective proj := by
    constructor
    · rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ he
      apply Subtype.ext
      change M.mulVecLin x = M.mulVecLin y
      change (M.mulVecLin x) ∘ Sum.inl = (M.mulVecLin y) ∘ Sum.inl at he
      rw [block,block] at he ⊢
      change x ∘ Sum.inl + φ a • (x ∘ Sum.inr) = y ∘ Sum.inl + φ a • (y ∘ Sum.inr) at he
      rw [he]
    · intro y
      let x : Index r → ZMod p := Sum.elim y 0
      refine ⟨⟨M.mulVecLin x,x,rfl⟩,?_⟩
      change (M.mulVecLin x) ∘ Sum.inl = y
      rw [block]
      change y + φ a • (0 : Fin r → ZMod p) = y
      rw [smul_zero,add_zero]
  exact ⟨(Pi.basisFun (ZMod p) (Fin r)).map (LinearEquiv.ofBijective proj hbij).symm⟩

def entropy (w : Fin 1 → Fin 2 → ℝ) : ℝ :=
  ∑ j : Fin 1, ∑ i : Fin 2,
    if w j i = 0 then 0 else w j i * Real.log |(1 : ℝ)| - w j i * Real.log (w j i)

/-- Both images have r basis vectors in 2r rows. This proves the
    obstruction for every feasible pair of weights in the slope family. -/
theorem slope_wall (hne : p ≠ q) {r : ℕ} (hr : 0 < r) {a b : ℤ}
    (hp : (p : ℤ) ∣ a+b) (hq : (q : ℤ) ∣ a+b)
    (w : Fin 1 → Fin 2 → ℝ) (h₀ : 0 ≤ w 0 0) (h₁ : 0 ≤ w 0 1)
    (hw : ∑ i : Fin 2, w 0 i = 1) :
    Nonempty (Module.Basis (Fin r) (ZMod p) ↥(imageAt p r a b)) ∧
    Nonempty (Module.Basis (Fin r) (ZMod q) ↥(imageAt q r a b)) ∧
    let drop := (2*(r : ℝ)-r)/(2*r)
    drop = 1/2 ∧ entropy w < drop*Real.log p + drop*Real.log q := by
  have he : (2*(r : ℝ)-r)/(2*r) = 1/2 := by
    have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    field_simp
    ring
  exact ⟨slope_basis r hp,slope_basis r hq,he,tv6b_consequence hne
    (sinkhorn_two_col_ones_le_log_two w h₀ h₁ hw) he he⟩

end Slope

private theorem nat_independent (hne : p ≠ q) {m n : ℕ}
    (h : (m : ℝ)*Real.log p = (n : ℝ)*Real.log q) : m = 0 ∧ n = 0 := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
  rw [← Real.log_pow,← Real.log_pow] at h
  have he : (p : ℝ)^m = (q : ℝ)^n :=
    Real.log_injOn_pos (pow_pos hp m) (pow_pos hq n) h
  have hnat : p^m = q^n := by exact_mod_cast he
  have hn : ¬ p ∣ q := by
    rw [Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : q.Prime)]
    exact hne
  have hm : m = 0 := by
    by_contra h0
    exact hn ((Fact.out : p.Prime).dvd_of_dvd_pow (hnat ▸ dvd_pow_self p h0 : p ∣ q^n))
  have hg : ¬ q ∣ p := by
    rw [Nat.prime_dvd_prime_iff_eq (Fact.out : q.Prime) (Fact.out : p.Prime)]
    exact hne.symm
  refine ⟨hm,?_⟩
  by_contra h0
  exact hg ((Fact.out : q.Prime).dvd_of_dvd_pow (hnat.symm ▸ dvd_pow_self q h0 : q ∣ p^m))

theorem integer_wall (hne : p ≠ q) {a b : ℤ} (hn : a ≠ 0 ∨ b ≠ 0) :
    0 < |(a : ℝ)*Real.log p - (b : ℝ)*Real.log q| := by
  apply abs_pos.mpr
  intro hz
  have he := congrArg abs (sub_eq_zero.mp hz)
  rw [abs_mul,abs_mul,abs_of_pos (log_pos p),abs_of_pos (log_pos q)] at he
  have ha (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [← ha,← ha] at he
  obtain ⟨hx,hy⟩ := nat_independent hne he
  omega

theorem irrational_ratio (hne : p ≠ q) : Irrational (Real.log q / Real.log p) := by
  rw [irrational_iff_ne_rational]
  intro a b hb he
  have h := (div_eq_div_iff (log_pos p).ne' (by exact_mod_cast hb : (b : ℝ) ≠ 0)).mp he
  have hz := integer_wall (a := a) hne (Or.inr hb)
  rw [← h,mul_comm (Real.log q),sub_self,abs_zero] at hz
  exact lt_irrefl _ hz

theorem cocycle (p q r : ℕ) [Fact q.Prime] :
    Real.log q / Real.log p * (Real.log r / Real.log q) = Real.log r / Real.log p := by
  rw [div_mul_div_comm,mul_comm (Real.log q),mul_div_mul_right _ _ (log_pos q).ne']

theorem normalized (U : Pair p q) :
    U.left.val = min (Real.log p) (Real.log q) / Real.log p ∧
    U.right.val = min (Real.log q) (Real.log p) / Real.log q := by
  exact ⟨(eq_div_iff (log_pos p).ne').mpr (U.left_degree (log_pos p) (log_pos q)),
    (eq_div_iff (log_pos q).ne').mpr (U.swap.left_degree (log_pos q) (log_pos p))⟩

theorem unique_normalized (U : Pair p q) : U = ordered p q := by
  have hl := Subtype.ext ((normalized U).1.trans (normalized (ordered p q)).1.symm)
  have hr := Subtype.ext ((normalized U).2.trans (normalized (ordered p q)).2.symm)
  generalize ordered p q = V at hl hr ⊢
  cases U
  cases V
  congr

theorem descending_ranks (h : q < p) :
    (ordered p q).left.val = Real.log q / Real.log p ∧
    (ordered p q).right.val = 1 ∧ (ordered p q).left.val < 1 := by
  obtain ⟨he,hr⟩ := left_of_descending h.le
  refine ⟨he,hr,?_⟩
  rw [he,div_lt_one (log_pos p)]
  exact Real.log_lt_log (Nat.cast_pos.mpr (Fact.out : q.Prime).pos) (Nat.cast_lt.mpr h)

def nearest (p q m : ℕ) : ℕ :=
  ⌊(2 : ℝ)^m * (Real.log q / Real.log p) + 1/2⌋₊

theorem dyadic (m : ℕ) :
    let k := nearest p q m
    let N := 2^m
    let error := |(k : ℝ)/(N : ℕ) * Real.log p - Real.log q|
    error = |Real.log ((p : ℝ)^k / (q : ℝ)^N)| / (2 : ℝ)^m ∧
    error ≤ Real.log p / (2 : ℝ)^(m+1) ∧
    (q ≤ p → k ≤ N) := by
  let k := nearest p q m
  let N := 2^m
  let x := (2 : ℝ)^m * (Real.log q / Real.log p)
  have hn : (N : ℝ) = (2 : ℝ)^m := by simp [N]
  have hd : 0 < (2 : ℝ)^m := by positivity
  have hp := log_pos p
  have hq := log_pos q
  have hx : 0 < x := mul_pos hd (div_pos hq hp)
  have hlo : (k : ℝ) ≤ x+1/2 := Nat.floor_le (by linarith : 0 ≤ x+1/2)
  have hhi : x+1/2 < (k : ℝ)+1 := Nat.lt_floor_add_one (x+1/2)
  have he : (k : ℝ)/(N : ℝ)*Real.log p - Real.log q =
      ((k : ℝ)*Real.log p - (N : ℝ)*Real.log q) / (2 : ℝ)^m := by
    rw [hn]
    field_simp
  have hh : x * Real.log p = (N : ℝ)*Real.log q := by
    rw [hn]
    unfold x
    rw [mul_assoc,div_mul_cancel₀ _ hp.ne']
  change |(k : ℝ)/(N : ℝ)*Real.log p - Real.log q| = _ ∧
    |(k : ℝ)/(N : ℝ)*Real.log p - Real.log q| ≤ _ ∧ _
  rw [he,abs_div,abs_of_pos hd]
  refine ⟨?_,?_,?_⟩
  · have pp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
    have pq : (0 : ℝ) < q := Nat.cast_pos.mpr (Fact.out : q.Prime).pos
    rw [Real.log_div (pow_pos pp _).ne' (pow_pos pq _).ne',Real.log_pow,Real.log_pow]
  · rw [← hh,← sub_mul,abs_mul,abs_of_pos hp,pow_succ,mul_comm ((2 : ℝ)^m), ← div_div]
    gcongr
    have hle : |(k : ℝ) - x| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    linarith [mul_le_mul_of_nonneg_right hle hp.le]
  · intro h
    have ht : Real.log q / Real.log p ≤ 1 := (div_le_one hp).mpr
      (Real.log_le_log (Nat.cast_pos.mpr (Fact.out : q.Prime).pos) (Nat.cast_le.mpr h))
    have hxn : x ≤ N := by rw [hn]; exact mul_le_of_le_one_right hd.le ht
    change k ≤ N
    have hs : k < N + 1 := by exact_mod_cast (show (k : ℝ) < (N : ℝ) + 1 by linarith)
    omega

end ShtarkiTwoLegContinuousBundle
end
