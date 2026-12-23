import ShtarkiBiPrimeBigWitt
import ShtarkiCrossLegWittWronskian
import ShtarkiTwoLegContinuousBundle
import ShtarkiArtinReciprocityOrientation
import ShtarkiMaster
import ShtarkiBiPrimeBigWittBridge
import ShtarkiCrossLegWittWronskianBridge
import ShtarkiTwoLegContinuousBundleBridge
import ShtarkiArtinReciprocityOrientationBridge

/-!
# Mark XI • Module 24
Two prime legs on the completed ZMod geometry. The algebraic inputs below
are propositions on actual Gaussian integers, matrices and polynomials.
The finite carry example does not assume a conclusion about rank.
-/

set_option autoImplicit false
noncomputable section

namespace ShtarkiTwoLegMaster
open ShtarkiCompletedGeometry ShtarkiMaster

abbrev Col := Unit ⊕ Unit
abbrev Rows := Fin 4
abbrev IMat := Matrix Rows Col ℤ
abbrev Weight := Set.Icc (0 : ℝ) 1

def L : Col := Sum.inl ()
def R : Col := Sum.inr ()

-- True indicates the corresponding input column is killed.
def Axes {K : Type} [Field K] (U : Matrix Rows Col K) (l r : Bool) : Prop :=
  ∀ x y : K, (∀ i, U i L * x + U i R * y = 0) ↔
    (x = 0 ∨ l = true) ∧ (y = 0 ∨ r = true)

/-! ## The completed two-column rank calculation -/

section Geometry
variable {K : Type} [Field K] {U : Matrix Rows Col K} {l r : Bool}

private theorem cantor_zero_iff (h : Axes U l r) (z : CantorVec K Col) :
    cantorMatLin U z = 0 ↔
      (cantorInlLin K Unit Unit z = 0 ∨ l = true) ∧
      (cantorInrLin K Unit Unit z = 0 ∨ r = true) := by
  have eqv (ω : BitStream) :
      (∀ i, cantorMatLin U z (i,ω) = 0) ↔
      (z (L,ω) = 0 ∨ l = true) ∧ (z (R,ω) = 0 ∨ r = true) := by
    simpa [cantorMatLin, Fintype.sum_sum_type, L, R] using h (z (L,ω)) (z (R,ω))
  constructor
  · intro hz
    have hf (ω : BitStream) := (eqv ω).mp (by rw [hz]; exact fun _ => rfl)
    constructor
    · by_cases hl : l = true
      · exact Or.inr hl
      exact Or.inl (funext fun ⟨(),ω⟩ => (hf ω).1.resolve_right hl)
    · by_cases hr : r = true
      · exact Or.inr hr
      exact Or.inl (funext fun ⟨(),ω⟩ => (hf ω).2.resolve_right hr)
  · rintro ⟨hx,hy⟩
    funext ⟨i,ω⟩
    exact (eqv ω).mpr ⟨hx.imp_left (fun e => congrFun e ((),ω)),
      hy.imp_left (fun e => congrFun e ((),ω))⟩ i

private theorem dyadic_axes (h : Axes U l r) (X Y : DyadicSub K Unit) :
    dyadicKer U (dyadicDirectSum X Y) =
      dyadicDirectSum (if l then X else ⊥) (if r then Y else ⊥) := by
  apply Subtype.ext
  ext z
  have hx : cantorInlLin K Unit Unit z = 0 →
      cantorInlLin K Unit Unit z ∈ X.val := fun e => e.symm ▸ X.val.zero_mem
  have hy : cantorInrLin K Unit Unit z = 0 →
      cantorInrLin K Unit Unit z ∈ Y.val := fun e => e.symm ▸ Y.val.zero_mem
  change ((cantorInlLin K Unit Unit z ∈ X.val ∧ cantorInrLin K Unit Unit z ∈ Y.val) ∧
    cantorMatLin U z ∈ (⊥ : Submodule K (CantorVec K Rows))) ↔
      (cantorInlLin K Unit Unit z ∈ (if l then X else ⊥).val ∧
       cantorInrLin K Unit Unit z ∈ (if r then Y else ⊥).val)
  rw [Submodule.mem_bot, cantor_zero_iff h]
  cases l <;> cases r <;>
    simp [show (⊥ : DyadicSub K Unit).val = ⊥ from rfl] <;> tauto

theorem completed_axes (h : Axes U l r) (X Y : CompletedSub K Unit) :
    completedKer U (completedDirectSum X Y) =
      completedDirectSum (if l then X else ⊥) (if r then Y else ⊥) := by
  obtain ⟨S, rfl⟩ := exists_mkCompleted X
  obtain ⟨T, rfl⟩ := exists_mkCompleted Y
  cases l <;> cases r <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    apply congrArg (mkCompleted (L := DyadicSub K Col)) <;>
    apply Subtype.ext <;> funext n <;> exact dyadic_axes h (S.val n) (T.val n)

private theorem image_rank (h : Axes U l r) (u v : Weight) :
    let M := shtarkiCompletedContinuousModule K
    let X := shtarkiCompletedStep K u.val u.property
    let Y := shtarkiCompletedStep K v.val v.property
    M.rk (M.map U (M.directSum X Y)) =
      u.val + v.val - ((if l then u.val else 0) + (if r then v.val else 0)) := by
  let X := completedStep K u.val u.property
  let Y := completedStep K v.val v.property
  change rkHat (completedMap U (completedDirectSum X Y)) = _
  have he := rkHat_completed_rank_nullity U (completedDirectSum X Y)
  rw [completed_axes h, rkHat_completedDirectSum, rkHat_completedDirectSum] at he
  apply eq_sub_of_add_eq
  cases l <;> cases r <;> simpa [X, Y, rkHat_bot, rkHat_completedStep] using he

end Geometry

local instance residueFields :
    ∀ (p : ℕ) [Fact p.Prime], Field (PrimeResidueZMod p) := fun _ _ => inferInstance
local instance residueChars :
    ∀ (p : ℕ) [Fact p.Prime], CharP (PrimeResidueZMod p) p := fun p _ => ZMod.charP p

/-- The frozen definition evaluated on a single direct sum of rational steps. -/
def loss (ℓ : ℕ) (U : IMat) (u v : Weight) : ℝ :=
  let G := canonicalCompletedShtarkiGeometryZMod
  completedPrimeDefect G ℓ U (G.M.directSum (G.step_Q u) (G.step_Q v))

theorem loss_of_axes {ℓ : ℕ} [Fact ℓ.Prime] {U : IMat} {l r : Bool}
    (h0 : Axes (U.map (Int.cast : ℤ → ℚ)) false false)
    (h : Axes (U.map (Int.cast : ℤ → ZMod ℓ)) l r) (u v : Weight) :
    loss ℓ U u v = (if l then u.val else 0) + (if r then v.val else 0) := by
  let G := canonicalCompletedShtarkiGeometryZMod
  unfold loss
  rw [completedPrimeDefect_eq_at_prime, G.rk_red, G.red_directSum, G.red_step, G.red_step]
  have e0 := image_rank h0 u v
  have e1 := image_rank h u v
  dsimp only at e0 e1
  exact (congrArg₂ (fun x y : ℝ => x - y) e0 e1).trans (by simp)

/-! ## Arithmetic input and the two-column integral map -/

abbrev O := GaussianInt

def mirror (a : O) : O := ⟨a.re, -a.im⟩
def normSq (a : O) : ℤ := a.re^2 + a.im^2
def Primary (a : O) : Prop := a.im % 2 = 0 ∧ (a.re + a.im) % 4 = 1
def ev {K : Type} [CommRing K] (a : O) (t : K) := (a.re : K) + t * (a.im : K)

@[simp] theorem mirror_twice (a : O) : mirror (mirror a) = a := by
  exact Zsqrtd.ext rfl (neg_neg _)

@[simp] theorem norm_mirror (a : O) : normSq (mirror a) = normSq a := by
  simp [normSq, mirror]

theorem primary_mirror {a : O} (ha : Primary a) : Primary (mirror a) := by
  simp only [Primary, mirror] at *
  omega

theorem ev_mirror {K : Type} [CommRing K] (a : O) (t : K) :
    ev (mirror a) t = ev a (-t) := by simp [ev, mirror]

private theorem norm_mul (a b : O) : normSq (a * b) = normSq a * normSq b := by
  simp only [normSq, Zsqrtd.re_mul, Zsqrtd.im_mul]
  ring

private theorem ev_mul {K : Type} [Field K] {t : K} (ht : t^2 = -1) (a b : O) :
    ev (a * b) t = ev a t * ev b t := by
  simp only [ev, Zsqrtd.re_mul, Zsqrtd.im_mul]
  push_cast
  linear_combination -(a.im : K) * b.im * ht

private theorem unit_at {K : Type} [Field K] {t : K} (ht : t^2 = -1)
    {z : O} (hn : (normSq z : K) ≠ 0) : ev z t ≠ 0 := by
  have e : ev z t * ev z (-t) = (normSq z : K) := by
    unfold ev normSq
    push_cast
    linear_combination -(z.im : K)^2 * ht
  exact left_ne_zero_of_mul (e.symm ▸ hn : ev z t * ev z (-t) ≠ 0)

def shift (r : ℤ) (j : Col) : O := ⟨Sum.elim (fun _ => r) (fun _ => r-1) j, 1⟩

/-- Stack multiplication by a*b and a*g after the same unimodular input change.
    The two columns are (r,1) and (r-1,1) in real/imaginary coordinates. -/
def testMap (a b g : O) (r : ℤ) : IMat :=
  Matrix.of fun i j =>
    let z := (a * b) * shift r j
    let w := (a * g) * shift r j
    ![z.re, z.im, w.re, w.im] i

section Local
variable {K : Type} [Field K]

def blockZero (z : O) (r : ℤ) (x y : K) : Prop :=
  ((z * shift r L).re : K) * x + ((z * shift r R).re : K) * y = 0 ∧
  ((z * shift r L).im : K) * x + ((z * shift r R).im : K) * y = 0

private theorem rows_iff (a b g : O) (r : ℤ) (x y : K) :
    (∀ i, ((testMap a b g r i L : ℤ) : K) * x +
       ((testMap a b g r i R : ℤ) : K) * y = 0) ↔
    blockZero (a*b) r x y ∧ blockZero (a*g) r x y := by
  simp [Rows, testMap, blockZero, Fin.forall_fin_succ, and_assoc]

private theorem split_iff {t : K} (ht : t^2 = -1) (hd : t ≠ -t)
    (a z : O) (r : ℤ) (x y : K) :
    blockZero (a*z) r x y ↔
      ev a t * ev z t * (((r : K)+t)*x + ((r : K)-1+t)*y) = 0 ∧
      ev a (-t) * ev z (-t) * (((r : K)-t)*x + ((r : K)-1-t)*y) = 0 := by
  let v := (a*z) * shift r L
  let w := (a*z) * shift r R
  let X := (v.re : K) * x + (w.re : K) * y
  let Y := (v.im : K) * x + (w.im : K) * y
  have eqn (s : K) (hs : s^2 = -1) :
      X + s*Y = ev a s * ev z s * (((r : K)+s)*x + ((r : K)-1+s)*y) := by
    calc
      _ = ev v s * x + ev w s * y := by unfold X Y ev; ring
      _ = _ := by
        unfold v w
        rw [ev_mul hs, ev_mul hs (a*z) (shift r R), ev_mul hs a z]
        simp [ev, shift, L, R]
        ring
  rw [← eqn t ht, sub_eq_add_neg (r : K) t, sub_eq_add_neg ((r : K)-1) t,
    ← eqn (-t) (by rw [neg_sq, ht])]
  change X = 0 ∧ Y = 0 ↔ _
  constructor
  · rintro ⟨hx,hy⟩
    simp [hx,hy]
  · rintro ⟨hp,hm⟩
    have hy : Y = 0 := (mul_eq_zero.mp (show (t - -t)*Y = 0 by
      rw [sub_mul]; exact sub_eq_zero.mpr (add_left_cancel (hp.trans hm.symm)))).resolve_left
        (sub_ne_zero.mpr hd)
    exact ⟨by simpa [hy] using hp, hy⟩

private theorem axes_regular {a b g : O} {r : ℤ}
    (hn : (normSq (a*b) : K) ≠ 0) :
    Axes ((testMap a b g r).map (Int.cast : ℤ → K)) false false := by
  intro x y
  change (∀ i, ((testMap a b g r i L : ℤ) : K)*x + ((testMap a b g r i R : ℤ) : K)*y = 0) ↔ _
  rw [rows_iff]
  simp only [Bool.false_eq_true, or_false]
  constructor
  · rintro ⟨⟨he,hf⟩, -⟩
    let z := a*b
    let A : K := z.re
    let B : K := z.im
    have hs : (A * (r : K) - B)*x + (A*((r : K)-1) - B)*y = 0 := by
      convert he using 1
      simp [A, B, z, L, R, shift, Zsqrtd.re_mul, Zsqrtd.im_mul]
      ring
    have ht : (A + B*(r : K))*x + (A + B*((r : K)-1))*y = 0 := by
      convert hf using 1
      simp [A, B, z, L, R, shift, Zsqrtd.re_mul, Zsqrtd.im_mul]
    have hn' : A^2+B^2 ≠ 0 := by simpa [normSq,A,B,z] using hn
    constructor
    · apply (mul_eq_zero.mp (show (A^2+B^2) * x = 0 by
        linear_combination (A+B*((r : K)-1))*hs - (A*((r : K)-1)-B)*ht)).resolve_left hn'
    · apply (mul_eq_zero.mp (show (A^2+B^2) * y = 0 by
        linear_combination -(A+B*(r : K))*hs + (A*(r : K)-B)*ht)).resolve_left hn'
  · rintro ⟨rfl,rfl⟩
    simp [blockZero]

end Local

/-- Data common to two tests. The index b is the selected primary candidate.
    The same g and the same CRT lift r must be used on its conjugate. -/
structure Aligned (p q : ℕ) (a b : O) (r : ℤ) : Prop where
  distinct : p ≠ q
  source : Primary a
  target : Primary b
  normA : normSq a = p
  normB : normSq b = q
  rootP : (r : ZMod p)^2 = -1
  rootQ : ((r : ZMod q)-1)^2 = -1
  srcZero : ev a (r : ZMod p) = 0
  srcOther : ev a (-(r : ZMod p)) ≠ 0
  dstZero : ev b ((r : ZMod q)-1) = 0
  dstOther : ev b (-((r : ZMod q)-1)) ≠ 0

/-- A unique zero of a residue score. The other place must be tested explicitly. -/
structure Frame (p q : ℕ) (a b g : O) (r : ℤ) : Prop extends Aligned p q a b r where
  zero : ev g ((r : ZMod q)-1) = 0
  other : ev g (-((r : ZMod q)-1)) ≠ 0

theorem Frame.separates {p q : ℕ} [Fact q.Prime] {a b g : O} {r : ℤ}
    (h : Frame p q a b g r) :
    ∃! t : ZMod q, t^2 = -1 ∧ ev g t = 0 := by
  refine ⟨(r : ZMod q)-1, ⟨h.rootQ,h.zero⟩, ?_⟩
  rintro t ⟨ht,hg⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ht.trans h.rootQ.symm) with e | e
  · exact e
  · exact (h.other (e ▸ hg)).elim

section Arithmetic
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {a b g : O} {r : ℤ}

private theorem different {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (h : p ≠ q) :
    (q : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq
    (Fact.out : p.Prime) (Fact.out : q.Prime)]
  exact h

theorem Frame.at_source (h : Frame p q a b g r) (c : O) (hc : normSq c = q) :
    Axes ((testMap a c g r).map (Int.cast : ℤ → ZMod p)) true false := by
  have hd : (r : ZMod p) ≠ -(r : ZMod p) := fun e =>
    h.srcOther (congrArg (ev a) e.symm |>.trans h.srcZero)
  have hu := unit_at (show (-(r : ZMod p))^2 = -1 by rw [neg_sq,h.rootP])
    (z := c) (by rw [hc,Int.cast_natCast]; exact different h.distinct)
  intro x y
  simp only [Matrix.map_apply, rows_iff, split_iff h.rootP hd]
  simp [h.srcZero, h.srcOther, hu, sub_right_comm (r : ZMod p) 1 (r : ZMod p)]
  exact Or.inr

theorem Frame.at_target (h : Frame p q a b g r) :
    Axes ((testMap a b g r).map (Int.cast : ℤ → ZMod q)) false true ∧
    Axes ((testMap a (mirror b) g r).map (Int.cast : ℤ → ZMod q)) false false := by
  let t := (r : ZMod q) - 1
  have hd : t ≠ -t := fun e => h.other (congrArg (ev g) e.symm |>.trans h.zero)
  have hn : (normSq a : ZMod q) ≠ 0 := by
    rw [h.normA,Int.cast_natCast]
    exact different h.distinct.symm
  have hp : ev a t ≠ 0 := unit_at h.rootQ hn
  have hm := unit_at (show (-t)^2 = -1 by rw [neg_sq]; exact h.rootQ) hn
  have hu : t+t ≠ 0 := by rw [← sub_neg_eq_add]; exact sub_ne_zero.mpr hd
  have h₁ : (r : ZMod q) - t = 1 := sub_sub_cancel _ _
  have hb : ev b t = 0 := h.dstZero
  have hbn : ev b (-t) ≠ 0 := h.dstOther
  have hg : ev g t = 0 := h.zero
  have hgn : ev g (-t) ≠ 0 := h.other
  constructor
  · intro x y
    simp only [Matrix.map_apply, rows_iff, split_iff h.rootQ hd]
    simp [hb,hg,hbn,hgn,hm,h₁,show (r : ZMod q)-1 = t from rfl]
  · intro x y
    simp only [Matrix.map_apply, rows_iff, split_iff h.rootQ hd]
    simp [ev_mirror, hb,hbn,hg,hgn,hp,hm,
      show (r : ZMod q)-1 = t from rfl,h₁]
    constructor <;> rintro ⟨h₂,h₃⟩ <;> simp_all

omit [Fact p.Prime] [Fact q.Prime] in
theorem Frame.regular (h : Frame p q a b g r) {K : Type} [Field K]
    (c : O) (hc : normSq c = q) (hp : (p : K) ≠ 0) (hq : (q : K) ≠ 0) :
    Axes ((testMap a c g r).map (Int.cast : ℤ → K)) false false := by
  apply axes_regular
  rw [norm_mul, h.normA, hc, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
  exact mul_ne_zero hp hq

end Arithmetic

/-! ## Both destinations, all residue characteristics, and signed degrees -/

section Balance

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {a b g : O} {r : ℤ}

theorem Frame.profile (h : Frame p q a b g r) (u v : Weight) :
    let S := testMap a b g r
    let T := testMap a (mirror b) g r
    loss p S u v = u.val ∧ loss q S u v = v.val ∧
    loss p T u v = u.val ∧ loss q T u v = 0 ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → ℓ ≠ q →
      loss ℓ S u v = 0 ∧ loss ℓ T u v = 0 := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hq : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  have hmb : normSq (mirror b) = q := (norm_mirror b).trans h.normB
  have hs := h.regular b h.normB hp hq
  have ht := h.regular (mirror b) hmb hp hq
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa using loss_of_axes hs (h.at_source b h.normB) u v
  · simpa using loss_of_axes hs h.at_target.1 u v
  · simpa using loss_of_axes ht (h.at_source (mirror b) hmb) u v
  · simpa using loss_of_axes ht h.at_target.2 u v
  · intro ℓ inst hl hk
    constructor
    · simpa using loss_of_axes hs (h.regular b h.normB (different hl) (different hk)) u v
    · simpa using loss_of_axes ht (h.regular (mirror b) hmb (different hl) (different hk)) u v

/-- Changing either integral lift while retaining the same two places and
    the same zero/nonzero test preserves both profiles at every prime. -/
theorem Frame.lift_invariance {g' : O} {r' : ℤ}
    (h : Frame p q a b g r) (k : Frame p q a b g' r')
    (u v : Weight) (ℓ : ℕ) [Fact ℓ.Prime] :
    loss ℓ (testMap a b g r) u v = loss ℓ (testMap a b g' r') u v ∧
    loss ℓ (testMap a (mirror b) g r) u v = loss ℓ (testMap a (mirror b) g' r') u v := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h.profile u v
  obtain ⟨k₁,k₂,k₃,k₄,k₅⟩ := k.profile u v
  by_cases hp : ℓ = p
  · rw [hp,h₁,h₃,k₁,k₃]
    exact ⟨rfl,rfl⟩
  by_cases hq : ℓ = q
  · rw [hq,h₂,h₄,k₂,k₄]
    exact ⟨rfl,rfl⟩
  exact ⟨(h₅ ℓ hp hq).1.trans (k₅ ℓ hp hq).1.symm, (h₅ ℓ hp hq).2.trans (k₅ ℓ hp hq).2.symm⟩

def mass (p q : ℕ) := min (Real.log p) (Real.log q)

theorem log_prime_pos (p : ℕ) [Fact p.Prime] : 0 < Real.log p :=
  Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem mass_pos (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : 0 < mass p q :=
  lt_min (log_prime_pos p) (log_prime_pos q)

def leg (p q : ℕ) [Fact p.Prime] [Fact q.Prime] : Weight :=
  ⟨mass p q / Real.log p, (div_pos (mass_pos p q) (log_prime_pos p)).le,
    (div_le_one (log_prime_pos p)).mpr (min_le_left _ _)⟩

theorem leg_degree (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    (leg p q).val * Real.log p = mass p q :=
  div_mul_cancel₀ _ (log_prime_pos p).ne'

theorem leg_normalized (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    0 < (leg p q).val ∧ 0 < (leg q p).val ∧ max (leg p q).val (leg q p).val = 1 := by
  refine ⟨div_pos (mass_pos p q) (log_prime_pos p),
    div_pos (mass_pos q p) (log_prime_pos q), ?_⟩
  rcases le_total (Real.log p) (Real.log q) with hp | hq
  · have hl : (leg p q).val = 1 := by
      simp [leg, mass, min_eq_left hp, (log_prime_pos p).ne']
    rw [hl, max_eq_left (leg q p).property.2]
  · have hl : (leg q p).val = 1 := by
      simp [leg, mass, min_eq_left hq, (log_prime_pos q).ne']
    rw [hl, max_eq_right (leg p q).property.2]

def gap (p q : ℕ) (U : IMat) (u v : Weight) : ℝ :=
  |loss p U u v * Real.log p - loss q U u v * Real.log q|

/-- Both candidates use the same input steps. The signed balance cannot
    hold at the conjugate once the source rank is positive. -/
theorem Frame.gaps (h : Frame p q a b g r) (u v : Weight) :
    gap p q (testMap a b g r) u v = |u.val * Real.log p - v.val * Real.log q| ∧
    gap p q (testMap a (mirror b) g r) u v = u.val * Real.log p := by
  obtain ⟨hs,ht,hu,hv,_⟩ := h.profile u v
  unfold gap
  rw [hs,ht,hu,hv,zero_mul,sub_zero,abs_of_nonneg (mul_nonneg u.property.1 (log_prime_pos p).le)]
  exact ⟨rfl,rfl⟩

theorem Frame.exact_mirror_gap (h : Frame p q a b g r) :
    gap p q (testMap a b g r) (leg p q) (leg q p) = 0 ∧
    gap p q (testMap a (mirror b) g r) (leg p q) (leg q p) = mass p q ∧
    0 < mass p q := by
  obtain ⟨hs,ht⟩ := h.gaps (leg p q) (leg q p)
  rw [leg_degree, leg_degree, show mass q p = mass p q from min_comm _ _, sub_self, abs_zero] at hs
  exact ⟨hs, ht.trans (leg_degree p q), mass_pos p q⟩

theorem Frame.unique_balance (h : Frame p q a b g r)
    {c : O} (hc : c = b ∨ c = mirror b) (u v : Weight)
    (hu : 0 < u.val) (hn : max u.val v.val = 1) :
    gap p q (testMap a c g r) u v = 0 ↔
      c = b ∧ u = leg p q ∧ v = leg q p := by
  constructor
  · intro hz
    rcases hc with rfl | rfl
    · have e := abs_eq_zero.mp ((h.gaps u v).1.symm.trans hz)
      have hd := sub_eq_zero.mp e
      have hm : mass p q = u.val * Real.log p := by
        apply le_antisymm
        · rcases max_choice u.val v.val with hmax | hmax
          · rw [← hmax, hn, one_mul]; exact min_le_left _ _
          · rw [hd, ← hmax, hn, one_mul]; exact min_le_right _ _
        · exact le_min (mul_le_of_le_one_left (log_prime_pos p).le u.property.2)
            (hd.le.trans (mul_le_of_le_one_left (log_prime_pos q).le v.property.2))
      refine ⟨rfl, Subtype.ext ((eq_div_iff (log_prime_pos p).ne').mpr hm.symm),
        Subtype.ext ((eq_div_iff (log_prime_pos q).ne').mpr ?_)⟩
      exact hd.symm.trans (hm.symm.trans (min_comm _ _))
    · exact ((mul_pos hu (log_prime_pos p)).ne' ((h.gaps u v).2.symm.trans hz)).elim
  · rintro ⟨rfl, rfl, rfl⟩
    exact h.exact_mirror_gap.1

end Balance

/-! ## A polynomial interface for Modules 20 and 21

The order below is (w₁, w_q, w_p, w_pq), so the two adjacent indices
used by the existing restricted-power theorem are exactly (w_p, w_pq).
The base change is integral followed by evaluation at a place of q.
There is no ring homomorphism from ZMod p to ZMod q in this argument.
-/

section Readout
open MvPolynomial ShtarkiAbcUpperWaistAndWitt

abbrev V := WittCoordVar Unit (fun _ => 4)
def x₁ : V := ⟨(), 0⟩
def xq : V := ⟨(), 1⟩
def xp : V := ⟨(), 2⟩
def topVar : V := ⟨(), 3⟩
abbrev Poly (q : ℕ) := MvPolynomial V (ZMod q)

def first (p q : ℕ) : Poly q := X x₁ ^ p + C (p : ZMod q) * X xp

/-- All quotients are taken in ℕ, before casting to the target characteristic. -/
def second (p q : ℕ) : Poly q :=
  X xq ^ p - C (↑(p * ((p^(q-1)-1)/q)) : ZMod q) * X xp ^ q -
    (∑ j ∈ Finset.range (q-1),
      C (↑(Nat.choose q (j+1) / q * p^(j+1)) : ZMod q) *
        X x₁ ^ (p * (q-(j+1))) * X xp ^ (j+1)) +
    C (p : ZMod q) * X topVar

/-- Divisibility witness for the q-coordinate of the constant-ghost lift.
    The equation fixes the sign and rules out truncated integer division. -/
def IsCarry (q : ℕ) (a d : O) : Prop := a^q + (q : O)*d = a

theorem ghost_product {q : ℕ} {a d : O} (hd : IsCarry q a d) (A B : O) :
    (a*A)^q + (q : O)*(a*B+d*A^q) = a*(A^q+(q : O)*B) := by
  rw [mul_pow]
  unfold IsCarry at hd
  linear_combination A^q * hd

def polynomial (p q : ℕ) (a d : O) (t : ZMod q) : Poly q :=
  C (ev a t) * second p q + C (ev d t) * first p q ^ q

def unitInput (q : ℕ) (j : V) : ZMod q := if j = x₁ then 1 else 0

def readCarry (p q : ℕ) (a d : O) (t : ZMod q) : ZMod q :=
  eval (unitInput q) (polynomial p q a d t)

def residual (q : ℕ) : Poly q → Poly q :=
  wittSubTopDeriv q topVar (by decide)

theorem residual_apply (q : ℕ) (f : Poly q) :
    residual q f = pderiv xp f - X xp ^ (q-1) * pderiv topVar f :=
  wittSubTopDeriv_apply q topVar (by decide) f

theorem residual_power (q : ℕ) [Fact q.Prime] (f : Poly q) :
    (residual q)^[q] f = pderiv topVar f :=
  wittSubTopDeriv_iterate_prime topVar (by decide) f

theorem readCarry_eq (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (a d : O) (t : ZMod q) :
    readCarry p q a d t = ev d t := by
  have hp := (Fact.out : p.Prime).ne_zero
  have hq := (Fact.out : q.Prime).ne_zero
  have he₁ : unitInput q x₁ = 1 := ite_eq_left rfl
  have heq : unitInput q xq = 0 := ite_eq_right (by decide)
  have hep : unitInput q xp = 0 := ite_eq_right (by decide)
  have het : unitInput q topVar = 0 := ite_eq_right (by decide)
  simp [readCarry, polynomial, second, first,he₁,heq,hep,het,hp,hq]

theorem readSource_eq (p q : ℕ) [Fact q.Prime] (a d : O) (t : ZMod q) :
    (residual q)^[q] (polynomial p q a d t) = C ((p : ZMod q) * ev a t) := by
  have h₁ : x₁ ≠ topVar := by decide
  have hq : xq ≠ topVar := by decide
  have hp : xp ≠ topVar := by decide
  rw [residual_power]
  simp [polynomial, second, first, h₁, hq, hp, mul_comm]

/-- A representative can be much smaller than the exact integral carry. -/
def Represents (q : ℕ) (d g : O) : Prop :=
  (d.re : ZMod q) = g.re ∧ (d.im : ZMod q) = g.im

theorem readCarry_rep {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {a d g : O} (h : Represents q d g) (t : ZMod q) :
    readCarry p q a d t = ev g t := by
  rw [readCarry_eq]
  simp only [ev,h.1,h.2]

end Readout

/-! ## Unlabeled target, common interface for the quadratic and carry cases -/

def readSource (p q : ℕ) (a d : O) (t : ZMod q) : ZMod q :=
  (p : ZMod q)⁻¹ * MvPolynomial.eval (unitInput q)
    ((residual q)^[q] (polynomial p q a d t))

theorem readSource_normalized {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hne : p ≠ q) (a d : O) (t : ZMod q) :
    readSource p q a d t = ev a t := by
  rw [readSource, readSource_eq, MvPolynomial.eval_C, inv_mul_cancel_left₀ (different hne.symm)]

def quadratic (p q : ℕ) (a d : O) (t : ZMod q) :=
  (readSource p q a d t)^((q-1)/2) - 1

def Chosen (q : ℕ) (score : ZMod q → ZMod q) (t : ZMod q) : Prop :=
  t^2 = -1 ∧ score t = 0

/-- Both choices are compared on exactly the same two completed steps. -/
structure Resolved (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (a b g : O) (r : ℤ) (score : ZMod q → ZMod q) : Prop where
  frame : Frame p q a b g r
  unique : ∃! t, Chosen q score t
  chosen : Chosen q score ((r : ZMod q)-1)
  rejected : ¬ Chosen q score (-((r : ZMod q)-1))
  normalized : 0 < (leg p q).val ∧ 0 < (leg q p).val ∧ max (leg p q).val (leg q p).val = 1
  exact_gap :
    gap p q (testMap a b g r) (leg p q) (leg q p) = 0 ∧
    gap p q (testMap a (mirror b) g r) (leg p q) (leg q p) = mass p q ∧
    0 < mass p q
  unique_balance : ∀ c : O, c = b ∨ c = mirror b → ∀ u v : Weight, 0 < u.val →
    max u.val v.val = 1 →
    (gap p q (testMap a c g r) u v = 0 ↔ c = b ∧ u = leg p q ∧ v = leg q p)

section Transport
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {a b d g : O} {r : ℤ}

/-- Only a score on roots of -1 is required. No ordering on the roots is used. -/
theorem twoLegMaster (h : Aligned p q a b r) (score : ZMod q → ZMod q)
    (hrep : ∀ t : ZMod q, t^2 = -1 → score t = ev g t)
    (hz : score ((r : ZMod q)-1) = 0)
    (ho : score (-((r : ZMod q)-1)) ≠ 0) :
    Resolved p q a b g r score := by
  have hf : Frame p q a b g r :=
    ⟨h, (hrep _ h.rootQ).symm.trans hz, by
      rw [← hrep _ (by rw [neg_sq,h.rootQ])]
      exact ho⟩
  have he : Chosen q score = (fun t => t^2 = -1 ∧ ev g t = 0) := by
    funext t
    unfold Chosen
    exact propext (and_congr_right fun ht => by rw [hrep t ht])
  refine ⟨hf, ?_, ⟨h.rootQ,hz⟩, fun hh => ho hh.2, leg_normalized p q,
    hf.exact_mirror_gap, fun _ hc u v => hf.unique_balance hc u v⟩
  rw [he]
  exact hf.separates

/-- A primary generator and the root at its place. Neither member of a pair
    of conjugates is privileged by this interface. -/
structure Place (p : ℕ) (a : O) (s : ZMod p) : Prop where
  primary : Primary a
  norm : normSq a = p
  root : s^2 = -1
  zero : ev a s = 0
  other : ev a (-s) ≠ 0

theorem Place.conjugate {s : ZMod p} (h : Place p a s) :
    Place p (mirror a) (-s) :=
  ⟨primary_mirror h.primary, (norm_mirror a).trans h.norm, by rw [neg_sq, h.root],
    by rw [ev_mirror, neg_neg, h.zero], by rw [ev_mirror, neg_neg]; exact h.other⟩

/-- One integral lift serves both tests. -/
theorem common_lift (hne : p ≠ q) (s : ZMod p) (t : ZMod q) :
    ∃ r : ℤ, (r : ZMod p) = s ∧ (r : ZMod q) - 1 = t := by
  let k : ZMod q := (t + 1 - s.val) / (p : ZMod q)
  refine ⟨(s.val : ℤ) + (p : ℤ) * k.val, ?_, ?_⟩
  · simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      zero_mul, add_zero, ZMod.natCast_zmod_val]
  · rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val k]
    unfold k
    rw [mul_div_cancel₀ _ (different hne.symm)]
    ring

/-- Start with either representative b above q. A unique zero chooses the
    output c before a lift is constructed. A tie cannot supply the premise. -/
theorem unlabeled_master {s : ZMod p} {t : ZMod q}
    (hne : p ≠ q) (ha : Place p a s) (hb : Place q b t)
    (score : ZMod q → ZMod q)
    (hrep : ∀ z : ZMod q, z^2 = -1 → score z = ev g z)
    (hsel : ∃! z, Chosen q score z) :
    ∃ c : O, (c = b ∨ c = mirror b) ∧ ∃ r : ℤ, Resolved p q a c g r score := by
  obtain ⟨z, hz, unique⟩ := hsel
  have atPlace (c : O) (hc : Place q c z) : ∃ r : ℤ, Resolved p q a c g r score := by
    have ho : score (-z) ≠ 0 := by
      intro he
      have eq := unique (-z) ⟨by rw [neg_sq, hz.1], he⟩
      exact hc.other (by rw [eq, hc.zero])
    obtain ⟨r, hp, hq⟩ := common_lift hne s z
    have h : Aligned p q a c r :=
      ⟨hne, ha.primary, hc.primary, ha.norm, hc.norm, hp.symm ▸ ha.root,
        by rw [hq,hc.root], by rw [hp,ha.zero], by rw [hp]; exact ha.other,
        by rw [hq,hc.zero], by rw [hq]; exact hc.other⟩
    exact ⟨r, twoLegMaster h score hrep (by rw [hq,hz.2]) (by rw [hq]; exact ho)⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hz.1.trans hb.root.symm) with e | e
  · exact ⟨b, Or.inl rfl, atPlace b (e.symm ▸ hb)⟩
  · exact ⟨mirror b, Or.inr rfl, atPlace (mirror b) (e.symm ▸ hb.conjugate)⟩

/-- Module 23 supplies the positive character and the opposite character.
    The base comes from the normalized derivative. -/
theorem quadratic_master (h : Aligned p q a b r) (d : O)
    (hz : ev a ((r : ZMod q)-1) ^ ((q-1)/2) = 1)
    (ho : ev a (-((r : ZMod q)-1)) ^ ((q-1)/2) ≠ 1) :
    Resolved p q a b (a^((q-1)/2)-1) r (quadratic p q a d) := by
  apply twoLegMaster h
  · intro t ht
    let φ : O →+* ZMod q := Zsqrtd.lift ⟨t, by simpa [pow_two] using ht⟩
    have he (z : O) : ev z t = φ z := by simp [φ,ev,mul_comm]
    rw [quadratic, readSource_normalized h.distinct, he, he, map_sub, map_pow, map_one]
  · rw [quadratic, readSource_normalized h.distinct, hz, sub_self]
  · rw [quadratic, readSource_normalized h.distinct]
    exact sub_ne_zero.mpr ho

/-- Carry refinement keeps the first observation tied and separates the
    second. Its ghost equality justifies using d as the second coordinate. -/
theorem carry_master (h : Aligned p q a b r) (hd : IsCarry q a d)
    (hg : Represents q d g)
    (tie : ev a ((r : ZMod q)-1) = ev a (-((r : ZMod q)-1)))
    (zero : ev d ((r : ZMod q)-1) = 0)
    (other : ev d (-((r : ZMod q)-1)) ≠ 0) :
    (∀ A B : O, (a*A)^q + (q : O)*(a*B+d*A^q) = a*(A^q+(q : O)*B)) ∧
    readSource p q a d ((r : ZMod q)-1) = readSource p q a d (-((r : ZMod q)-1)) ∧
    Resolved p q a b g r (readCarry p q a d) := by
  refine ⟨ghost_product hd, ?_, twoLegMaster h _ (fun t _ => readCarry_rep hg t) ?_ ?_⟩
  · rwa [readSource_normalized h.distinct,readSource_normalized h.distinct]
  · rwa [readCarry_eq]
  · rwa [readCarry_eq]

theorem readCarry_mirror (a d : O) (t : ZMod q) :
    readCarry p q (mirror a) (mirror d) t = readCarry p q a d (-t) := by
  rw [readCarry_eq, readCarry_eq, ev_mirror]

theorem chosen_mirror (a d : O) (t : ZMod q) :
    Chosen q (readCarry p q (mirror a) (mirror d)) t ↔
      Chosen q (readCarry p q a d) (-t) := by
  rw [Chosen, Chosen, neg_sq, readCarry_mirror]

end Transport

/-! ## A closed regression theorem, 269 → 5 -/

namespace Carry269
local instance prime269 : Fact (Nat.Prime 269) := ⟨by norm_num⟩
local instance prime5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

def a : O := ⟨-13,10⟩
def b : O := ⟨-1,-2⟩
def d : O := ⟨-235144,32392⟩
def g : O := ⟨1,2⟩
def r : ℤ := -187

theorem alignment : Aligned 269 5 a b r := by
  constructor <;> norm_num [Primary, normSq, ev, a, b, r] <;> decide

theorem integral_carry : IsCarry 5 a d ∧ IsCarry 5 (mirror a) (mirror d) := by
  constructor <;> unfold IsCarry <;> apply Zsqrtd.ext <;> decide

theorem values :
    ev a (2 : ZMod 5) = 2 ∧ ev a (3 : ZMod 5) = 2 ∧
    ev d (2 : ZMod 5) = 0 ∧ ev d (3 : ZMod 5) = 2 ∧ Represents 5 d g := by
  unfold Represents
  decide

theorem matrices (i : Rows) :
    testMap a b g r i L = ![-6187,-2959,6187,2959] i ∧
    testMap a b g r i R = ![-6220,-2975,6220,2975] i ∧
    testMap a (mirror b) g r i L = ![1345,6725,6187,2959] i ∧
    testMap a (mirror b) g r i R = ![1352,6761,6220,2975] i := by
  fin_cases i <;> decide

theorem carry_refinement :
    readSource 269 5 a d 2 = 2 ∧ readSource 269 5 a d 3 = 2 ∧
    readCarry 269 5 a d 2 = 0 ∧ readCarry 269 5 a d 3 = 2 ∧
    readCarry 269 5 (mirror a) (mirror d) 2 = 2 ∧
    readCarry 269 5 (mirror a) (mirror d) 3 = 0 ∧
    Resolved 269 5 a b g r (readCarry 269 5 a d) := by
  obtain ⟨h₂,h₃,k₂,k₃,hg⟩ := values
  have e₂ : (r : ZMod 5)-1 = 2 := by decide
  have e₃ : -((r : ZMod 5)-1) = 3 := by decide
  refine ⟨(readSource_normalized alignment.distinct _ _ _).trans h₂,
    (readSource_normalized alignment.distinct _ _ _).trans h₃,
    (readCarry_eq _ _ _ _ _).trans k₂, (readCarry_eq _ _ _ _ _).trans k₃, ?_, ?_, ?_⟩
  · rw [readCarry_mirror, readCarry_eq, show -(2 : ZMod 5) = 3 by decide, k₃]
  · rw [readCarry_mirror, readCarry_eq, show -(3 : ZMod 5) = 2 by decide, k₂]
  · exact (carry_master alignment integral_carry.1 hg
      (by rw [e₃,e₂,h₂,h₃]) (by rw [e₂,k₂]) (by rw [e₃,k₃]; decide)).2.2

/-- Every test of the first observation alone ties, with arbitrary codomain. -/
theorem first_blind {α : Type*} (f : ZMod 5 → α) :
    f (readSource 269 5 a d 2) = f (readSource 269 5 a d 3) :=
  congrArg f (carry_refinement.1.trans carry_refinement.2.1.symm)

theorem exact_mirror_gap :
    (leg 269 5).val = Real.log 5 / Real.log 269 ∧ (leg 5 269).val = 1 ∧
    gap 269 5 (testMap a b g r) (leg 269 5) (leg 5 269) = 0 ∧
    gap 269 5 (testMap a (mirror b) g r) (leg 269 5) (leg 5 269) = Real.log 5 ∧
    0 < Real.log 5 := by
  obtain ⟨_,_,_,_,_,_,resolved⟩ := carry_refinement
  have h := resolved.exact_gap
  have hle : Real.log 5 ≤ Real.log 269 := Real.log_le_log (by norm_num) (by norm_num)
  have hm : mass 269 5 = Real.log 5 := by norm_num [mass, min_eq_right hle]
  have hm' : mass 5 269 = Real.log 5 := by norm_num [mass, min_eq_left hle]
  rw [hm] at h
  refine ⟨?_, ?_, h⟩
  · change mass 269 5 / Real.log (269 : ℕ) = _
    rw [hm]; norm_num
  · change mass 5 269 / Real.log (5 : ℕ) = _
    rw [hm']
    norm_num

end Carry269

namespace Quadratic5
local instance prime5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
local instance prime13 : Fact (Nat.Prime 13) := ⟨by norm_num⟩

def a : O := ⟨-1,2⟩
def b : O := ⟨3,2⟩
def d : O := ⟨-680,-2600⟩

/-- Opposite prime ordering. The two raw residues are 9 and 2 at roots 5 and 8. -/
theorem quadratic_selection :
    IsCarry 13 a d ∧
    Resolved 5 13 a b (a^6-1) (-7) (quadratic 5 13 a d) := by
  have h : Aligned 5 13 a b (-7) := by
    constructor <;> norm_num [Primary, normSq, ev, a, b] <;> decide
  refine ⟨?_, quadratic_master h d (by decide) (by decide)⟩
  unfold IsCarry
  apply Zsqrtd.ext <;> decide

end Quadratic5
end ShtarkiTwoLegMaster
end

/-! # Mark XI bridge theorems -/

noncomputable section
namespace ShtarkiTwoLegMaster.Bridge
open MvPolynomial MarkXI

section
/-! ## Universal coordinate comparison and differential transport -/

abbrev Whole := Cross.Four O
def universalInput : Witt.Square Whole := fun i => X i

/-- A single integral polynomial, shared by both residue homomorphisms. -/
def integral (p q : ℕ) (a d : O) : Whole :=
  Witt.readout p q (C a) (C d) universalInput

variable {p q : ℕ} {a b d g : O} {t : ZMod q}

/-- Use only coefficientwise cancellation. No dimension of the monomial
    monoid is needed to cancel a positive integer. -/
theorem cancel_coeff (q : ℕ) [Fact q.Prime] (X Y : Whole)
    (h : (q : Whole)*X = (q : Whole)*Y) : X = Y := by
  have hq : (q : O) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero
  rw [← map_natCast (C : O →+* Whole) q] at h
  ext m : 1
  have hm := congrArg (fun f : Whole => f.coeff m) h
  rw [coeff_C_mul,coeff_C_mul] at hm
  exact mul_left_cancel₀ hq hm

/-- The product and the Frobenius may be supplied by any realization of
    the square. Only their p and pq ghost identities are used. -/
theorem frobenius_component [Fact p.Prime] [Fact q.Prime] (hne : p ≠ q)
    {c : Witt.Square O} {z : Witt.Square Whole} {A B : Whole}
    (hc : Witt.Constant p q a c) (hd : c 2 = d)
    (hm : Witt.GhostProduct p q (C ∘ c) universalInput z) (hf : Witt.GhostFrob p q z A B) :
    A = C a * Witt.lower p universalInput ∧ B = integral p q a d := by
  have hl : Witt.Constant p q (C a) (C ∘ c : Witt.Square Whole) := hc.map (C : O →+* Whole)
  have he := Witt.component (R := Whole) (c := C ∘ c) (w := universalInput)
    (z := z) (A := A) (B := B) hne (cancel_coeff q) hl hm hf
  simp only [Function.comp_apply,hd] at he
  exact he

theorem integral_ghost [Fact p.Prime] [Fact q.Prime] (hne : p ≠ q) (hd : IsCarry q a d) :
    let A := C a * Witt.lower p universalInput
    A^q + (q : Whole) * integral p q a d = C a * Witt.upper p q universalInput ∧
    ∀ B : Whole, A^q + (q : Whole)*B = C a * Witt.upper p q universalInput → B = integral p q a d := by
  have hc : (C a : Whole)^q + (q : Whole)*C d = C a := by
    unfold IsCarry at hd
    simpa using congrArg (C : O →+* Whole) hd
  have h := Witt.readout_ghost hne hc universalInput
  exact ⟨h,fun B hb => cancel_coeff q B _ (add_left_cancel (hb.trans h.symm))⟩

def reduceAt (ht : t^2 = -1) (P : Whole) : Cross.Four (ZMod q) :=
  MvPolynomial.map (Orientation.atRoot ht) P

theorem specialize (p : ℕ) (a d : O) (ht : t^2 = -1) :
    rename Cross.slots (reduceAt ht (integral p q a d)) = polynomial p q a d t := by
  simp only [integral, Witt.readout, Witt.offDiagonal, Witt.mixed, Witt.lower,
    universalInput, reduceAt, map_add, map_mul, map_sub, map_sum, map_pow, map_natCast, map_X,
    map_C, rename_C, rename_X, Orientation.atRoot_apply, polynomial, first, second]
  rfl

def carryScore (P : Whole) (t : ZMod q) : ZMod q :=
  if ht : t^2 = -1 then eval (unitInput q) (rename Cross.slots (reduceAt ht P)) else 0

def sourceScore (p : ℕ) (P : Whole) (t : ZMod q) : ZMod q :=
  if ht : t^2 = -1 then
    (p : ZMod q)⁻¹ * eval (unitInput q) (rename Cross.slots ((Cross.E q)^[q] (reduceAt ht P)))
  else 0

theorem carry_transport (p : ℕ) (a d : O) (ht : t^2 = -1) :
    carryScore (integral p q a d) t = readCarry p q a d t := by
  rw [carryScore,dite_eq_left ht,specialize,readCarry]

theorem source_transport (p : ℕ) (a d : O) (ht : t^2 = -1) :
    sourceScore p (integral p q a d) t = readSource p q a d t := by
  rw [sourceScore,dite_eq_left ht,Cross.iterate_transport,specialize,readSource]
  rfl

/-- Transport the q-th iterate of the actual integral residual after
    changing coefficients, then use the same slot convention as readSource. -/
theorem source_actual [Fact p.Prime] [Fact q.Prime] (hne : p ≠ q) (a d : O)
    (ht : t^2 = -1) :
    sourceScore p (integral p q a d) t = readSource p q a d t := by
  rw [sourceScore,dite_eq_left ht,
    ← funext (ShtarkiCrossLegWittWronskian.E_apply (R := ZMod q) q),
    (ShtarkiCrossLegWittWronskian.lift_certificate hne).2.2,
    ← pderiv_rename Cross.slots_injective,specialize,readSource,residual_power]
  rfl

theorem observations [Fact p.Prime] [Fact q.Prime] (hne : p ≠ q) (a d : O)
    (ht : t^2 = -1) :
    sourceScore p (integral p q a d) t = ev a t ∧
    carryScore (integral p q a d) t = ev d t := by
  rw [source_actual hne a d ht,carry_transport p a d ht,readSource_normalized hne,readCarry_eq]
  exact ⟨rfl,rfl⟩
end

section
/-! ## Oriented inputs and normalized completed steps -/
open ShtarkiCompletedGeometry ShtarkiMaster
open MarkXI.Orientation

local instance zmodFields :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], Field (PrimeResidueZMod ℓ) := fun _ _ => inferInstance
local instance zmodChars :
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], CharP (PrimeResidueZMod ℓ) ℓ := fun ℓ _ => ZMod.charP ℓ

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {a b d g : O} {r : ℤ}

theorem place_of_generator (hb : Generator q b) : Place q b (root q b) := by
  have maps := ShtarkiArtinReciprocityOrientation.split_maps hb
  have hz := maps.2.1
  have ho := maps.2.2.1
  rw [atRoot_apply] at hz
  rw [atRoot_apply,ShtarkiArtinReciprocityOrientation.conjugate_root] at ho
  exact ⟨(primary_iff b).mp hb.primary,hb.norm,(root_spec hb).1,hz,ho⟩

theorem constant_lift (hne : p ≠ q) (ha : Generator p a)
    (hb : Generator q b) (hd : IsCarry q a d) :
    ∃ c : Witt.Square O, Witt.Constant p q a c ∧ c 2 = d :=
  Witt.constant_exists hne (split_fermat ha) (split_fermat hb) hd

theorem carry_exists (hb : Generator q b) (a : O) : ∃ d : O, IsCarry q a d := by
  obtain ⟨d,hd⟩ := split_fermat hb a
  exact ⟨d,by unfold IsCarry; linear_combination -hd⟩

theorem weights (U : Bundle.Pair p q) :
    U.left = leg p q ∧ U.right = leg q p := by
  obtain ⟨hl,hr⟩ := ShtarkiTwoLegContinuousBundle.normalized U
  exact ⟨Subtype.ext hl,Subtype.ext hr⟩

def defect (U : Bundle.Pair p q) (ℓ : ℕ) (T : IMat) : ℝ :=
  completedPrimeDefect canonicalCompletedShtarkiGeometryZMod ℓ T U.steps

omit [Fact p.Prime] [Fact q.Prime] in
theorem defect_eq (U : Bundle.Pair p q) (ℓ : ℕ) (T : IMat) :
    defect U ℓ T = loss ℓ T U.left U.right := rfl

/-- Any normalized Module 22 input yields the two full profiles on its
    own steps, with exactly the same lift and representative in both tests. -/
structure Measurement (U : Bundle.Pair p q) (a b g : O) (r : ℤ) : Prop where
  weights : U.left = leg p q ∧ U.right = leg q p
  selected : defect U p (testMap a b g r) = U.left.val ∧
    defect U q (testMap a b g r) = U.right.val
  reflected : defect U p (testMap a (mirror b) g r) = U.left.val ∧
    defect U q (testMap a (mirror b) g r) = 0
  outside : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → ℓ ≠ q →
    defect U ℓ (testMap a b g r) = 0 ∧ defect U ℓ (testMap a (mirror b) g r) = 0
  gaps : gap p q (testMap a b g r) U.left U.right = 0 ∧
    gap p q (testMap a (mirror b) g r) U.left U.right = mass p q ∧ 0 < mass p q

theorem measure (h : Frame p q a b g r) (U : Bundle.Pair p q) :
    Measurement U a b g r := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h.profile U.left U.right
  obtain ⟨hl,hr⟩ := weights U
  refine ⟨⟨hl,hr⟩,⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,?_⟩
  rw [hl,hr]
  exact h.exact_mirror_gap
end

section
/-! ## Construct the polynomial from the four ghosts and accept any
    upstream product and Frobenius satisfying their coordinate laws. -/
open MarkXI.Orientation
variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {a b d g : O} {r : ℤ} {P : Whole}

/-- An integral object with proofs of its origin and both observations.
    No choice of target root appears in the construction. -/
structure Readout (p q : ℕ) (a d : O) (P : Whole) : Prop where
  carry : IsCarry q a d
  constructed : ∃ c : Witt.Square O, Witt.Constant p q a c ∧ c 2 = d ∧
    let z := Witt.timesConstant p q (C ∘ c) universalInput
    Witt.GhostProduct p q (C ∘ c) universalInput z ∧
    Witt.GhostFrob p q z (Witt.lower p z) P ∧ P = Witt.offDiagonal p q z
  universal : ∀ (c : Witt.Square O) (z : Witt.Square Whole) (A B : Whole),
    Witt.Constant p q a c → c 2 = d → Witt.GhostProduct p q (C ∘ c) universalInput z →
      Witt.GhostFrob p q z A B → B = P
  solution : let A := C a * Witt.lower p universalInput
    A^q + (q : Whole)*P = C a * Witt.upper p q universalInput ∧
    ∀ B : Whole, A^q + (q : Whole)*B = C a * Witt.upper p q universalInput → B = P
  projection : ∀ (t : ZMod q) (ht : t^2 = -1),
    rename Cross.slots (reduceAt ht P) = polynomial p q a d t
  scores : ∀ t : ZMod q, t^2 = -1 → sourceScore p P t = ev a t ∧ carryScore P t = ev d t

private theorem polynomial_readout (hne : p ≠ q) (ha : Generator p a)
    (hb : Generator q b) (hd : IsCarry q a d) : Readout p q a d (integral p q a d) := by
  refine ⟨hd,?_,?_,integral_ghost hne hd,fun _ => specialize p a d,fun _ => observations hne a d⟩
  · obtain ⟨c,hc,he⟩ := constant_lift hne ha hb hd
    let z := Witt.timesConstant p q (C ∘ c) universalInput
    have hm : Witt.GhostProduct p q (C ∘ c) universalInput z :=
      (Witt.product_witness (hc.map (C : O →+* Whole)) universalInput).2.2
    have hf : Witt.GhostFrob p q z (Witt.lower p z) (Witt.offDiagonal p q z) :=
      ⟨rfl,Witt.ghost_frobenius hne z⟩
    have eq := (frobenius_component hne hc he hm hf).2
    exact ⟨c,hc,he,hm,eq ▸ hf,eq.symm⟩
  · intro c z A B hc he hm hf
    exact (frobenius_component hne hc he hm hf).2

/-- Adapter for the q-coordinate B exported by Module 20. -/
theorem from_product (hne : p ≠ q) (ha : Generator p a) (hb : Generator q b)
    {c : Witt.Square O} {z : Witt.Square Whole} {A B : Whole}
    (hc : Witt.Constant p q a c) (hm : Witt.GhostProduct p q (C ∘ c) universalInput z)
    (hf : Witt.GhostFrob p q z A B) : Readout p q a (c 2) B := by
  have hd : IsCarry q a (c 2) := by simpa only [IsCarry,Witt.side,hc.one] using hc.atQ
  rw [(frobenius_component hne hc rfl hm hf).2]
  exact polynomial_readout hne ha hb hd

/-- The readout comes from multiplication in the integral square, followed
    by the ring homomorphism Fp. The equality holds before any reduction. -/
theorem ring_realization (hne : p ≠ q) (ha : Generator p a)
    (hb : Generator q b) (hd : IsCarry q a d) :
    ∃ c : Witt.Square O, Witt.Constant p q a c ∧ c 2 = d ∧
      let e := ShtarkiBiPrimeBigWitt.coordinates p q Whole
      let x := e.symm (C ∘ c) * e.symm universalInput
      let y := ShtarkiBiPrimeBigWitt.Fp p q x
      y.b = integral p q a d ∧ Readout p q a d y.b := by
  obtain ⟨c,hc,he⟩ := constant_lift hne ha hb hd
  have h := ShtarkiBiPrimeBigWitt.bridge hne (C ∘ c) universalInput
  have hP := from_product hne ha hb hc h.1 h.2
  rw [he] at hP
  exact ⟨c,hc,he,(frobenius_component hne hc he h.1 h.2).2,hP⟩

theorem build_readout (hne : p ≠ q) (ha : Generator p a)
    (hb : Generator q b) (hd : IsCarry q a d) : Readout p q a d (integral p q a d) := by
  obtain ⟨c,hc,he,eq,hP⟩ := ring_realization hne ha hb hd
  rw [eq] at hP
  exact hP

omit [Fact p.Prime] in
/-- Adapter for Module 21. A proof on the four variables suffices for
    the normalized derivative of the actual Module 20 output. -/
theorem from_derivation (hP : Readout p q a d P)
    (D : Derivation (ZMod q) (Cross.Four (ZMod q)) (Cross.Four (ZMod q)))
    (h : ∀ i : Fin 4, D (X i) = Cross.E q (X i))
    (t : ZMod q) (ht : t^2 = -1) :
    (p : ZMod q)⁻¹ * eval (unitInput q) (rename Cross.slots
      ((D : Cross.Four (ZMod q) → Cross.Four (ZMod q))^[q] (reduceAt ht P))) = ev a t := by
  have he : (D : Cross.Four (ZMod q) → Cross.Four (ZMod q)) = Cross.E q :=
    funext (Cross.of_derivation q D h)
  rw [he,← (hP.scores t ht).1,sourceScore,dite_eq_left ht]
end

section
/-! ## Two independent selection criteria feeding the same rank test -/
open MarkXI.Orientation

structure Wired (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (a d c g : O) (r : ℤ)
    (P : Whole) (score : ZMod q → ZMod q) : Prop where
  input : Readout p q a d P
  represented : ∀ t : ZMod q, t^2 = -1 → score t = ev g t
  selection : Resolved p q a c g r score
  measurements : ∀ U : Bundle.Pair p q, Measurement U a c g r

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {a b d g : O} {P : Whole}

omit [Fact p.Prime] in
private theorem unique_of_pair {t : ZMod q} (ht : t^2 = -1)
    (score : ZMod q → ZMod q)
    (he : (score t = 0 ∧ score (-t) ≠ 0) ∨ (score (-t) = 0 ∧ score t ≠ 0)) :
    ∃! z, Chosen q score z := by
  have one_root (x : ZMod q) (hx : x^2 = -1) (hz : score x = 0)
      (ho : score (-x) ≠ 0) : ∃! z, Chosen q score z := by
    refine ⟨x,⟨hx,hz⟩,?_⟩
    rintro z ⟨hs,h⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans hx.symm) with rfl | e
    · rfl
    · exact (ho (e ▸ h)).elim
  rcases he with h | h
  · exact one_root t ht h.1 h.2
  · exact one_root (-t) (by rw [neg_sq,ht]) h.1 (by rw [neg_neg]; exact h.2)

theorem assemble (hne : p ≠ q) (ha : Generator p a) (hb : Generator q b)
    (hP : Readout p q a d P) (score : ZMod q → ZMod q)
    (hrep : ∀ t : ZMod q, t^2 = -1 → score t = ev g t)
    (hsel : ∃! t, Chosen q score t) :
    ∃ c : O, (c = b ∨ c = mirror b) ∧ ∃ r : ℤ, Wired p q a d c g r P score := by
  obtain ⟨c,hc,r,h⟩ := unlabeled_master hne (place_of_generator ha) (place_of_generator hb)
    score hrep hsel
  exact ⟨c,hc,r,hP,hrep,h,measure h.frame⟩

omit [Fact p.Prime] in
/-- The norm criterion tests the residue class as a whole. It never
    assumes which member of the target pair wins. -/
theorem carry_separates (hb : Generator q b)
    (hd : (normSq g : ZMod q) = 0) (hn : ¬ (q : O) ∣ g) :
    ∃! t, Chosen q (ev g) t := by
  let t := root q b
  have ht : t^2 = -1 := (root_spec hb).1
  have hm : ev g t * ev g (-t) = 0 := by
    unfold ev
    unfold normSq at hd
    push_cast at hd
    linear_combination hd - (g.im : ZMod q)^2 * ht
  have he (h : ev g t = 0) (k : ev g (-t) = 0) : False :=
    hn (split_dvd (distinct_roots hb) (z := g) h k)
  apply unique_of_pair ht
  rcases mul_eq_zero.mp hm with h | h
  · exact Or.inl ⟨h,he h⟩
  · exact Or.inr ⟨h,fun k => he k h⟩

theorem carry_bridge (hne : p ≠ q) (ha : Generator p a) (hb : Generator q b)
    (hP : Readout p q a d P) (hg : Represents q d g)
    (tie : (a.im : ZMod q) = 0)
    (hd : (normSq g : ZMod q) = 0) (hn : ¬ (q : O) ∣ g) :
    (∀ t u : ZMod q, t^2 = -1 → u^2 = -1 → sourceScore p P t = sourceScore p P u) ∧
    ∃ c : O, (c = b ∨ c = mirror b) ∧ ∃ r : ℤ, Wired p q a d c g r P (carryScore P) := by
  have he (t : ZMod q) (ht : t^2 = -1) : carryScore P t = ev g t := by
    rw [(hP.scores t ht).2]
    simp only [ev,hg.1,hg.2]
  refine ⟨?_,assemble hne ha hb hP _ he ?_⟩
  · intro t u ht hu
    rw [(hP.scores t ht).1,(hP.scores u hu).1]
    simp [ev,tie]
  · have eq : Chosen q (carryScore P) = Chosen q (ev g) := by
      funext t
      exact propext (and_congr_right fun ht => by rw [he t ht])
    rw [eq]
    exact carry_separates hb hd hn

def powerScore (p k : ℕ) (P : Whole) (t : ZMod q) :=
  sourceScore p P t ^ k - 1

/-- Each successful power test produces a representative in the same
    Gaussian ring as the lift and both defect measurements. -/
theorem power_bridge (hne : p ≠ q) (ha : Generator p a) (hb : Generator q b)
    (hP : Readout p q a d P) (k : ℕ)
    (hw : ∃! t : ZMod q, ShtarkiArtinReciprocityOrientation.wins a k t) :
    ∃ c : O, (c = b ∨ c = mirror b) ∧ ∃ r : ℤ,
      Wired p q a d c (a^k-1) r P (powerScore p k P) := by
  apply assemble hne ha hb hP
  · intro t ht
    have he (x : O) : ev x t = atRoot ht x := (atRoot_apply ht x).symm
    rw [powerScore,(hP.scores t ht).1,he,he,map_sub,map_pow,map_one]
  · have he : Chosen q (powerScore p k P) =
        (fun t : ZMod q => ShtarkiArtinReciprocityOrientation.wins a k t) := by
      funext t
      unfold Chosen ShtarkiArtinReciprocityOrientation.wins
      exact propext (and_congr_right fun ht => by
        rw [powerScore,(hP.scores t ht).1,sub_eq_zero]
        rfl)
    rw [he]
    exact hw

theorem depth_bridge (hne : p ≠ q) (ha : Generator p a) (hb : Generator q b)
    (hP : Readout p q a d P) {j : ℕ} {t : ZMod q}
    (hw : ShtarkiArtinReciprocityOrientation.depthWins a j t) :
    ∃ c : O, (c = b ∨ c = mirror b) ∧ ∃ r : ℤ,
      Wired p q a d c (a^((q-1)/2^j)-1) r P (powerScore p ((q-1)/2^j) P) := by
  apply power_bridge hne ha hb hP
  exact ShtarkiArtinReciprocityOrientation.unique_at hw.2.1.1 hw.2.1.2
    (fun h => hw.2.2 ⟨by rw [neg_sq,hw.2.1.1],h⟩)

def characterScore (p q : ℕ) (P : Whole) (t : ZMod q) :=
  sourceScore p P t ^ ((q-1)/2) - 1

theorem quadratic_bridge (hne : p ≠ q) (ha : Generator p a) (hb : Generator q b)
    (hP : Readout p q a d P) (hχ : (p : ZMod q)^((q-1)/2) = -1) :
    ∃ c : O, (c = b ∨ c = mirror b) ∧ ∃ r : ℤ,
      Wired p q a d c (a^((q-1)/2)-1) r P (characterScore p q P) := by
  exact power_bridge hne ha hb hP ((q-1)/2)
    (ShtarkiArtinReciprocityOrientation.quadratic ha hb hχ)
end

section
/-! ## Independence of target enumeration and closed regressions -/
open MarkXI.Orientation

theorem identify {p q : ℕ} [Fact p.Prime] [Fact q.Prime] {a b c d g : O}
    {P : Whole} {r r' : ℤ} {score : ZMod q → ZMod q}
    (h : Wired p q a d c g r' P score) (hc : c = b ∨ c = mirror b)
    (halign : Aligned p q a b r) (hz : score ((r : ZMod q)-1) = 0) :
    c = b ∧ Wired p q a d b g r P score := by
  have he := h.selection.unique.unique h.selection.chosen (show Chosen q score
    ((r : ZMod q)-1) from ⟨halign.rootQ,hz⟩)
  have hec := h.selection.frame.dstZero
  rw [he] at hec
  have heq : c = b := hc.resolve_right (by
    intro eq
    rw [eq,ev_mirror] at hec
    exact halign.dstOther hec)
  have ho : score (-((r : ZMod q)-1)) ≠ 0 := by
    rw [← he]
    exact fun e => h.selection.rejected ⟨by rw [neg_sq,h.selection.frame.rootQ],e⟩
  have h' := twoLegMaster halign score h.represented hz ho
  exact ⟨heq,h.input,h.represented,h',measure h'.frame⟩

namespace CarryExample
open ShtarkiTwoLegMaster.Carry269
local instance : Fact (Nat.Prime 269) := Carry269.prime269
local instance : Fact (Nat.Prime 5) := Carry269.prime5

theorem source : Generator 269 a :=
  ⟨by decide,(primary_iff _).mpr alignment.source,alignment.normA⟩
theorem target : Generator 5 (mirror b) :=
  ⟨by decide,(primary_iff _).mpr (primary_mirror alignment.target),
    (norm_mirror b).trans alignment.normB⟩

def P : Whole := integral 269 5 a d

theorem input : Readout 269 5 a d P :=
  build_readout alignment.distinct source target integral_carry.1

theorem split :
    sourceScore 269 P (2 : ZMod 5) = 2 ∧ sourceScore 269 P (3 : ZMod 5) = 2 ∧
    carryScore P (2 : ZMod 5) = 0 ∧ carryScore P (3 : ZMod 5) = 2 ∧
    carryScore (integral 269 5 (mirror a) (mirror d)) (2 : ZMod 5) = 2 ∧
    carryScore (integral 269 5 (mirror a) (mirror d)) (3 : ZMod 5) = 0 := by
  have h₂ : (2 : ZMod 5)^2 = -1 := by decide
  have h₃ : (3 : ZMod 5)^2 = -1 := by decide
  obtain ⟨s₂,s₃,k₂,k₃,_⟩ := values
  have opp : Generator 269 (mirror a) :=
    ⟨by decide,(primary_iff _).mpr (primary_mirror alignment.source),
      (norm_mirror a).trans alignment.normA⟩
  have hm := build_readout alignment.distinct opp target integral_carry.2
  rw [(input.scores _ h₂).1,(input.scores _ h₃).1,
    (input.scores _ h₂).2,(input.scores _ h₃).2,(hm.scores _ h₂).2,(hm.scores _ h₃).2,
    ev_mirror,ev_mirror,show -(2 : ZMod 5) = 3 by decide,show -(3 : ZMod 5) = 2 by decide]
  exact ⟨s₂,s₃,k₂,k₃,k₃,k₂⟩

/-- Start from the opposite primary generator and recover the predeclared lift. -/
theorem wired : Wired 269 5 a d b g r P (carryScore P) := by
  have hn : ¬ (5 : O) ∣ g := by
    rintro ⟨w,h⟩
    have hr := congrArg Zsqrtd.re h
    norm_num [g,Zsqrtd.re_mul] at hr
    omega
  obtain ⟨_,c,hc,s,hw⟩ := carry_bridge alignment.distinct source target input
    values.2.2.2.2 (by decide) (by decide) (by exact_mod_cast hn)
  have hc' : c = b ∨ c = mirror b := by simpa using hc.symm
  have hz : carryScore P ((r : ZMod 5)-1) = 0 := by
    rw [show (r : ZMod 5)-1 = 2 by decide]
    exact split.2.2.1
  exact (identify hw hc' alignment hz).2

theorem measured_gap :
    let U := Bundle.ordered 269 5
    U.left.val = Real.log 5 / Real.log 269 ∧ U.right.val = 1 ∧
    gap 269 5 (testMap a b g r) U.left U.right = 0 ∧
    gap 269 5 (testMap a (mirror b) g r) U.left U.right = Real.log 5 ∧
    0 < Real.log 5 := by
  have h := (wired.measurements (Bundle.ordered 269 5)).gaps
  have hl : Real.log 5 ≤ Real.log 269 := Real.log_le_log (by norm_num) (by norm_num)
  have hm : mass 269 5 = Real.log 5 := by norm_num [mass,min_eq_right hl]
  rw [hm] at h
  obtain ⟨hu,hv⟩ := Bundle.left_of_descending (show 5 ≤ 269 by decide)
  exact ⟨by simpa using hu,hv,h⟩

end CarryExample

namespace QuadraticExample
open ShtarkiTwoLegMaster.Quadratic5
local instance : Fact (Nat.Prime 5) := Quadratic5.prime5
local instance : Fact (Nat.Prime 13) := Quadratic5.prime13

theorem wired :
    Wired 5 13 a d b (a^6-1) (-7) (integral 5 13 a d)
      (characterScore 5 13 (integral 5 13 a d)) := by
  have h : Aligned 5 13 a b (-7) := by
    constructor <;> norm_num [Primary,normSq,ev,a,b] <;> decide
  have hd : IsCarry 13 a d := by
    unfold IsCarry
    apply Zsqrtd.ext <;> decide
  have ha : Generator 5 a := ⟨by decide,(primary_iff _).mpr h.source,h.normA⟩
  have hb : Generator 13 (mirror b) := ⟨by decide,(primary_iff _).mpr (primary_mirror h.target),
    (norm_mirror b).trans h.normB⟩
  have hi := build_readout h.distinct ha hb hd
  obtain ⟨c,hc,s,hw⟩ := quadratic_bridge h.distinct ha hb hi (by decide)
  have hc' : c = b ∨ c = mirror b := by simpa using hc.symm
  apply (identify hw hc' h ?_).2
  rw [characterScore,(hi.scores _ h.rootQ).1]
  decide

end QuadraticExample

namespace DepthExample
open ShtarkiTwoLegMaster.Quadratic5 (a)
local instance : Fact (Nat.Prime 5) := Quadratic5.prime5
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

def b : O := ⟨-5,-2⟩
def d : O := ⟨362545400,-300067720⟩
def P : Whole := integral 5 29 a d

theorem alignment : Aligned 5 29 a b 13 := by
  constructor <;> norm_num [Primary,normSq,ev,a,b] <;> decide

theorem source : Generator 5 a :=
  ⟨by decide,(primary_iff _).mpr alignment.source,alignment.normA⟩

theorem target : Generator 29 (mirror b) :=
  ⟨by decide,(primary_iff _).mpr (primary_mirror alignment.target),
    (norm_mirror _).trans alignment.normB⟩

theorem input : Readout 5 29 a d P := by
  apply build_readout alignment.distinct source target
  unfold IsCarry
  apply Zsqrtd.ext <;> decide

theorem tied :
    characterScore 5 29 P 12 = 0 ∧ characterScore 5 29 P 17 = 0 ∧
    powerScore 5 7 P (12 : ZMod 29) = 0 ∧ powerScore 5 7 P (17 : ZMod 29) ≠ 0 := by
  have h₁ : (12 : ZMod 29)^2 = -1 := by decide
  have h₂ : (17 : ZMod 29)^2 = -1 := by decide
  simp only [characterScore,powerScore,(input.scores _ h₁).1,(input.scores _ h₂).1]
  decide

/-- A fourth-power test on the same readout resolves the quadratic tie. -/
theorem wired : Wired 5 29 a d b (a^7-1) 13 P (powerScore 5 7 P) := by
  have hw := ShtarkiArtinReciprocityOrientation.depth_5_29.2.2.1
  obtain ⟨c,hc,s,h⟩ := depth_bridge alignment.distinct source target input hw
  have hc' : c = b ∨ c = mirror b := by simpa using hc.symm
  apply (identify h hc' alignment ?_).2
  exact tied.2.2.1

end DepthExample
end

end ShtarkiTwoLegMaster.Bridge
end
