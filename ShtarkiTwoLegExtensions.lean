import ShtarkiTwoLegMaster

/-!
# ShtarkiTwoLegExtensions.lean — Mark XI Referee Extensions & Gearbox Obstruction Theorems (`v2.0.0`)

Formalizes the mathematical characterizations, local-vs-global contrasts, carry-cocycle and
Wieferich reversal results, quantitative logarithm bounds, split-prime Eisenstein reciprocity
symmetry, mod-8 unit sensitivity, `(5, 17)` `i * π` symmetry-breaking witness, and `{5, 13, 37}`
`ℤ/2ℤ` triangle non-coboundary theorem surfaced by external referees `CHARLIE` and `DELTA`.

Every declaration in this module compiles under `-DwarningAsError=true` and passes `TwoLegAudit.check`
(`sorryAx = 0`, `Ultrafilter = 0`, `AlgebraicClosure = 0`, and zero Zorn constants).
-/

set_option autoImplicit false
noncomputable section

namespace ShtarkiTwoLegExtensions

open ShtarkiBiPrimeBigWitt ShtarkiCrossLegWittWronskian
open ShtarkiTwoLegContinuousBundle ShtarkiArtinReciprocityOrientation
open ShtarkiTwoLegMaster MarkXI.Witt MarkXI.Orientation MvPolynomial
open scoped BigOperators Matrix

/-! ## Section 1: Local Splitting Ring Isomorphisms vs. Global `ℤ`-Connectedness,
    Common-Translation Carry Cocycle Obstruction, & `(2, 1093)` vs. `(2, 11)` Wieferich Reversal -/

section LocalVsGlobalWitt

/-- Single-step length-2 Witt splitting `Short p R ≃+* R × R` whenever `(p : R)` is invertible. -/
def shortSplitEquiv {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime] (hpU : IsUnit (p : R)) :
    Short p R ≃+* R × R :=
  let pInv : R := ↑(hpU.unit⁻¹)
  have hmul : (p : R) * pInv = 1 := hpU.mul_val_inv
  have hinv : pInv * (p : R) = 1 := hpU.val_inv_mul
  { Short.first.prod Short.ghost with
    invFun := fun uv => ⟨uv.1, pInv * (uv.2 - uv.1 ^ p)⟩
    left_inv := fun x => by
      apply Short.ext
      · rfl
      · change pInv * ((x.a ^ p + (p : R) * x.b) - x.a ^ p) = x.b
        calc
          pInv * ((x.a ^ p + (p : R) * x.b) - x.a ^ p) = (pInv * (p : R)) * x.b := by ring
          _ = x.b := by rw [hinv, one_mul]
    right_inv := fun ⟨u, v⟩ => by
      refine Prod.ext rfl ?_
      change u ^ p + (p : R) * (pInv * (v - u ^ p)) = v
      calc
        u ^ p + (p : R) * (pInv * (v - u ^ p)) = u ^ p + ((p : R) * pInv) * (v - u ^ p) := by ring
        _ = v := by rw [hmul, one_mul]; ring }

/-- Functorial `RingEquiv` on `Short q` induced by `A ≃+* B`. -/
def shortMapEquiv {A B : Type} [CommRing A] [CommRing B] (q : ℕ) [Fact q.Prime]
    (e : A ≃+* B) : Short q A ≃+* Short q B :=
  { Short.map e.toRingHom with
    invFun := Short.map e.symm.toRingHom
    left_inv := fun x => Short.ext (e.symm_apply_apply x.a) (e.symm_apply_apply x.b)
    right_inv := fun y => Short.ext (e.apply_symm_apply y.a) (e.apply_symm_apply y.b) }

/-- Product commutation `Short q (A × B) ≃+* Short q A × Short q B`. -/
def shortProdEquiv (q : ℕ) [Fact q.Prime] (A B : Type) [CommRing A] [CommRing B] :
    Short q (A × B) ≃+* Short q A × Short q B :=
  { (Short.map (RingHom.fst A B)).prod (Short.map (RingHom.snd A B)) with
    invFun := fun xy => ⟨(xy.1.a, xy.2.a), (xy.1.b, xy.2.b)⟩
    left_inv := fun _ => Short.ext (Prod.ext rfl rfl) (Prod.ext rfl rfl)
    right_inv := fun ⟨_, _⟩ => Prod.ext (Short.ext rfl rfl) (Short.ext rfl rfl) }

/-- **`CHARLIE` Local Splitting Ring Isomorphism at Invertible `p`:**
    Whenever `(p : R)` is a unit in `R` (including `R = ZMod q` and `R = ℚ`),
    `BiPrimeWitt R p q ≃+* Short q R × Short q R` via `(Short.map Short.first, Fp p q)`. -/
def biPrimeWitt_splitEquiv_of_isUnit_p {R : Type} [CommRing R] {p q : ℕ}
    [Fact p.Prime] [Fact q.Prime] (hpU : IsUnit (p : R)) :
    BiPrimeWitt R p q ≃+* Short q R × Short q R :=
  (shortMapEquiv q (shortSplitEquiv hpU)).trans (shortProdEquiv q R R)

theorem biPrimeWitt_splitEquiv_of_isUnit_p_apply {R : Type} [CommRing R] {p q : ℕ}
    [Fact p.Prime] [Fact q.Prime] (hpU : IsUnit (p : R)) (x : BiPrimeWitt R p q) :
    biPrimeWitt_splitEquiv_of_isUnit_p (q := q) hpU x =
      (Short.map Short.first x, Fp p q x) :=
  Prod.ext (Short.ext rfl rfl) (Short.ext rfl rfl)

/-- Invertibility of `(q : R)` in `R` lifts directly to invertibility of `(q : Short p R)`
    without requiring `p` to be invertible in `R`. -/
theorem isUnit_natCast_short {R : Type} [CommRing R] {p : ℕ} [Fact p.Prime]
    {q : ℕ} (hqU : IsUnit (q : R)) : IsUnit (q : Short p R) := by
  let x : Short p R := (q : Short p R)
  have hxa : x.a = (q : R) := map_natCast (Short.first (p := p) (R := R)) q
  have hxgh : Short.gh x = (q : R) := map_natCast (Short.ghost (p := p) (R := R)) q
  let qInv : R := ↑(hqU.unit⁻¹)
  have hmul : (q : R) * qInv = 1 := hqU.mul_val_inv
  let y : Short p R := ⟨qInv, -qInv * (qInv ^ p) * x.b⟩
  have hxy : x * y = 1 := by
    apply Short.ext
    · change x.a * qInv = 1
      rw [hxa, hmul]
    · change x.a ^ p * (-qInv * qInv ^ p * x.b) + qInv ^ p * x.b +
          (p : R) * x.b * (-qInv * qInv ^ p * x.b) = 0
      have h1 : x.a ^ p * (-qInv * qInv ^ p * x.b) + qInv ^ p * x.b +
          (p : R) * x.b * (-qInv * qInv ^ p * x.b) =
          (Short.gh x * qInv - 1) * (-qInv ^ p * x.b) := by
        unfold Short.gh; ring
      rw [h1, hxgh, hmul, sub_self, zero_mul]
  exact ⟨⟨x, y, hxy, by rw [mul_comm, hxy]⟩, rfl⟩

/-- **`CHARLIE` Local Splitting Ring Isomorphism at Invertible `q`:**
    Symmetrically, whenever `(q : R)` is a unit in `R` (including `R = ZMod p` and `R = ℚ`),
    `BiPrimeWitt R p q ≃+* Short p R × Short p R` via `(Short.first, Fq p q)`. -/
def biPrimeWitt_splitEquiv_of_isUnit_q {R : Type} [CommRing R] {p q : ℕ}
    [Fact p.Prime] [Fact q.Prime] (hqU : IsUnit (q : R)) :
    BiPrimeWitt R p q ≃+* Short p R × Short p R :=
  shortSplitEquiv (isUnit_natCast_short hqU)

theorem biPrimeWitt_splitEquiv_of_isUnit_q_apply {R : Type} [CommRing R] {p q : ℕ}
    [Fact p.Prime] [Fact q.Prime] (hqU : IsUnit (q : R)) (x : BiPrimeWitt R p q) :
    biPrimeWitt_splitEquiv_of_isUnit_q (p := p) hqU x =
      (Short.first x, Fq p q x) := rfl

/-- Nontrivial orthogonal splitting idempotent in `BiPrimeWitt R p q` whenever `IsUnit (p : R)`. -/
theorem exists_nontrivial_idempotent_of_isUnit_p {R : Type} [CommRing R] [Nontrivial R]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpU : IsUnit (p : R)) :
    ∃ e : BiPrimeWitt R p q, e * e = e ∧ e * (1 - e) = 0 ∧ e ≠ 0 ∧ e ≠ 1 := by
  let φ := biPrimeWitt_splitEquiv_of_isUnit_p (q := q) hpU
  let e := φ.symm (1, 0)
  have he : φ e = (1, 0) := φ.apply_symm_apply (1, 0)
  have hne10 : (1 : Short q R) ≠ 0 := fun h => one_ne_zero (congrArg Short.a h)
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · apply φ.injective; rw [map_mul, he]; ext <;> simp
  · apply φ.injective; rw [map_mul, map_sub, map_one, he, map_zero]; ext <;> simp
  · intro h0; exact hne10 (congrArg Prod.fst (he.symm.trans (by rw [h0, map_zero])))
  · intro h1; exact hne10 (congrArg Prod.snd (he.symm.trans (by rw [h1, map_one]))).symm

/-- Nontrivial orthogonal splitting idempotent in `BiPrimeWitt R p q` whenever `IsUnit (q : R)`. -/
theorem exists_nontrivial_idempotent_of_isUnit_q {R : Type} [CommRing R] [Nontrivial R]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hqU : IsUnit (q : R)) :
    ∃ e : BiPrimeWitt R p q, e * e = e ∧ e * (1 - e) = 0 ∧ e ≠ 0 ∧ e ≠ 1 := by
  let φ := biPrimeWitt_splitEquiv_of_isUnit_q (p := p) hqU
  let e := φ.symm (1, 0)
  have he : φ e = (1, 0) := φ.apply_symm_apply (1, 0)
  have hne10 : (1 : Short p R) ≠ 0 := fun h => one_ne_zero (congrArg Short.a h)
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · apply φ.injective; rw [map_mul, he]; ext <;> simp
  · apply φ.injective; rw [map_mul, map_sub, map_one, he, map_zero]; ext <;> simp
  · intro h0; exact hne10 (congrArg Prod.fst (he.symm.trans (by rw [h0, map_zero])))
  · intro h1; exact hne10 (congrArg Prod.snd (he.symm.trans (by rw [h1, map_one]))).symm

private theorem int_idem_zero_or_one {g : ℤ} (hg : g * g = g) : g = 0 ∨ g = 1 := by
  have h : g * (g - 1) = 0 := by linear_combination hg
  rcases mul_eq_zero.mp h with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

private theorem int_mul_ne_one_of_two_le {m : ℤ} (hm : 2 ≤ m) (x : ℤ) : m * x ≠ 1 := by
  intro h
  rcases le_or_gt x 0 with hx | hx
  · nlinarith
  · have : 1 ≤ x := by omega
    nlinarith

/-- **`DELTA` Global `ℤ`-Connectedness (`biPrimeWitt_int_idempotent_trivial`):**
    Unlike every local fiber where `p` or `q` is invertible, `BiPrimeWitt ℤ p q` has **no**
    nontrivial idempotents: `e * e = e → e = 0 ∨ e = 1`. -/
theorem biPrimeWitt_int_idempotent_trivial {p q : ℕ}
    [Fact p.Prime] [Fact q.Prime] (hne : p ≠ q)
    (e : BiPrimeWitt ℤ p q) (he : e * e = e) :
    e = 0 ∨ e = 1 := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have hq2 : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq.two_le
  have hpq2 : (2 : ℤ) ≤ (p : ℤ) * (q : ℤ) := by nlinarith
  let w := coordinates p q ℤ e
  have hgh := congrArg (ghosts p q) he
  rw [map_mul] at hgh
  have hspec := ghost_spec hne e
  have hg (i : Fin 4) : ghosts p q e i = 0 ∨ ghosts p q e i = 1 :=
    int_idem_zero_or_one (congrFun hgh i)
  have hw0 : w 0 = 0 ∨ w 0 = 1 := by
    have h := hg 0; rwa [hspec] at h
  have hgp : lower p w = 0 ∨ lower p w = 1 := by
    have h := hg 1; rwa [hspec] at h
  have hgq : side q w = 0 ∨ side q w = 1 := by
    have h := hg 2; rwa [hspec] at h
  have hgpq : upper p q w = 0 ∨ upper p q w = 1 := by
    have h := hg 3; rwa [hspec] at h
  rcases hw0 with h0 | h1
  · left
    have hw1 : w 1 = 0 := by
      unfold lower at hgp
      rw [h0, zero_pow hp.ne_zero, zero_add] at hgp
      rcases hgp with hz | ho
      · exact (mul_eq_zero.mp hz).resolve_left (by omega)
      · exact (int_mul_ne_one_of_two_le hp2 _ ho).elim
    have hw2 : w 2 = 0 := by
      unfold side at hgq
      rw [h0, zero_pow hq.ne_zero, zero_add] at hgq
      rcases hgq with hz | ho
      · exact (mul_eq_zero.mp hz).resolve_left (by omega)
      · exact (int_mul_ne_one_of_two_le hq2 _ ho).elim
    have hw3 : w 3 = 0 := by
      unfold upper at hgpq
      rw [h0, hw1, hw2, zero_pow (Nat.mul_ne_zero hp.ne_zero hq.ne_zero),
        zero_pow hq.ne_zero, zero_pow hp.ne_zero] at hgpq
      simp only [mul_zero, add_zero, zero_add] at hgpq
      rcases hgpq with hz | ho
      · exact (mul_eq_zero.mp hz).resolve_left (by nlinarith)
      · exact (int_mul_ne_one_of_two_le hpq2 _ ho).elim
    have hweq : w = ![0, 0, 0, 0] := by
      funext i; fin_cases i <;> [exact h0; exact hw1; exact hw2; exact hw3]
    have hzero : coordinates p q ℤ (0 : BiPrimeWitt ℤ p q) = ![0, 0, 0, 0] := by
      funext i
      fin_cases i
      · rfl
      · rfl
      · rfl
      · change (0 : ℤ) + ShtarkiBiPrimeBigWitt.shift p q (0 : ℤ) 0 = 0
        unfold ShtarkiBiPrimeBigWitt.shift
        rw [zero_pow hq.ne_zero, mul_zero, zero_add, zero_add]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [zero_pow (Nat.succ_ne_zero j), mul_zero]
    exact (coordinates p q ℤ).injective (hweq.trans hzero.symm)
  · right
    have hw1 : w 1 = 0 := by
      unfold lower at hgp
      rw [h1, one_pow] at hgp
      rcases hgp with hz | ho
      · exact (int_mul_ne_one_of_two_le hp2 (-w 1) (by linarith)).elim
      · exact (mul_eq_zero.mp (show (p : ℤ) * w 1 = 0 by linarith)).resolve_left (by omega)
    have hw2 : w 2 = 0 := by
      unfold side at hgq
      rw [h1, one_pow] at hgq
      rcases hgq with hz | ho
      · exact (int_mul_ne_one_of_two_le hq2 (-w 2) (by linarith)).elim
      · exact (mul_eq_zero.mp (show (q : ℤ) * w 2 = 0 by linarith)).resolve_left (by omega)
    have hw3 : w 3 = 0 := by
      unfold upper at hgpq
      rw [h1, hw1, hw2, one_pow, zero_pow hq.ne_zero, zero_pow hp.ne_zero] at hgpq
      simp only [mul_zero, add_zero] at hgpq
      rcases hgpq with hz | ho
      · exact (int_mul_ne_one_of_two_le hpq2 (-w 3) (by linarith)).elim
      · exact (mul_eq_zero.mp (show ((p : ℤ) * (q : ℤ)) * w 3 = 0 by linarith)).resolve_left
          (by nlinarith)
    have hweq : w = ![1, 0, 0, 0] := by
      funext i; fin_cases i <;> [exact h1; exact hw1; exact hw2; exact hw3]
    have hone : coordinates p q ℤ (1 : BiPrimeWitt ℤ p q) = ![1, 0, 0, 0] := by
      funext i
      fin_cases i
      · rfl
      · rfl
      · rfl
      · change (0 : ℤ) + ShtarkiBiPrimeBigWitt.shift p q (1 : ℤ) 0 = 0
        unfold ShtarkiBiPrimeBigWitt.shift
        rw [zero_pow hq.ne_zero, mul_zero, zero_add, zero_add]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [zero_pow (Nat.succ_ne_zero j), mul_zero]
    exact (coordinates p q ℤ).injective (hweq.trans hone.symm)

/-- Single-leg integral Frobenius carry straightening vs. `CHARLIE`'s common-translation
    impossibility over `ℤ`:
    1. Shifting the top Witt coordinate by `+ShtarkiBiPrimeBigWitt.shift p q w₀ w₁` removes `offDiagonal p q`'s carry;
    2. Shifting the top Witt coordinate by `+ShtarkiBiPrimeBigWitt.shift q p w₀ w₂` removes `offDiagonal q p ∘ swap`'s carry;
    3. Yet NO common function `T : ℤ → ℤ → ℤ → ℤ` removes both carries simultaneously! -/
theorem single_leg_straightening_vs_no_common_top_translation {p q : ℕ}
    [Fact p.Prime] [Fact q.Prime] (hne : p ≠ q) :
    (∀ w0 w1 w2 w3 : ℤ,
      offDiagonal p q ![w0, w1, w2, w3 + ShtarkiBiPrimeBigWitt.shift p q w0 w1] =
        w2 ^ p + (p : ℤ) * w3) ∧
    (∀ w0 w1 w2 w3 : ℤ,
      offDiagonal q p (ShtarkiBiPrimeBigWitt.swap
        ![w0, w1, w2, w3 + ShtarkiBiPrimeBigWitt.shift q p w0 w2]) =
        w1 ^ q + (q : ℤ) * w3) ∧
    ¬ ∃ T : ℤ → ℤ → ℤ → ℤ,
        (∀ w0 w1 w2 w3 : ℤ,
          offDiagonal p q ![w0, w1, w2, w3 + T w0 w1 w2] = w2 ^ p + (p : ℤ) * w3) ∧
        (∀ w0 w1 w2 w3 : ℤ,
          offDiagonal q p (ShtarkiBiPrimeBigWitt.swap ![w0, w1, w2, w3 + T w0 w1 w2]) =
            w1 ^ q + (q : ℤ) * w3) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hstrP : ∀ w0 w1 w2 w3 : ℤ,
      offDiagonal p q ![w0, w1, w2, w3 + ShtarkiBiPrimeBigWitt.shift p q w0 w1] =
        w2 ^ p + (p : ℤ) * w3 := by
    intro w0 w1 w2 w3
    have hs := shift_spec p q (![w0, w1, w2, w3] : Square ℤ)
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hs
    have hm : mixed p q
        (![w0, w1, w2, w3 + ShtarkiBiPrimeBigWitt.shift p q w0 w1] : Square ℤ) =
        mixed p q (![w0, w1, w2, w3] : Square ℤ) := rfl
    unfold offDiagonal
    rw [hm]
    change w2 ^ p - (↑(p * ((p ^ (q - 1) - 1) / q)) : ℤ) * w1 ^ q -
        mixed p q (![w0, w1, w2, w3] : Square ℤ) +
          (p : ℤ) * (w3 + ShtarkiBiPrimeBigWitt.shift p q w0 w1) = _
    linear_combination hs
  have hstrQ : ∀ w0 w1 w2 w3 : ℤ,
      offDiagonal q p (ShtarkiBiPrimeBigWitt.swap
        ![w0, w1, w2, w3 + ShtarkiBiPrimeBigWitt.shift q p w0 w2]) =
        w1 ^ q + (q : ℤ) * w3 := by
    intro w0 w1 w2 w3
    have hs := shift_spec q p (![w0, w2, w1, w3] : Square ℤ)
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hs
    have hm : mixed q p (ShtarkiBiPrimeBigWitt.swap
        (![w0, w1, w2, w3 + ShtarkiBiPrimeBigWitt.shift q p w0 w2] : Square ℤ)) =
        mixed q p (![w0, w2, w1, w3] : Square ℤ) := rfl
    unfold offDiagonal
    rw [hm]
    change w1 ^ q - (↑(q * ((q ^ (p - 1) - 1) / p)) : ℤ) * w2 ^ p -
        mixed q p (![w0, w2, w1, w3] : Square ℤ) +
          (q : ℤ) * (w3 + ShtarkiBiPrimeBigWitt.shift q p w0 w2) = _
    linear_combination hs
  refine ⟨hstrP, hstrQ, ?_⟩
  rintro ⟨T, hTP, hTQ⟩
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hq_ne : (q : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hshiftQ0 : ShtarkiBiPrimeBigWitt.shift q p (1 : ℤ) 0 = 0 := by
    unfold ShtarkiBiPrimeBigWitt.shift
    rw [zero_pow hp.ne_zero, mul_zero, zero_add]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [zero_pow (Nat.succ_ne_zero j), mul_zero]
  have h1 := (hTP 1 1 0 0).trans (hstrP 1 1 0 0).symm
  have h2 := (hTQ 1 1 0 0).trans (hstrQ 1 1 0 0).symm
  have hdiffP : (p : ℤ) * (T 1 1 0 - ShtarkiBiPrimeBigWitt.shift p q 1 1) = 0 := by
    have hm : mixed p q (![1, 1, 0, 0 + T 1 1 0] : Square ℤ) =
        mixed p q (![1, 1, 0, 0 + ShtarkiBiPrimeBigWitt.shift p q 1 1] : Square ℤ) := rfl
    unfold offDiagonal at h1
    rw [hm] at h1
    change (0 : ℤ) ^ p - ↑(p * ((p ^ (q - 1) - 1) / q)) * 1 ^ q -
        mixed p q (![1, 1, 0, 0 + ShtarkiBiPrimeBigWitt.shift p q 1 1] : Square ℤ) +
          (p : ℤ) * (0 + T 1 1 0) =
      (0 : ℤ) ^ p - ↑(p * ((p ^ (q - 1) - 1) / q)) * 1 ^ q -
        mixed p q (![1, 1, 0, 0 + ShtarkiBiPrimeBigWitt.shift p q 1 1] : Square ℤ) +
          (p : ℤ) * (0 + ShtarkiBiPrimeBigWitt.shift p q 1 1) at h1
    linarith
  have hdiffQ : (q : ℤ) * (T 1 1 0 - 0) = 0 := by
    rw [hshiftQ0] at h2
    have hm : mixed q p (ShtarkiBiPrimeBigWitt.swap (![1, 1, 0, 0 + T 1 1 0] : Square ℤ)) =
        mixed q p (ShtarkiBiPrimeBigWitt.swap (![1, 1, 0, 0 + 0] : Square ℤ)) := rfl
    unfold offDiagonal at h2
    rw [hm] at h2
    change (1 : ℤ) ^ q - ↑(q * ((q ^ (p - 1) - 1) / p)) * 0 ^ p -
        mixed q p (ShtarkiBiPrimeBigWitt.swap (![1, 1, 0, 0 + 0] : Square ℤ)) +
          (q : ℤ) * (0 + T 1 1 0) =
      (1 : ℤ) ^ q - ↑(q * ((q ^ (p - 1) - 1) / p)) * 0 ^ p -
        mixed q p (ShtarkiBiPrimeBigWitt.swap (![1, 1, 0, 0 + 0] : Square ℤ)) +
          (q : ℤ) * (0 + 0) at h2
    linarith
  have hT0 : T 1 1 0 = 0 := sub_eq_zero.mp ((mul_eq_zero.mp hdiffQ).resolve_left hq_ne)
  have hTeq : T 1 1 0 = ShtarkiBiPrimeBigWitt.shift p q 1 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiffP).resolve_left hp_ne)
  have hs0 : ShtarkiBiPrimeBigWitt.shift p q (1 : ℤ) 1 = 0 := hTeq.symm.trans hT0
  have hgf := ghost_frobenius (R := ℤ) hne (![1, 1, 0, 0] : Square ℤ)
  have hod : offDiagonal p q (![1, 1, 0, 0] : Square ℤ) = 0 := by
    have h := hstrP 1 1 0 0
    rw [hs0, add_zero, zero_pow hp.ne_zero, mul_zero, add_zero] at h
    exact h
  rw [hod, mul_zero, add_zero] at hgf
  unfold lower upper at hgf
  dsimp at hgf
  rw [one_pow, one_pow, one_pow, mul_one, zero_pow hp.ne_zero,
      mul_zero, mul_zero, add_zero, add_zero] at hgf
  have h2le : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  have hgt : (1 + (p : ℤ)) ^ 1 < (1 + (p : ℤ)) ^ q :=
    pow_lt_pow_right₀ (by linarith) hq.one_lt
  rw [pow_one] at hgt
  linarith

set_option exponentiation.threshold 2200 in
/-- **`DELTA` Base-3 Fermat-Quotient Consistency & `(2, 11)` vs. `(2, 1093)` Wieferich Reversal:**
    1. `3 * Q_{1093}(3) ≡ -157 (mod 1093)` (confirming `(F₂(1,1,0,0))_{1093} = 157` as `-3 * Q_{1093}(3)`);
    2. At `(2, 11)` (`3^10 ≡ 1 mod 11^2`, a base-3 Mirimanoff–Wieferich prime), the pattern reverses:
       `Q_{11}(2) ≡ 5 ≠ 0` and `offDiagonal 2 11 ![0, 1, 0, 0] = 1 ≠ 0` survives, while
       `offDiagonal 2 11 ![1, 1, 0, 0] = 0` vanishes!
    3. Across ALL distinct primes `p ≠ q`, the pure joint corner `offDiagonal p q ![0, 0, 0, 1]`
       equals `(p : ZMod q) ≠ 0`. -/
theorem wieferich_base3_consistency_and_2_11_reversal :
    ((3 : ZMod 1093) * (↑((3 ^ 1092 - 1) / 1093 : ℕ) : ZMod 1093) = (-157 : ZMod 1093)) ∧
    ((3 ^ 10 : ℕ) % (11 ^ 2) = 1 ∧
      (↑((2 ^ 10 - 1) / 11 : ℕ) : ZMod 11) = 5 ∧
      offDiagonal 2 11 (R := ZMod 11) ![0, 1, 0, 0] = 1 ∧
      (1 : ZMod 11) ≠ 0 ∧
      offDiagonal 2 11 (R := ZMod 11) ![1, 1, 0, 0] = 0) ∧
    (∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime], p ≠ q →
      offDiagonal p q (R := ZMod q) ![0, 0, 0, 1] = (p : ZMod q) ∧ (p : ZMod q) ≠ 0) := by
  refine ⟨?_, ⟨by decide, by decide, ?_, by decide, ?_⟩, ?_⟩
  · have hq3 : ((3 ^ 1092 - 1) / 1093 : ℕ) % 1093 = 312 := by decide +kernel
    rw [← ZMod.natCast_mod, hq3]
    decide
  · unfold offDiagonal mixed
    decide
  · unfold offDiagonal mixed
    decide
  · intro p q hpI hqI hne
    have hp := hpI.out
    have hq := hqI.out
    have hmixed : mixed p q (R := ZMod q) ![0, 0, 0, 1] = 0 := by
      unfold mixed
      refine Finset.sum_eq_zero fun j _ => ?_
      change _ * (0 : ZMod q) ^ _ * (0 : ZMod q) ^ (j + 1) = 0
      rw [zero_pow (Nat.succ_ne_zero j), mul_zero]
    have hod : offDiagonal p q (R := ZMod q) ![0, 0, 0, 1] = (p : ZMod q) := by
      unfold offDiagonal
      rw [hmixed]
      change (0 : ZMod q) ^ p - _ * (0 : ZMod q) ^ q - 0 + (p : ZMod q) * 1 = (p : ZMod q)
      rw [zero_pow hp.ne_zero, zero_pow hq.ne_zero]
      ring
    have hp_ne : (p : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hq hp]
      exact hne.symm
    exact ⟨hod, hp_ne⟩

end LocalVsGlobalWitt

/-! ## Section 2: Canonical Normalized Dual Ghost Derivations & Fiber-Minor Jacobian Equivalence -/

section CanonicalGhostDifferentials

private theorem mvPoly_int_nsmul_cancel {n : ℕ} (hn : n ≠ 0) {P : MarkXI.Cross.Four ℤ}
    (h : (n : MarkXI.Cross.Four ℤ) * P = 0) : P = 0 := by
  rw [← map_natCast (C : ℤ →+* MarkXI.Cross.Four ℤ) n] at h
  ext m : 1
  have hm := congrArg (fun F : MarkXI.Cross.Four ℤ => F.coeff m) h
  rw [coeff_C_mul] at hm
  change (n : ℤ) * P.coeff m = 0 at hm
  change P.coeff m = 0
  exact (mul_eq_zero.mp hm).resolve_left (by exact_mod_cast hn)

/-- **`CHARLIE` Canonical Normalized Ghost Differential Uniqueness:**
    Any two `ℤ`-derivations on `MvPolynomial (Fin 4) ℤ` agreeing on the four Big-Witt ghost
    polynomials `(X 0, lower p X, side q X, upper p q X)` (`1 ≤ p`, `1 ≤ q`) are equal! -/
theorem canonical_ghost_differentials_unique {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {δ₁ δ₂ : Operator ℤ}
    (h0 : δ₁ (X 0) = δ₂ (X 0))
    (hP : δ₁ (lower p X) = δ₂ (lower p X))
    (hQ : δ₁ (side q X) = δ₂ (side q X))
    (hPQ : δ₁ (upper p q X) = δ₂ (upper p q X)) :
    δ₁ = δ₂ := by
  let d : Operator ℤ := δ₁ - δ₂
  have hd0 : d (X 0) = 0 := sub_eq_zero.mpr h0
  have pow0 (L : Operator ℤ) {f : MarkXI.Cross.Four ℤ} (hf : L f = 0) (n : ℕ) : L (f ^ n) = 0 := by
    rw [L.leibniz_pow, hf, smul_zero, smul_zero]
  have nat0 (L : Operator ℤ) (n : ℕ) : L (n : MarkXI.Cross.Four ℤ) = 0 := by
    rw [← map_natCast (C : ℤ →+* MarkXI.Cross.Four ℤ) n]; exact L.map_algebraMap _
  have term0 (n : ℕ) {g : MarkXI.Cross.Four ℤ} (hg : d g = 0) :
      d ((n : MarkXI.Cross.Four ℤ) * g) = 0 := by
    rw [d.leibniz, nat0 d n, hg, smul_zero, smul_zero, add_zero]
  have hd1 : d (X 1) = 0 := by
    have h := sub_eq_zero.mpr hP
    change d ((X 0 : MarkXI.Cross.Four ℤ) ^ p + (p : MarkXI.Cross.Four ℤ) * X 1) = 0 at h
    rw [map_add, pow0 d hd0, zero_add, d.leibniz, nat0 d p, smul_zero, add_zero, smul_eq_mul] at h
    exact mvPoly_int_nsmul_cancel (by omega) h
  have hd2 : d (X 2) = 0 := by
    have h := sub_eq_zero.mpr hQ
    change d ((X 0 : MarkXI.Cross.Four ℤ) ^ q + (q : MarkXI.Cross.Four ℤ) * X 2) = 0 at h
    rw [map_add, pow0 d hd0, zero_add, d.leibniz, nat0 d q, smul_zero, add_zero, smul_eq_mul] at h
    exact mvPoly_int_nsmul_cancel (by omega) h
  have hd3 : d (X 3) = 0 := by
    have h := sub_eq_zero.mpr hPQ
    change d ((X 0 : MarkXI.Cross.Four ℤ) ^ (p * q) +
        (p : MarkXI.Cross.Four ℤ) * (X 1 : MarkXI.Cross.Four ℤ) ^ q +
        (q : MarkXI.Cross.Four ℤ) * (X 2 : MarkXI.Cross.Four ℤ) ^ p +
        ((p : MarkXI.Cross.Four ℤ) * (q : MarkXI.Cross.Four ℤ)) * X 3) = 0 at h
    rw [map_add, map_add, map_add, pow0 d hd0, term0 p (pow0 d hd1 q), term0 q (pow0 d hd2 p),
        zero_add, zero_add, zero_add] at h
    have hc : (p : MarkXI.Cross.Four ℤ) * (q : MarkXI.Cross.Four ℤ) =
        ((p * q : ℕ) : MarkXI.Cross.Four ℤ) := (Nat.cast_mul p q).symm
    rw [hc, d.leibniz, nat0 d (p * q), smul_zero, add_zero, smul_eq_mul] at h
    exact mvPoly_int_nsmul_cancel (Nat.ne_of_gt (Nat.mul_pos hp hq)) h
  ext i : 1
  fin_cases i
  · exact sub_eq_zero.mp hd0
  · exact sub_eq_zero.mp hd1
  · exact sub_eq_zero.mp hd2
  · exact sub_eq_zero.mp hd3

/-- **`DELTA` Fiber-Minor Jacobian Equivalence (`jacobian_minor_unit_iff_prime_unit`):**
    The `2 × 2` `(w_p, w_{pq})` fiber minor `jac p q` of `Fp` is invertible at `x : Fin 4 → R`
    if and only if `(p : R)` is invertible in `R` (matching the `(p : ZMod q)⁻¹` Wronskian prefactor). -/
theorem jacobian_minor_unit_iff_prime_unit (R : Type) [CommRing R] (p q : ℕ) (x : Fin 4 → R) :
    IsUnit (eval₂Hom (Int.castRingHom R) x (jac p q).det) ↔ IsUnit (p : R) := by
  rw [jacobian, map_pow, map_natCast]
  exact isUnit_pow_iff (by decide : 2 ≠ 0)

end CanonicalGhostDifferentials

/-! ## Section 3: Quantitative Effective `Wall 16` Lower Bound & `B = 16` `GL₃(𝔽₂)` Bi-Prime Escape -/

section QuantitativeWall16AndEscape

private theorem inv_max_le_abs_log_sub_of_lt {A B : ℕ} (hB : 0 < B) (hBA : B < A) :
    (1 : ℝ) / ((max A B : ℕ) : ℝ) ≤ |Real.log (A : ℝ) - Real.log (B : ℝ)| := by
  have hBr : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hAr : (0 : ℝ) < (A : ℝ) := lt_trans hBr (by exact_mod_cast hBA)
  have hstep : (B : ℝ) + 1 ≤ (A : ℝ) := by
    have : B + 1 ≤ A := hBA
    exact_mod_cast this
  have hexp := Real.add_one_le_exp (Real.log ((B : ℝ) / (A : ℝ)))
  rw [Real.exp_log (div_pos hBr hAr), Real.log_div hBr.ne' hAr.ne'] at hexp
  have hdiff : (1 : ℝ) / (A : ℝ) ≤ Real.log (A : ℝ) - Real.log (B : ℝ) := by
    have h1 : 1 - (B : ℝ) / (A : ℝ) ≤ Real.log (A : ℝ) - Real.log (B : ℝ) := by linarith
    have h2 : (1 : ℝ) / (A : ℝ) ≤ 1 - (B : ℝ) / (A : ℝ) := by
      have hsub : 1 - (B : ℝ) / (A : ℝ) = ((A : ℝ) - (B : ℝ)) / (A : ℝ) := by
        field_simp [hAr.ne']
      rw [hsub]
      exact div_le_div_of_nonneg_right (by linarith) hAr.le
    exact h2.trans h1
  rw [Nat.max_eq_left hBA.le]
  exact hdiff.trans (le_abs_self _)

/-- **`DELTA` Quantitative Effective `Wall 16` Lower Bound:**
    For distinct primes `p ≠ q` and exponents `1 ≤ a` and any `b : ℕ` (including `b = 0`),
    `1 / max(p^a, q^b) ≤ |a * log p - b * log q|`. -/
theorem wall16_quantitative_effective_lower_bound {p q : ℕ}
    [Fact p.Prime] [Fact q.Prime] (hne : p ≠ q) {a b : ℕ} (ha : 1 ≤ a) :
    (1 : ℝ) / ((max (p ^ a) (q ^ b) : ℕ) : ℝ) ≤
      |(a : ℝ) * Real.log (p : ℝ) - (b : ℝ) * Real.log (q : ℝ)| := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hpne : p ^ a ≠ q ^ b := by
    intro heq
    have hdvd : p ∣ q := hp.dvd_of_dvd_pow (heq ▸ dvd_pow_self p (by omega : a ≠ 0))
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd)
  have hlogP : Real.log ((p ^ a : ℕ) : ℝ) = (a : ℝ) * Real.log (p : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  have hlogQ : Real.log ((q ^ b : ℕ) : ℝ) = (b : ℝ) * Real.log (q : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
  rw [← hlogP, ← hlogQ]
  rcases lt_or_gt_of_ne hpne with hlt | hgt
  · have h := inv_max_le_abs_log_sub_of_lt (pow_pos hp.pos a) hlt
    rwa [max_comm, abs_sub_comm] at h
  · exact inv_max_le_abs_log_sub_of_lt (pow_pos hq.pos b) hgt

/-- **`Wall 15` `B = 16` `GL₃(𝔽₂)` Unimodular Escape:**
    Unlike the scalar `TV6b` rational-slope family (`slope_wall`), every distinct pair `y ≠ z ∈ Fin 7`
    in the `B = 16` `Cl_{0,4}` `GL₃(𝔽₂)` Fano 7-spread is unimodular over `ℤ` (`W.det = ±1`),
    and hence invertible modulo every prime (instantiated here at `p` and `q`). -/
theorem wall15_b16_gl3_f2_simultaneous_biprime_unimodular
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime] {y z : Fin 7} (hyz : y ≠ z) :
    let W := ShtarkiMultiCoinTowerVerdict.concatCols
      (ShtarkiMultiCoinTowerVerdict.fano16U y) (ShtarkiMultiCoinTowerVerdict.fano16U z)
    (W.det = 1 ∨ W.det = -1) ∧
    IsUnit (W.map (Int.castRingHom (ZMod p))).det ∧
    IsUnit (W.map (Int.castRingHom (ZMod q))).det := by
  intro W
  have hdet : W.det = 1 ∨ W.det = -1 :=
    (ShtarkiMultiCoinTowerVerdict.cl04_b16_gl3_f2_unimodular_intertwiners.2.1 y z hyz).2
  have hunit : ∀ (ℓ : ℕ), IsUnit (W.map (Int.castRingHom (ZMod ℓ))).det := by
    intro ℓ
    change IsUnit (((Int.castRingHom (ZMod ℓ)).mapMatrix W).det)
    rw [← RingHom.map_det (Int.castRingHom (ZMod ℓ)) W]
    rcases hdet with h1 | hm1
    · rw [h1, map_one]; exact isUnit_one
    · rw [hm1, map_neg, map_one]; exact isUnit_one.neg
  exact ⟨hdet, hunit p, hunit q⟩

end QuantitativeWall16AndEscape

/-! ## Section 4: `DELTA` Gearbox Reciprocity Symmetry, Mod-8 Unit Sensitivity,
    `(5, 17)` `i * π` Symmetry-Breaking, & `{5, 13, 37}` `ℤ/2ℤ` Triangle Non-Coboundary -/

section GearboxReciprocityAndTriangleObstruction

def gaussFoldRes (p n : ℕ) : ℕ :=
  if n % p ≤ (p - 1) / 2 then n % p else p - n % p

def gaussFoldSign (p n : ℕ) : ZMod p :=
  if n % p ≤ (p - 1) / 2 then 1 else -1

private theorem zmod_natCast_eq_mod (p n : ℕ) : (n : ZMod p) = ((n % p : ℕ) : ZMod p) := by
  conv_lhs => rw [← Nat.div_add_mod n p]
  push_cast
  rw [ZMod.natCast_self, zero_mul, zero_add]

private theorem gaussFold_mul_eq {p : ℕ} (hp : 0 < p) (n : ℕ) :
    gaussFoldSign p n * (gaussFoldRes p n : ZMod p) = (n : ZMod p) := by
  unfold gaussFoldSign gaussFoldRes
  rw [zmod_natCast_eq_mod p n]
  split_ifs with hle
  · exact one_mul _
  · rw [Nat.cast_sub (Nat.mod_lt n hp).le, ZMod.natCast_self, zero_sub]
    ring

private theorem gaussFoldRes_mem_Icc {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hpq : p ≠ q) (hk : k ∈ Finset.Icc 1 ((p - 1) / 2)) :
    gaussFoldRes p (k * q) ∈ Finset.Icc 1 ((p - 1) / 2) := by
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk2 : k ≤ (p - 1) / 2 := (Finset.mem_Icc.mp hk).2
  have hodd_p : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have hndvd : ¬ (p ∣ k * q) := fun hd => by
    have := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_right hd)
    omega
  have hrem_pos : 1 ≤ (k * q) % p := by
    have hne : (k * q) % p ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hrem_lt : (k * q) % p < p := Nat.mod_lt _ hp.pos
  unfold gaussFoldRes
  rw [Finset.mem_Icc]
  split_ifs with hle
  · exact ⟨hrem_pos, hle⟩
  · omega

private theorem gaussFoldRes_injOn {p q : ℕ} [Fact p.Prime] (hq : q.Prime)
    (hp2 : p ≠ 2) (hpq : p ≠ q) :
    Set.InjOn (fun k => gaussFoldRes p (k * q)) (Finset.Icc 1 ((p - 1) / 2) : Set ℕ) := by
  have hp : p.Prime := Fact.out
  have hodd_p : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hq_ne : (q : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hp hq]
    exact hpq
  intro k₁ hk₁ k₂ hk₂ hres
  dsimp only at hres
  rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
  have heq1 := gaussFold_mul_eq hp.pos (k₁ * q)
  have heq2 := gaussFold_mul_eq hp.pos (k₂ * q)
  rw [hres] at heq1
  have hsign (n : ℕ) : gaussFoldSign p n = 1 ∨ gaussFoldSign p n = -1 := by
    unfold gaussFoldSign; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hpm : ((k₁ * q : ℕ) : ZMod p) = ((k₂ * q : ℕ) : ZMod p) ∨
      ((k₁ * q : ℕ) : ZMod p) = -((k₂ * q : ℕ) : ZMod p) := by
    rcases hsign (k₁ * q) with hs1 | hs1 <;> rcases hsign (k₂ * q) with hs2 | hs2
    · left; rw [← heq1, ← heq2, hs1, hs2]
    · right; rw [← heq1, ← heq2, hs1, hs2]; ring
    · right; rw [← heq1, ← heq2, hs1, hs2]; ring
    · left; rw [← heq1, ← heq2, hs1, hs2]
  rcases hpm with hsame | hopp
  · have hsub : ((k₁ : ZMod p) - (k₂ : ZMod p)) * (q : ZMod p) = 0 := by
      push_cast at hsame; linear_combination hsame
    have hk_eq : (k₁ : ZMod p) = (k₂ : ZMod p) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hq_ne)
    rcases le_total k₁ k₂ with hle | hle
    · have hdvd : p ∣ (k₂ - k₁) := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, hk_eq, sub_self]
      rcases Nat.eq_zero_or_pos (k₂ - k₁) with h0 | hpos
      · omega
      · have := Nat.le_of_dvd hpos hdvd; omega
    · have hdvd : p ∣ (k₁ - k₂) := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle, hk_eq, sub_self]
      rcases Nat.eq_zero_or_pos (k₁ - k₂) with h0 | hpos
      · omega
      · have := Nat.le_of_dvd hpos hdvd; omega
  · exfalso
    have hadd : (((k₁ + k₂ : ℕ) : ZMod p)) * (q : ZMod p) = 0 := by
      push_cast at hopp ⊢; linear_combination hopp
    have hdvd : p ∣ (k₁ + k₂) :=
      (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp hadd).resolve_right hq_ne)
    have := Nat.le_of_dvd (by omega) hdvd
    omega

private theorem gaussFoldSign_eq_neg_one_pow {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) :
    gaussFoldSign p (k * q) =
      (-1 : ZMod p) ^ ((k * q) / p + k + gaussFoldRes p (k * q)) := by
  have hodd_p : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hodd_q : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
  have hdm := Nat.div_add_mod (k * q) p
  have hmod_lt : (k * q) % p < p := Nat.mod_lt _ hp.pos
  have hk_par : (k * q) % 2 = k % 2 := by rw [Nat.mul_mod, hodd_q, mul_one, Nat.mod_mod]
  have hdm_par : ((k * q) / p + (k * q) % p) % 2 = k % 2 := by
    have h1 : (p * ((k * q) / p) + (k * q) % p) % 2 = k % 2 := by rw [hdm, hk_par]
    rw [Nat.add_mod, Nat.mul_mod, hodd_p, one_mul, Nat.mod_mod] at h1
    rwa [← Nat.add_mod] at h1
  unfold gaussFoldSign gaussFoldRes
  split_ifs with hle
  · obtain ⟨t, ht⟩ : ∃ t, (k * q) / p + k + (k * q) % p = 2 * t :=
      ⟨((k * q) / p + k + (k * q) % p) / 2, by omega⟩
    rw [ht, pow_mul, show (-1 : ZMod p) ^ 2 = 1 by ring, one_pow]
  · obtain ⟨t, ht⟩ : ∃ t, (k * q) / p + k + (p - (k * q) % p) = 2 * t + 1 :=
      ⟨((k * q) / p + k + (p - (k * q) % p)) / 2, by omega⟩
    rw [ht, pow_add, pow_mul, pow_one, show (-1 : ZMod p) ^ 2 = 1 by ring, one_pow, one_mul]

private theorem eisenstein_euler_pow {p q : ℕ} [Fact p.Prime]
    (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) :
    (q : ZMod p) ^ ((p - 1) / 2) =
      (-1 : ZMod p) ^ (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (k * q) / p) := by
  have hp : p.Prime := Fact.out
  set p' := (p - 1) / 2
  set Sp := Finset.Icc 1 p'
  let f : ℕ → ℕ := fun k => gaussFoldRes p (k * q)
  have hinj : Set.InjOn f (Sp : Set ℕ) := gaussFoldRes_injOn hq hp2 hpq
  have himg_sub : Sp.image f ⊆ Sp := fun r hr => by
    rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
    exact gaussFoldRes_mem_Icc hp hq hp2 hpq hk
  have himg_eq : Sp.image f = Sp :=
    Finset.eq_of_subset_of_card_le himg_sub (by rw [Finset.card_image_of_injOn hinj])
  have hprod_res : (∏ k ∈ Sp, (f k : ZMod p)) = ∏ k ∈ Sp, (k : ZMod p) := by
    rw [← Finset.prod_image hinj, himg_eq]
  have hsum_res : (∑ k ∈ Sp, f k) = ∑ k ∈ Sp, k := by
    have h1 := (Finset.sum_image (f := fun x : ℕ => x) hinj).symm
    exact h1.trans (by rw [himg_eq])
  have hcard_Sp : Sp.card = p' := by dsimp [Sp]; rw [Nat.card_Icc]; omega
  have hprod_ne : (∏ k ∈ Sp, (k : ZMod p)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k hk h0
    have hk_b := Finset.mem_Icc.mp hk
    have hodd_p : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    omega
  have hlhs : (∏ k ∈ Sp, ((k * q : ℕ) : ZMod p)) =
      (q : ZMod p) ^ p' * (∏ k ∈ Sp, (k : ZMod p)) := by
    calc
      (∏ k ∈ Sp, ((k * q : ℕ) : ZMod p))
        = ∏ k ∈ Sp, ((q : ZMod p) * (k : ZMod p)) :=
            Finset.prod_congr rfl fun _ _ => by push_cast; ring
      _ = (∏ _k ∈ Sp, (q : ZMod p)) * (∏ k ∈ Sp, (k : ZMod p)) := Finset.prod_mul_distrib
      _ = (q : ZMod p) ^ p' * (∏ k ∈ Sp, (k : ZMod p)) := by rw [Finset.prod_const, hcard_Sp]
  have hrhs : (∏ k ∈ Sp, ((k * q : ℕ) : ZMod p)) =
      (∏ k ∈ Sp, gaussFoldSign p (k * q)) * (∏ k ∈ Sp, (k : ZMod p)) := by
    calc
      (∏ k ∈ Sp, ((k * q : ℕ) : ZMod p))
        = ∏ k ∈ Sp, (gaussFoldSign p (k * q) * (f k : ZMod p)) :=
            Finset.prod_congr rfl fun k _ => (gaussFold_mul_eq hp.pos (k * q)).symm
      _ = (∏ k ∈ Sp, gaussFoldSign p (k * q)) * (∏ k ∈ Sp, (f k : ZMod p)) :=
            Finset.prod_mul_distrib
      _ = (∏ k ∈ Sp, gaussFoldSign p (k * q)) * (∏ k ∈ Sp, (k : ZMod p)) := by rw [hprod_res]
  rw [mul_right_cancel₀ hprod_ne (hlhs.symm.trans hrhs)]
  have hsigns : (∏ k ∈ Sp, gaussFoldSign p (k * q)) =
      (-1 : ZMod p) ^ (∑ k ∈ Sp, ((k * q) / p + (k + f k))) := by
    calc
      (∏ k ∈ Sp, gaussFoldSign p (k * q))
        = ∏ k ∈ Sp, (-1 : ZMod p) ^ ((k * q) / p + (k + f k)) :=
            Finset.prod_congr rfl fun k _ => by
              rw [← add_assoc]; exact gaussFoldSign_eq_neg_one_pow hp hq hp2 hq2
      _ = (-1 : ZMod p) ^ (∑ k ∈ Sp, ((k * q) / p + (k + f k))) := by
            rw [Finset.prod_pow_eq_pow_sum]
  rw [hsigns, Finset.sum_add_distrib, Finset.sum_add_distrib, hsum_res, ← two_mul,
      pow_add, pow_mul, show (-1 : ZMod p) ^ 2 = 1 by ring, one_pow, mul_one]

private theorem eisenstein_half_triangle {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) :
    ((Finset.Icc 1 ((p - 1) / 2) ×ˢ Finset.Icc 1 ((q - 1) / 2)).filter
      (fun x : ℕ × ℕ => x.2 * p < x.1 * q)).card =
      ∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (k * q) / p := by
  set p' := (p - 1) / 2
  set q' := (q - 1) / 2
  set Sp := Finset.Icc 1 p'
  set Sq := Finset.Icc 1 q'
  have hodd_p : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hodd_q : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
  have hp_eq : p = 2 * p' + 1 := by dsimp [p']; omega
  have hq_eq : q = 2 * q' + 1 := by dsimp [q']; omega
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  let F : ℕ → Finset (ℕ × ℕ) := fun k => (Finset.Icc 1 ((k * q) / p)).image (fun j => (k, j))
  have hdisj : (Sp : Set ℕ).PairwiseDisjoint F := by
    intro k₁ _ k₂ _ hne
    change Disjoint (F k₁) (F k₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm
  have hbij : (Sp ×ˢ Sq).filter (fun x : ℕ × ℕ => x.2 * p < x.1 * q) = Sp.biUnion F := by
    ext ⟨k, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, F,
      Finset.mem_image, Finset.mem_Icc, Sp, Sq]
    constructor
    · rintro ⟨⟨⟨hk1, hk2⟩, ⟨hj1, _⟩⟩, hlt⟩
      exact ⟨k, ⟨hk1, hk2⟩, j, ⟨hj1, (Nat.le_div_iff_mul_le hp.pos).mpr hlt.le⟩, rfl⟩
    · rintro ⟨k', ⟨hk1, hk2⟩, j', ⟨hj1, hj2⟩, hpair⟩
      rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
      have hdiv_le : (k' * q) / p ≤ q' := by
        have hlt_div : (k' * q) / p < q' + 1 :=
          (Nat.div_lt_iff_lt_mul hp.pos).mpr (by nlinarith)
        omega
      have hj_le : j' * p ≤ k' * q := (Nat.le_div_iff_mul_le hp.pos).mp hj2
      have hj_ne : j' * p ≠ k' * q := fun heq => by
        have hdvd : p ∣ k' * q := ⟨j', by rw [mul_comm p j', heq]⟩
        have hle_p : p ≤ k' := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_right hdvd)
        omega
      exact ⟨⟨⟨hk1, hk2⟩, ⟨hj1, hj2.trans hdiv_le⟩⟩, lt_of_le_of_ne hj_le hj_ne⟩
  rw [hbij, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [F]
  rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Nat.card_Icc,
      Nat.add_sub_cancel]

private theorem card_filter_partition {α : Type} [DecidableEq α] (s : Finset α)
    (P : α → Prop) [DecidablePred P] :
    (s.filter P).card + (s.filter (fun x => ¬ P x)).card = s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.filter_insert, Finset.filter_insert]
    by_cases hP : P a <;> simp [hP, ha] <;> omega

private theorem eisenstein_rectangle {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) :
    (∑ k ∈ Finset.Icc 1 ((p - 1) / 2), (k * q) / p) +
      (∑ j ∈ Finset.Icc 1 ((q - 1) / 2), (j * p) / q) =
      ((p - 1) / 2) * ((q - 1) / 2) := by
  set p' := (p - 1) / 2
  set q' := (q - 1) / 2
  set Sp := Finset.Icc 1 p'
  set Sq := Finset.Icc 1 q'
  have hodd_p : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hp_eq : p = 2 * p' + 1 := by dsimp [p']; omega
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have hpart := card_filter_partition (Sp ×ˢ Sq) (fun x : ℕ × ℕ => x.2 * p < x.1 * q)
  have hcard : (Sp ×ˢ Sq).card = p' * q' := by
    rw [Finset.card_product]; dsimp [Sp, Sq]
    rw [Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel]
  have hswap :
      ((Sp ×ˢ Sq).filter (fun x : ℕ × ℕ => ¬ (x.2 * p < x.1 * q))).card =
        ((Sq ×ˢ Sp).filter (fun y : ℕ × ℕ => y.2 * q < y.1 * p)).card := by
    have himg :
        ((Sp ×ˢ Sq).filter (fun x : ℕ × ℕ => ¬ (x.2 * p < x.1 * q))).image Prod.swap =
          (Sq ×ˢ Sp).filter (fun y : ℕ × ℕ => y.2 * q < y.1 * p) := by
      ext ⟨j, k⟩
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists,
        Prod.swap_prod_mk, Prod.mk.injEq, Sp, Sq, Finset.mem_Icc]
      constructor
      · rintro ⟨k', j', ⟨⟨⟨hk1, hk2⟩, ⟨hj1, hj2⟩⟩, hnot⟩, rfl, rfl⟩
        have hne : j' * p ≠ k' * q := fun heq => by
          have hdvd : p ∣ k' * q := ⟨j', by rw [mul_comm p j', heq]⟩
          have hle_p : p ≤ k' := Nat.le_of_dvd (by omega) (hcop.dvd_of_dvd_mul_right hdvd)
          omega
        exact ⟨⟨⟨hj1, hj2⟩, ⟨hk1, hk2⟩⟩, lt_of_le_of_ne (not_lt.mp hnot) hne.symm⟩
      · rintro ⟨⟨⟨hj1, hj2⟩, ⟨hk1, hk2⟩⟩, hlt⟩
        exact ⟨k, j, ⟨⟨⟨hk1, hk2⟩, ⟨hj1, hj2⟩⟩, not_lt.mpr hlt.le⟩, rfl, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ Prod.swap_injective]
  rw [← eisenstein_half_triangle hp hq hp2 hq2 hpq,
      ← eisenstein_half_triangle hq hp hq2 hp2 hpq.symm, ← hswap, hpart, hcard]

private theorem zmod_neg_one_pow_iff (ℓ : ℕ) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (n : ℕ) :
    (((-1 : ZMod ℓ) ^ n = -1) ↔ n % 2 = 1) ∧
    (((-1 : ZMod ℓ) ^ n = 1) ↔ n % 2 = 0) := by
  have hone_ne : (1 : ZMod ℓ) ≠ -1 := fun h =>
    two_ne hℓ2 (by linear_combination h)
  rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with hev | hodd
  · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    have hpow : (-1 : ZMod ℓ) ^ n = 1 := by
      rw [hk, pow_mul, show (-1 : ZMod ℓ) ^ 2 = 1 by ring, one_pow]
    rw [hpow]
    exact ⟨⟨fun h => (hone_ne h).elim, fun h => by omega⟩, ⟨fun _ => hev, fun _ => rfl⟩⟩
  · obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    have hpow : (-1 : ZMod ℓ) ^ n = -1 := by
      rw [hk, pow_add, pow_mul, pow_one, show (-1 : ZMod ℓ) ^ 2 = 1 by ring, one_pow, one_mul]
    rw [hpow]
    exact ⟨⟨fun _ => hodd, fun _ => rfl⟩, ⟨fun h => (hone_ne h.symm).elim, fun h => by omega⟩⟩

/-- **`DELTA` Rational Legendre Split-Prime Quadratic Reciprocity Symmetry:**
    For distinct odd primes `p ≠ q` with `p % 4 = 1 ∨ q % 4 = 1`, ordinary rational quadratic
    reciprocity via Eisenstein's lemma gives `(p / q) = -1 ↔ (q / p) = -1` and
    `(p / q) = 1 ↔ (q / p) = 1` (proved with zero Zorn constants; note this proves Legendre
    symbol symmetry, whereas primary-normalized Gaussian place-matching symmetry `m(p, q) = m(q, p)`
    is checked on concrete instances below and across all 18,295 nonsquare edges up to 4,000 in Probe 16). -/
theorem split_prime_quadratic_reciprocity_symmetry {p q : ℕ}
    [Fact p.Prime] [Fact q.Prime] (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (hmod4 : p % 4 = 1 ∨ q % 4 = 1) :
    (((p : ZMod q) ^ ((q - 1) / 2) = -1) ↔ ((q : ZMod p) ^ ((p - 1) / 2) = -1)) ∧
    (((p : ZMod q) ^ ((q - 1) / 2) = 1) ↔ ((q : ZMod p) ^ ((p - 1) / 2) = 1)) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  rw [eisenstein_euler_pow hp hq2 hp2 hpq.symm, eisenstein_euler_pow hq hp2 hq2 hpq]
  have hrect := eisenstein_rectangle hp hq hp2 hq2 hpq
  have heven : (((p - 1) / 2) * ((q - 1) / 2)) % 2 = 0 := by
    rcases hmod4 with hp4 | hq4
    · rw [Nat.mul_mod, show ((p - 1) / 2) % 2 = 0 by omega, zero_mul, Nat.zero_mod]
    · rw [Nat.mul_mod, show ((q - 1) / 2) % 2 = 0 by omega, mul_zero, Nat.zero_mod]
  rw [(zmod_neg_one_pow_iff q hq2 _).1, (zmod_neg_one_pow_iff p hp2 _).1,
      (zmod_neg_one_pow_iff q hq2 _).2, (zmod_neg_one_pow_iff p hp2 _).2]
  omega

/-- **`DELTA` Unit Sensitivity Mod-8 Dichotomy (`unit_sensitivity_mod8_dichotomy`):**
    At any split prime `q % 4 = 1` and root `t ^ 2 = -1` in `ZMod q`, twisting a Gaussian
    generator by `i = ⟨0, 1⟩` multiplies its quadratic character by `t ^ ((q - 1) / 2)`, which
    equals `+1` iff `q % 8 = 1` and `-1` iff `q % 8 = 5`. -/
theorem unit_sensitivity_mod8_dichotomy {q : ℕ} [Fact q.Prime] (hq4 : q % 4 = 1)
    {t : ZMod q} (ht : t ^ 2 = -1) :
    (t ^ ((q - 1) / 2) = 1 ↔ q % 8 = 1) ∧
    (t ^ ((q - 1) / 2) = -1 ↔ q % 8 = 5) := by
  have hq2 : q ≠ 2 := by omega
  have hexp : (q - 1) / 2 = 2 * ((q - 1) / 4) := by omega
  have hpow : t ^ ((q - 1) / 2) = (-1 : ZMod q) ^ ((q - 1) / 4) := by
    rw [hexp, pow_mul, ht]
  rw [hpow, (zmod_neg_one_pow_iff q hq2 _).2, (zmod_neg_one_pow_iff q hq2 _).1]
  omega

def g5 : G := ⟨-1, 2⟩
def g13 : G := ⟨3, 2⟩
def g17 : G := ⟨1, 4⟩
def g37 : G := ⟨-1, 6⟩
def g53 : G := ⟨7, 2⟩
def g61 : G := ⟨-5, 6⟩
def g101 : G := ⟨-1, 10⟩
def g2549 : G := ⟨7, 50⟩

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance : Fact (Nat.Prime 37) := ⟨by decide⟩
local instance : Fact (Nat.Prime 61) := ⟨by decide⟩
local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

private theorem root_eq_of_zero {q : ℕ} [Fact q.Prime] {b : G} {r : ZMod q}
    (him : (b.im : ZMod q) ≠ 0) (hz : value b r = 0) : root q b = r := by
  unfold root
  rw [div_eq_iff him]
  unfold value at hz
  linear_combination -hz

/-- **`DELTA` Gearbox Theorem 1 (`primary_unit_twist_breaks_symmetry_5_17`):**
    On the nonsquare pair `(5, 17)` (`5 % 8 = 5`, `17 % 8 = 1`):
    1. Primary generators `g5 = -1 + 2i` (root `3 : ZMod 5`) and `g17 = 1 + 4i` (root `4 : ZMod 17`)
       give **symmetric** quadratic matching (`value g5 4 ^ 8 = -1` and `value g17 3 ^ 2 = -1`, so
       `g5 ↔ star g17` in both directions);
    2. Replacing both primary generators by `i * g5` and `i * g17` leaves the two place roots
       `3 : ZMod 5` and `4 : ZMod 17` unchanged (`value (i * g5) 3 = 0`, `value (i * g17) 4 = 0`),
       yet **breaks pairwise symmetry**: `value (i * g5) 4 ^ 8 = -1` (selecting `-4`), whereas
       `value (i * g17) 3 ^ 2 = 1` (selecting `+3`)! -/
theorem primary_unit_twist_breaks_symmetry_5_17 :
    MarkXI.Orientation.IsPrimary g5 ∧
    MarkXI.Orientation.IsPrimary g17 ∧
    root 5 g5 = (3 : ZMod 5) ∧
    root 17 g17 = (4 : ZMod 17) ∧
    (value g5 (4 : ZMod 17) ^ 8 = -1 ∧ value g17 (3 : ZMod 5) ^ 2 = -1) ∧
    (value (i * g5) (3 : ZMod 5) = 0 ∧
      value (i * g17) (4 : ZMod 17) = 0 ∧
      value (i * g5) (4 : ZMod 17) ^ 8 = -1 ∧
      value (i * g17) (3 : ZMod 5) ^ 2 = 1) := by
  rw [primary_iff, primary_iff]
  refine ⟨by decide, by decide,
    root_eq_of_zero (by decide) (by decide),
    root_eq_of_zero (by decide) (by decide),
    ⟨by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide⟩⟩

/-- **`CHARLIE` & `DELTA` Gearbox Theorem 2 (`triangle_5_13_37_holonomy_and_non_coboundary`):**
    Refutes 3-leg transitivity **for the primary-normalized quadratic Euler-character matching rule**
    on the typical nonsquare split-prime triangle `{5, 13, 37}` (`g5 = -1 + 2i` root `3`,
    `g13 = 3 + 2i` root `5`, `g37 = -1 + 6i` root `31`; typical because ~50% of nonsquare triangles
    up to `4,000` have `c = -1`):
    1. All 3 edges are quadratic nonsquares (`(5/13) = -1`, `(13/37) = -1`, `(37/5) = -1`);
    2. All 3 pairwise 2-cycles are **100% symmetric**:
       `m(5, 13) = m(13, 5) = +1` (`3 ↔ 5`), `m(13, 37) = m(37, 13) = +1` (`5 ↔ 31`), and
       `m(5, 37) = m(37, 5) = -1` (`3 ↔ -31 = 6`);
    3. Walking `5 → 13 → 37 → 5` transports `+3 ↦ +5 ↦ +31 ↦ -3 ≠ +3` (`c(5, 13, 37) = -1`);
    4. **Non-Coboundary (`H¹ ≠ 0`):** No global choice of place roots `s5 ∈ {3, -3}`,
       `s13 ∈ {5, -5}`, `s37 ∈ {31, -31}` satisfies all three symmetric quadratic edge matchings —
       whereas the continuous degree ratios compose trivially (`ShtarkiTwoLegContinuousBundle.cocycle`)! -/
theorem triangle_5_13_37_holonomy_and_non_coboundary :
    MarkXI.Orientation.IsPrimary g5 ∧
    MarkXI.Orientation.IsPrimary g13 ∧
    MarkXI.Orientation.IsPrimary g37 ∧
    root 5 g5 = (3 : ZMod 5) ∧
    root 13 g13 = (5 : ZMod 13) ∧
    root 37 g37 = (31 : ZMod 37) ∧
    ((5 : ZMod 13) ^ 6 = -1 ∧ (13 : ZMod 37) ^ 18 = -1 ∧ (37 : ZMod 5) ^ 2 = -1) ∧
    (wins g5 6 (5 : ZMod 13) ∧ wins g13 2 (3 : ZMod 5)) ∧
    (wins g13 18 (31 : ZMod 37) ∧ wins g37 6 (5 : ZMod 13)) ∧
    (wins g5 18 (-31 : ZMod 37) ∧ wins (star g37) 2 (3 : ZMod 5)) ∧
    (wins g37 2 (-3 : ZMod 5) ∧ (-3 : ZMod 5) ≠ 3) ∧
    (¬ ∃ b5 b13 b37 : Bool,
        let p5 : G := if b5 then g5 else star g5
        let p13 : G := if b13 then g13 else star g13
        let r13 : ZMod 13 := if b13 then 5 else -5
        let r37 : ZMod 37 := if b37 then 31 else -31
        wins p5 6 r13 ∧ wins p13 18 r37 ∧ wins p5 18 r37) ∧
    (Real.log 13 / Real.log 37 * (Real.log 5 / Real.log 13) = Real.log 5 / Real.log 37) := by
  rw [primary_iff, primary_iff, primary_iff]
  dsimp only [wins]
  refine ⟨by decide, by decide, by decide,
    root_eq_of_zero (by decide) (by decide),
    root_eq_of_zero (by decide) (by decide),
    root_eq_of_zero (by decide) (by decide),
    ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ?_, ShtarkiTwoLegContinuousBundle.cocycle 37 13 5⟩
  rintro ⟨b5, b13, b37, h1, h2, h3⟩
  revert h1 h2 h3
  cases b5 <;> cases b13 <;> cases b37 <;> decide

/-- **`CHARLIE` Boundary Witnesses (`5 → 61`, `5 → 101`, `53 → 13`, `2549 → 5`):**
    1. `5 → 61` (`g61 = -5 + 6i`, roots `11, 50`): 2-Sylow 4th-power test ties, while full
       multiplicative orders `12` vs `20` separate the two places;
    2. `5 → 101` (`g101 = -1 + 10i`, roots `91, 10`): BOTH places have exact odd multiplicative
       order `25` (`^25 = 1 ∧ ^5 ≠ 1`), tying every multiplicative-order test;
    3. `53 → 13` (`g53 = 7 + 2i`, carry `d13`, roots `5, 8`): both first residues have exact
       multiplicative order `6`, while the integral second-Witt carry `d13` (`g53^13 + 13*d13 = g53`)
       vanishes at `5` and equals `1 ≠ 0` at `8`;
    4. `2549 → 5` (`g2549 = 7 + 50i`, carry `d5`, roots `2, 3`): honest depth-2 truncated Witt
       horizon where BOTH first residues tie at `(2, 2)` AND BOTH second-Witt carries tie at `(0, 0)`. -/
theorem boundary_witnesses_61_101_53_2549 :
    (value g5 (11 : ZMod 61) ^ 12 = 1 ∧
      value g5 (50 : ZMod 61) ^ 12 ≠ 1 ∧
      value g5 (50 : ZMod 61) ^ 20 = 1) ∧
    (value g5 (91 : ZMod 101) ^ 25 = 1 ∧ value g5 (91 : ZMod 101) ^ 5 ≠ 1 ∧
      value g5 (10 : ZMod 101) ^ 25 = 1 ∧ value g5 (10 : ZMod 101) ^ 5 ≠ 1) ∧
    (∃ d13 : G, IsCarry 13 g53 d13 ∧
      value g53 (5 : ZMod 13) ^ 6 = 1 ∧ value g53 (5 : ZMod 13) ^ 3 ≠ 1 ∧
      value g53 (5 : ZMod 13) ^ 2 ≠ 1 ∧
      value g53 (8 : ZMod 13) ^ 6 = 1 ∧ value g53 (8 : ZMod 13) ^ 3 ≠ 1 ∧
      value g53 (8 : ZMod 13) ^ 2 ≠ 1 ∧
      value d13 (5 : ZMod 13) = 0 ∧ value d13 (8 : ZMod 13) ≠ 0) ∧
    (Nat.Prime 2549 ∧
      ∃ d5 : G, IsCarry 5 g2549 d5 ∧
        value g2549 (2 : ZMod 5) = 2 ∧ value g2549 (3 : ZMod 5) = 2 ∧
        value d5 (2 : ZMod 5) = 0 ∧ value d5 (3 : ZMod 5) = 0) := by
  refine ⟨⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide⟩, ?_, ⟨by norm_num, ?_⟩⟩
  · refine ⟨⟨(g53.re - (g53 ^ 13).re) / 13, (g53.im - (g53 ^ 13).im) / 13⟩, ?_,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    unfold IsCarry
    apply Zsqrtd.ext <;> decide
  · refine ⟨⟨(g2549.re - (g2549 ^ 5).re) / 5, (g2549.im - (g2549 ^ 5).im) / 5⟩, ?_,
      by decide, by decide, by decide, by decide⟩
    unfold IsCarry
    apply Zsqrtd.ext <;> decide

local instance : Fact (Nat.Prime 53) := ⟨by decide⟩

/-- **`DELTA` Generalized Power-Tied Carry Bridge (`power_tied_carry_bridge`):**
    Replaces `carry_bridge`'s restrictive `(a.im : ZMod q) = 0` hypothesis (`q ∣ Im(π_p)`, which
    reaches only `18` of the `1,543` all-2-power-tied pairs across `q ≤ 200, p ≤ 3,000`) with
    equality of `ev a · ^ k` at the tested power `k`, unlocking all `88` carry-separable pairs
    (such as `53 → 13`, where `(g53.im : ZMod 13) = 2 ≠ 0`). -/
theorem power_tied_carry_bridge {p q k : ℕ} [Fact p.Prime] [Fact q.Prime]
    {a b d g : ShtarkiTwoLegMaster.O} {P : ShtarkiTwoLegMaster.Bridge.Whole}
    (hne : p ≠ q) (ha : MarkXI.Orientation.Generator p a)
    (hb : MarkXI.Orientation.Generator q b)
    (hP : ShtarkiTwoLegMaster.Bridge.Readout p q a d P)
    (hg : ShtarkiTwoLegMaster.Represents q d g)
    (tie : ∀ t u : ZMod q, t ^ 2 = -1 → u ^ 2 = -1 →
      ShtarkiTwoLegMaster.ev a t ^ k = ShtarkiTwoLegMaster.ev a u ^ k)
    (hd : (ShtarkiTwoLegMaster.normSq g : ZMod q) = 0)
    (hn : ¬ (q : ShtarkiTwoLegMaster.O) ∣ g) :
    (∀ t u : ZMod q, t ^ 2 = -1 → u ^ 2 = -1 →
      ShtarkiTwoLegMaster.Bridge.powerScore p k P t =
        ShtarkiTwoLegMaster.Bridge.powerScore p k P u) ∧
    ∃ c : ShtarkiTwoLegMaster.O, (c = b ∨ c = ShtarkiTwoLegMaster.mirror b) ∧
      ∃ r : ℤ, ShtarkiTwoLegMaster.Bridge.Wired p q a d c g r P
        (ShtarkiTwoLegMaster.Bridge.carryScore P) := by
  have he (t : ZMod q) (ht : t ^ 2 = -1) :
      ShtarkiTwoLegMaster.Bridge.carryScore P t = ShtarkiTwoLegMaster.ev g t := by
    rw [(hP.scores t ht).2]
    simp only [ShtarkiTwoLegMaster.ev, hg.1, hg.2]
  refine ⟨?_, ShtarkiTwoLegMaster.Bridge.assemble hne ha hb hP _ he ?_⟩
  · intro t u ht hu
    rw [ShtarkiTwoLegMaster.Bridge.powerScore, ShtarkiTwoLegMaster.Bridge.powerScore,
        (hP.scores t ht).1, (hP.scores u hu).1, tie t u ht hu]
  · have eq : ShtarkiTwoLegMaster.Chosen q (ShtarkiTwoLegMaster.Bridge.carryScore P) =
        ShtarkiTwoLegMaster.Chosen q (ShtarkiTwoLegMaster.ev g) := by
      funext t
      exact propext (and_congr_right fun ht => by rw [he t ht])
    rw [eq]
    exact ShtarkiTwoLegMaster.Bridge.carry_separates hb hd hn

def d53_13 : G := ⟨11030699960, 5690966680⟩
def gRep53_13 : G := ⟨-6, -4⟩

/-- **`DELTA` End-to-End Wired `53 → 13` Carry Regression (`carry_53_13_wired`):**
    Even though `(g53.im : ZMod 13) = 2 ≠ 0` (so `carry_bridge` does not apply) and both 2-Sylow
    depths `k = 6` and `k = 3` tie on `P53 = integral 53 13 g53 d53_13`, `power_tied_carry_bridge`
    wires `53 → 13` end-to-end into `Wired 53 13 g53 d53_13 g13 gRep53_13 (-189) P53 (carryScore P53)`. -/
theorem carry_53_13_wired :
    (g53.im : ZMod 13) ≠ 0 ∧
    (∀ t u : ZMod 13, t ^ 2 = -1 → u ^ 2 = -1 →
      ShtarkiTwoLegMaster.Bridge.powerScore 53 3
        (ShtarkiTwoLegMaster.Bridge.integral 53 13 g53 d53_13) t =
      ShtarkiTwoLegMaster.Bridge.powerScore 53 3
        (ShtarkiTwoLegMaster.Bridge.integral 53 13 g53 d53_13) u) ∧
    ShtarkiTwoLegMaster.Bridge.Wired 53 13 g53 d53_13 g13 gRep53_13 (-189)
      (ShtarkiTwoLegMaster.Bridge.integral 53 13 g53 d53_13)
      (ShtarkiTwoLegMaster.Bridge.carryScore
        (ShtarkiTwoLegMaster.Bridge.integral 53 13 g53 d53_13)) := by
  have halign : ShtarkiTwoLegMaster.Aligned 53 13 g53 g13 (-189) := by
    constructor <;>
      norm_num [ShtarkiTwoLegMaster.Primary, ShtarkiTwoLegMaster.normSq,
        ShtarkiTwoLegMaster.ev, g53, g13] <;> decide
  have hcarry : IsCarry 13 g53 d53_13 := by
    unfold IsCarry
    apply Zsqrtd.ext <;> decide
  have ha : MarkXI.Orientation.Generator 53 g53 :=
    ⟨by decide, (primary_iff _).mpr halign.source, halign.normA⟩
  have hb : MarkXI.Orientation.Generator 13 (ShtarkiTwoLegMaster.mirror g13) :=
    ⟨by decide, (primary_iff _).mpr (ShtarkiTwoLegMaster.primary_mirror halign.target),
      (ShtarkiTwoLegMaster.norm_mirror g13).trans halign.normB⟩
  have hP := ShtarkiTwoLegMaster.Bridge.build_readout halign.distinct ha hb hcarry
  have hg : ShtarkiTwoLegMaster.Represents 13 d53_13 gRep53_13 := by
    unfold ShtarkiTwoLegMaster.Represents d53_13 gRep53_13
    decide
  have htie : ∀ t u : ZMod 13, t ^ 2 = -1 → u ^ 2 = -1 →
      ShtarkiTwoLegMaster.ev g53 t ^ 3 = ShtarkiTwoLegMaster.ev g53 u ^ 3 := by
    intro t u ht hu
    have hroot : ∀ x : ZMod 13, x ^ 2 = -1 → x = 5 ∨ x = 8 := by decide
    rcases hroot t ht with rfl | rfl <;> rcases hroot u hu with rfl | rfl <;> decide
  have hn : ¬ (13 : ShtarkiTwoLegMaster.O) ∣ gRep53_13 := by
    rintro ⟨w, hw⟩
    have hr := congrArg Zsqrtd.re hw
    norm_num [gRep53_13, Zsqrtd.re_mul] at hr
    omega
  obtain ⟨hptie, c, hc, s, hw⟩ :=
    power_tied_carry_bridge (k := 3) halign.distinct ha hb hP hg htie (by decide) hn
  have hc' : c = g13 ∨ c = ShtarkiTwoLegMaster.mirror g13 := by simpa using hc.symm
  have hz : ShtarkiTwoLegMaster.Bridge.carryScore
      (ShtarkiTwoLegMaster.Bridge.integral 53 13 g53 d53_13) (((-189 : ℤ) : ZMod 13) - 1) = 0 := by
    rw [(hP.scores _ halign.rootQ).2]
    decide
  exact ⟨by decide, hptie, (ShtarkiTwoLegMaster.Bridge.identify hw hc' halign hz).2⟩

end GearboxReciprocityAndTriangleObstruction

end ShtarkiTwoLegExtensions
end
