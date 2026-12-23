import ShtarkiGaussianQuadraticReciprocity

/-!
# `ShtarkiCarrierAndLocalPrimeAlgebra` (Module 29 — `Mark XII` Carrier Prediction & Local Trichotomy)

Clean-room `0`-`zorn`, `0`-`AlgebraicClosure`, `0`-`Ultrafilter` `Lean 4.34.1` formalization of
`CHARLIE`'s two forward-looking architectural layers (Modules 33 & 34):

1. **Labeled vs. Unlabeled Height-CRT Reconstruction of a Global Orientation Datum (`CHARLIE` §33):**
   - **`bounded_carrier_height_uniqueness`**: If `H, H' ∈ ℤ[i]` satisfy `normSq H ≤ R²` and
     `normSq H' ≤ R²`, and agree (`value H t_p = value H' t_p`) at the **same labeled** places above
     distinct primes `ps : List ℕ` with `4 * R² < ps.prod`, then `H = H'` uniquely.
   - **`carrier_12_31i_heldout_17_resolved`**: For the global datum `H = 12 + 31i` (`N(H) = 1105 =
     5 · 13 · 17 ≤ 34²`), proves labeled uniqueness over `(5, 13, 97)` (eliminating the `(5, 13)`
     ghost `10i`), universally quantifies over **all** `normSq H' ≤ 34²` under **unlabeled** `(13, 97)`
     readings (departure `3 : ZMod 5` fixed) to prove `H' ∈ {12 + 31i, -7 - i}` and `H' = 12 + 31i`
     once unlabeled `29` is added, and reads off the encoded `17 ∣ N(H)` factor `(0, 7)` (a separate
     carrier protocol that does not make the signed `B1` quadratic transport flat).

2. **Unified All-Prime Local Reduction Trichotomy of `ℤ[i] / (p)` (`CHARLIE` §34):**
   Constructs `GaussianMod p ≅ (ZMod p)[i]` and proves the exact three-regime dichotomy across
   every rational prime `p`:
   - **Split (`p % 4 = 1`, e.g. `p = 5`):** `splitGaussianEquiv` gives `GaussianMod p ≃+* ZMod p × ZMod p`,
     nontrivial orthogonal idempotents exist, and the `p`-Frobenius `w ↦ w^p` is the identity
     (`split_frobenius_fixes_both_places`);
   - **Inert (`p % 4 = 3`, general theorem + `p = 7`):** No `𝔽_p` root of `-1` exists,
     `w.re^2 + w.im^2 = 0 → w = 0` (`GaussianMod p ≅ 𝔽_{p^2}` has zero non-zero-divisors and only
     trivial idempotents `0, 1`), and `w^p = conjMod w` **swaps conjugates** (`inert_regime_mod4_eq_3`);
   - **Ramified (`p = 2`):** `1 + i ≠ 0` satisfies `(1 + i)^2 = 0` (nonzero nilpotent direction),
     and `GaussianMod 2` has only trivial idempotents `0, 1` (`ramified_regime_at_two`).
-/

set_option autoImplicit false
noncomputable section

namespace ShtarkiCarrierAndLocalPrimeAlgebra

open MarkXI.Orientation ShtarkiTwoLegMaster

/-! ## Section 1: Labeled vs. Unlabeled Bounded Global-Carrier Height-CRT Uniqueness -/

theorem normSq_sub_le_four_mul {H H' : O} {R2 : ℤ}
    (hH : normSq H ≤ R2) (hH' : normSq H' ≤ R2) :
    0 ≤ normSq (H - H') ∧ normSq (H - H') ≤ 4 * R2 := by
  have hnonneg_sub : 0 ≤ normSq (H - H') := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hnonneg_add : 0 ≤ normSq (H + H') := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hpar : normSq (H - H') + normSq (H + H') = 2 * (normSq H + normSq H') := by
    unfold normSq
    simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_add, Zsqrtd.im_add]
    ring
  exact ⟨hnonneg_sub, by linarith⟩

theorem prime_dvd_normSq_sub_of_value_eq {p : ℕ} {t : ZMod p} (ht : t ^ 2 = -1)
    {H H' : O} (hval : value H t = value H' t) :
    (p : ℤ) ∣ normSq (H - H') := by
  let d : O := H - H'
  have hd0 : value d t = 0 := by
    dsimp [d]
    unfold value at hval ⊢
    simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, Int.cast_sub]
    linear_combination hval
  have hcast : (normSq d : ZMod p) = value d t * value d (-t) := by
    unfold normSq value
    push_cast
    linear_combination (d.im : ZMod p) ^ 2 * ht
  rw [hd0, zero_mul] at hcast
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (normSq d) p).mp hcast

private theorem coprime_list_prod_right {p : ℕ} :
    ∀ (L : List ℕ), (∀ q ∈ L, Nat.Coprime p q) → Nat.Coprime p L.prod
  | [], _ => Nat.coprime_one_right p
  | q :: rest, h => by
    rw [List.prod_cons]
    exact Nat.Coprime.mul_right (h q List.mem_cons_self)
      (coprime_list_prod_right rest (fun r hr => h r (List.mem_cons_of_mem q hr)))

private theorem prod_primes_dvd_int {N : ℤ} :
    ∀ (ps : List ℕ), ps.Nodup → (∀ p ∈ ps, p.Prime) → (∀ p ∈ ps, (p : ℤ) ∣ N) →
      ((ps.prod : ℕ) : ℤ) ∣ N
  | [], _, _, _ => by simp
  | p :: rest, hnodup, hprime, hdvd => by
    obtain ⟨hp_notin, hrest_nodup⟩ := List.nodup_cons.mp hnodup
    have hp : p.Prime := hprime p List.mem_cons_self
    have hcop_nat : Nat.Coprime p rest.prod := by
      apply coprime_list_prod_right
      intro q hq
      have hqp : q.Prime := hprime q (List.mem_cons_of_mem p hq)
      have hne : p ≠ q := fun he => hp_notin (he ▸ hq)
      exact (Nat.coprime_primes hp hqp).mpr hne
    have hcop_int : IsCoprime (p : ℤ) ((rest.prod : ℕ) : ℤ) := hcop_nat.cast
    have hdvd_rest : ((rest.prod : ℕ) : ℤ) ∣ N :=
      prod_primes_dvd_int rest hrest_nodup
        (fun q hq => hprime q (List.mem_cons_of_mem p hq))
        (fun q hq => hdvd q (List.mem_cons_of_mem p hq))
    rw [List.prod_cons, Nat.cast_mul]
    exact hcop_int.mul_dvd (hdvd p List.mem_cons_self) hdvd_rest

/-- **`CHARLIE` Module 33 — Labeled Bounded Global-Carrier Height-CRT Uniqueness Theorem:**
    If two Gaussian integers `H, H' ∈ ℤ[i]` with `normSq H ≤ R2` and `normSq H' ≤ R2` agree at the
    **same labeled** oriented places (`t^2 = -1`, `value H t = value H' t`) above a duplicate-free
    list `ps` of rational primes satisfying `4 * R2 < ps.prod`, then `H = H'`.
    *(Scope note: under **unlabeled** observations where `H` and `H'` may match opposite conjugate
    branches `±t_p` at different primes, `4 * R2 < ps.prod` alone does not prevent cross-branch
    survivors until unlabeled branch pruning leaves a certified singleton; see `⟨-7, -1⟩` in
    `carrier_12_31i_heldout_17_resolved`. Moreover, recovering a global datum `H` defines a
    carrier-based orientation protocol and does **not** make the `B1` quadratic-matching signed
    transport flat on negative-holonomy cycles.)* -/
theorem bounded_carrier_height_uniqueness (ps : List ℕ) (hnodup : ps.Nodup)
    (hprimes : ∀ p ∈ ps, p.Prime) {R2 : ℤ} (hM : 4 * R2 < ((ps.prod : ℕ) : ℤ))
    {H H' : O} (hH : normSq H ≤ R2) (hH' : normSq H' ≤ R2)
    (hobs : ∀ p ∈ ps, ∃ t : ZMod p, t ^ 2 = -1 ∧ value H t = value H' t) :
    H = H' := by
  obtain ⟨h0, hle4⟩ := normSq_sub_le_four_mul hH hH'
  have hdvd_each : ∀ p ∈ ps, (p : ℤ) ∣ normSq (H - H') := by
    intro p hp
    obtain ⟨t, ht, hv⟩ := hobs p hp
    exact prime_dvd_normSq_sub_of_value_eq ht hv
  obtain ⟨k, hk⟩ := prod_primes_dvd_int ps hnodup hprimes hdvd_each
  let M : ℤ := ((ps.prod : ℕ) : ℤ)
  have hM_pos : 0 < M := by
    have hR2_nonneg : 0 ≤ R2 := le_trans (add_nonneg (sq_nonneg H.re) (sq_nonneg H.im)) hH
    dsimp [M]; linarith
  have hk0 : k = 0 := by
    change normSq (H - H') = M * k at hk
    by_contra hkne
    rcases lt_or_gt_of_ne hkne with hneg | hpos
    · have hk_le : k ≤ -1 := by omega
      have : M * k < 0 := by nlinarith
      linarith
    · have hk_ge : 1 ≤ k := by omega
      have : M ≤ M * k := by nlinarith
      linarith
  have hnorm0 : (H - H').re ^ 2 + (H - H').im ^ 2 = 0 := by
    change normSq (H - H') = 0
    rw [hk, hk0, mul_zero]
  have hre0 : (H - H').re = 0 := by
    nlinarith [sq_nonneg (H - H').re, sq_nonneg (H - H').im]
  have him0 : (H - H').im = 0 := by
    nlinarith [sq_nonneg (H - H').re, sq_nonneg (H - H').im]
  exact Zsqrtd.ext (sub_eq_zero.mp hre0) (sub_eq_zero.mp him0)

def carrier33 : O := ⟨12, 31⟩

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : Fact (Nat.Prime 97) := ⟨by decide⟩

private def unlabeledCheck34 (a b : ℤ) : Bool :=
  if a * a + b * b > 1156 then true
  else if decide (value (⟨a, b⟩ : O) (3 : ZMod 5) ≠ 0) then true
  else if !(decide (value (⟨a, b⟩ : O) (5 : ZMod 13) = 11) ||
            decide (value (⟨a, b⟩ : O) (-(5 : ZMod 13)) = 11)) then true
  else if !(decide (value (⟨a, b⟩ : O) (22 : ZMod 97) = 15) ||
            decide (value (⟨a, b⟩ : O) (-(22 : ZMod 97)) = 15)) then true
  else decide ((⟨a, b⟩ : O) = carrier33 ∨ (⟨a, b⟩ : O) = ⟨-7, -1⟩)

private def unlabeledGrid34 : Bool :=
  (List.range 69).all fun ia =>
    (List.range 69).all fun ib =>
      unlabeledCheck34 ((ia : ℤ) - 34) ((ib : ℤ) - 34)

/-- **`CHARLIE` Module 33 & `DELTA` Non-Circularity Scope — Labeled vs. Unlabeled Height-CRT
    Reconstruction of a Global Orientation Datum `H = 12 + 31i` (`N(H) = 1105 = 5 · 13 · 17`):**
    1. **Global Orientation Datum (`17 ∣ N(H)`):** `normSq ⟨12, 31⟩ = 1,105 = 5 * 13 * 17 ≤ 34^2 = 1,156`
       and `4 * 34^2 = 4,624 < 5 * 13 * 97 = 6,305`. Because `17 ∣ N(12 + 31i)` (`1 + 4i ∣ 12 + 31i`),
       `H` is a pre-chosen **global orientation datum** in `ℤ[i]`, not an unencoded prime discovery;
    2. **Labeled `(5, 13)` Ghost vs. `(5, 13, 97)` Labeled Uniqueness:** At the **same labeled**
       places `(5, 3) ↦ 0` and `(13, 5) ↦ 11`, `(5, 13)` alone admits the height-10 ghost `⟨0, 10⟩`,
       whereas adding labeled `(97, 22) ↦ 15` reconstructs `H = ⟨12, 31⟩` uniquely among all
       `normSq H' ≤ 34^2`;
    3. **Universal Radius-34 Unlabeled Branch Pruning & Singleton Certification (`CHARLIE` RC2):**
       With departure root `3 : ZMod 5` fixed, if the observations `(11, 15)` above `(13, 97)` are
       **unlabeled** across conjugate roots `±5 : ZMod 13` and `±22 : ZMod 97`, **every** candidate
       `H' ∈ ℤ[i]` with `normSq H' ≤ 34^2` is either `carrier33 = ⟨12, 31⟩` or `⟨-7, -1⟩`
       (`normSq = 50 ≤ 34^2`, surviving along `(3, -5, -22) = (3, 8, 75)` despite `5 * 13 * 97 > 4 * 34^2`),
       and adding the fourth unlabeled reading at `29` (`±12 : ZMod 29`, where `-12 = 17` and
       `⟨-7, -1⟩` gives `{10, 5}` vs. `{7, 17}`) uniquely forces `H' = carrier33` across **all**
       `normSq H' ≤ 34^2`;
    4. **Reading Out Encoded `17` Does Not Flatten `B1` Transport:** Evaluating `H` at `17` reads off
       the encoded factor `g17 = 1 + 4i ∣ H` (`(0, 7)` at `(4, 13)`, feeding `Resolved`), while at
       unencoded `29 ∤ 1,105` `H` gives nonzero `(7, 17)` — a separate carrier-selection protocol
       that does **not** remove `B1` negative-cycle holonomy. -/
theorem carrier_12_31i_heldout_17_resolved :
    normSq carrier33 = 1105 ∧
    (1105 : ℤ) = 5 * 13 * 17 ∧
    4 * (34 ^ 2 : ℤ) < (([5, 13, 97] : List ℕ).prod : ℤ) ∧
    (normSq (⟨0, 10⟩ : O) ≤ 34 ^ 2 ∧
      value (⟨0, 10⟩ : O) (3 : ZMod 5) = 0 ∧
      value (⟨0, 10⟩ : O) (5 : ZMod 13) = 11 ∧
      value (⟨0, 10⟩ : O) (22 : ZMod 97) ≠ 15) ∧
    (normSq (⟨-7, -1⟩ : O) ≤ 34 ^ 2 ∧
      value (⟨-7, -1⟩ : O) (3 : ZMod 5) = 0 ∧
      value (⟨-7, -1⟩ : O) (-5 : ZMod 13) = 11 ∧
      value (⟨-7, -1⟩ : O) (-22 : ZMod 97) = 15 ∧
      value (⟨-7, -1⟩ : O) (12 : ZMod 29) = 10 ∧
      value (⟨-7, -1⟩ : O) (17 : ZMod 29) = 5) ∧
    (value carrier33 (3 : ZMod 5) = 0 ∧
      value carrier33 (5 : ZMod 13) = 11 ∧
      value carrier33 (22 : ZMod 97) = 15) ∧
    (∀ H' : O, normSq H' ≤ 34 ^ 2 →
      value H' (3 : ZMod 5) = 0 →
      value H' (5 : ZMod 13) = 11 →
      value H' (22 : ZMod 97) = 15 →
      H' = carrier33) ∧
    (∀ H' : O, normSq H' ≤ 34 ^ 2 →
      value H' (3 : ZMod 5) = 0 →
      (value H' (5 : ZMod 13) = 11 ∨ value H' (-5 : ZMod 13) = 11) →
      (value H' (22 : ZMod 97) = 15 ∨ value H' (-22 : ZMod 97) = 15) →
      H' = carrier33 ∨ H' = ⟨-7, -1⟩) ∧
    (∀ H' : O, normSq H' ≤ 34 ^ 2 →
      value H' (3 : ZMod 5) = 0 →
      (value H' (5 : ZMod 13) = 11 ∨ value H' (-5 : ZMod 13) = 11) →
      (value H' (22 : ZMod 97) = 15 ∨ value H' (-22 : ZMod 97) = 15) →
      (value H' (12 : ZMod 29) = 7 ∨ value H' (-12 : ZMod 29) = 7) →
      H' = carrier33) ∧
    (value carrier33 (4 : ZMod 17) = 0 ∧ value carrier33 (13 : ZMod 17) = 7 ∧
      value carrier33 (12 : ZMod 29) = 7 ∧ value carrier33 (17 : ZMod 29) = 17) ∧
    ∃ r : ℤ, Resolved 5 17
      ShtarkiTwoLegExtensions.g5 ShtarkiTwoLegExtensions.g17 carrier33 r
      (ev carrier33) := by
  have hv5 : value carrier33 (3 : ZMod 5) = 0 := by decide
  have hv13 : value carrier33 (5 : ZMod 13) = 11 := by decide
  have hv97 : value carrier33 (22 : ZMod 97) = 15 := by decide
  have huniq : ∀ H' : O, normSq H' ≤ 34 ^ 2 →
      value H' (3 : ZMod 5) = 0 →
      value H' (5 : ZMod 13) = 11 →
      value H' (22 : ZMod 97) = 15 →
      H' = carrier33 := by
    intro H' hH' k5 k13 k97
    symm
    refine bounded_carrier_height_uniqueness [5, 13, 97] (by decide)
      (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> decide)
      (by decide) (by unfold normSq carrier33; norm_num) hH' ?_
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨3, by decide, hv5.trans k5.symm⟩
    · exact ⟨5, by decide, hv13.trans k13.symm⟩
    · exact ⟨22, by decide, hv97.trans k97.symm⟩
  have hgrid : unlabeledGrid34 = true := by decide
  have hunlab3 : ∀ H' : O, normSq H' ≤ 34 ^ 2 →
      value H' (3 : ZMod 5) = 0 →
      (value H' (5 : ZMod 13) = 11 ∨ value H' (-5 : ZMod 13) = 11) →
      (value H' (22 : ZMod 97) = 15 ∨ value H' (-22 : ZMod 97) = 15) →
      H' = carrier33 ∨ H' = ⟨-7, -1⟩ := by
    intro H' hH' k5 k13 k97
    have hnorm : H'.re * H'.re + H'.im * H'.im ≤ 1156 := by
      unfold normSq at hH'; nlinarith
    have hre_b : -34 ≤ H'.re ∧ H'.re ≤ 34 := by
      constructor <;> nlinarith [sq_nonneg H'.im, sq_nonneg (H'.re + 34), sq_nonneg (34 - H'.re)]
    have him_b : -34 ≤ H'.im ∧ H'.im ≤ 34 := by
      constructor <;> nlinarith [sq_nonneg H'.re, sq_nonneg (H'.im + 34), sq_nonneg (34 - H'.im)]
    let ia : ℕ := (H'.re + 34).toNat
    let ib : ℕ := (H'.im + 34).toNat
    have hia : ia ∈ List.range 69 := List.mem_range.mpr (by omega)
    have hib : ib ∈ List.range 69 := List.mem_range.mpr (by omega)
    have ha_eq : (ia : ℤ) - 34 = H'.re := by omega
    have hb_eq : (ib : ℤ) - 34 = H'.im := by omega
    have h1 := (List.all_eq_true.mp hgrid) ia hia
    have h2 := (List.all_eq_true.mp h1) ib hib
    rw [ha_eq, hb_eq] at h2
    have hH_eta : (⟨H'.re, H'.im⟩ : O) = H' := by cases H'; rfl
    have hnot1 : ¬ (H'.re * H'.re + H'.im * H'.im > 1156) := by omega
    have hnot2 : decide (value H' (3 : ZMod 5) ≠ 0) = false := by simp [k5]
    have hnot3 : (!(decide (value H' (5 : ZMod 13) = 11) ||
                    decide (value H' (-(5 : ZMod 13)) = 11))) = false := by
      rcases k13 with h | h <;> simp [h]
    have hnot4 : (!(decide (value H' (22 : ZMod 97) = 15) ||
                    decide (value H' (-(22 : ZMod 97)) = 15))) = false := by
      rcases k97 with h | h <;> simp [h]
    unfold unlabeledCheck34 at h2
    simp only [hH_eta, hnot1, hnot2, hnot3, hnot4, ↓reduceIte, Bool.false_eq_true] at h2
    exact of_decide_eq_true h2
  have hunlab4 : ∀ H' : O, normSq H' ≤ 34 ^ 2 →
      value H' (3 : ZMod 5) = 0 →
      (value H' (5 : ZMod 13) = 11 ∨ value H' (-5 : ZMod 13) = 11) →
      (value H' (22 : ZMod 97) = 15 ∨ value H' (-22 : ZMod 97) = 15) →
      (value H' (12 : ZMod 29) = 7 ∨ value H' (-12 : ZMod 29) = 7) →
      H' = carrier33 := by
    intro H' hH' k5 k13 k97 k29
    rcases hunlab3 H' hH' k5 k13 k97 with rfl | rfl
    · rfl
    · rcases k29 with h29 | h29
      · exact ((by decide : value (⟨-7, -1⟩ : O) (12 : ZMod 29) ≠ 7) h29).elim
      · exact ((by decide : value (⟨-7, -1⟩ : O) (-12 : ZMod 29) ≠ 7) h29).elim
  have ha5 : Generator 5 ShtarkiTwoLegExtensions.g5 := by
    refine ⟨by decide, ?_, by decide⟩; rw [primary_iff]; decide
  have hb17 : Generator 17 ShtarkiTwoLegExtensions.g17 := by
    refine ⟨by decide, ?_, by decide⟩; rw [primary_iff]; decide
  have hsel : ∃! z : ZMod 17, Chosen 17 (ev carrier33) z := by
    refine ⟨4, ⟨by decide, by decide⟩, ?_⟩
    rintro z ⟨hz, h0⟩
    have hroots : ∀ x : ZMod 17, x ^ 2 = -1 → x = 4 ∨ x = 13 := by decide
    rcases hroots z hz with rfl | rfl
    · rfl
    · exact ((by decide : ev carrier33 (13 : ZMod 17) ≠ 0) h0).elim
  obtain ⟨c, hc, r, hres⟩ := unlabeled_master (by decide : 5 ≠ 17)
    (ShtarkiTwoLegMaster.Bridge.place_of_generator ha5)
    (ShtarkiTwoLegMaster.Bridge.place_of_generator hb17)
    (ev carrier33) (fun _ _ => rfl) hsel
  have hc_eq : c = ShtarkiTwoLegExtensions.g17 := by
    rcases hc with rfl | hmir
    · rfl
    · exfalso
      have hr4 : (r : ZMod 17) - 1 = 4 :=
        hsel.unique hres.chosen ⟨by decide, by decide⟩
      have hdst := hres.frame.dstZero
      rw [hmir, ev_mirror, hr4] at hdst
      exact (by decide : ev ShtarkiTwoLegExtensions.g17 (-(4 : ZMod 17)) ≠ 0) hdst
  subst hc_eq
  exact ⟨by decide, by decide, by decide,
    ⟨by unfold normSq; norm_num, by decide, by decide, by decide⟩,
    ⟨by unfold normSq; norm_num, by decide, by decide, by decide, by decide, by decide⟩,
    ⟨hv5, hv13, hv97⟩, huniq, hunlab3, hunlab4,
    ⟨by decide, by decide, by decide, by decide⟩, r, hres⟩

/-! ## Section 2: Unified All-Prime Local Reduction Trichotomy `(ZMod p)[i]` (`CHARLIE` §34) -/

/-- Explicit local Gaussian quotient ring `(ZMod p)[i] ≅ ℤ[i] / (p)` defined at every modulus `p`. -/
@[ext] structure GaussianMod (p : ℕ) where
  re : ZMod p
  im : ZMod p
  deriving DecidableEq

namespace GaussianMod

variable {p : ℕ}

instance : Zero (GaussianMod p) := ⟨⟨0, 0⟩⟩
instance : One (GaussianMod p) := ⟨⟨1, 0⟩⟩
instance : Add (GaussianMod p) := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg (GaussianMod p) := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Mul (GaussianMod p) :=
  ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

instance : CommRing (GaussianMod p) :=
  CommRing.ofMinimalAxioms
    (fun a b c => by ext <;> [exact add_assoc a.re b.re c.re; exact add_assoc a.im b.im c.im])
    (fun a => by ext <;> [exact zero_add a.re; exact zero_add a.im])
    (fun a => by ext <;> [exact neg_add_cancel a.re; exact neg_add_cancel a.im])
    (fun a b c => by
      ext
      · change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
          a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
        ring
      · change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
          a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
        ring)
    (fun a b => by
      ext
      · change a.re * b.re - a.im * b.im = b.re * a.re - b.im * a.im; ring
      · change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re; ring)
    (fun a => by
      ext
      · change 1 * a.re - 0 * a.im = a.re; ring
      · change 1 * a.im + 0 * a.re = a.im; ring)
    (fun a b c => by
      ext
      · change a.re * (b.re + c.re) - a.im * (b.im + c.im) =
          (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im); ring
      · change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
          (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re); ring)

instance [NeZero p] : Fintype (GaussianMod p) :=
  Fintype.ofEquiv (ZMod p × ZMod p)
    { toFun := fun xy => ⟨xy.1, xy.2⟩
      invFun := fun w => (w.re, w.im)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- Canonical reduction `ℤ[i] →+* GaussianMod p`. -/
def reduce (p : ℕ) : O →+* GaussianMod p where
  toFun z := ⟨z.re, z.im⟩
  map_one' := by ext <;> [exact Int.cast_one; exact Int.cast_zero]
  map_zero' := by ext <;> exact Int.cast_zero
  map_add' x y := by ext <;> [exact Int.cast_add x.re y.re; exact Int.cast_add x.im y.im]
  map_mul' x y := by
    ext
    · simp only [Zsqrtd.re_mul]
      change ((x.re * y.re + -1 * x.im * y.im : ℤ) : ZMod p) =
        (x.re : ZMod p) * y.re - (x.im : ZMod p) * y.im
      push_cast; ring
    · simp only [Zsqrtd.im_mul]
      change ((x.re * y.im + x.im * y.re : ℤ) : ZMod p) =
        (x.re : ZMod p) * y.im + (x.im : ZMod p) * y.re
      push_cast; ring

/-- Conjugation `a + b i ↦ a - b i` on `GaussianMod p`. -/
def conj (p : ℕ) : GaussianMod p →+* GaussianMod p where
  toFun w := ⟨w.re, -w.im⟩
  map_one' := by ext <;> [rfl; exact neg_zero]
  map_zero' := by ext <;> [rfl; exact neg_zero]
  map_add' x y := by
    ext
    · rfl
    · change -(x.im + y.im) = -x.im + -y.im; ring
  map_mul' x y := by
    ext
    · change x.re * y.re - x.im * y.im = x.re * y.re - (-x.im) * (-y.im); ring
    · change -(x.re * y.im + x.im * y.re) = x.re * (-y.im) + (-x.im) * y.re; ring

def iUnit (p : ℕ) : GaussianMod p := ⟨0, 1⟩

theorem iUnit_sq (p : ℕ) : (iUnit p) ^ 2 = -1 := by
  rw [sq]
  ext
  · change (0 : ZMod p) * 0 - 1 * 1 = -1; ring
  · change (0 : ZMod p) * 1 + 1 * 0 = -0; ring

theorem decomp (w : GaussianMod p) :
    w = ⟨w.re, 0⟩ + ⟨w.im, 0⟩ * iUnit p := by
  ext
  · change w.re = w.re + (w.im * 0 - 0 * 1); ring
  · change w.im = 0 + (w.im * 1 + 0 * 0); ring

def constHom (p : ℕ) : ZMod p →+* GaussianMod p where
  toFun c := ⟨c, 0⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' a b := by ext <;> [rfl; exact (add_zero 0).symm]
  map_mul' a b := by
    ext
    · change a * b = a * b - 0 * 0; ring
    · change (0 : ZMod p) = a * 0 + 0 * b; ring

instance instCharP [Fact p.Prime] : CharP (GaussianMod p) p := by
  refine ⟨fun n => ?_⟩
  have hcast : (n : GaussianMod p) = constHom p (n : ZMod p) := by
    rw [← map_natCast (constHom p) n]
  rw [hcast]
  constructor
  · intro h0
    have hre : (n : ZMod p) = 0 := congrArg GaussianMod.re h0
    exact (ZMod.natCast_eq_zero_iff n p).mp hre
  · intro hdvd
    have hre : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hdvd
    rw [hre, map_zero]

end GaussianMod

/-- **Regime 1 (`p % 4 = 1`, Split): Two-Place `ZMod p × ZMod p` Isomorphism & Identity Frobenius:**
    Whenever `p % 4 = 1` and `t : ZMod p` satisfies `t^2 = -1`, `GaussianMod p ≃+* ZMod p × ZMod p`
    via `w ↦ (w.re + t * w.im, w.re - t * w.im)`, producing nontrivial orthogonal place idempotents,
    and the `p`-Frobenius `w ↦ w^p` fixes every element (`w^p = w`). -/
def splitGaussianEquiv {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {t : ZMod p} (ht : t ^ 2 = -1) :
    GaussianMod p ≃+* ZMod p × ZMod p :=
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : ZMod p) ≠ 0 := two_ne hp2
  have ht0 : t ≠ 0 := fun h => by
    rw [h, zero_pow (by decide : 2 ≠ 0)] at ht
    exact (neg_ne_zero.mpr one_ne_zero) ht.symm
  have h2t : (2 * t : ZMod p) ≠ 0 := mul_ne_zero h2 ht0
  let φpos : GaussianMod p →+* ZMod p :=
    { toFun := fun w => w.re + t * w.im
      map_one' := by change (1 : ZMod p) + t * 0 = 1; ring
      map_zero' := by change (0 : ZMod p) + t * 0 = 0; ring
      map_add' := fun x y => by change (x.re + y.re) + t * (x.im + y.im) = _; ring
      map_mul' := fun x y => by
        change (x.re * y.re - x.im * y.im) + t * (x.re * y.im + x.im * y.re) =
          (x.re + t * x.im) * (y.re + t * y.im)
        linear_combination -x.im * y.im * ht }
  let φneg : GaussianMod p →+* ZMod p :=
    { toFun := fun w => w.re - t * w.im
      map_one' := by change (1 : ZMod p) - t * 0 = 1; ring
      map_zero' := by change (0 : ZMod p) - t * 0 = 0; ring
      map_add' := fun x y => by change (x.re + y.re) - t * (x.im + y.im) = _; ring
      map_mul' := fun x y => by
        change (x.re * y.re - x.im * y.im) - t * (x.re * y.im + x.im * y.re) =
          (x.re - t * x.im) * (y.re - t * y.im)
        linear_combination -x.im * y.im * ht }
  { φpos.prod φneg with
    invFun := fun uv => ⟨(uv.1 + uv.2) / 2, (uv.1 - uv.2) / (2 * t)⟩
    left_inv := fun w => by
      apply GaussianMod.ext
      · change ((w.re + t * w.im) + (w.re - t * w.im)) / 2 = w.re
        rw [div_eq_iff h2]; ring
      · change ((w.re + t * w.im) - (w.re - t * w.im)) / (2 * t) = w.im
        rw [div_eq_iff h2t]; ring
    right_inv := fun ⟨u, v⟩ => by
      apply Prod.ext
      · change (u + v) / 2 + t * ((u - v) / (2 * t)) = u
        have hdiv : t * ((u - v) / (2 * t)) = (u - v) / 2 := by
          rw [eq_div_iff h2]
          calc t * ((u - v) / (2 * t)) * 2 = ((u - v) / (2 * t)) * (2 * t) := by ring
            _ = u - v := div_mul_cancel₀ _ h2t
        rw [hdiv, ← add_div, div_eq_iff h2]; ring
      · change (u + v) / 2 - t * ((u - v) / (2 * t)) = v
        have hdiv : t * ((u - v) / (2 * t)) = (u - v) / 2 := by
          rw [eq_div_iff h2]
          calc t * ((u - v) / (2 * t)) * 2 = ((u - v) / (2 * t)) * (2 * t) := by ring
            _ = u - v := div_mul_cancel₀ _ h2t
        rw [hdiv, ← sub_div, div_eq_iff h2]; ring }

theorem split_frobenius_fixes_both_places {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {t : ZMod p} (ht : t ^ 2 = -1) (w : GaussianMod p) :
    w ^ p = w := by
  let e := splitGaussianEquiv hp4 ht
  apply e.injective
  rw [map_pow]
  exact Prod.ext (MarkXI.Witt.frobenius_fixed (e w).1) (MarkXI.Witt.frobenius_fixed (e w).2)

/-- **Regime 2 (`p % 4 = 3`, Inert — e.g. `p = 7`): Zero `𝔽_p` Places, Integral Domain `𝔽_{p^2}`,
    & Conjugate-Swapping Frobenius (`w^p = conj w`):**
    For every prime `p % 4 = 3`:
    1. No `t : ZMod p` satisfies `t^2 = -1`;
    2. `w.re^2 + w.im^2 = 0 → w = 0`, so `GaussianMod p` has no nontrivial idempotents (`e^2 = e → e = 0 ∨ e = 1`);
    3. The `p`-Frobenius satisfies `w^p = GaussianMod.conj p w` (swapping conjugates instead of fixing two `𝔽_p` places). -/
theorem inert_regime_mod4_eq_3 {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3) :
    (¬ ∃ t : ZMod p, t ^ 2 = -1) ∧
    (∀ w : GaussianMod p, w.re ^ 2 + w.im ^ 2 = 0 → w = 0) ∧
    (∀ e : GaussianMod p, e * e = e → e = 0 ∨ e = 1) ∧
    (∀ w : GaussianMod p, w ^ p = GaussianMod.conj p w) := by
  have hp2 : p ≠ 2 := by omega
  have h1m1 : (-1 : ZMod p) ≠ 1 := fun h => two_ne hp2 (by linear_combination -h)
  have hneg1_nonsq : (-1 : ZMod p) ^ ((p - 1) / 2) = -1 := by
    have hodd : ((p - 1) / 2) % 2 = 1 := by omega
    obtain ⟨k, hk⟩ : ∃ k, (p - 1) / 2 = 2 * k + 1 := ⟨((p - 1) / 2) / 2, by omega⟩
    rw [hk, pow_add, pow_mul, pow_one, show (-1 : ZMod p) ^ 2 = 1 by ring, one_pow, one_mul]
  have hno_root : ¬ ∃ t : ZMod p, t ^ 2 = -1 := by
    rintro ⟨t, ht⟩
    have ht0 : t ≠ 0 := fun h => by
      rw [h, zero_pow (by decide : 2 ≠ 0)] at ht
      exact (neg_ne_zero.mpr one_ne_zero) ht.symm
    have h1 : (-1 : ZMod p) ^ ((p - 1) / 2) = 1 := by
      rw [← ht, ← pow_mul, show 2 * ((p - 1) / 2) = p - 1 by omega, MarkXI.Witt.fermat ht0]
    exact h1m1 (hneg1_nonsq.symm.trans h1)
  have haniso : ∀ w : GaussianMod p, w.re ^ 2 + w.im ^ 2 = 0 → w = 0 := by
    intro w hw
    by_cases him : w.im = 0
    · rw [him, zero_pow (by decide : 2 ≠ 0), add_zero] at hw
      exact GaussianMod.ext (eq_zero_of_pow_eq_zero hw) him
    · exfalso
      apply hno_root
      refine ⟨w.re / w.im, ?_⟩
      rw [div_pow, div_eq_iff (pow_ne_zero 2 him)]
      linear_combination hw
  have hidem : ∀ e : GaussianMod p, e * e = e → e = 0 ∨ e = 1 := by
    intro e he
    have hnorm_mul (u v : GaussianMod p) :
        (u * v).re ^ 2 + (u * v).im ^ 2 = (u.re ^ 2 + u.im ^ 2) * (v.re ^ 2 + v.im ^ 2) := by
      change (u.re * v.re - u.im * v.im) ^ 2 + (u.re * v.im + u.im * v.re) ^ 2 = _
      ring
    have hzero : e * (e - 1) = 0 := by linear_combination he
    have hprod0 : (e.re ^ 2 + e.im ^ 2) * ((e - 1).re ^ 2 + (e - 1).im ^ 2) = 0 := by
      rw [← hnorm_mul e (e - 1), hzero]
      simp [show (0 : GaussianMod p).re = 0 from rfl, show (0 : GaussianMod p).im = 0 from rfl]
    rcases mul_eq_zero.mp hprod0 with h0 | h1
    · exact Or.inl (haniso e h0)
    · exact Or.inr (sub_eq_zero.mp (haniso (e - 1) h1))
  have hfrob : ∀ w : GaussianMod p, w ^ p = GaussianMod.conj p w := by
    intro w
    have hi_pow : (GaussianMod.iUnit p) ^ p = -(GaussianMod.iUnit p) := by
      obtain ⟨k, hk⟩ : ∃ k, p = 4 * k + 3 := ⟨p / 4, by omega⟩
      have hi4 : (GaussianMod.iUnit p) ^ 4 = 1 := by
        calc (GaussianMod.iUnit p) ^ 4 = ((GaussianMod.iUnit p) ^ 2) ^ 2 := by ring
          _ = (-1 : GaussianMod p) ^ 2 := by rw [GaussianMod.iUnit_sq]
          _ = 1 := by ring
      have hi3 : (GaussianMod.iUnit p) ^ 3 = -(GaussianMod.iUnit p) := by
        calc (GaussianMod.iUnit p) ^ 3 = (GaussianMod.iUnit p) ^ 2 * GaussianMod.iUnit p := by ring
          _ = -(GaussianMod.iUnit p) := by rw [GaussianMod.iUnit_sq]; ring
      calc (GaussianMod.iUnit p) ^ p
          = (GaussianMod.iUnit p) ^ (4 * k + 3) := congrArg ((GaussianMod.iUnit p) ^ ·) hk
        _ = -(GaussianMod.iUnit p) := by
            rw [pow_add, pow_mul, hi4, one_pow, one_mul, hi3]
    conv_lhs => rw [GaussianMod.decomp w]
    have hadd := add_pow_char (GaussianMod.constHom p w.re)
      (GaussianMod.constHom p w.im * GaussianMod.iUnit p)
    change (GaussianMod.constHom p w.re + GaussianMod.constHom p w.im * GaussianMod.iUnit p) ^ p = _
    rw [hadd, mul_pow, ← map_pow, ← map_pow,
        MarkXI.Witt.frobenius_fixed w.re, MarkXI.Witt.frobenius_fixed w.im, hi_pow]
    ext
    · change w.re + (w.im * -(0 : ZMod p) - 0 * -(1 : ZMod p)) = w.re; ring
    · change 0 + (w.im * -(1 : ZMod p) + 0 * -(0 : ZMod p)) = -w.im; ring
  exact ⟨hno_root, haniso, hidem, hfrob⟩

/-- **Regime 3 (`p = 2`, Ramified): Nonzero Nilpotent Direction `1 + i` & No Place Splitting:**
    In `GaussianMod 2 ≅ 𝔽₂[i] / (i^2 + 1) ≅ 𝔽₂[ε] / (ε^2)`:
    1. `η = ⟨1, 1⟩` (`1 + i`) satisfies `η ≠ 0` and `η^2 = 0` (nonzero nilpotent);
    2. Every idempotent `e ∈ GaussianMod 2` (`e * e = e`) is `0` or `1`, so no two-place product
       decomposition exists at the ramified prime `p = 2`. -/
theorem ramified_regime_at_two :
    let η : GaussianMod 2 := ⟨1, 1⟩
    η ≠ 0 ∧ η ^ 2 = 0 ∧
    (∀ e : GaussianMod 2, e * e = e → e = 0 ∨ e = 1) := by
  refine ⟨by decide, ?_, ?_⟩
  · ext <;> decide
  · intro ⟨a, b⟩ he
    have hre : a * a - b * b = a := congrArg GaussianMod.re he
    fin_cases a <;> fin_cases b
    · exact Or.inl rfl
    · exfalso; exact (by decide : (0 : ZMod 2) * 0 - 1 * 1 ≠ 0) hre
    · exact Or.inr rfl
    · exfalso; exact (by decide : (1 : ZMod 2) * 1 - 1 * 1 ≠ 1) hre

end ShtarkiCarrierAndLocalPrimeAlgebra
end
