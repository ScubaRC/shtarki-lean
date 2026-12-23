import ShtarkiGaussianQuadraticReciprocity

/-!
# `ShtarkiWittDepthAndSelection` (Module 26 — `Mark XII` Optional Depth & Selection Study)

Clean-room `0`-`zorn`, `0`-`AlgebraicClosure`, `0`-`Ultrafilter` `Lean 4.34.1` formalization
strictly separating **arbitrary-depth constant-ghost Witt coordinate separation** from **canonical
place selection and multi-prime route synchronization** (`CHARLIE` & `DELTA` scoping):

1. **Part A — Valuation-Based Constant-Ghost Witt Depth Separation (Independent of Selection):**
   For any split prime `q` (`Generator q b`) and Gaussian integer `x ∈ ℤ[i]`, defines the
   infinite constant-ghost Witt tower `z : ℕ → ℤ[i]` satisfying
   `∑_{j=0}^n q^j * (z j)^(q^(n - j)) = x` for every `n : ℕ`, proves universal existence and
   uniqueness over `ℤ[i]` (`exists_unique_constant_ghost_witt_tower`), and proves the exact
   valuation separation threshold (`witt_tower_valuation_separation`): if `x.im = q^k * b₀` with
   `(b₀ : ZMod q) ≠ 0`, then:
   - for every `j < k`, `value (z j) t = value (z j) (-t)` (indistinguishable mod `q`);
   - at `j = k`, `value (z k) t - value (z k) (-t) = 2 * t * (b₀ : ZMod q) ≠ 0`.
   *(Scope note per `DELTA`: this is the Witt-coordinate reflection of the elementary fact that the
   two `q`-adic embeddings `ℤ[i] → ℤ_q` differ on `x` by `2 * x.im * i`; separation of values is
   not by itself a canonical place selector.)*

2. **Part B — Admissible Target-Reading Criterion, Carry-Power Bridge, `2549 → 5`, & `5 → 13 → 17`:**
   - **`CHARLIE` Admissible Reading Criterion (`admissible_reading_unique_root`):** Once a
     separated coordinate `w` has `(w.im : ZMod q) ≠ 0`, a proposed reading `v : ZMod q` uniquely
     determines `t = (v - w.re) / w.im`, which is a valid place root (`t^2 = -1`) iff
     `((v - w.re) / w.im)^2 = -1`.
   - **Carry-Power Bridge (`carry_power_bridge` & `carry_power_101_5_wired`):** Applies character
     powers `(carryScore P t)^m - 1` to the depth-2 Witt carry readout (expanding empirical
     resolution on the `1,543` all-2-power-tied pairs across `q ≤ 200, p ≤ 3,000` from `88` to
     `1,015 / 1,543` (`65.78%`), while `528` (`34.22%`) remain unresolved at depth 2), and wires
     `101 → 5` end-to-end (`carryScore` evaluates to `(4, 1)` with no zero, resolved at `m = 1`).
   - **Depth-3 `2549 → 5` Resolution (`depth2_blind_2549_5` & `depth3_2549_5_resolved`):** Proves
     every function of `(z₀, z₁) mod 5` ties on `7 + 50i` (`(2, 0)` at both roots), while the third
     constant-ghost Witt coordinate `z₂` separates as `(2, 4)` at roots `(2, 3)` and feeds
     `ShtarkiTwoLegMaster.unlabeled_master` via `z₂^2 - 1 ↦ (3, 0)`.
   - **`CHARLIE` Separation-Is-Not-Synchronization Regression (`separation_not_synchronization_5_13_17`):**
     Records `5 → 13 → 17` under deterministic min-residue selection (`13 ≠ 4` in `ZMod 17` already
     at depth `0`), documenting why local separation does not imply route composition.
-/

set_option autoImplicit false
noncomputable section

namespace ShtarkiWittDepthAndSelection

open Finset MarkXI.Orientation

/-! ## Part A: Arbitrary-Depth Constant-Ghost Witt Tower & Valuation Threshold -/

/-- Truncated `q`-power big-Witt ghost polynomial `Φ_{q^n}(z₀, …, zₙ) = ∑_{j=0}^n q^j z_j^{q^{n-j}}`. -/
def wittGhostPoly {R : Type*} [CommRing R] (q : ℕ) (z : ℕ → R) (n : ℕ) : R :=
  ∑ j ∈ range (n + 1), ((q : R) ^ j) * (z j) ^ (q ^ (n - j))

/-- An infinite sequence `z : ℕ → R` has constant `q`-power ghost readings equal to `x` at every
    depth `n : ℕ` (`z₀ = x`, `z₀^q + q z₁ = x`, `z₀^{q^2} + q z₁^q + q^2 z₂ = x`, …). -/
def IsConstantGhostWittTower {R : Type*} [CommRing R] (q : ℕ) (x : R) (z : ℕ → R) : Prop :=
  ∀ n : ℕ, wittGhostPoly q z n = x

private theorem natCast_pow_gaussian (q n : ℕ) :
    ((q : G) ^ n) = ⟨(q : ℤ) ^ n, 0⟩ := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, pow_succ, ih]
    exact Zsqrtd.ext (by simp) (by simp)

private theorem g_mul_cancel_q_pow {q : ℕ} (hq : q ≠ 0) (n : ℕ) {u v : G}
    (h : ((q : G) ^ n) * u = ((q : G) ^ n) * v) : u = v := by
  have hqn : ((q : ℤ) ^ n) ≠ 0 := pow_ne_zero n (by exact_mod_cast hq)
  rw [natCast_pow_gaussian q n] at h
  have hre : ((q : ℤ) ^ n) * u.re = ((q : ℤ) ^ n) * v.re := by
    simpa using congrArg Zsqrtd.re h
  have him : ((q : ℤ) ^ n) * u.im = ((q : ℤ) ^ n) * v.im := by
    simpa using congrArg Zsqrtd.im h
  exact Zsqrtd.ext (mul_left_cancel₀ hqn hre) (mul_left_cancel₀ hqn him)

/-- Elementary `q`-adic binomial lifting over any commutative ring: for `m ≥ 1`,
    `(q : R)^m ∣ u - v` implies `(q : R)^(m + 1) ∣ u^q - v^q` (because the `i = 1` binomial term
    carries `q * q^m = q^(m+1)` and every `i ≥ 2` term carries `q^(m*i)` with `m*i ≥ 2*m ≥ m+1`). -/
theorem q_pow_dvd_pow_sub_pow {R : Type*} [CommRing R] {q m : ℕ} (hm : 1 ≤ m)
    {u v : R} (hdvd : (q : R) ^ m ∣ u - v) :
    (q : R) ^ (m + 1) ∣ u ^ q - v ^ q := by
  obtain ⟨d, hd⟩ := hdvd
  have hu : u = ((q : R) ^ m * d) + v := by linear_combination hd
  rw [hu, add_pow]
  have hsplit : (∑ i ∈ range (q + 1), ((q : R) ^ m * d) ^ i * v ^ (q - i) * (q.choose i : R)) -
      v ^ q = ∑ j ∈ range q, ((q : R) ^ m * d) ^ (j + 1) * v ^ (q - (j + 1)) *
        (q.choose (j + 1) : R) := by
    rw [sum_range_succ' (fun i => ((q : R) ^ m * d) ^ i * v ^ (q - i) * (q.choose i : R)) q]
    simp
  rw [hsplit]
  apply dvd_sum
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp only [zero_add, pow_one, Nat.choose_one_right]
    refine ⟨d * v ^ (q - 1), ?_⟩
    rw [pow_succ]
    ring
  · have hle : m + 1 ≤ m * (j + 1) := by
      have : 2 ≤ j + 1 := by omega
      calc m + 1 ≤ m + m := by omega
        _ = m * 2 := by ring
        _ ≤ m * (j + 1) := Nat.mul_le_mul_left m this
    obtain ⟨t, ht⟩ : ∃ t, m * (j + 1) = (m + 1) + t := ⟨m * (j + 1) - (m + 1), by omega⟩
    refine ⟨(q : R) ^ t * d ^ (j + 1) * v ^ (q - (j + 1)) * (q.choose (j + 1) : R), ?_⟩
    rw [mul_pow, ← pow_mul, ht, pow_add]
    ring

/-- Iterating `q_pow_dvd_pow_sub_pow` `r` times lifts `(q : R)^m ∣ u - v` (`m ≥ 1`) to
    `(q : R)^(m + r) ∣ u^(q^r) - v^(q^r)`. -/
theorem q_pow_dvd_pow_q_pow_sub {R : Type*} [CommRing R] {q m : ℕ} (hm : 1 ≤ m)
    (r : ℕ) {u v : R} (hdvd : (q : R) ^ m ∣ u - v) :
    (q : R) ^ (m + r) ∣ u ^ (q ^ r) - v ^ (q ^ r) := by
  induction r with
  | zero =>
    simpa using hdvd
  | succ r ih =>
    have hm_r : 1 ≤ m + r := by omega
    have hstep := q_pow_dvd_pow_sub_pow hm_r ih
    simpa only [Nat.add_assoc, pow_succ, pow_mul] using hstep

private theorem split_fermat_q_pow {q : ℕ} [Fact q.Prime] {b : G} (hb : Generator q b)
    (w : G) (r : ℕ) :
    (q : G) ^ (r + 1) ∣ w ^ (q ^ r) - w ^ (q ^ (r + 1)) := by
  have hbase : (q : G) ^ 1 ∣ w - w ^ q := by simpa using split_fermat hb w
  have hlift := q_pow_dvd_pow_q_pow_sub (le_refl 1) r hbase
  have hexp : (w ^ q) ^ (q ^ r) = w ^ (q ^ (r + 1)) := by
    rw [← pow_mul, ← pow_succ']
  rwa [Nat.add_comm 1 r, hexp] at hlift

private def buildWittStep {q : ℕ} [Fact q.Prime] {b : G} (hb : Generator q b) (x : G) :
    (n : ℕ) → { f : ℕ → G // ∀ k ≤ n, wittGhostPoly q f k = x }
  | 0 =>
    ⟨fun _ => x, by
      intro k hk
      have hk0 : k = 0 := Nat.le_zero.mp hk
      subst hk0
      simp [wittGhostPoly]⟩
  | n + 1 =>
    let prev := buildWittStep hb x n
    let f := prev.1
    have hf_n : wittGhostPoly q f n = x := prev.2 n (le_refl n)
    let rem : G := x - ∑ j ∈ range (n + 1), ((q : G) ^ j) * (f j) ^ (q ^ (n + 1 - j))
    have hdvd_rem : (q : G) ^ (n + 1) ∣ rem := by
      have hrew : rem = ∑ j ∈ range (n + 1),
          ((q : G) ^ j) * ((f j) ^ (q ^ (n - j)) - (f j) ^ (q ^ (n + 1 - j))) := by
        dsimp [rem]
        rw [← hf_n, wittGhostPoly, ← sum_sub_distrib]
        refine sum_congr rfl fun j _ => ?_
        ring
      rw [hrew]
      apply dvd_sum
      intro j hj
      have hle : j ≤ n := by have := mem_range.mp hj; omega
      have hsub : n + 1 - j = (n - j) + 1 := by omega
      rw [hsub]
      obtain ⟨c, hc⟩ := split_fermat_q_pow hb (f j) (n - j)
      refine ⟨c, ?_⟩
      rw [hc, ← mul_assoc, ← pow_add, show j + (n - j + 1) = n + 1 by omega]
    let zn1 : G := Classical.choose hdvd_rem
    have hzn1 : ((q : G) ^ (n + 1)) * zn1 = rem := (Classical.choose_spec hdvd_rem).symm
    let g : ℕ → G := fun m => if m = n + 1 then zn1 else f m
    ⟨g, by
      intro k hk
      rcases Nat.of_le_succ hk with hle | rfl
      · have hcong : wittGhostPoly q g k = wittGhostPoly q f k := by
          unfold wittGhostPoly
          refine sum_congr rfl fun j hj => ?_
          have hj_ne : j ≠ n + 1 := by have := mem_range.mp hj; omega
          simp [g, hj_ne]
        exact hcong.trans (prev.2 k hle)
      · unfold wittGhostPoly
        rw [sum_range_succ]
        have hsum_eq : (∑ j ∈ range (n + 1), ((q : G) ^ j) * (g j) ^ (q ^ (n + 1 - j))) =
            ∑ j ∈ range (n + 1), ((q : G) ^ j) * (f j) ^ (q ^ (n + 1 - j)) := by
          refine sum_congr rfl fun j hj => ?_
          have hj_ne : j ≠ n + 1 := by have := mem_range.mp hj; omega
          simp [g, hj_ne]
        rw [hsum_eq]
        simp only [g, ↓reduceIte, Nat.sub_self, pow_zero, pow_one, hzn1]
        dsimp [rem]
        ring⟩

/-- **Universal Integrality & Uniqueness of the Infinite Constant-Ghost Witt Tower (`CHARLIE` 26A.1):**
    For every split prime `q` (`Generator q b`) and every Gaussian integer `x : ℤ[i]`, there exists
    a unique infinite sequence `z : ℕ → ℤ[i]` of integral Witt coordinates whose constant-ghost
    equations `∑_{j=0}^n q^j z_j^{q^{n-j}} = x` hold for every `n : ℕ`. -/
theorem exists_unique_constant_ghost_witt_tower {q : ℕ} [Fact q.Prime] {b : G}
    (hb : Generator q b) (x : G) :
    ∃! z : ℕ → G, IsConstantGhostWittTower q x z := by
  have hq0 : q ≠ 0 := (Fact.out : q.Prime).ne_zero
  let z : ℕ → G := fun n => (buildWittStep hb x n).1 n
  have hagree : ∀ m n : ℕ, m ≤ n → (buildWittStep hb x n).1 m = z m := by
    intro m n hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d with
    | zero => rfl
    | succ d ih =>
      have hm_ne : m ≠ m + d + 1 := by omega
      change (if m = m + d + 1 then _ else (buildWittStep hb x (m + d)).1 m) = z m
      simp only [hm_ne, ↓reduceIte]
      exact ih (Nat.le_add_right m d)
  have hz : IsConstantGhostWittTower q x z := by
    intro n
    have h1 := (buildWittStep hb x n).2 n (le_refl n)
    have hcong : wittGhostPoly q z n = wittGhostPoly q (buildWittStep hb x n).1 n := by
      unfold wittGhostPoly
      refine sum_congr rfl fun j hj => ?_
      have hle : j ≤ n := by have := mem_range.mp hj; omega
      rw [hagree j n hle]
    exact hcong.trans h1
  refine ⟨z, hz, ?_⟩
  intro w hw
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have heq := (hw n).trans (hz n).symm
    unfold wittGhostPoly at heq
    rw [sum_range_succ, sum_range_succ] at heq
    have hprefix : (∑ j ∈ range n, ((q : G) ^ j) * (w j) ^ (q ^ (n - j))) =
        ∑ j ∈ range n, ((q : G) ^ j) * (z j) ^ (q ^ (n - j)) := by
      refine sum_congr rfl fun j hj => ?_
      rw [ih j (mem_range.mp hj)]
    rw [hprefix, Nat.sub_self, pow_zero, pow_one, pow_one] at heq
    exact g_mul_cancel_q_pow hq0 n (add_left_cancel heq)

private theorem witt_conj_diff_eq {q : ℕ} {x : G} {z : ℕ → G}
    (hz : IsConstantGhostWittTower q x z) (n : ℕ) :
    ∑ j ∈ range (n + 1), ((q : G) ^ j) * ((z j) ^ (q ^ (n - j)) - (star (z j)) ^ (q ^ (n - j))) =
      x - star x := by
  have h1 := hz n
  have h2 := congrArg (starRingEnd G) (hz n)
  unfold wittGhostPoly at h1 h2
  simp only [map_sum, map_mul, map_pow, map_natCast, starRingEnd_apply] at h2
  rw [← h2, ← h1, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  ring

private theorem x_sub_star_eq_im (x : G) : x - star x = ⟨0, 2 * x.im⟩ :=
  Zsqrtd.ext (by simp) (by simp; ring)

private theorem witt_tower_conj_divisibility {q : ℕ} [Fact q.Prime] {x : G} {z : ℕ → G}
    (hz : IsConstantGhostWittTower q x z) {k : ℕ} {b₀ : ℤ}
    (him : x.im = (q : ℤ) ^ k * b₀) :
    ∀ n < k, (q : G) ^ (k - n) ∣ z n - star (z n) := by
  have hq0 : q ≠ 0 := (Fact.out : q.Prime).ne_zero
  have hx_diff : x - star x = ((q : G) ^ k) * ⟨0, 2 * b₀⟩ := by
    rw [x_sub_star_eq_im, him, natCast_pow_gaussian q k]
    exact Zsqrtd.ext (by simp) (by simp; ring)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hnk
    have hsum := witt_conj_diff_eq hz n
    rw [sum_range_succ, Nat.sub_self, pow_zero, pow_one, pow_one, hx_diff] at hsum
    have hprefix_dvd : (q : G) ^ k ∣
        ∑ j ∈ range n, ((q : G) ^ j) * ((z j) ^ (q ^ (n - j)) - (star (z j)) ^ (q ^ (n - j))) := by
      apply dvd_sum
      intro j hj
      have hjn : j < n := mem_range.mp hj
      have hjk : j < k := lt_trans hjn hnk
      have hj_dvd := ih j hjn hjk
      have h1 : 1 ≤ k - j := by omega
      have hlift := q_pow_dvd_pow_q_pow_sub h1 (n - j) hj_dvd
      obtain ⟨c, hc⟩ := hlift
      obtain ⟨t, ht⟩ : ∃ t, j + ((k - j) + (n - j)) = k + t := ⟨n - j, by omega⟩
      refine ⟨(q : G) ^ t * c, ?_⟩
      rw [hc, ← mul_assoc, ← pow_add, ht, pow_add, mul_assoc]
    obtain ⟨p, hp⟩ := hprefix_dvd
    have hrem : ((q : G) ^ n) * (z n - star (z n)) =
        ((q : G) ^ n) * (((q : G) ^ (k - n)) * (⟨0, 2 * b₀⟩ - p)) := by
      have hk_split : (q : G) ^ k = ((q : G) ^ n) * ((q : G) ^ (k - n)) := by
        rw [← pow_add, show n + (k - n) = k by omega]
      have hlin : ((q : G) ^ n) * (z n - star (z n)) =
          ((q : G) ^ k) * ⟨0, 2 * b₀⟩ - ((q : G) ^ k) * p := by
        rw [hp] at hsum
        linear_combination hsum
      rw [hlin, hk_split]
      ring
    exact ⟨⟨0, 2 * b₀⟩ - p, g_mul_cancel_q_pow hq0 n hrem⟩

/-- **Valuation-Based Constant-Ghost Witt Depth Separation Theorem (`CHARLIE` 26A.2):**
    Let `q` be an odd split prime (`Generator q b`), `t = root q b`, and `z : ℕ → ℤ[i]` satisfy
    `IsConstantGhostWittTower q x z`. If `x.im = q^k * b₀` with `(b₀ : ZMod q) ≠ 0`, then:
    1. For every coordinate index `j < k`, `value (z j) t = value (z j) (-t)`;
    2. At index `j = k`, `value (z k) t - value (z k) (-t) = 2 * t * (b₀ : ZMod q) ≠ 0`. -/
theorem witt_tower_valuation_separation {q : ℕ} [Fact q.Prime] {b : G}
    (hb : Generator q b) {x : G} {z : ℕ → G} (hz : IsConstantGhostWittTower q x z)
    {k : ℕ} {b₀ : ℤ} (him : x.im = (q : ℤ) ^ k * b₀) (hb₀ : (b₀ : ZMod q) ≠ 0) :
    let t := root q b
    (∀ j < k, value (z j) t = value (z j) (-t)) ∧
    value (z k) t - value (z k) (-t) = 2 * t * (b₀ : ZMod q) ∧
    2 * t * (b₀ : ZMod q) ≠ 0 := by
  have hq0 : q ≠ 0 := (Fact.out : q.Prime).ne_zero
  let t := root q b
  have ht : t ^ 2 = -1 := (root_spec hb).1
  have hval_diff (w : G) : value w t - value w (-t) = atRoot ht (w - star w) := by
    rw [map_sub, atRoot_apply, atRoot_apply]
    unfold value
    simp
  have hq_ker (c : G) : atRoot ht ((q : G) * c) = 0 := by
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  have hprev := witt_tower_conj_divisibility hz him
  refine ⟨?_, ?_, ?_⟩
  · intro j hjk
    obtain ⟨c, hc⟩ := hprev j hjk
    have hpos : 1 ≤ k - j := by omega
    obtain ⟨m, hm⟩ : ∃ m, k - j = 1 + m := ⟨k - j - 1, by omega⟩
    have hmul : z j - star (z j) = (q : G) * ((q : G) ^ m * c) := by
      rw [hc, hm, pow_add, pow_one, mul_assoc]
    apply sub_eq_zero.mp
    rw [hval_diff, hmul, hq_ker]
  · have hx_diff : x - star x = ((q : G) ^ k) * ⟨0, 2 * b₀⟩ := by
      rw [x_sub_star_eq_im, him, natCast_pow_gaussian q k]
      exact Zsqrtd.ext (by simp) (by simp; ring)
    have hsum := witt_conj_diff_eq hz k
    rw [sum_range_succ, Nat.sub_self, pow_zero, pow_one, pow_one, hx_diff] at hsum
    have hprefix_dvd : (q : G) ^ (k + 1) ∣
        ∑ j ∈ range k, ((q : G) ^ j) * ((z j) ^ (q ^ (k - j)) - (star (z j)) ^ (q ^ (k - j))) := by
      apply dvd_sum
      intro j hj
      have hjk : j < k := mem_range.mp hj
      have hj_dvd := hprev j hjk
      have h1 : 1 ≤ k - j := by omega
      obtain ⟨c, hc⟩ := q_pow_dvd_pow_q_pow_sub h1 (k - j) hj_dvd
      obtain ⟨r, hr⟩ : ∃ r, j + ((k - j) + (k - j)) = (k + 1) + r := ⟨k - j - 1, by omega⟩
      refine ⟨(q : G) ^ r * c, ?_⟩
      rw [hc, ← mul_assoc, ← pow_add, hr, pow_add, mul_assoc]
    obtain ⟨p, hp⟩ := hprefix_dvd
    have hrem : ((q : G) ^ k) * ((z k - star (z k)) - ⟨0, 2 * b₀⟩) =
        ((q : G) ^ k) * (-(q : G) * p) := by
      rw [hp, pow_succ] at hsum
      linear_combination hsum
    have hmod := g_mul_cancel_q_pow hq0 k hrem
    have heq : z k - star (z k) = ⟨0, 2 * b₀⟩ + (q : G) * (-p) := by
      linear_combination hmod
    rw [hval_diff, heq, map_add, hq_ker, add_zero, atRoot_apply]
    unfold value
    simp
    ring
  · have ht_ne : t ≠ 0 := by
      intro h0; rw [h0, zero_pow (by decide : 2 ≠ 0)] at ht
      exact (neg_ne_zero.mpr one_ne_zero) ht.symm
    exact mul_ne_zero (mul_ne_zero (two_ne hb.odd) ht_ne) hb₀

/-! ## Part B: Admissible Reading Criterion, Carry-Power Bridge, `2549 → 5`, & `5 → 13 → 17` -/

/-- Proposed root recovery `(v - w.re) / w.im` from a separated coordinate `w` and target reading `v`. -/
def recoveredRoot (q : ℕ) [Fact q.Prime] (w : G) (v : ZMod q) : ZMod q :=
  (v - (w.re : ZMod q)) / (w.im : ZMod q)

/-- **`CHARLIE` Admissible Target-Reading Uniqueness Criterion (`admissible_reading_unique_root`):**
    When a separated coordinate `w : ℤ[i]` has `(w.im : ZMod q) ≠ 0`, a proposed reading
    `v : ZMod q` is realized by a unique root `t` of `t^2 = -1` (`value w t = v`) if and only if
    `(recoveredRoot q w v)^2 = -1`, in which case that unique root is `recoveredRoot q w v`. -/
theorem admissible_reading_unique_root {q : ℕ} [Fact q.Prime] {w : G}
    (hB : (w.im : ZMod q) ≠ 0) (v : ZMod q) :
    ((∃ t : ZMod q, t ^ 2 = -1 ∧ value w t = v) ↔ (recoveredRoot q w v) ^ 2 = -1) ∧
    ((recoveredRoot q w v) ^ 2 = -1 →
      ∃! t : ZMod q, t ^ 2 = -1 ∧ value w t = v) := by
  have heq_iff (t : ZMod q) : value w t = v ↔ t = recoveredRoot q w v := by
    unfold value recoveredRoot
    rw [eq_div_iff hB]
    exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨t, ht, hv⟩
    rwa [← (heq_iff t).mp hv]
  · intro hsq
    exact ⟨recoveredRoot q w v, hsq, (heq_iff _).mpr rfl⟩
  · intro hsq
    refine ⟨recoveredRoot q w v, ⟨hsq, (heq_iff _).mpr rfl⟩, ?_⟩
    rintro t ⟨_, hv⟩
    exact (heq_iff t).mp hv

/-- Power-character score on the depth-2 integral carry readout (`(carryScore P t)^m - 1`). -/
def carryPowerScore {q : ℕ} (m : ℕ) (P : ShtarkiTwoLegMaster.Bridge.Whole) (t : ZMod q) : ZMod q :=
  ShtarkiTwoLegMaster.Bridge.carryScore P t ^ m - 1

private theorem unique_chosen_of_sep {q : ℕ} [Fact q.Prime] {t : ZMod q} (ht : t ^ 2 = -1)
    (score : ZMod q → ZMod q)
    (he : (score t = 0 ∧ score (-t) ≠ 0) ∨ (score (-t) = 0 ∧ score t ≠ 0)) :
    ∃! z, ShtarkiTwoLegMaster.Chosen q score z := by
  have one_root (x : ZMod q) (hx : x ^ 2 = -1) (hz : score x = 0)
      (ho : score (-x) ≠ 0) : ∃! z, ShtarkiTwoLegMaster.Chosen q score z := by
    refine ⟨x, ⟨hx, hz⟩, ?_⟩
    rintro z ⟨hs, h⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hs.trans hx.symm) with rfl | e
    · rfl
    · exact (ho (e ▸ h)).elim
  rcases he with h | h
  · exact one_root t ht h.1 h.2
  · exact one_root (-t) (by rw [neg_sq, ht]) h.1 (by rw [neg_neg]; exact h.2)

/-- **Depth-2 Carry-Power Bridge (`carry_power_bridge`):**
    Applies character powers `(carryScore P t)^m - 1` (represented in `ℤ[i]` by `g^m - 1` where
    `Represents q d g`) to the depth-2 integral carry readout `Readout p q a d P`.
    *(Coverage note per `DELTA`: on the `1,543` all-2-power-tied pairs across `q ≤ 200, p ≤ 3,000`,
    combining zero-carry and 2-Sylow carry powers resolves `1,015 / 1,543` (`65.78%`), while
    `528 / 1,543` (`34.22%`) remain tied at depth 2.)* -/
theorem carry_power_bridge {p q m : ℕ} [Fact p.Prime] [Fact q.Prime]
    {a b d g : ShtarkiTwoLegMaster.O} {P : ShtarkiTwoLegMaster.Bridge.Whole}
    (hne : p ≠ q) (ha : Generator p a) (hb : Generator q b)
    (hP : ShtarkiTwoLegMaster.Bridge.Readout p q a d P)
    (hg : ShtarkiTwoLegMaster.Represents q d g)
    (hsep : (ShtarkiTwoLegMaster.ev g (root q b) ^ m = 1 ∧
              ShtarkiTwoLegMaster.ev g (-root q b) ^ m ≠ 1) ∨
            (ShtarkiTwoLegMaster.ev g (-root q b) ^ m = 1 ∧
              ShtarkiTwoLegMaster.ev g (root q b) ^ m ≠ 1)) :
    ∃ c : ShtarkiTwoLegMaster.O, (c = b ∨ c = ShtarkiTwoLegMaster.mirror b) ∧
      ∃ r : ℤ, ShtarkiTwoLegMaster.Bridge.Wired p q a d c (g ^ m - 1) r P
        (carryPowerScore m P) := by
  have hrep : ∀ t : ZMod q, t ^ 2 = -1 →
      carryPowerScore m P t = ShtarkiTwoLegMaster.ev (g ^ m - 1) t := by
    intro t ht
    have h1 : ShtarkiTwoLegMaster.Bridge.carryScore P t = ShtarkiTwoLegMaster.ev g t := by
      rw [(hP.scores t ht).2]
      simp only [ShtarkiTwoLegMaster.ev, hg.1, hg.2]
    have hev (w : ShtarkiTwoLegMaster.O) : ShtarkiTwoLegMaster.ev w t = atRoot ht w :=
      (atRoot_apply ht w).symm
    rw [carryPowerScore, h1, hev, hev, map_sub, map_pow, map_one]
  apply ShtarkiTwoLegMaster.Bridge.assemble hne ha hb hP (carryPowerScore m P) hrep
  apply unique_chosen_of_sep (root_spec hb).1 (carryPowerScore m P)
  have ht_pos : (root q b) ^ 2 = -1 := (root_spec hb).1
  have ht_neg : (-root q b) ^ 2 = -1 := by rw [neg_sq, ht_pos]
  have hscore_eq (t : ZMod q) (ht : t ^ 2 = -1) :
      carryPowerScore m P t = ShtarkiTwoLegMaster.ev g t ^ m - 1 := by
    rw [carryPowerScore, (hP.scores t ht).2]
    simp only [ShtarkiTwoLegMaster.ev, hg.1, hg.2]
  rw [hscore_eq _ ht_pos, hscore_eq _ ht_neg]
  rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨sub_eq_zero.mpr h1, sub_ne_zero.mpr h2⟩
  · exact Or.inr ⟨sub_eq_zero.mpr h1, sub_ne_zero.mpr h2⟩

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance : Fact (Nat.Prime 101) := ⟨by decide⟩
local instance : Fact (Nat.Prime 2549) := ⟨by norm_num⟩

def d101_5 : G :=
  ⟨(ShtarkiTwoLegExtensions.g101.re - (ShtarkiTwoLegExtensions.g101 ^ 5).re) / 5,
   (ShtarkiTwoLegExtensions.g101.im - (ShtarkiTwoLegExtensions.g101 ^ 5).im) / 5⟩

def gRep101_5 : G := ⟨0, 2⟩

/-- **Concrete Carry-Power End-to-End Wiring (`101 → 5`, `carry_power_101_5_wired`):**
    On `101 → 5` (`g101 = -1 + 10i`, `5 ∣ 10`), all first-residue power tests tie (`(4, 4)`), AND
    `carryScore` evaluates to `(4, 1)` at roots `(2, 3)` — neither root vanishes, so `Mark XI`'s
    zero-carry criterion (`(normSq g : ZMod 5) = 0`) does not apply (`normSq ⟨0, 2⟩ = 4 ≠ 0 mod 5`).
    Applying `carry_power_bridge` at `m = 1` (`carryScore P t - 1`) selects `t = 3` (`g5 = -1 + 2i`)
    and wires `101 → 5` end-to-end into `ShtarkiTwoLegMaster.Bridge.Wired`. -/
theorem carry_power_101_5_wired :
    let P := ShtarkiTwoLegMaster.Bridge.integral 101 5 ShtarkiTwoLegExtensions.g101 d101_5
    ShtarkiTwoLegMaster.Bridge.carryScore P (2 : ZMod 5) = 4 ∧
    ShtarkiTwoLegMaster.Bridge.carryScore P (3 : ZMod 5) = 1 ∧
    (ShtarkiTwoLegMaster.normSq gRep101_5 : ZMod 5) ≠ 0 ∧
    ∃ r : ℤ, ShtarkiTwoLegMaster.Bridge.Wired 101 5
      ShtarkiTwoLegExtensions.g101 d101_5 ShtarkiTwoLegExtensions.g5 (gRep101_5 ^ 1 - 1) r P
      (carryPowerScore 1 P) := by
  let P := ShtarkiTwoLegMaster.Bridge.integral 101 5 ShtarkiTwoLegExtensions.g101 d101_5
  have hcarry : ShtarkiTwoLegMaster.IsCarry 5 ShtarkiTwoLegExtensions.g101 d101_5 := by
    unfold ShtarkiTwoLegMaster.IsCarry d101_5
    apply Zsqrtd.ext <;> decide
  have ha : Generator 101 ShtarkiTwoLegExtensions.g101 := by
    refine ⟨by decide, ?_, by decide⟩
    rw [primary_iff]; decide
  have hb : Generator 5 ShtarkiTwoLegExtensions.g5 := by
    refine ⟨by decide, ?_, by decide⟩
    rw [primary_iff]; decide
  have hP := ShtarkiTwoLegMaster.Bridge.build_readout (by decide : 101 ≠ 5) ha hb hcarry
  have hg : ShtarkiTwoLegMaster.Represents 5 d101_5 gRep101_5 := by
    unfold ShtarkiTwoLegMaster.Represents d101_5 gRep101_5
    decide
  have h2 : (2 : ZMod 5) ^ 2 = -1 := by decide
  have h3 : (3 : ZMod 5) ^ 2 = -1 := by decide
  have hc2 : ShtarkiTwoLegMaster.Bridge.carryScore P (2 : ZMod 5) = 4 := by
    rw [(hP.scores 2 h2).2]; decide
  have hc3 : ShtarkiTwoLegMaster.Bridge.carryScore P (3 : ZMod 5) = 1 := by
    rw [(hP.scores 3 h3).2]; decide
  have hroot5 : root 5 ShtarkiTwoLegExtensions.g5 = (3 : ZMod 5) := by
    unfold root ShtarkiTwoLegExtensions.g5
    rw [div_eq_iff (by decide)]
    decide
  have hsep : (ShtarkiTwoLegMaster.ev gRep101_5 (root 5 ShtarkiTwoLegExtensions.g5) ^ 1 = 1 ∧
        ShtarkiTwoLegMaster.ev gRep101_5 (-root 5 ShtarkiTwoLegExtensions.g5) ^ 1 ≠ 1) ∨
      (ShtarkiTwoLegMaster.ev gRep101_5 (-root 5 ShtarkiTwoLegExtensions.g5) ^ 1 = 1 ∧
        ShtarkiTwoLegMaster.ev gRep101_5 (root 5 ShtarkiTwoLegExtensions.g5) ^ 1 ≠ 1) := by
    rw [hroot5]
    left
    decide
  obtain ⟨c, hc, r, hw⟩ := carry_power_bridge (m := 1) (by decide : 101 ≠ 5) ha hb hP hg hsep
  have hc_eq : c = ShtarkiTwoLegExtensions.g5 := by
    rcases hc with rfl | hmir
    · rfl
    · exfalso
      have hchosen := hw.selection.chosen
      have hdst := hw.selection.frame.dstZero
      rw [hmir, ShtarkiTwoLegMaster.ev_mirror] at hdst
      have hroots : ∀ x : ZMod 5, x ^ 2 = -1 → x = 2 ∨ x = 3 := by decide
      rcases hroots ((r : ZMod 5) - 1) hchosen.1 with hr2 | hr3
      · have : carryPowerScore 1 P (2 : ZMod 5) ≠ 0 := by rw [carryPowerScore, hc2]; decide
        exact this (hr2 ▸ hchosen.2)
      · rw [hr3] at hdst
        exact (by decide : ShtarkiTwoLegMaster.ev ShtarkiTwoLegExtensions.g5 (-(3 : ZMod 5)) ≠ 0) hdst
  subst hc_eq
  exact ⟨hc2, hc3, by decide, r, hw⟩

def z0_2549 : G := ShtarkiTwoLegExtensions.g2549

def z1_2549 : G :=
  ⟨(z0_2549.re - (z0_2549 ^ 5).re) / 5,
   (z0_2549.im - (z0_2549 ^ 5).im) / 5⟩

def z2_2549 : G :=
  ⟨(z0_2549.re - (z0_2549 ^ 25).re - 5 * (z1_2549 ^ 5).re) / 25,
   (z0_2549.im - (z0_2549 ^ 25).im - 5 * (z1_2549 ^ 5).im) / 25⟩

def gRepZ2_2549_5 : G := ⟨-2, 2⟩

/-- **Depth-2 Blindness on `2549 → 5` (`depth2_blind_2549_5`):**
    Because `v₅(Im(7 + 50i)) = v₅(50) = 2`, both of the first two constant-ghost Witt coordinates
    `(z₀, z₁)` agree at the two conjugate roots `2, 3 : ZMod 5` (`(2, 0)` at both roots), so every
    function `f : ZMod 5 × ZMod 5 → α` of the depth-2 observation pair ties identically. -/
theorem depth2_blind_2549_5 {α : Type*} (f : ZMod 5 × ZMod 5 → α) :
    z0_2549 ^ 5 + (5 : G) * z1_2549 = z0_2549 ∧
    (value z0_2549 (2 : ZMod 5), value z1_2549 (2 : ZMod 5)) = (2, 0) ∧
    (value z0_2549 (3 : ZMod 5), value z1_2549 (3 : ZMod 5)) = (2, 0) ∧
    f (value z0_2549 (2 : ZMod 5), value z1_2549 (2 : ZMod 5)) =
      f (value z0_2549 (3 : ZMod 5), value z1_2549 (3 : ZMod 5)) := by
  have hg1 : z0_2549 ^ 5 + (5 : G) * z1_2549 = z0_2549 := by
    apply Zsqrtd.ext <;> decide
  have hp2 : (value z0_2549 (2 : ZMod 5), value z1_2549 (2 : ZMod 5)) = (2, 0) := by decide
  have hp3 : (value z0_2549 (3 : ZMod 5), value z1_2549 (3 : ZMod 5)) = (2, 0) := by decide
  exact ⟨hg1, hp2, hp3, by rw [hp2, hp3]⟩

/-- **Depth-3 Constant-Ghost Witt Separation & `Resolved` Wiring on `2549 → 5` (`depth3_2549_5_resolved`):**
    At depth `k₀ = 2` (the third constant-ghost Witt coordinate `z₂`, satisfying
    `z₀^25 + 5 * z₁^5 + 25 * z₂ = z₀`), `z₂` evaluates to `(2, 4)` at roots `(2, 3)` (difference
    `2 - 4 = 3 = 2 * 2 * (50 / 25) mod 5`), and the uniform quadratic score `(value z₂ t)^2 - 1`
    evaluates to `(3, 0)`, feeding `ShtarkiTwoLegMaster.unlabeled_master` to select `g5 = -1 + 2i`
    with exact mirror gap `0` vs `Real.log 5`. -/
theorem depth3_2549_5_resolved :
    z0_2549 ^ 25 + (5 : G) * z1_2549 ^ 5 + (25 : G) * z2_2549 = z0_2549 ∧
    value z2_2549 (2 : ZMod 5) = 2 ∧
    value z2_2549 (3 : ZMod 5) = 4 ∧
    ((value z2_2549 (2 : ZMod 5)) ^ 2 - 1 = 3 ∧ (value z2_2549 (3 : ZMod 5)) ^ 2 - 1 = 0) ∧
    ∃ r : ℤ, ShtarkiTwoLegMaster.Resolved 2549 5
      z0_2549 ShtarkiTwoLegExtensions.g5 (gRepZ2_2549_5 ^ 2 - 1) r
      (fun t : ZMod 5 => (value z2_2549 t) ^ 2 - 1) := by
  have hg2 : z0_2549 ^ 25 + (5 : G) * z1_2549 ^ 5 + (25 : G) * z2_2549 = z0_2549 := by
    apply Zsqrtd.ext <;> decide
  have hv2 : value z2_2549 (2 : ZMod 5) = 2 := by decide
  have hv3 : value z2_2549 (3 : ZMod 5) = 4 := by decide
  have ha : Generator 2549 z0_2549 := by
    refine ⟨by decide, ?_, by decide⟩
    rw [primary_iff]; decide
  have hb : Generator 5 ShtarkiTwoLegExtensions.g5 := by
    refine ⟨by decide, ?_, by decide⟩
    rw [primary_iff]; decide
  let score : ZMod 5 → ZMod 5 := fun t => (value z2_2549 t) ^ 2 - 1
  have hrep : ∀ t : ZMod 5, t ^ 2 = -1 →
      score t = ShtarkiTwoLegMaster.ev (gRepZ2_2549_5 ^ 2 - 1) t := by
    intro t ht
    have hroots : ∀ x : ZMod 5, x ^ 2 = -1 → x = 2 ∨ x = 3 := by decide
    rcases hroots t ht with rfl | rfl <;> decide
  have hsel : ∃! t : ZMod 5, ShtarkiTwoLegMaster.Chosen 5 score t := by
    refine ⟨3, ⟨by decide, by dsimp [score]; rw [hv3]; decide⟩, ?_⟩
    rintro t ⟨ht, h0⟩
    have hroots : ∀ x : ZMod 5, x ^ 2 = -1 → x = 2 ∨ x = 3 := by decide
    rcases hroots t ht with rfl | rfl
    · exfalso
      have hne : score 2 ≠ 0 := by dsimp [score]; rw [hv2]; decide
      exact hne h0
    · rfl
  obtain ⟨c, hc, r, hres⟩ := ShtarkiTwoLegMaster.unlabeled_master (by decide : 2549 ≠ 5)
    (ShtarkiTwoLegMaster.Bridge.place_of_generator ha)
    (ShtarkiTwoLegMaster.Bridge.place_of_generator hb) score hrep hsel
  have hc_eq : c = ShtarkiTwoLegExtensions.g5 := by
    rcases hc with rfl | hmir
    · rfl
    · exfalso
      have hchosen := hres.chosen
      have hdst := hres.frame.dstZero
      rw [hmir, ShtarkiTwoLegMaster.ev_mirror] at hdst
      have hr3 : (r : ZMod 5) - 1 = 3 := (hsel.unique hchosen ⟨by decide, by dsimp [score]; rw [hv3]; decide⟩)
      rw [hr3] at hdst
      exact (by decide : ShtarkiTwoLegMaster.ev ShtarkiTwoLegExtensions.g5 (-(3 : ZMod 5)) ≠ 0) hdst
  subst hc_eq
  exact ⟨hg2, hv2, hv3, ⟨by rw [hv2]; decide, by rw [hv3]; decide⟩, r, hres⟩

/-- Deterministic least-nonnegative residue selector between the two roots `{t, -t}` of `-1`:
    picks whichever root yields the smaller `.val` in `{0, …, q - 1}` when `value x t ≠ value x (-t)`. -/
def minResidueSelect {q : ℕ} (x : G) (t : ZMod q) : ZMod q :=
  if (value x t).val < (value x (-t)).val then t else -t

/-- **`CHARLIE` Separation-Is-Not-Synchronization Regression (`separation_not_synchronization_5_13_17`):**
    Under the deterministic depth-0 least-residue selector (`minResidueSelect`):
    - `5 → 13`: `g5 = -1 + 2i` evaluates to `(9, 2)` at roots `(5, 8)` and selects `8` (`star g13 = 3 - 2i`);
    - `13 → 17`: `star g13 = 3 - 2i` evaluates to `(12, 11)` at roots `(4, 13)` and selects `13`;
    - Direct `5 → 17`: `g5 = -1 + 2i` evaluates to `(7, 8)` at roots `(4, 13)` and selects `4 ≠ 13`.
    All three pairs separate already at depth `0`, demonstrating that separation of conjugate
    readings does not by itself synchronize three-prime routes. -/
theorem separation_not_synchronization_5_13_17 :
    let a5 := ShtarkiTwoLegExtensions.g5
    let b13 := ShtarkiTwoLegExtensions.g13
    (value a5 (5 : ZMod 13) = 9 ∧ value a5 (8 : ZMod 13) = 2 ∧
      minResidueSelect a5 (5 : ZMod 13) = (8 : ZMod 13) ∧
      value (star b13) (8 : ZMod 13) = 0) ∧
    (value (star b13) (4 : ZMod 17) = 12 ∧ value (star b13) (13 : ZMod 17) = 11 ∧
      minResidueSelect (star b13) (4 : ZMod 17) = (13 : ZMod 17)) ∧
    (value a5 (4 : ZMod 17) = 7 ∧ value a5 (13 : ZMod 17) = 8 ∧
      minResidueSelect a5 (4 : ZMod 17) = (4 : ZMod 17)) ∧
    minResidueSelect (star b13) (4 : ZMod 17) ≠ minResidueSelect a5 (4 : ZMod 17) := by
  decide

end ShtarkiWittDepthAndSelection
end
