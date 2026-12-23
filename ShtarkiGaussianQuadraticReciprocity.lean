import ShtarkiTwoLegExtensions
import Mathlib.Data.Nat.Factors

/-!
# `ShtarkiGaussianQuadraticReciprocity` (Module 25 — `Mark XII` Pillar 1)

Clean-room `0`-`zorn`, `0`-`AlgebraicClosure`, `0`-`Ultrafilter` `Lean 4.34.1` formalization of
classical quadratic reciprocity in `ℤ[i]` (`[π_p / π_q]₂ = [π_q / π_p]₂`; Gauss / Dirichlet;
cf. Kenneth Ireland & Michael Rosen, *A Classical Introduction to Modern Number Theory*, Ch. 9,
and Franz Lemmermeyer, *Reciprocity Laws: From Euler to Eisenstein*, Springer, 2000) via an
explicit `0`-`zorn` composite-modulus odd Jacobi symbol `jacobiOdd` and the Euclidean dot-product
identity:

1. **`0`-`zorn` Composite-Modulus Jacobi Symbol (`jacobiOdd`):**
   Because `Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol` pulls in `AlgebraicClosure` and
   `zorn_subset`, we build `jacobiOdd (x : ℤ) (n : ℕ) : ℤ` via `Nat.primeFactorsList`, prove
   multiplicativity in both arguments (`jacobiOdd_mul_left`, `jacobiOdd_mul_right`) and odd
   composite reciprocity against `p ≡ 1 (mod 4)` (`jacobiOdd_prime_swap_mod4`).
2. **Exact Parity Scope (`even_im_gaussian_quadratic_reciprocity`):**
   Uses normalization **solely** through `a.im % 2 = 0` and `b.im % 2 = 0` (which force `a.re` and
   `b.re` to be odd when `p, q ≡ 1 (mod 4)`, explaining why twisting by `i` swaps parity and breaks
   symmetry when `p ≢ q (mod 8)`). Proves across **every** distinct split-prime pair `p ≠ q`
   (`p % 4 = 1`, `q % 4 = 1`):
   `unitSignZMod (value a (root q b)) = legendreInt q (dotInt a b) =
    legendreInt p (dotInt a b) = unitSignZMod (value b (root p a))`.
3. **Nonsquare-Only Unique Reversible Matching & Square-Edge Negative Controls (`CHARLIE` Scope):**
   Proves unique reversible unlabeled place matching **only** on nonsquare edges
   `(p : ZMod q) ^ ((q - 1) / 2) = -1` (`nonsquare_symmetric_reversible_matching`), while keeping
   `5 → 29` (`(+1, +1)` double-winner tie) and `5 → 41` (`(-1, -1)` zero-winner tie) as explicit
   negative controls (`quadratic_ties_negative_controls_5_29_and_5_41`).
-/

set_option autoImplicit false
noncomputable section

namespace ShtarkiGaussianQuadraticReciprocity

open MarkXI.Orientation

/-- Euclidean dot product `Re(conj a * b) = a.re * b.re + a.im * b.im` on `ℤ[i]`. -/
def dotInt (a b : G) : ℤ := a.re * b.re + a.im * b.im

/-- Euclidean cross product `Im(conj a * b) = a.re * b.im - a.im * b.re` on `ℤ[i]`. -/
def crossInt (a b : G) : ℤ := a.re * b.im - a.im * b.re

/-- Multiplicative Euler character sign in `{-1, 0, 1} ⊂ ℤ` on `ZMod ℓ`, defined without
    `Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol` (which touches `AlgebraicClosure` & `zorn`). -/
def unitSignZMod {ℓ : ℕ} (u : ZMod ℓ) : ℤ :=
  if u = 0 then 0 else if u ^ ((ℓ - 1) / 2) = 1 then 1 else -1

/-- Prime Legendre character sign `(x / ℓ) ∈ {-1, 0, 1} ⊂ ℤ`. -/
def legendreInt (ℓ : ℕ) (x : ℤ) : ℤ :=
  unitSignZMod (x : ZMod ℓ)

/-- `0`-`zorn` composite-modulus Jacobi symbol `(x / n)` built over `n.primeFactorsList`. -/
def jacobiOdd (x : ℤ) (n : ℕ) : ℤ :=
  (n.primeFactorsList.map fun ℓ => legendreInt ℓ x).prod

theorem dot_sq_add_cross_sq (a b : G) :
    dotInt a b ^ 2 + crossInt a b ^ 2 =
      (a.re ^ 2 + a.im ^ 2) * (b.re ^ 2 + b.im ^ 2) := by
  unfold dotInt crossInt
  ring

theorem dot_product_eval_poly {K : Type*} [CommRing K] (a b c d : ℤ) (t : K) :
    (c : K) * ((a : K) + t * (b : K)) - ((a * c + b * d : ℤ) : K) =
      (b : K) * t * ((c : K) + t * (d : K)) - (b : K) * (d : K) * (t ^ 2 + 1) := by
  push_cast
  ring

theorem dot_product_eval_eq {q : ℕ} (a b : G) {t : ZMod q}
    (ht : t ^ 2 = -1) (hb0 : value b t = 0) :
    (b.re : ZMod q) * value a t = (dotInt a b : ZMod q) := by
  unfold value at hb0 ⊢
  unfold dotInt
  rw [← sub_eq_zero, dot_product_eval_poly, hb0, mul_zero, zero_sub,
      show t ^ 2 + 1 = (0 : ZMod q) by linear_combination ht, mul_zero, neg_zero]

private theorem neg_one_ne_one_zmod {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) :
    (-1 : ZMod ℓ) ≠ 1 := by
  intro h
  exact two_ne hℓ2 (by linear_combination -h)

private theorem pm_one_eq_of_cast_zmod {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    {s₁ s₂ : ℤ} (h₁ : s₁ = 1 ∨ s₁ = -1) (h₂ : s₂ = 1 ∨ s₂ = -1)
    (heq : (s₁ : ZMod ℓ) = (s₂ : ZMod ℓ)) : s₁ = s₂ := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · rfl
  · exfalso; apply neg_one_ne_one_zmod hℓ2; simpa using heq.symm
  · exfalso; apply neg_one_ne_one_zmod hℓ2; simpa using heq
  · rfl

theorem euler_pow_dichotomy {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    {u : ZMod ℓ} (hu : u ≠ 0) :
    u ^ ((ℓ - 1) / 2) = 1 ∨ u ^ ((ℓ - 1) / 2) = -1 := by
  have hodd := (Fact.out : ℓ.Prime).eq_two_or_odd.resolve_left hℓ2
  have he : ((ℓ - 1) / 2) * 2 = ℓ - 1 := by omega
  have hsq : (u ^ ((ℓ - 1) / 2)) ^ 2 = (1 : ZMod ℓ) ^ 2 := by
    rw [← pow_mul, he, MarkXI.Witt.fermat hu, one_pow]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

theorem unitSignZMod_pm_one {ℓ : ℕ} {u : ZMod ℓ} (hu : u ≠ 0) :
    unitSignZMod u = 1 ∨ unitSignZMod u = -1 := by
  unfold unitSignZMod
  split_ifs with h0 h1
  · exact (hu h0).elim
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem unitSignZMod_cast_eq {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (u : ZMod ℓ) :
    ((unitSignZMod u : ℤ) : ZMod ℓ) = u ^ ((ℓ - 1) / 2) := by
  have h1 : (ℓ - 1) / 2 ≠ 0 := by
    have := (Fact.out : ℓ.Prime).two_le
    omega
  unfold unitSignZMod
  split_ifs with hu hpow
  · rw [hu, zero_pow h1, Int.cast_zero]
  · rw [hpow, Int.cast_one]
  · rcases euler_pow_dichotomy hℓ2 hu with hpos | hneg
    · exact (hpow hpos).elim
    · rw [hneg, Int.cast_neg, Int.cast_one]

theorem unitSignZMod_eq_one_iff {ℓ : ℕ} {u : ZMod ℓ} (hu : u ≠ 0) :
    unitSignZMod u = 1 ↔ u ^ ((ℓ - 1) / 2) = 1 := by
  unfold unitSignZMod
  split_ifs with h0 h1
  · exact (hu h0).elim
  · exact ⟨fun _ => h1, fun _ => rfl⟩
  · exact ⟨fun hc => by norm_num at hc, fun hc => (h1 hc).elim⟩

theorem unitSignZMod_eq_neg_one_iff {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2)
    {u : ZMod ℓ} (hu : u ≠ 0) :
    unitSignZMod u = -1 ↔ u ^ ((ℓ - 1) / 2) = -1 := by
  unfold unitSignZMod
  split_ifs with h0 h1
  · exact (hu h0).elim
  · exact ⟨fun hc => by norm_num at hc,
           fun hc => (neg_one_ne_one_zmod hℓ2 (hc.symm.trans h1)).elim⟩
  · rcases euler_pow_dichotomy hℓ2 hu with hpos | hneg
    · exact (h1 hpos).elim
    · exact ⟨fun _ => hneg, fun _ => rfl⟩

theorem unitSignZMod_mul {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (u v : ZMod ℓ) :
    unitSignZMod (u * v) = unitSignZMod u * unitSignZMod v := by
  by_cases hu : u = 0
  · simp [unitSignZMod, hu]
  by_cases hv : v = 0
  · simp [unitSignZMod, hv]
  have huv : u * v ≠ 0 := mul_ne_zero hu hv
  have h1 := unitSignZMod_pm_one huv
  have h2 : unitSignZMod u * unitSignZMod v = 1 ∨ unitSignZMod u * unitSignZMod v = -1 := by
    rcases unitSignZMod_pm_one hu with ha | ha <;>
      rcases unitSignZMod_pm_one hv with hb | hb <;>
      rw [ha, hb] <;> decide
  apply pm_one_eq_of_cast_zmod hℓ2 h1 h2
  rw [Int.cast_mul, unitSignZMod_cast_eq hℓ2, unitSignZMod_cast_eq hℓ2,
      unitSignZMod_cast_eq hℓ2, mul_pow]

theorem legendreInt_mul {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (x y : ℤ) :
    legendreInt ℓ (x * y) = legendreInt ℓ x * legendreInt ℓ y := by
  unfold legendreInt
  rw [Int.cast_mul, unitSignZMod_mul hℓ2]

private theorem legendreInt_list_prod {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (L : List ℕ) :
    legendreInt ℓ (L.prod : ℕ) = (L.map fun m : ℕ => legendreInt ℓ (m : ℤ)).prod := by
  induction L with
  | nil =>
    simp [legendreInt, unitSignZMod]
  | cons m ms ih =>
    rw [List.prod_cons, Nat.cast_mul, legendreInt_mul hℓ2, List.map_cons, List.prod_cons, ih]

theorem legendreInt_neg_one_of_mod4 {q : ℕ} [Fact q.Prime] (hq4 : q % 4 = 1) :
    legendreInt q (-1) = 1 := by
  have hexp : (q - 1) / 2 = 2 * ((q - 1) / 4) := by omega
  have hpow : (-1 : ZMod q) ^ ((q - 1) / 2) = 1 := by
    rw [hexp, pow_mul, show (-1 : ZMod q) ^ 2 = 1 by ring, one_pow]
  have hnz : (-1 : ZMod q) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  unfold legendreInt unitSignZMod
  simp [Int.cast_neg, Int.cast_one, hnz, hpow]

theorem legendreInt_eq_natAbs_of_mod4 {q : ℕ} [Fact q.Prime] (hq4 : q % 4 = 1) (x : ℤ) :
    legendreInt q x = legendreInt q (x.natAbs : ℤ) := by
  have hq2 : q ≠ 2 := by omega
  rcases Int.natAbs_eq x with h | h
  · conv_lhs => rw [h]
  · conv_lhs => rw [h]
    rw [show -(x.natAbs : ℤ) = (-1 : ℤ) * (x.natAbs : ℤ) by ring,
        legendreInt_mul hq2, legendreInt_neg_one_of_mod4 hq4, one_mul]

private theorem legendreInt_prime_swap {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]
    (hp4 : p % 4 = 1) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) :
    legendreInt p (ℓ : ℤ) = legendreInt ℓ (p : ℤ) := by
  have hp : p.Prime := Fact.out
  have hℓ : ℓ.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hnz_p : ((ℓ : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hp hℓ]
    exact hpℓ
  have hnz_ℓ : ((p : ℤ) : ZMod ℓ) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hℓ hp]
    exact fun h => hpℓ h.symm
  have hsym := ShtarkiTwoLegExtensions.split_prime_quadratic_reciprocity_symmetry
    hp2 hℓ2 hpℓ (Or.inl hp4)
  unfold legendreInt unitSignZMod
  simp only [Int.cast_natCast] at hnz_p hnz_ℓ ⊢
  by_cases h1 : (p : ZMod ℓ) ^ ((ℓ - 1) / 2) = 1
  · have h2 : (ℓ : ZMod p) ^ ((p - 1) / 2) = 1 := hsym.2.mp h1
    simp [hnz_p, hnz_ℓ, h1, h2]
  · have h2 : (ℓ : ZMod p) ^ ((p - 1) / 2) ≠ 1 := fun h => h1 (hsym.2.mpr h)
    simp [hnz_p, hnz_ℓ, h1, h2]

/-- **`DELTA` Composite-Modulus Jacobi Reciprocity Against `p ≡ 1 (mod 4)` (`jacobiOdd_prime_swap_mod4`):**
    For any prime `p % 4 = 1` and any positive odd integer `n` (`n % 2 = 1`) not divisible by `p`,
    the composite Jacobi symbol `jacobiOdd (p : ℤ) n` equals `legendreInt p (n : ℤ)`, and
    `jacobiOdd` is multiplicative in composite denominators (`jacobiOdd_mul_right`). -/
theorem jacobiOdd_mul_right (x : ℤ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    jacobiOdd x (m * n) = jacobiOdd x m * jacobiOdd x n := by
  unfold jacobiOdd
  have hperm := Nat.perm_primeFactorsList_mul hm hn
  rw [(hperm.map (fun ℓ => legendreInt ℓ x)).prod_eq, List.map_append, List.prod_append]

theorem jacobiOdd_mul_left {n : ℕ} (hn_odd : n % 2 = 1) (x y : ℤ) :
    jacobiOdd (x * y) n = jacobiOdd x n * jacobiOdd y n := by
  unfold jacobiOdd
  have hall : ∀ ℓ ∈ n.primeFactorsList,
      legendreInt ℓ (x * y) = legendreInt ℓ x * legendreInt ℓ y := by
    intro ℓ hmem
    have hℓp : ℓ.Prime := Nat.prime_of_mem_primeFactorsList hmem
    have : Fact ℓ.Prime := ⟨hℓp⟩
    have hℓ_dvd : ℓ ∣ n := Nat.dvd_of_mem_primeFactorsList hmem
    have hℓ2 : ℓ ≠ 2 := by
      intro h2; rw [h2] at hℓ_dvd; omega
    exact legendreInt_mul hℓ2 x y
  suffices hL : ∀ L : List ℕ,
      (∀ ℓ ∈ L, legendreInt ℓ (x * y) = legendreInt ℓ x * legendreInt ℓ y) →
      (L.map fun ℓ => legendreInt ℓ (x * y)).prod =
        (L.map fun ℓ => legendreInt ℓ x).prod * (L.map fun ℓ => legendreInt ℓ y).prod from
    hL n.primeFactorsList hall
  intro L hL_all
  induction L with
  | nil => simp
  | cons ℓ ms ih =>
    have hhead := hL_all ℓ List.mem_cons_self
    have htail : ∀ q ∈ ms, legendreInt q (x * y) = legendreInt q x * legendreInt q y :=
      fun q hq => hL_all q (List.mem_cons_of_mem ℓ hq)
    simp only [List.map_cons, List.prod_cons, hhead, ih htail]
    ring

theorem jacobiOdd_prime_swap_mod4 {p n : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    (hn_odd : n % 2 = 1) (hnot_dvd : ¬ (p ∣ n)) :
    legendreInt p (n : ℤ) = jacobiOdd (p : ℤ) n := by
  have hp2 : p ≠ 2 := by omega
  have hn0 : n ≠ 0 := by omega
  unfold jacobiOdd
  conv_lhs => rw [← Nat.prod_primeFactorsList hn0]
  rw [legendreInt_list_prod hp2]
  congr 1
  apply List.map_congr_left
  intro ℓ hmem
  have hℓp : ℓ.Prime := Nat.prime_of_mem_primeFactorsList hmem
  have : Fact ℓ.Prime := ⟨hℓp⟩
  have hℓ_dvd : ℓ ∣ n := Nat.dvd_of_mem_primeFactorsList hmem
  have hℓ2 : ℓ ≠ 2 := by
    intro h2; rw [h2] at hℓ_dvd; omega
  have hpℓ : p ≠ ℓ := by
    intro heq; subst heq; exact hnot_dvd hℓ_dvd
  exact legendreInt_prime_swap hp4 hℓ2 hpℓ

/-- **`DELTA` Explicit Parity Lemma:**
    If `z.re ^ 2 + z.im ^ 2 = p` with `p % 4 = 1` and `z.im % 2 = 0`, then `z.re` is odd
    (`z.re % 2 ≠ 0`) and `z.im ≠ 0` when `p.Prime`. -/
theorem even_im_implies_odd_re_and_im_ne_zero {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1)
    {z : G} (hnorm : z.re ^ 2 + z.im ^ 2 = p) (heven : z.im % 2 = 0) :
    z.re % 2 ≠ 0 ∧ z.im ≠ 0 ∧ (z.im : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hre_odd : z.re % 2 ≠ 0 := by
    intro hre_ev
    obtain ⟨kr, hkr⟩ : ∃ k, z.re = 2 * k := ⟨z.re / 2, by omega⟩
    obtain ⟨ki, hki⟩ : ∃ k, z.im = 2 * k := ⟨z.im / 2, by omega⟩
    have h4 : (z.re ^ 2 + z.im ^ 2) % 4 = 0 := by
      rw [hkr, hki]; ring_nf; omega
    have hp_int : (p : ℤ) % 4 = 1 := by exact_mod_cast hp4
    rw [hnorm] at h4
    omega
  have him_ne : z.im ≠ 0 := by
    intro him0
    have hsq : (p : ℤ) = (z.re.natAbs : ℤ) ^ 2 := by
      rw [← hnorm, him0]
      cases Int.natAbs_eq z.re with
      | inl h => (conv_lhs => rw [h]); ring
      | inr h => (conv_lhs => rw [h]); ring
    have hnat : p = z.re.natAbs * z.re.natAbs := by
      have : p = z.re.natAbs ^ 2 := by exact_mod_cast hsq
      linarith [sq z.re.natAbs]
    rcases hp.eq_one_or_self_of_dvd z.re.natAbs ⟨z.re.natAbs, hnat⟩ with h1 | hself
    · rw [h1, mul_one] at hnat; exact hp.ne_one hnat
    · have : 2 ≤ p := hp.two_le
      nlinarith
  have him_zmod : (z.im : ZMod p) ≠ 0 := by
    intro hz0
    obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.im p).mp hz0
    have hy0 : y = 0 := by
      by_contra hynz
      have hy2 : (1 : ℤ) ≤ y ^ 2 := by
        have h1nat : 1 ≤ y.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hynz)
        have h1int : (1 : ℤ) ≤ (y.natAbs : ℤ) := by exact_mod_cast h1nat
        have hsq : (1 : ℤ) ≤ (y.natAbs : ℤ) ^ 2 := by nlinarith
        have heq : (y.natAbs : ℤ) ^ 2 = y ^ 2 := by
          cases Int.natAbs_eq y with
          | inl h => conv_rhs => rw [h]
          | inr h => (conv_rhs => rw [h]); ring
        linarith
      have hp5_nat : 5 ≤ p := by
        have := hp.two_le
        omega
      have hp_ge : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5_nat
      have him_ge : (p : ℤ) ^ 2 ≤ z.im ^ 2 := by
        rw [hy]; nlinarith
      nlinarith [sq_nonneg z.re]
    apply him_ne
    rw [hy, hy0, mul_zero]
  exact ⟨hre_odd, him_ne, him_zmod⟩

/-- For any split prime `q % 4 = 1` and `b : ℤ[i]` with `b.re ^ 2 + b.im ^ 2 = q` and
    `b.im % 2 = 0`, the real part has Legendre sign `(b.re / q) = +1`. -/
theorem legendreInt_re_eq_one {q : ℕ} [Fact q.Prime] (hq4 : q % 4 = 1)
    {b : G} (hnorm : b.re ^ 2 + b.im ^ 2 = q) (heven : b.im % 2 = 0) :
    legendreInt q b.re = 1 := by
  have hq : q.Prime := Fact.out
  obtain ⟨hodd, him_ne, _⟩ := even_im_implies_odd_re_and_im_ne_zero hq4 hnorm heven
  have hca_odd : b.re.natAbs % 2 = 1 := by
    cases Int.natAbs_eq b.re with
    | inl h => omega
    | inr h => omega
  have hca_ne : b.re.natAbs ≠ 0 := by omega
  have hca_lt : b.re.natAbs < q := by
    have him2_pos : (0 : ℤ) < b.im ^ 2 := sq_pos_of_ne_zero him_ne
    have hsq : (b.re.natAbs : ℤ) ^ 2 < (q : ℤ) := by
      have heq : (b.re.natAbs : ℤ) ^ 2 = b.re ^ 2 := by
        cases Int.natAbs_eq b.re with
        | inl h => conv_rhs => rw [h]
        | inr h => (conv_rhs => rw [h]); ring
      linarith
    have hsq_nat : b.re.natAbs * b.re.natAbs < q := by
      have : b.re.natAbs ^ 2 < q := by exact_mod_cast hsq
      linarith [sq b.re.natAbs]
    have h1 : 1 ≤ b.re.natAbs := Nat.one_le_iff_ne_zero.mpr hca_ne
    nlinarith
  have hnot_q_dvd : ¬ (q ∣ b.re.natAbs) := by
    intro hdvd
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hca_ne) hdvd
    omega
  rw [legendreInt_eq_natAbs_of_mod4 hq4, jacobiOdd_prime_swap_mod4 hq4 hca_odd hnot_q_dvd]
  unfold jacobiOdd
  apply List.prod_eq_one
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨ℓ, hmem, rfl⟩ := hx
  have hℓp : ℓ.Prime := Nat.prime_of_mem_primeFactorsList hmem
  have : Fact ℓ.Prime := ⟨hℓp⟩
  have hℓ_dvd_nat : ℓ ∣ b.re.natAbs := Nat.dvd_of_mem_primeFactorsList hmem
  have hℓ2 : ℓ ≠ 2 := by
    intro h2; rw [h2] at hℓ_dvd_nat; omega
  have hqℓ : q ≠ ℓ := by
    have hle : ℓ ≤ b.re.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hca_ne) hℓ_dvd_nat
    omega
  have hdvd_c : (ℓ : ℤ) ∣ b.re :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hℓ_dvd_nat)
  have hc0 : (b.re : ZMod ℓ) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd b.re ℓ).mpr hdvd_c
  have hq_eq : ((q : ℤ) : ZMod ℓ) = (b.im : ZMod ℓ) ^ 2 := by
    have hcast := congrArg (Int.cast : ℤ → ZMod ℓ) hnorm
    simpa [hc0] using hcast.symm
  have hq_nz : ((q : ℤ) : ZMod ℓ) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hℓp hq]
    exact fun h => hqℓ h.symm
  have hd_nz : (b.im : ZMod ℓ) ≠ 0 := by
    intro hd0; rw [hd0, zero_pow (by decide : 2 ≠ 0)] at hq_eq; exact hq_nz hq_eq
  have hodd_ℓ := hℓp.eq_two_or_odd.resolve_left hℓ2
  have he : 2 * ((ℓ - 1) / 2) = ℓ - 1 := by omega
  have hpow : ((q : ℤ) : ZMod ℓ) ^ ((ℓ - 1) / 2) = 1 := by
    rw [hq_eq, ← pow_mul, he, MarkXI.Witt.fermat hd_nz]
  exact (unitSignZMod_eq_one_iff hq_nz).mpr hpow

/-- Universal composite-Jacobi symmetry of the Euclidean dot product `S = a.re * b.re + a.im * b.im`:
    for all distinct primes `p ≠ q` with `p % 4 = 1`, `q % 4 = 1`, and even imaginary parts
    `a.im % 2 = 0`, `b.im % 2 = 0`, `(S / p) = jacobiOdd p |S| = jacobiOdd q |S| = (S / q) ∈ {1, -1}`. -/
theorem legendreInt_dot_eq {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) (hpq : p ≠ q)
    {a b : G} (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : a.im % 2 = 0)
    (hb_norm : b.re ^ 2 + b.im ^ 2 = q) (hb_even : b.im % 2 = 0) :
    legendreInt p (dotInt a b) = legendreInt q (dotInt a b) ∧
    (legendreInt q (dotInt a b) = 1 ∨ legendreInt q (dotInt a b) = -1) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  obtain ⟨ha_odd, _, _⟩ := even_im_implies_odd_re_and_im_ne_zero hp4 ha_norm ha_even
  obtain ⟨hb_odd, _, _⟩ := even_im_implies_odd_re_and_im_ne_zero hq4 hb_norm hb_even
  let S := dotInt a b
  let D := crossInt a b
  have hSD : S ^ 2 + D ^ 2 = (p : ℤ) * (q : ℤ) := by
    have h := dot_sq_add_cross_sq a b
    rw [ha_norm, hb_norm] at h
    exact h
  have hS_odd : S % 2 ≠ 0 := by
    obtain ⟨ka, hka⟩ : ∃ k, a.re = 2 * k + 1 := ⟨a.re / 2, by omega⟩
    obtain ⟨kb, hkb⟩ : ∃ k, b.re = 2 * k + 1 := ⟨b.re / 2, by omega⟩
    obtain ⟨la, hla⟩ : ∃ l, a.im = 2 * l := ⟨a.im / 2, by omega⟩
    obtain ⟨lb, hlb⟩ : ∃ l, b.im = 2 * l := ⟨b.im / 2, by omega⟩
    change (a.re * b.re + a.im * b.im) % 2 ≠ 0
    rw [hka, hkb, hla, hlb]
    ring_nf
    omega
  have hSa_odd : S.natAbs % 2 = 1 := by
    cases Int.natAbs_eq S with
    | inl h => omega
    | inr h => omega
  have hnot_dvd_q : ¬ ((q : ℤ) ∣ S) := by
    intro hqS
    have hS0 : (S : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd S q).mpr hqS
    have hD2 : (D : ZMod q) ^ 2 = 0 := by
      have hcast := congrArg (Int.cast : ℤ → ZMod q) hSD
      simpa [hS0] using hcast
    have hD0 : (D : ZMod q) = 0 := eq_zero_of_pow_eq_zero hD2
    obtain ⟨u, hu⟩ := hqS
    obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd D q).mp hD0
    have hdiv : (q : ℤ) * ((q : ℤ) * (u ^ 2 + v ^ 2)) = (q : ℤ) * (p : ℤ) := by
      calc (q : ℤ) * ((q : ℤ) * (u ^ 2 + v ^ 2))
          = ((q : ℤ) * u) ^ 2 + ((q : ℤ) * v) ^ 2 := by ring
        _ = S ^ 2 + D ^ 2 := by rw [← hu, ← hv]
        _ = (p : ℤ) * (q : ℤ) := hSD
        _ = (q : ℤ) * (p : ℤ) := mul_comm _ _
    have hqp : (q : ℤ) ∣ (p : ℤ) :=
      ⟨u ^ 2 + v ^ 2, (mul_left_cancel₀ (by exact_mod_cast hq.ne_zero) hdiv).symm⟩
    have hqp_nat : q ∣ p := Int.ofNat_dvd.mp hqp
    exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp_nat).symm
  have hnot_dvd_p : ¬ ((p : ℤ) ∣ S) := by
    intro hpS
    have hS0 : (S : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd S p).mpr hpS
    have hD2 : (D : ZMod p) ^ 2 = 0 := by
      have hcast := congrArg (Int.cast : ℤ → ZMod p) hSD
      simpa [hS0] using hcast
    have hD0 : (D : ZMod p) = 0 := eq_zero_of_pow_eq_zero hD2
    obtain ⟨u, hu⟩ := hpS
    obtain ⟨v, hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp hD0
    have hdiv : (p : ℤ) * ((p : ℤ) * (u ^ 2 + v ^ 2)) = (p : ℤ) * (q : ℤ) := by
      calc (p : ℤ) * ((p : ℤ) * (u ^ 2 + v ^ 2))
          = ((p : ℤ) * u) ^ 2 + ((p : ℤ) * v) ^ 2 := by ring
        _ = S ^ 2 + D ^ 2 := by rw [← hu, ← hv]
        _ = (p : ℤ) * (q : ℤ) := hSD
    have hpq_int : (p : ℤ) ∣ (q : ℤ) :=
      ⟨u ^ 2 + v ^ 2, (mul_left_cancel₀ (by exact_mod_cast hp.ne_zero) hdiv).symm⟩
    have hpq_nat : p ∣ q := Int.ofNat_dvd.mp hpq_int
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq_nat)
  have hSq_nz : (S : ZMod q) ≠ 0 := fun h0 =>
    hnot_dvd_q ((ZMod.intCast_zmod_eq_zero_iff_dvd S q).mp h0)
  have hnot_p_nat : ¬ (p ∣ S.natAbs) := fun hd =>
    hnot_dvd_p (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd))
  have hnot_q_nat : ¬ (q ∣ S.natAbs) := fun hd =>
    hnot_dvd_q (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd))
  refine ⟨?_, unitSignZMod_pm_one hSq_nz⟩
  change legendreInt p S = legendreInt q S
  rw [legendreInt_eq_natAbs_of_mod4 hp4, legendreInt_eq_natAbs_of_mod4 hq4,
      jacobiOdd_prime_swap_mod4 hp4 hSa_odd hnot_p_nat,
      jacobiOdd_prime_swap_mod4 hq4 hSa_odd hnot_q_nat]
  unfold jacobiOdd
  congr 1
  apply List.map_congr_left
  intro ℓ hmem
  have hℓp : ℓ.Prime := Nat.prime_of_mem_primeFactorsList hmem
  have : Fact ℓ.Prime := ⟨hℓp⟩
  have hℓ_dvd_nat : ℓ ∣ S.natAbs := Nat.dvd_of_mem_primeFactorsList hmem
  have hℓ_dvd_S : (ℓ : ℤ) ∣ S :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hℓ_dvd_nat)
  have hℓ2 : ℓ ≠ 2 := by
    intro h2; rw [h2] at hℓ_dvd_nat; omega
  have hpℓ : p ≠ ℓ := by
    intro heq; subst heq; exact hnot_dvd_p hℓ_dvd_S
  have hqℓ : q ≠ ℓ := by
    intro heq; subst heq; exact hnot_dvd_q hℓ_dvd_S
  have hS0 : (S : ZMod ℓ) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd S ℓ).mpr hℓ_dvd_S
  have hpq_eq : ((p * q : ℤ) : ZMod ℓ) = (D : ZMod ℓ) ^ 2 := by
    have hcast := congrArg (Int.cast : ℤ → ZMod ℓ) hSD
    simpa [hS0, Int.cast_mul] using hcast.symm
  have hp_nz : ((p : ℤ) : ZMod ℓ) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hℓp hp]
    exact fun h => hpℓ h.symm
  have hq_nz : ((q : ℤ) : ZMod ℓ) ≠ 0 := by
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hℓp hq]
    exact fun h => hqℓ h.symm
  have hpq_nz : ((p * q : ℤ) : ZMod ℓ) ≠ 0 := by
    rw [Int.cast_mul]; exact mul_ne_zero hp_nz hq_nz
  have hD_nz : (D : ZMod ℓ) ≠ 0 := by
    intro hD0; rw [hD0, zero_pow (by decide : 2 ≠ 0)] at hpq_eq; exact hpq_nz hpq_eq
  have hodd_ℓ := hℓp.eq_two_or_odd.resolve_left hℓ2
  have he : 2 * ((ℓ - 1) / 2) = ℓ - 1 := by omega
  have hpow1 : ((p * q : ℤ) : ZMod ℓ) ^ ((ℓ - 1) / 2) = 1 := by
    rw [hpq_eq, ← pow_mul, he, MarkXI.Witt.fermat hD_nz]
  have hprod1 : legendreInt ℓ p * legendreInt ℓ q = 1 := by
    rw [← legendreInt_mul hℓ2]
    exact (unitSignZMod_eq_one_iff hpq_nz).mpr hpow1
  rcases unitSignZMod_pm_one hp_nz with h1 | h1 <;>
    rcases unitSignZMod_pm_one hq_nz with h2 | h2
  · change unitSignZMod ((p : ℤ) : ZMod ℓ) = unitSignZMod ((q : ℤ) : ZMod ℓ)
    rw [h1, h2]
  · exfalso
    change unitSignZMod ((p : ℤ) : ZMod ℓ) * unitSignZMod ((q : ℤ) : ZMod ℓ) = 1 at hprod1
    rw [h1, h2] at hprod1; norm_num at hprod1
  · exfalso
    change unitSignZMod ((p : ℤ) : ZMod ℓ) * unitSignZMod ((q : ℤ) : ZMod ℓ) = 1 at hprod1
    rw [h1, h2] at hprod1; norm_num at hprod1
  · change unitSignZMod ((p : ℤ) : ZMod ℓ) = unitSignZMod ((q : ℤ) : ZMod ℓ)
    rw [h1, h2]

private theorem root_spec_of_even_im {q : ℕ} [Fact q.Prime] (hq4 : q % 4 = 1)
    {b : G} (hnorm : b.re ^ 2 + b.im ^ 2 = q) (heven : b.im % 2 = 0) :
    root q b ^ 2 = -1 ∧ value b (root q b) = 0 := by
  obtain ⟨_, _, him⟩ := even_im_implies_odd_re_and_im_ne_zero hq4 hnorm heven
  have e : (b.re : ZMod q) ^ 2 + (b.im : ZMod q) ^ 2 = 0 := by
    have he := congrArg (Int.cast : ℤ → ZMod q) hnorm
    simpa using he
  refine ⟨?_, ?_⟩
  · rw [root, div_pow, neg_sq, div_eq_iff (pow_ne_zero 2 him)]
    linear_combination e
  · rw [value, root, div_mul_cancel₀ _ him, add_neg_cancel]

/-- **Main Theorem 1 (`even_im_gaussian_quadratic_reciprocity`, Gauss / Lemmermeyer Ch. 5):**
    For **every** pair of distinct split primes `p ≠ q` (`p % 4 = 1`, `q % 4 = 1`) and Gaussian
    generators `a, b ∈ ℤ[i]` with `a.re^2 + a.im^2 = p`, `b.re^2 + b.im^2 = q`, and even
    imaginary parts `a.im % 2 = 0`, `b.im % 2 = 0` (no `mod 4` congruence needed beyond even `im`),
    the quadratic character scores in both directions coincide with the rational Legendre sign
    of `dotInt a b = a.re * b.re + a.im * b.im`:
    `unitSignZMod (value a (root q b)) = legendreInt q (dotInt a b) =
     legendreInt p (dotInt a b) = unitSignZMod (value b (root p a))`. -/
theorem even_im_gaussian_quadratic_reciprocity {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) (hpq : p ≠ q)
    {a b : G} (ha_norm : a.re ^ 2 + a.im ^ 2 = p) (ha_even : a.im % 2 = 0)
    (hb_norm : b.re ^ 2 + b.im ^ 2 = q) (hb_even : b.im % 2 = 0) :
    unitSignZMod (value a (root q b)) = legendreInt q (dotInt a b) ∧
    legendreInt q (dotInt a b) = legendreInt p (dotInt a b) ∧
    unitSignZMod (value b (root p a)) = legendreInt p (dotInt a b) ∧
    unitSignZMod (value a (root q b)) = unitSignZMod (value b (root p a)) ∧
    (value a (root q b) ^ ((q - 1) / 2) = 1 ↔ value b (root p a) ^ ((p - 1) / 2) = 1) ∧
    (value a (root q b) ^ ((q - 1) / 2) = -1 ↔ value b (root p a) ^ ((p - 1) / 2) = -1) := by
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  obtain ⟨htq, hzb⟩ := root_spec_of_even_im hq4 hb_norm hb_even
  obtain ⟨htp, hza⟩ := root_spec_of_even_im hp4 ha_norm ha_even
  have heval_q := dot_product_eval_eq a b htq hzb
  have heval_p : (a.re : ZMod p) * value b (root p a) = (dotInt a b : ZMod p) := by
    have h := dot_product_eval_eq b a htp hza
    have hcomm : dotInt b a = dotInt a b := by unfold dotInt; ring
    rwa [hcomm] at h
  have hre_q := legendreInt_re_eq_one hq4 hb_norm hb_even
  have hre_p := legendreInt_re_eq_one hp4 ha_norm ha_even
  have hdot := legendreInt_dot_eq hp4 hq4 hpq ha_norm ha_even hb_norm hb_even
  have h1 : unitSignZMod (value a (root q b)) = legendreInt q (dotInt a b) := by
    have hm := unitSignZMod_mul hq2 (b.re : ZMod q) (value a (root q b))
    rw [heval_q] at hm
    change legendreInt q (dotInt a b) = legendreInt q b.re * unitSignZMod (value a (root q b)) at hm
    rw [hre_q, one_mul] at hm
    exact hm.symm
  have h2 : unitSignZMod (value b (root p a)) = legendreInt p (dotInt a b) := by
    have hm := unitSignZMod_mul hp2 (a.re : ZMod p) (value b (root p a))
    rw [heval_p] at hm
    change legendreInt p (dotInt a b) = legendreInt p a.re * unitSignZMod (value b (root p a)) at hm
    rw [hre_p, one_mul] at hm
    exact hm.symm
  have h3 : unitSignZMod (value a (root q b)) = unitSignZMod (value b (root p a)) :=
    h1.trans (hdot.1.symm.trans h2.symm)
  have hva_nz : value a (root q b) ≠ 0 := by
    intro h0
    have : unitSignZMod (value a (root q b)) = 0 := by simp [unitSignZMod, h0]
    rw [h1] at this
    cases hdot.2 with
    | inl hp1 => omega
    | inr hm1 => omega
  have hvb_nz : value b (root p a) ≠ 0 := by
    intro h0
    have : unitSignZMod (value b (root p a)) = 0 := by simp [unitSignZMod, h0]
    rw [h2, hdot.1] at this
    cases hdot.2 with
    | inl hp1 => omega
    | inr hm1 => omega
  refine ⟨h1, hdot.1.symm, h2, h3, ?_, ?_⟩
  · rw [← unitSignZMod_eq_one_iff hva_nz, ← unitSignZMod_eq_one_iff hvb_nz, h3]
  · rw [← unitSignZMod_eq_neg_one_iff hq2 hva_nz, ← unitSignZMod_eq_neg_one_iff hp2 hvb_nz, h3]

/-- **Corollary (`primary_gaussian_quadratic_reciprocity_all_pairs`):**
    Specializes `even_im_gaussian_quadratic_reciprocity` to primary generators `Generator p a`,
    `Generator q b` across **every** distinct pair `p ≠ q` with `p % 4 = 1`, `q % 4 = 1`. -/
theorem primary_gaussian_quadratic_reciprocity_all_pairs {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) (hpq : p ≠ q)
    {a b : G} (ha : Generator p a) (hb : Generator q b) :
    unitSignZMod (value a (root q b)) = legendreInt q (dotInt a b) ∧
    legendreInt q (dotInt a b) = legendreInt p (dotInt a b) ∧
    unitSignZMod (value a (root q b)) = unitSignZMod (value b (root p a)) ∧
    (value a (root q b) ^ ((q - 1) / 2) = 1 ↔ value b (root p a) ^ ((p - 1) / 2) = 1) ∧
    (value a (root q b) ^ ((q - 1) / 2) = -1 ↔ value b (root p a) ^ ((p - 1) / 2) = -1) := by
  have h := even_im_gaussian_quadratic_reciprocity hp4 hq4 hpq
    ha.norm ((primary_iff a).mp ha.primary).1 hb.norm ((primary_iff b).mp hb.primary).1
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- **Nonsquare-Edge Unique Reversible Symmetric Matching (`CHARLIE` Scope Guardrail):**
    On nonsquare edges `(p : ZMod q) ^ ((q - 1) / 2) = -1`, both directions have a unique quadratic
    winner, reverse under source conjugation, and agree symmetrically (`a` selects `root q b` iff
    `b` selects `root p a`, and `a` selects `-root q b` iff `b` selects `-root p a`). -/
theorem nonsquare_symmetric_reversible_matching {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp4 : p % 4 = 1) (hq4 : q % 4 = 1) (hpq : p ≠ q)
    {a b : G} (ha : Generator p a) (hb : Generator q b)
    (hχ : (p : ZMod q) ^ ((q - 1) / 2) = -1) :
    let eq_p := (p - 1) / 2
    let eq_q := (q - 1) / 2
    (∃! t : ZMod q, ShtarkiArtinReciprocityOrientation.wins a eq_q t) ∧
    (∃! s : ZMod p, ShtarkiArtinReciprocityOrientation.wins b eq_p s) ∧
    (ShtarkiArtinReciprocityOrientation.wins a eq_q (root q b) ↔
      ShtarkiArtinReciprocityOrientation.wins b eq_p (root p a)) ∧
    (ShtarkiArtinReciprocityOrientation.wins a eq_q (-root q b) ↔
      ShtarkiArtinReciprocityOrientation.wins b eq_p (-root p a)) ∧
    (∀ t : ZMod q, ShtarkiArtinReciprocityOrientation.wins (star a) eq_q t ↔
      ShtarkiArtinReciprocityOrientation.wins a eq_q (-t)) := by
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have hχ_rev : (q : ZMod p) ^ ((p - 1) / 2) = -1 :=
    (ShtarkiTwoLegExtensions.split_prime_quadratic_reciprocity_symmetry
      hp2 hq2 hpq (Or.inl hp4)).1.mp hχ
  have hrec := primary_gaussian_quadratic_reciprocity_all_pairs hp4 hq4 hpq ha hb
  have hprod_q : value a (root q b) ^ ((q - 1) / 2) * value a (-root q b) ^ ((q - 1) / 2) = -1 :=
    (product_sign ha (root_spec hb).1).trans hχ
  have hprod_p : value b (root p a) ^ ((p - 1) / 2) * value b (-root p a) ^ ((p - 1) / 2) = -1 :=
    (product_sign hb (root_spec ha).1).trans hχ_rev
  refine ⟨ShtarkiArtinReciprocityOrientation.quadratic ha hb hχ,
    ShtarkiArtinReciprocityOrientation.quadratic hb ha hχ_rev, ?_, ?_, ?_⟩
  · unfold ShtarkiArtinReciprocityOrientation.wins
    exact ⟨fun ⟨_, h1⟩ => ⟨(root_spec ha).1, hrec.2.2.2.1.mp h1⟩,
           fun ⟨_, h1⟩ => ⟨(root_spec hb).1, hrec.2.2.2.1.mpr h1⟩⟩
  · unfold ShtarkiArtinReciprocityOrientation.wins
    have hneg_q : value a (-root q b) ^ ((q - 1) / 2) = 1 ↔
        value a (root q b) ^ ((q - 1) / 2) = -1 := by
      constructor
      · intro h1; rw [h1, mul_one] at hprod_q; exact hprod_q
      · intro hm1; rw [hm1, neg_one_mul, neg_inj] at hprod_q; exact hprod_q
    have hneg_p : value b (-root p a) ^ ((p - 1) / 2) = 1 ↔
        value b (root p a) ^ ((p - 1) / 2) = -1 := by
      constructor
      · intro h1; rw [h1, mul_one] at hprod_p; exact hprod_p
      · intro hm1; rw [hm1, neg_one_mul, neg_inj] at hprod_p; exact hprod_p
    exact ⟨fun ⟨_, h1⟩ => ⟨by rw [neg_sq, (root_spec ha).1],
              hneg_p.mpr (hrec.2.2.2.2.mp (hneg_q.mp h1))⟩,
           fun ⟨_, h1⟩ => ⟨by rw [neg_sq, (root_spec hb).1],
              hneg_q.mpr (hrec.2.2.2.2.mpr (hneg_p.mp h1))⟩⟩
  · intro t
    unfold ShtarkiArtinReciprocityOrientation.wins
    rw [ShtarkiArtinReciprocityOrientation.value_star]
    exact ⟨fun ⟨ht, hv⟩ => ⟨by rw [neg_sq, ht], hv⟩,
           fun ⟨ht, hv⟩ => ⟨by rwa [neg_sq] at ht, hv⟩⟩

def g29 : G := ⟨-5, 2⟩
def g41 : G := ⟨5, 4⟩

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 29) := ⟨by decide⟩
local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

/-- **`CHARLIE` Square-Edge Negative Controls (`5 → 29` Double-Winner & `5 → 41` Zero-Winner Ties):**
    1. `5 → 29` (`(5 / 29) = +1`, `dotInt g5 g29 = 9`, `(9 / 29) = +1`): **both** conjugate target
       places `17, 12 : ZMod 29` satisfy `wins g5 14` (`(+1, +1)` double-winner tie, `¬ ∃! t`);
    2. `5 → 41` (`(5 / 41) = +1`, `dotInt g5 g41 = 3`, `(3 / 41) = -1`): **neither** conjugate
       target place `9, 32 : ZMod 41` satisfies `wins g5 20` (`(-1, -1)` zero-winner tie, `¬ ∃ t`). -/
theorem quadratic_ties_negative_controls_5_29_and_5_41 :
    (IsPrimary ShtarkiTwoLegExtensions.g5 ∧ IsPrimary g29 ∧ IsPrimary g41) ∧
    ((5 : ZMod 29) ^ 14 = 1 ∧ dotInt ShtarkiTwoLegExtensions.g5 g29 = 9 ∧
      ShtarkiArtinReciprocityOrientation.wins ShtarkiTwoLegExtensions.g5 14 (17 : ZMod 29) ∧
      ShtarkiArtinReciprocityOrientation.wins ShtarkiTwoLegExtensions.g5 14 (12 : ZMod 29) ∧
      ¬ ∃! t : ZMod 29, ShtarkiArtinReciprocityOrientation.wins ShtarkiTwoLegExtensions.g5 14 t) ∧
    ((5 : ZMod 41) ^ 20 = 1 ∧ dotInt ShtarkiTwoLegExtensions.g5 g41 = 3 ∧
      value ShtarkiTwoLegExtensions.g5 (9 : ZMod 41) ^ 20 = -1 ∧
      value ShtarkiTwoLegExtensions.g5 (32 : ZMod 41) ^ 20 = -1 ∧
      ¬ ∃ t : ZMod 41, ShtarkiArtinReciprocityOrientation.wins ShtarkiTwoLegExtensions.g5 20 t) := by
  rw [primary_iff, primary_iff, primary_iff]
  dsimp only [ShtarkiArtinReciprocityOrientation.wins, dotInt]
  refine ⟨⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, ?_⟩,
    ⟨by decide, by decide, by decide, by decide, by decide⟩⟩
  rintro ⟨t, _, huniq⟩
  have h17 : (17 : ZMod 29) ^ 2 = -1 ∧
      value ShtarkiTwoLegExtensions.g5 (17 : ZMod 29) ^ 14 = 1 := by decide
  have h12 : (12 : ZMod 29) ^ 2 = -1 ∧
      value ShtarkiTwoLegExtensions.g5 (12 : ZMod 29) ^ 14 = 1 := by decide
  have heq : (17 : ZMod 29) = 12 := (huniq 17 h17).trans (huniq 12 h12).symm
  exact (by decide : (17 : ZMod 29) ≠ 12) heq

end ShtarkiGaussianQuadraticReciprocity
end
