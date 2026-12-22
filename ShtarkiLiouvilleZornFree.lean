import Mathlib

/-!
# Mark IX — Task 2: `LiouvilleFlat` & Eliminating Zorn's Lemma #1 (`ShtarkiLiouvilleZornFree`)

Clean-room Lean 4.34.1 formalization for Group ZULU's Shtarki campaign (Boxes 3 → 5),
replacing the last transfinite compactness/maximality steps of `P/M51174` while formalizing
`P/M82827`, `P/M66062`, `P/M59938`, and `P/M95223` with zero non-constructive ultrafilter
or Zorn machinery:

* **Section `LZ1` (Eliminating Zorn #1 & Tychonoff Compactness — `P/M51174:74, 119-170`):**
  Proves 1D closed-interval sequential compactness `bolzano_weierstrass_Icc` from scratch via
  elementary 1D interval bisection and `iSup` (purging Mathlib's `isCompact_Icc` ultrafilter
  dependency from the transitive proof DAG), derives `cantor_diagonal_subseq`, constructs the
  recursive lexicographic minimization tower `KSeq K n`, and proves both pointwise-minimal
  valuations (`LZ1a`, `exists_zornFree_minimal_valuation`) and quantitative `(N, δ)` finite-prefix
  lower stability (`LZ1b`, `zornFree_minimal_lower_stability`).
* **Section `LZ2` (Bounded Convex Ray & Shift-Translation Constancy — `P/M51174:25-70`):**
  Proves that any convex function on a real module bounded above along lines (or globally) is
  constant via the discrete `1 / (n + 1)` convex secant squeeze, and deduces translation
  invariance of Lipschitz collapse-zero convex shift valuations (`Flat.v414582`).
* **Section `LZ3` (`CleanFlat`, `CleanLiouvilleFlat`, `dist² = 128` Bound, Skeleton-to-Uncountable Bridge & Dichotomy — `P/M82827`, `P/M66062`, `P/M94712`):**
  Formalizes `CleanFlat` and `CleanLiouvilleFlat`, proves abstract CAT(0) midpoint uniqueness and
  metric-square side/diagonal locking (`P/M94712.w398231`) directly from `quad_cat0`, proves the
  exact 4-point planar configuration `dist² = 128` and CAT(0) quadrilateral `32 * s` sum bound
  (`P/M66062.w961654`), establishes the two-sided Pythagorean dyadic Gaussian squeeze and
  second-order remainder bound, constructs an explicit countable dense rational-disk skeleton
  `exists_denseUnitBallSkeleton`, lifts `LZ1a` + `LZ1b` across ALL uncountable `TensorConfig Plane2`
  configurations (`exists_zornFree_uncountable_cleanFlat_minimal_and_stable`,
  `CleanLiouvilleFlat.lower_stability`, `exists_zornFree_cleanLiouvilleFlat`), and upgrades lower
  stability into the Liouville trichotomy (`P/M66062.w474197`).
* **Section `LZ4` (CRT `S`-Adic `(1/2) mod ℤ` Synthesis for All Primes & CAT(0) Midpoint Rigidity — `P/M59938`, `P/M95223`):**
  Proves the Bezout/CRT `(1/2) mod ℤ` phase bridge across arbitrary finite prime sets `S`
  (including `p = 2` via parity split on `∏_{p ∈ S} p^{b_p}`), together with the Apollonius
  parallelogram midpoint identity and unique metric midpoint rigidity on `ℝ²`.
-/

set_option autoImplicit false

open Finset Filter Topology

namespace ShtarkiLiouvilleZornFree

/-!
## Section 1 (`LZ1`): Cantor Diagonalization & Lexicographic `sInf` (Eliminating Zorn #1)
-/

section LZ1

/-- Countable coordinate box `∏_{k : ℕ} [0, B k]` bounding evaluation sequences. -/
def Box (B : ℕ → ℝ) : Set (ℕ → ℝ) :=
  { F : ℕ → ℝ | ∀ k, F k ∈ Set.Icc 0 (B k) }

/-- Sequential closedness under coordinatewise convergence in `ℕ → ℝ`. -/
def SeqClosed (K : Set (ℕ → ℝ)) : Prop :=
  ∀ (G : ℕ → (ℕ → ℝ)) (F : ℕ → ℝ),
    (∀ n, G n ∈ K) →
    (∀ k, Tendsto (fun n => G n k) atTop (𝓝 (F k))) →
    F ∈ K

lemma box_nonempty {B : ℕ → ℝ} (hB : ∀ k, 0 ≤ B k) : (Box B).Nonempty :=
  ⟨fun _ => 0, fun k => ⟨le_rfl, hB k⟩⟩

lemma box_seqClosed (B : ℕ → ℝ) : SeqClosed (Box B) := by
  intro G F hG hlim k
  exact ⟨ge_of_tendsto' (hlim k) fun n => (hG n k).1,
    le_of_tendsto' (hlim k) fun n => (hG n k).2⟩

private lemma nat_add_one_le_two_pow (m : ℕ) : (m : ℝ) + 1 ≤ (2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    rw [pow_succ]
    push_cast
    linarith

private lemma exists_gt_of_infinite {S : Set ℕ} (hS : S.Infinite) (N : ℕ) :
    ∃ j ∈ S, N < j := by
  by_contra! h_le
  refine hS ((Finset.range (N + 1)).finite_toSet.subset fun j hj => ?_)
  simpa only [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff] using h_le j hj

/-- One step of 1D interval bisection for a sequence `u : ℕ → ℝ`: selects the left half
`[a, (a+b)/2]` whenever infinitely many indices land in it, and `[(a+b)/2, b]` otherwise. -/
noncomputable def bisectStep (u : ℕ → ℝ) (ab : ℝ × ℝ) : ℝ × ℝ :=
  open Classical in
  let mid := (ab.1 + ab.2) / 2
  if { j : ℕ | u j ∈ Set.Icc ab.1 mid }.Infinite then (ab.1, mid) else (mid, ab.2)

/-- Recursive 1D bisection interval sequence starting from `[0, B]`. -/
noncomputable def bisectIv (u : ℕ → ℝ) (B : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, B)
  | m + 1 => bisectStep u (bisectIv u B m)

private lemma bisectIv_props {u : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ j, u j ∈ Set.Icc 0 B) (m : ℕ) :
    { j : ℕ | u j ∈ Set.Icc (bisectIv u B m).1 (bisectIv u B m).2 }.Infinite ∧
    0 ≤ (bisectIv u B m).1 ∧
    (bisectIv u B m).1 ≤ (bisectIv u B m).2 ∧
    (bisectIv u B m).2 ≤ B ∧
    (bisectIv u B m).2 - (bisectIv u B m).1 = B / (2 : ℝ) ^ m := by
  induction m with
  | zero =>
    have h_univ : { j : ℕ | u j ∈ Set.Icc 0 B } = Set.univ :=
      Set.eq_univ_of_forall hu
    refine ⟨?_, le_rfl, hB, le_rfl, by simp [bisectIv]⟩
    simpa only [bisectIv, h_univ] using Set.infinite_univ
  | succ m ih =>
    obtain ⟨h_inf, ha0, hab, hbB, h_width⟩ := ih
    classical
    set a : ℝ := (bisectIv u B m).1
    set b : ℝ := (bisectIv u B m).2
    let mid : ℝ := (a + b) / 2
    change { j : ℕ | u j ∈ Set.Icc
      (if { j : ℕ | u j ∈ Set.Icc a mid }.Infinite then (a, mid) else (mid, b)).1
      (if { j : ℕ | u j ∈ Set.Icc a mid }.Infinite then (a, mid) else (mid, b)).2 }.Infinite ∧
      0 ≤ (if { j : ℕ | u j ∈ Set.Icc a mid }.Infinite then (a, mid) else (mid, b)).1 ∧
      (if { j : ℕ | u j ∈ Set.Icc a mid }.Infinite then (a, mid) else (mid, b)).1 ≤
        (if { j : ℕ | u j ∈ Set.Icc a mid }.Infinite then (a, mid) else (mid, b)).2 ∧
      (if { j : ℕ | u j ∈ Set.Icc a mid }.Infinite then (a, mid) else (mid, b)).2 ≤ B ∧
      (if { j : ℕ | u j ∈ Set.Icc a mid }.Infinite then (a, mid) else (mid, b)).2 -
        (if { j : ℕ | u j ∈ Set.Icc a mid }.Infinite then (a, mid) else (mid, b)).1 =
        B / (2 : ℝ) ^ (m + 1)
    split_ifs with hL
    · refine ⟨hL, ha0, by dsimp [mid]; linarith, by dsimp [mid]; linarith, ?_⟩
      dsimp [mid]
      rw [pow_succ, ← div_div]
      linarith
    · have hR : { j : ℕ | u j ∈ Set.Icc mid b }.Infinite := by
        intro hR_fin
        have hL_fin : { j : ℕ | u j ∈ Set.Icc a mid }.Finite := Set.not_infinite.1 hL
        have h_sub : { j : ℕ | u j ∈ Set.Icc a b } ⊆
            { j : ℕ | u j ∈ Set.Icc a mid } ∪ { j : ℕ | u j ∈ Set.Icc mid b } := by
          intro j hj
          rcases le_total (u j) mid with h_le | h_ge
          · exact Or.inl ⟨hj.1, h_le⟩
          · exact Or.inr ⟨h_ge, hj.2⟩
        exact h_inf ((hL_fin.union hR_fin).subset h_sub)
      refine ⟨hR, by dsimp [mid]; linarith, by dsimp [mid]; linarith, hbB, ?_⟩
      dsimp [mid]
      rw [pow_succ, ← div_div]
      linarith

private lemma bisectIv_step_mono {u : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ j, u j ∈ Set.Icc 0 B) (m : ℕ) :
    (bisectIv u B m).1 ≤ (bisectIv u B (m + 1)).1 ∧
    (bisectIv u B (m + 1)).2 ≤ (bisectIv u B m).2 := by
  have hab : (bisectIv u B m).1 ≤ (bisectIv u B m).2 :=
    (bisectIv_props hB hu m).2.2.1
  classical
  set a : ℝ := (bisectIv u B m).1
  set b : ℝ := (bisectIv u B m).2
  let mid : ℝ := (a + b) / 2
  change a ≤ (if { j : ℕ | u j ∈ Set.Icc a mid }.Infinite then (a, mid) else (mid, b)).1 ∧
    (if { j : ℕ | u j ∈ Set.Icc a mid }.Infinite then (a, mid) else (mid, b)).2 ≤ b
  split_ifs
  · exact ⟨le_rfl, by dsimp [mid]; linarith⟩
  · exact ⟨by dsimp [mid]; linarith, le_rfl⟩

/-- Elementary 1D Bolzano–Weierstrass theorem on `[0, B]` via interval bisection and `iSup`,
completely avoiding Mathlib's `isCompact_Icc` (and its internal ultrafilter proof). -/
theorem bolzano_weierstrass_Icc {B : ℝ} (hB : 0 ≤ B)
    (u : ℕ → ℝ) (hu : ∀ j, u j ∈ Set.Icc 0 B) :
    ∃ (x : ℝ) (ψ : ℕ → ℕ),
      x ∈ Set.Icc 0 B ∧
      StrictMono ψ ∧
      Tendsto (fun m => u (ψ m)) atTop (𝓝 x) := by
  have h_props := bisectIv_props hB hu
  have h_mono_left : Monotone (fun m => (bisectIv u B m).1) :=
    monotone_nat_of_le_succ fun m => (bisectIv_step_mono hB hu m).1
  have h_anti_right : Antitone (fun m => (bisectIv u B m).2) :=
    antitone_nat_of_succ_le fun m => (bisectIv_step_mono hB hu m).2
  have h_cross : ∀ m n : ℕ, (bisectIv u B m).1 ≤ (bisectIv u B n).2 := fun m n =>
    (h_mono_left (le_max_left m n)).trans
      (((h_props (max m n)).2.2.1).trans (h_anti_right (le_max_right m n)))
  have h_bdd : BddAbove (Set.range fun m : ℕ => (bisectIv u B m).1) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact ((h_props m).2.2.1).trans (h_props m).2.2.2.1
  let x : ℝ := ⨆ m : ℕ, (bisectIv u B m).1
  have hx_iv : ∀ m : ℕ, x ∈ Set.Icc (bisectIv u B m).1 (bisectIv u B m).2 := fun m =>
    ⟨le_ciSup h_bdd m, ciSup_le fun n => h_cross n m⟩
  have hx_mem : x ∈ Set.Icc 0 B := by
    simpa only [bisectIv] using hx_iv 0
  let ψ : ℕ → ℕ :=
    Nat.rec ((h_props 0).1.nonempty.choose) fun m prev =>
      (exists_gt_of_infinite (h_props (m + 1)).1 prev).choose
  have hψ_mem : ∀ m : ℕ, u (ψ m) ∈ Set.Icc (bisectIv u B m).1 (bisectIv u B m).2 := by
    intro m
    cases m with
    | zero => exact (h_props 0).1.nonempty.choose_spec
    | succ m => exact (exists_gt_of_infinite (h_props (m + 1)).1 (ψ m)).choose_spec.1
  have hψ_mono : StrictMono ψ :=
    strictMono_nat_of_lt_succ fun m =>
      (exists_gt_of_infinite (h_props (m + 1)).1 (ψ m)).choose_spec.2
  refine ⟨x, ψ, hx_mem, hψ_mono, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (B / ε)
  refine ⟨M, fun m hm => ?_⟩
  have h_dist_le : dist (u (ψ m)) x ≤ B / (2 : ℝ) ^ m := by
    rw [Real.dist_eq, ← (h_props m).2.2.2.2, abs_sub_le_iff]
    exact ⟨by linarith [(hψ_mem m).2, (hx_iv m).1], by linarith [(hx_iv m).2, (hψ_mem m).1]⟩
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h_pow_gt : B / ε < (2 : ℝ) ^ m := by
    have hm_cast : (M : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hm
    linarith [hM, hm_cast, nat_add_one_le_two_pow m]
  have h_width_lt : B / (2 : ℝ) ^ m < ε := by
    rw [div_lt_iff₀ h2m_pos]
    have hB_lt : B < (2 : ℝ) ^ m * ε := (div_lt_iff₀ hε).1 h_pow_gt
    linarith
  exact lt_of_le_of_lt h_dist_le h_width_lt

/-- Single-coordinate 1D Bolzano–Weierstrass subsequence extraction on `[0, B k]` via
elementary interval bisection (`bolzano_weierstrass_Icc`). -/
private lemma coord_subseq_extract {B : ℕ → ℝ} (hB : ∀ k, 0 ≤ B k) {G : ℕ → (ℕ → ℝ)}
    (hG : ∀ n k, G n k ∈ Set.Icc 0 (B k)) (k : ℕ)
    (φ : { f : ℕ → ℕ // StrictMono f }) :
    ∃ (x : ℝ) (ψ : ℕ → ℕ),
      x ∈ Set.Icc 0 (B k) ∧
      StrictMono ψ ∧
      Tendsto (fun j => G (φ.1 (ψ j)) k) atTop (𝓝 x) :=
  bolzano_weierstrass_Icc (hB k) (fun j => G (φ.1 j) k) (fun j => hG (φ.1 j) k)

/-- Explicit 1D Bolzano–Weierstrass Cantor diagonalization on `∏_{k : ℕ} [0, B k]`,
using only elementary 1D interval bisection (`bolzano_weierstrass_Icc`) and `Nat` recursion. -/
theorem cantor_diagonal_subseq {B : ℕ → ℝ} (hB : ∀ k, 0 ≤ B k)
    (G : ℕ → (ℕ → ℝ)) (hG : ∀ n k, G n k ∈ Set.Icc 0 (B k)) :
    ∃ (F : ℕ → ℝ) (Δ : ℕ → ℕ),
      (∀ k, F k ∈ Set.Icc 0 (B k)) ∧
      StrictMono Δ ∧
      ∀ k, Tendsto (fun j => G (Δ j) k) atTop (𝓝 (F k)) := by
  let limVal : ℕ → { f : ℕ → ℕ // StrictMono f } → ℝ :=
    fun k φ => (coord_subseq_extract hB hG k φ).choose
  let nextSub : ℕ → { f : ℕ → ℕ // StrictMono f } → (ℕ → ℕ) :=
    fun k φ => (coord_subseq_extract hB hG k φ).choose_spec.choose
  have hSpec : ∀ k φ,
      limVal k φ ∈ Set.Icc 0 (B k) ∧
      StrictMono (nextSub k φ) ∧
      Tendsto (fun j => G (φ.1 (nextSub k φ j)) k) atTop (𝓝 (limVal k φ)) :=
    fun k φ => (coord_subseq_extract hB hG k φ).choose_spec.choose_spec
  let φSeq : ℕ → { f : ℕ → ℕ // StrictMono f } :=
    Nat.rec ⟨id, strictMono_id⟩ fun k φ =>
      ⟨φ.1 ∘ nextSub k φ, φ.2.comp (hSpec k φ).2.1⟩
  let F : ℕ → ℝ := fun k => limVal k (φSeq k)
  let Δ : ℕ → ℕ := fun j => (φSeq j).1 j
  have hΔ_mono : StrictMono Δ := by
    refine strictMono_nat_of_lt_succ fun j => ?_
    have h_step : j < nextSub j (φSeq j) (j + 1) :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self j) ((hSpec j (φSeq j)).2.1.id_le (j + 1))
    exact (φSeq j).2 h_step
  let tail : ℕ → ℕ → (ℕ → ℕ) := fun m =>
    Nat.rec id fun d t => t ∘ nextSub (m + d) (φSeq (m + d))
  have htail_mono : ∀ m d, StrictMono (tail m d) := by
    intro m d
    induction d with
    | zero => exact strictMono_id
    | succ d ih => exact ih.comp (hSpec (m + d) (φSeq (m + d))).2.1
  have hφ_add : ∀ m d x, (φSeq (m + d)).1 x = (φSeq m).1 (tail m d x) := by
    intro m d
    induction d with
    | zero => intro x; rfl
    | succ d ih =>
      intro x
      change (φSeq (m + d)).1 (nextSub (m + d) (φSeq (m + d)) x) =
        (φSeq m).1 (tail m d (nextSub (m + d) (φSeq (m + d)) x))
      exact ih (nextSub (m + d) (φSeq (m + d)) x)
  have hF_mem : ∀ k, F k ∈ Set.Icc 0 (B k) := fun k =>
    ⟨(hSpec k (φSeq k)).1.1,
      (hSpec k (φSeq k)).1.2.trans ((le_max_left (B k) 0).trans (max_eq_left (hB k)).le)⟩
  refine ⟨F, Δ, hF_mem, hΔ_mono, fun k => ?_⟩
  let τ : ℕ → ℕ := fun j => tail (k + 1) j (j + (k + 1))
  have hτ_top : Tendsto τ atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) tendsto_id
    exact le_trans (Nat.le_add_right j (k + 1)) ((htail_mono (k + 1) j).id_le (j + (k + 1)))
  have h_base : Tendsto (fun n => G ((φSeq (k + 1)).1 n) k) atTop (𝓝 (F k)) :=
    (hSpec k (φSeq k)).2.2
  have h_comp : Tendsto (fun j => G ((φSeq (k + 1)).1 (τ j)) k) atTop (𝓝 (F k)) :=
    h_base.comp hτ_top
  have h_eq : (fun j => G ((φSeq (k + 1)).1 (τ j)) k) = fun j => G (Δ (j + (k + 1))) k := by
    funext j
    have hidx : (φSeq (k + 1)).1 (τ j) = Δ (j + (k + 1)) := by
      dsimp [τ, Δ]
      rw [← hφ_add (k + 1) j (j + (k + 1)), Nat.add_comm (k + 1) j]
    rw [hidx]
  rw [h_eq] at h_comp
  exact (tendsto_add_atTop_iff_nat (k + 1)).1 h_comp

/-- Coordinatewise `sInf` slice `{ G ∈ S | G k = inf_{H ∈ S} H k }`. -/
noncomputable def coordMinSlice (S : Set (ℕ → ℝ)) (k : ℕ) : Set (ℕ → ℝ) :=
  { G ∈ S | G k = sInf ((fun H : ℕ → ℝ => H k) '' S) }

lemma coord_image_bddBelow {B : ℕ → ℝ} {S : Set (ℕ → ℝ)} (hSB : S ⊆ Box B) (k : ℕ) :
    BddBelow ((fun H : ℕ → ℝ => H k) '' S) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨H, hHS, rfl⟩
  exact (hSB hHS k).1

/-- For any nonempty sequentially closed `S ⊆ Box B` and coordinate `k`, the coordinate
infimum `sInf ((fun H => H k) '' S)` is attained on `S`, and the minimizing slice remains
sequentially closed and contained in `S`. -/
theorem coordMinSlice_nonempty_and_seqClosed {B : ℕ → ℝ} (hB : ∀ k, 0 ≤ B k)
    {S : Set (ℕ → ℝ)} (hSB : S ⊆ Box B) (hS_closed : SeqClosed S) (hS_ne : S.Nonempty)
    (k : ℕ) :
    (coordMinSlice S k).Nonempty ∧ SeqClosed (coordMinSlice S k) ∧ coordMinSlice S k ⊆ S := by
  set m : ℝ := sInf ((fun H : ℕ → ℝ => H k) '' S)
  have h_approx : ∀ j : ℕ, ∃ G ∈ S, G k < m + 1 / ((j : ℝ) + 1) := by
    intro j
    have hpos : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    obtain ⟨y, ⟨G, hGS, rfl⟩, hy⟩ := Real.lt_sInf_add_pos (hS_ne.image _) hpos
    exact ⟨G, hGS, hy⟩
  choose G hGS hG_lt using h_approx
  obtain ⟨F, Δ, _, hΔ, hlim⟩ :=
    cantor_diagonal_subseq hB G (fun j i => hSB (hGS j) i)
  have hFS : F ∈ S := hS_closed (fun j => G (Δ j)) F (fun j => hGS (Δ j)) hlim
  have hm_le : m ≤ F k :=
    csInf_le (coord_image_bddBelow hSB k) ⟨F, hFS, rfl⟩
  have h_rhs : Tendsto (fun j : ℕ => m + 1 / ((Δ j : ℝ) + 1)) atTop (𝓝 m) := by
    simpa using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hΔ.tendsto_atTop).const_add m
  have hF_le : F k ≤ m :=
    le_of_tendsto_of_tendsto' (hlim k) h_rhs fun j => (hG_lt (Δ j)).le
  have hFk : F k = m := le_antisymm hF_le hm_le
  refine ⟨⟨F, hFS, hFk⟩, ?_, fun _ hH => hH.1⟩
  intro H L hH hL_lim
  refine ⟨hS_closed H L (fun n => (hH n).1) hL_lim, ?_⟩
  have h_const : Tendsto (fun n => H n k) atTop (𝓝 m) :=
    tendsto_const_nhds.congr fun n => ((hH n).2).symm
  exact tendsto_nhds_unique (hL_lim k) h_const

/-- Recursive lexicographic minimization tower:
`KSeq K 0 = K`, `KSeq K (n + 1) = { G ∈ KSeq K n | G n = inf_{H ∈ KSeq K n} H n }`. -/
noncomputable def KSeq (K : Set (ℕ → ℝ)) : ℕ → Set (ℕ → ℝ)
  | 0 => K
  | n + 1 => coordMinSlice (KSeq K n) n

lemma KSeq_subset_prev (K : Set (ℕ → ℝ)) (n : ℕ) : KSeq K (n + 1) ⊆ KSeq K n :=
  fun _ h => h.1

lemma KSeq_anti (K : Set (ℕ → ℝ)) {m n : ℕ} (hmn : m ≤ n) : KSeq K n ⊆ KSeq K m := by
  induction n, hmn using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ n _ ih => exact (KSeq_subset_prev K n).trans ih

lemma KSeq_invariants {B : ℕ → ℝ} (hB : ∀ k, 0 ≤ B k) {K : Set (ℕ → ℝ)}
    (hKB : K ⊆ Box B) (hK_closed : SeqClosed K) (hK_ne : K.Nonempty) (n : ℕ) :
    KSeq K n ⊆ Box B ∧ SeqClosed (KSeq K n) ∧ (KSeq K n).Nonempty := by
  induction n with
  | zero => exact ⟨hKB, hK_closed, hK_ne⟩
  | succ n ih =>
    obtain ⟨h_ne, h_cl, h_sub⟩ :=
      coordMinSlice_nonempty_and_seqClosed hB ih.1 ih.2.1 ih.2.2 n
    exact ⟨h_sub.trans ih.1, h_cl, h_ne⟩

/-- **`LZ1a` (`exists_zornFree_minimal_valuation` — Replaces Zorn #1 `P/M51174.w389242`):**
Every nonempty sequentially closed subset `K ⊆ Box B` possesses an explicit Cantor-diagonal
lexicographic minimum `F_* ∈ K` satisfying `∀ G ∈ K, (∀ k, G k ≤ F_* k) → G = F_*`,
with zero appeals to Zorn's lemma or ultrafilter compactness. -/
theorem exists_zornFree_minimal_valuation {B : ℕ → ℝ} (hB : ∀ k, 0 ≤ B k)
    {K : Set (ℕ → ℝ)} (hKB : K ⊆ Box B) (hK_closed : SeqClosed K) (hK_ne : K.Nonempty) :
    ∃ F_star ∈ K,
      (∀ n, F_star ∈ KSeq K n) ∧
      ∀ G ∈ K, (∀ k, G k ≤ F_star k) → G = F_star := by
  have hInv := fun n => KSeq_invariants hB hKB hK_closed hK_ne n
  choose G hG_mem using fun n => (hInv n).2.2
  obtain ⟨F_star, Δ, _, hΔ, hlim⟩ :=
    cantor_diagonal_subseq hB G (fun n k => (hInv n).1 (hG_mem n) k)
  have hF_all : ∀ n, F_star ∈ KSeq K n := by
    intro n
    refine (hInv n).2.1 (fun j => G (Δ (j + n))) F_star (fun j => ?_) (fun k => ?_)
    · have hle : n ≤ Δ (j + n) :=
        le_trans (Nat.le_add_left n j) (hΔ.id_le (j + n))
      exact KSeq_anti K hle (hG_mem (Δ (j + n)))
    · exact (tendsto_add_atTop_iff_nat n).2 (hlim k)
  refine ⟨F_star, hF_all 0, hF_all, fun H hHK h_le => ?_⟩
  have hH_all : ∀ n, H ∈ KSeq K n := by
    intro n
    induction n with
    | zero => exact hHK
    | succ n ih =>
      have h_inf_eq : F_star n = sInf ((fun M : ℕ → ℝ => M n) '' KSeq K n) := (hF_all (n + 1)).2
      have h_inf_le : sInf ((fun M : ℕ → ℝ => M n) '' KSeq K n) ≤ H n :=
        csInf_le (coord_image_bddBelow (hInv n).1 n) ⟨H, ih, rfl⟩
      have h_eq_n : H n = sInf ((fun M : ℕ → ℝ => M n) '' KSeq K n) :=
        le_antisymm ((h_le n).trans_eq h_inf_eq) h_inf_le
      exact ⟨ih, h_eq_n⟩
  funext k
  have hH_eq : H k = sInf ((fun M : ℕ → ℝ => M k) '' KSeq K k) := (hH_all (k + 1)).2
  have hF_eq : F_star k = sInf ((fun M : ℕ → ℝ => M k) '' KSeq K k) := (hF_all (k + 1)).2
  exact hH_eq.trans hF_eq.symm

/-- **`LZ1b` (`zornFree_minimal_lower_stability` — Replaces `P/M51174.w883009`):**
For any minimal element `F_* ∈ K` of a sequentially closed `K ⊆ Box B`, every target
coordinate `k₀ : ℕ` and tolerance `ε > 0` admits a finite prefix `N : ℕ` and margin `δ > 0`
such that `∀ G ∈ K, (∀ k < N, G k ≤ F_* k + δ) → F_* k₀ - ε ≤ G k₀`. -/
theorem zornFree_minimal_lower_stability {B : ℕ → ℝ} (hB : ∀ k, 0 ≤ B k)
    {K : Set (ℕ → ℝ)} (hKB : K ⊆ Box B) (hK_closed : SeqClosed K)
    {F_star : ℕ → ℝ} (hF_min : ∀ G ∈ K, (∀ k, G k ≤ F_star k) → G = F_star)
    (k₀ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (δ : ℝ),
      0 < δ ∧
      ∀ G ∈ K, (∀ k < N, G k ≤ F_star k + δ) → F_star k₀ - ε ≤ G k₀ := by
  by_contra! h_bad
  have h_seq : ∀ N : ℕ, ∃ G ∈ K,
      (∀ k < N, G k ≤ F_star k + 1 / ((N : ℝ) + 1)) ∧ G k₀ < F_star k₀ - ε := by
    intro N
    exact h_bad N (1 / ((N : ℝ) + 1)) (by positivity)
  choose G hGK hG_pref hG_low using h_seq
  obtain ⟨G_inf, Δ, _, hΔ, hlim⟩ :=
    cantor_diagonal_subseq hB G (fun N k => hKB (hGK N) k)
  have hG_inf_mem : G_inf ∈ K :=
    hK_closed (fun j => G (Δ j)) G_inf (fun j => hGK (Δ j)) hlim
  have hG_inf_le : ∀ k, G_inf k ≤ F_star k := by
    intro k
    have h_rhs : Tendsto (fun j : ℕ => F_star k + 1 / ((Δ j : ℝ) + 1)) atTop (𝓝 (F_star k)) := by
      simpa using
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hΔ.tendsto_atTop).const_add
          (F_star k)
    have h_ev : ∀ᶠ j : ℕ in atTop, G (Δ j) k ≤ F_star k + 1 / ((Δ j : ℝ) + 1) := by
      filter_upwards [eventually_ge_atTop (k + 1)] with j hj
      have hk_lt : k < Δ j := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (hj.trans (hΔ.id_le j))
      exact hG_pref (Δ j) k hk_lt
    exact le_of_tendsto_of_tendsto (hlim k) h_rhs h_ev
  have h_eq : G_inf = F_star := hF_min G_inf hG_inf_mem hG_inf_le
  have h_k0_le : G_inf k₀ ≤ F_star k₀ - ε :=
    le_of_tendsto' (hlim k₀) fun j => (hG_low (Δ j)).le
  rw [h_eq] at h_k0_le
  linarith

/-- Combined Zorn-free existence + quantitative lower stability package (`LZ1a` + `LZ1b`). -/
theorem exists_zornFree_liouville_minimal_package {B : ℕ → ℝ} (hB : ∀ k, 0 ≤ B k)
    {K : Set (ℕ → ℝ)} (hKB : K ⊆ Box B) (hK_closed : SeqClosed K) (hK_ne : K.Nonempty) :
    ∃ F_star ∈ K,
      (∀ G ∈ K, (∀ k, G k ≤ F_star k) → G = F_star) ∧
      ∀ (k₀ : ℕ) {ε : ℝ}, 0 < ε →
        ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧
          ∀ G ∈ K, (∀ k < N, G k ≤ F_star k + δ) → F_star k₀ - ε ≤ G k₀ := by
  obtain ⟨F_star, hF_mem, _, hF_min⟩ :=
    exists_zornFree_minimal_valuation hB hKB hK_closed hK_ne
  exact ⟨F_star, hF_mem, hF_min,
    fun k₀ _ hε => zornFree_minimal_lower_stability hB hKB hK_closed hF_min k₀ hε⟩

end LZ1

/-!
## Section 2 (`LZ2`): Bounded Convex Ray & Shift-Translation Constancy (`P/M51174:25-70`)
-/

section LZ2

/-- Discrete convex secant squeeze (`(1 - 1/(n+1)) • x + (1/(n+1)) • (x + (n+1) • (y - x)) = y`):
if `f : E → ℝ` is convex on `Set.univ` and bounded above along the natural-number ray from `x`
through `y`, then `f y ≤ f x` (clean-room counterpart of `P/M51174.w396593`). -/
theorem convexOn_le_of_bddAbove_nat_ray {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {x y : E} {M : ℝ}
    (hM : ∀ n : ℕ, f (x + ((n : ℝ) + 1) • (y - x)) ≤ M) :
    f y ≤ f x := by
  have h_step : ∀ n : ℕ,
      f y ≤ (1 - 1 / ((n : ℝ) + 1)) * f x + (1 / ((n : ℝ) + 1)) * M := by
    intro n
    set r : ℝ := 1 / ((n : ℝ) + 1)
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hr_nonneg : 0 ≤ r := by positivity
    have hr_le_one : r ≤ 1 := by
      dsimp [r]
      rw [div_le_one hn_pos]
      linarith [n.cast_nonneg (α := ℝ)]
    have h_comb : (1 - r) • x + r • (x + ((n : ℝ) + 1) • (y - x)) = y := by
      have h_mul : r * ((n : ℝ) + 1) = 1 := one_div_mul_cancel hn_pos.ne'
      rw [smul_add, smul_smul, h_mul, one_smul, sub_smul, one_smul]
      abel
    have h_conv := hf.2 (Set.mem_univ x) (Set.mem_univ (x + ((n : ℝ) + 1) • (y - x)))
      (sub_nonneg.2 hr_le_one) hr_nonneg (sub_add_cancel 1 r)
    rw [h_comb, smul_eq_mul, smul_eq_mul] at h_conv
    have h_mul_le := mul_le_mul_of_nonneg_left (hM n) hr_nonneg
    linarith
  have h_lim : Tendsto
      (fun n : ℕ => (1 - 1 / ((n : ℝ) + 1)) * f x + (1 / ((n : ℝ) + 1)) * M)
      atTop (𝓝 (f x)) := by
    have hz := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h1 : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 1)) * f x) atTop (𝓝 ((1 - 0) * f x)) :=
      (tendsto_const_nhds.sub hz).mul_const (f x)
    have h2 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) * M) atTop (𝓝 (0 * M)) :=
      hz.mul_const M
    simpa using h1.add h2
  exact ge_of_tendsto' h_lim h_step

/-- Any convex function `f : E → ℝ` bounded above along every affine line `t ↦ x + t • (y - x)`
is globally constant (`∀ x y, f x = f y`). -/
theorem convexOn_const_of_bddAbove_lines {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (h_lines : ∀ x y : E, ∃ M : ℝ, ∀ t : ℝ, f (x + t • (y - x)) ≤ M) :
    ∀ x y : E, f x = f y := by
  intro x y
  obtain ⟨M₁, hM₁⟩ := h_lines x y
  obtain ⟨M₂, hM₂⟩ := h_lines y x
  exact le_antisymm
    (convexOn_le_of_bddAbove_nat_ray hf fun n => hM₂ ((n : ℝ) + 1))
    (convexOn_le_of_bddAbove_nat_ray hf fun n => hM₁ ((n : ℝ) + 1))

/-- Any globally bounded-above convex function `f : E → ℝ` on a real module is constant. -/
theorem convexOn_const_of_bddAbove {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) {M : ℝ} (hM : ∀ x : E, f x ≤ M) :
    ∀ x y : E, f x = f y :=
  convexOn_const_of_bddAbove_lines hf fun _ _ => ⟨M, fun _ => hM _⟩

/-- Translation-invariance of bounded convex shift valuations (`P/M51174` `Flat.v414582`):
if `Φ : (V → E) → ℝ` is convex, vanishes on constant configurations, and is Lipschitz with
respect to coordinatewise shift distances, then `Φ (fun v => y v + c) = Φ y` for all `c : E`. -/
theorem shift_valuation_translation_invariant {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : (V → E) → ℝ} (hconv : ConvexOn ℝ Set.univ Φ)
    (hcollapse : ∀ c : E, Φ (fun _ => c) = 0)
    {N : ℝ} (hlip : ∀ u w : V → E, Φ u ≤ Φ w + N * ∑ v : V, ‖u v - w v‖)
    (y : V → E) (c : E) :
    Φ (fun v => y v + c) = Φ y := by
  let φ : E → ℝ := fun z => Φ (fun v => y v + z)
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab => ?_⟩
    have h_aff : (fun v => y v + (a • z₁ + b • z₂)) =
        a • (fun v => y v + z₁) + b • (fun v => y v + z₂) := by
      funext v
      simp only [Pi.add_apply, Pi.smul_apply]
      rw [show a = 1 - b by linarith]
      module
    dsimp [φ]
    rw [h_aff]
    exact hconv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hφ_bdd : ∀ z : E, φ z ≤ N * ∑ v : V, ‖y v‖ := by
    intro z
    have h1 := hlip (fun v => y v + z) (fun _ => z)
    simp only [hcollapse z, zero_add, add_sub_cancel_right] at h1
    exact h1
  have h_eq := convexOn_const_of_bddAbove hφ_conv hφ_bdd c 0
  simpa [φ] using h_eq

end LZ2

/-!
## Section 3 (`LZ3`): `CleanFlat`, `CleanLiouvilleFlat`, 4-Point `dist² = 128` Bound & Dichotomy
-/

section LZ3

/-- 2D Euclidean plane `ℝ²` (`v297605` in `P/M82827.lean:13`). -/
abbrev Plane2 := EuclideanSpace ℝ (Fin 2)

/-- 4-point corner index type `Fin 2 × Bool` (`w651222` in `P/M66062.lean`). -/
abbrev CornerIdx := Fin 2 × Bool

/-- Explicit 2D Euclidean vector constructor `(x₀, x₁) ∈ Plane2`. -/
noncomputable def vec2 (x₀ x₁ : ℝ) : Plane2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x₀, x₁]

@[simp] lemma vec2_zero (x₀ x₁ : ℝ) : vec2 x₀ x₁ 0 = x₀ := rfl
@[simp] lemma vec2_one (x₀ x₁ : ℝ) : vec2 x₀ x₁ 1 = x₁ := rfl

/-- Exact 4-point planar configuration from `P/M16933.lean:22-23` (`w246940`):
`(0, false) ↦ (-8, -3)`, `(0, true) ↦ (8, -3)`, `(1, false) ↦ (0, -11)`, `(1, true) ↦ (0, 5)`. -/
noncomputable def squareCorner (l : CornerIdx) : Plane2 :=
  vec2 0 (-3) + PiLp.single 2 l.1 (if l.2 then (8 : ℝ) else -8)

theorem squareCorner_injective : Function.Injective squareCorner := by
  rintro ⟨i, b⟩ ⟨j, c⟩ h
  have hp := congrArg (fun p : Plane2 => (p 0, p 1)) h
  fin_cases i <;> fin_cases j <;> cases b <;> cases c <;>
    first
      | rfl
      | (simp [squareCorner] at hp; done)
      | (simp [squareCorner] at hp; norm_num at hp)

theorem squareCorner_outside_unit_ball (l : CornerIdx) :
    1 < ‖squareCorner l‖ ∧ ‖squareCorner l‖ ≤ 11 := by
  rcases l with ⟨i, b⟩
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  fin_cases i <;> cases b <;>
    (simp [squareCorner, Real.lt_sqrt, Real.sqrt_le_left]; norm_num)

/-- All four cross-axis distances squared equal `128` (`P/M66062.w481362`). -/
theorem squareCorner_side_dist_sq (b c : Bool) :
    dist (squareCorner (0, b)) (squareCorner (1, c)) ^ 2 = 128 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  cases b <;> cases c <;>
    (simp [squareCorner]; norm_num)

/-- Non-opposite vertex pair predicate (`P/M66062.w960977`). -/
def NonOppositePair {Λ : Type*} (e : CornerIdx → Λ) (p q : Λ) : Prop :=
  ∀ (i : Fin 2) (b : Bool), (p, q) ≠ (e (i, b), e (i, !b))

theorem nonOpposite_cross_corners {Λ : Type*} {pos : Λ → Plane2} {e : CornerIdx → Λ}
    (he : ∀ l, pos (e l) = squareCorner l) (b c : Bool) :
    NonOppositePair e (e (0, b)) (e (1, c)) := by
  intro i b' h
  have hinj : Function.Injective e := fun l₁ l₂ h_eq =>
    squareCorner_injective (by rw [← he l₁, ← he l₂, h_eq])
  have h1 := congrArg Prod.fst (hinj (Prod.mk.inj h).1)
  have h2 := congrArg Prod.fst (hinj (Prod.mk.inj h).2)
  exact Fin.zero_ne_one (h1.trans h2.symm)

/-- Canonical finite tensor configuration positioned in `P` (`w048932 P` in `P/M64375:102-110`). -/
structure TensorConfig (P : Type) where
  arity : ℕ
  dim : Fin arity → ℕ
  T : (∀ v : Fin arity, Fin (dim v)) → ℚ
  y : Fin arity → P

/-- Pushforward of spatial anchor points `y` along `f : P → Q` (`w156992 x.T (f ∘ x.y)`). -/
def TensorConfig.pushPos {P Q : Type} (f : P → Q) (x : TensorConfig P) : TensorConfig Q :=
  { arity := x.arity, dim := x.dim, T := x.T, y := f ∘ x.y }

/-- Logarithmic dimension capacity `∑ v, log (dim v)` (`w048932.v818434`). -/
noncomputable def TensorConfig.logCard {P : Type} (x : TensorConfig P) : ℝ :=
  ∑ v : Fin x.arity, Real.log (x.dim v)

/-- Coordinate support capacity bound (`w048932.w185712`). -/
def TensorConfig.SupportBound {P : Type} (x : TensorConfig P) (N : ℝ) : Prop :=
  ∃ A : ∀ v : Fin x.arity, Finset (Fin (x.dim v)),
    (∀ z, x.T z ≠ 0 → ∀ v, z v ∈ A v) ∧
    ∑ v : Fin x.arity, Real.log (A v).card ≤ N

lemma TensorConfig.supportBound_logCard {P : Type} (x : TensorConfig P) :
    x.SupportBound x.logCard := by
  refine ⟨fun _ => Finset.univ, fun _ _ _ => Finset.mem_univ _, ?_⟩
  simp [TensorConfig.logCard]

lemma TensorConfig.supportBound_mono {P : Type} {x : TensorConfig P} {M N : ℝ}
    (hM : x.SupportBound M) (hMN : M ≤ N) : x.SupportBound N := by
  obtain ⟨A, hA1, hA2⟩ := hM
  exact ⟨A, hA1, hA2.trans hMN⟩

lemma TensorConfig.supportBound_pushPos {P Q : Type} (f : P → Q)
    {x : TensorConfig P} {N : ℝ} (hN : x.SupportBound N) :
    (x.pushPos f).SupportBound N := hN

/-- Tensor integral predicate (`Integral` in `P/M64375:44`). -/
def TensorIntegral {ι : Type*} (T : ι → ℚ) : Prop :=
  ∀ z, ∃ n : ℤ, T z = n

/-- `m`-fold Kronecker tensor power (`w857491` in `P/M64375:32-33`). -/
def tensorPow {arity : ℕ} {dim : Fin arity → ℕ} (m : ℕ)
    (T : (∀ v : Fin arity, Fin (dim v)) → ℚ)
    (z : ∀ v : Fin arity, Fin m → Fin (dim v)) : ℚ :=
  ∏ i : Fin m, T (fun v => z v i)

/-- Clean-room CAT(0) metric tensor valuation (`v412880 P` in `P/M64375` + `P/M37047`). -/
structure CleanMetricVal (P : Type) where
  val : TensorConfig P → ℝ
  d : P → P → ℝ
  val_nonneg : ∀ x, 0 ≤ val x
  d_nonneg : ∀ p q, 0 ≤ d p q
  d_symm : ∀ p q, d p q = d q p
  d_self : ∀ p, d p p = 0
  d_triangle : ∀ p q r, d p r ≤ d p q + d q r
  quad_cat0 : ∀ a b c u,
    d a c ^ 2 + d b u ^ 2 ≤ d a b ^ 2 + d b c ^ 2 + d c u ^ 2 + d u a ^ 2
  val_collapse : ∀ (x : TensorConfig P) (c : P), (∀ v, x.y v = c) → val x = 0
  val_lipschitz : ∀ (x : TensorConfig P) (N r : ℝ) (y' : Fin x.arity → P),
    x.SupportBound N → 0 ≤ r → (∀ v, d (x.y v) (y' v) ≤ r) →
    val { x with y := y' } ≤ val x + r * N

namespace CleanMetricVal

/-- **Abstract CAT(0) Midpoint Uniqueness (`P/M95223` / `P/M37047.w098123`):**
Directly from the Reshetnyak CAT(0) 4-point quadrilateral inequality `quad_cat0` (without
assuming an inner-product space or geodesic structure), any two metric midpoints `m₁, m₂` of
`(x, y)` satisfy `f.d m₁ m₂ = 0`. -/
theorem cat0_unique_metric_midpoint {P : Type} (f : CleanMetricVal P) {x y m₁ m₂ : P}
    (hm₁x : f.d x m₁ = f.d x y / 2) (hm₁y : f.d m₁ y = f.d x y / 2)
    (hm₂x : f.d x m₂ = f.d x y / 2) (hm₂y : f.d m₂ y = f.d x y / 2) :
    f.d m₁ m₂ = 0 := by
  have hq := f.quad_cat0 x m₁ y m₂
  rw [f.d_symm y m₂, f.d_symm m₂ x, hm₁x, hm₁y, hm₂x, hm₂y] at hq
  have h_sq_le : f.d m₁ m₂ ^ 2 ≤ 0 := by nlinarith
  have h_sq_zero : f.d m₁ m₂ ^ 2 = 0 := le_antisymm h_sq_le (sq_nonneg _)
  exact pow_eq_zero_iff two_ne_zero |>.mp h_sq_zero

/-- Separated-metric corollary of `cat0_unique_metric_midpoint`: `m₁ = m₂`. -/
theorem cat0_unique_metric_midpoint_eq {P : Type} (f : CleanMetricVal P)
    (h_sep : ∀ p q : P, f.d p q = 0 → p = q) {x y m₁ m₂ : P}
    (hm₁x : f.d x m₁ = f.d x y / 2) (hm₁y : f.d m₁ y = f.d x y / 2)
    (hm₂x : f.d x m₂ = f.d x y / 2) (hm₂y : f.d m₂ y = f.d x y / 2) :
    m₁ = m₂ :=
  h_sep m₁ m₂ (f.cat0_unique_metric_midpoint hm₁x hm₁y hm₂x hm₂y)

/-- **Abstract CAT(0) Metric-Square Side & Diagonal Locking (`P/M94712.w398231`):**
In any `CleanMetricVal P`, if four vertices `A, B, C, D` have sides `≤ L` and diagonal sum
`2 * √2 * L ≤ f.d A C + f.d B D`, then `quad_cat0` locks all four sides to `L` and both
squared diagonals to `2 * L ^ 2` (`f.d A C = f.d B D`). In the MIT repository, `P/M95223`
builds its `[0, 1]² → P` bilinear geodesic square parameterization `w232456` on top of this
exact square-locking predicate (`v036033`), feeding `P/M16933.v209279` (`PlanarSquareRigidity`). -/
theorem cat0_metric_square_lock {P : Type} (f : CleanMetricVal P) {L : ℝ} {A B C D : P}
    (hAB : f.d A B ≤ L) (hBC : f.d B C ≤ L) (hCD : f.d C D ≤ L) (hDA : f.d D A ≤ L)
    (h_diag : 2 * Real.sqrt 2 * L ≤ f.d A C + f.d B D) :
    f.d A B = L ∧ f.d B C = L ∧ f.d C D = L ∧ f.d D A = L ∧
    f.d A C ^ 2 = 2 * L ^ 2 ∧ f.d B D ^ 2 = 2 * L ^ 2 ∧ f.d A C = f.d B D := by
  have hL : 0 ≤ L := (f.d_nonneg A B).trans hAB
  have hq := f.quad_cat0 A B C D
  have h_diag_sq : (2 * Real.sqrt 2 * L) ^ 2 ≤ (f.d A C + f.d B D) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h_diag 2
  rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two] at h_diag_sq
  have hAB2 : f.d A B ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (f.d_nonneg A B) hAB 2
  have hBC2 : f.d B C ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (f.d_nonneg B C) hBC 2
  have hCD2 : f.d C D ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (f.d_nonneg C D) hCD 2
  have hDA2 : f.d D A ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (f.d_nonneg D A) hDA 2
  have h_eq_diag : f.d A C = f.d B D := by
    nlinarith [sq_nonneg (f.d A C - f.d B D)]
  have hAC2 : f.d A C ^ 2 = 2 * L ^ 2 := by
    rw [← h_eq_diag] at h_diag_sq hq
    nlinarith
  have hBD2 : f.d B D ^ 2 = 2 * L ^ 2 := h_eq_diag ▸ hAC2
  have h_side_eq : ∀ {u v : P}, f.d u v ≤ L → L ^ 2 ≤ f.d u v ^ 2 → f.d u v = L :=
    fun {u v} huv huv2 => le_antisymm huv (by nlinarith [f.d_nonneg u v])
  exact ⟨h_side_eq hAB (by nlinarith), h_side_eq hBC (by nlinarith),
    h_side_eq hCD (by nlinarith), h_side_eq hDA (by nlinarith), hAC2, hBD2, h_eq_diag⟩

end CleanMetricVal

/-- **`P/M66062.w961654` (4-point planar diagonal `dist² = 128` → `32 * s` sum bound):**
If `f : CleanMetricVal Λ` has `s`-Lipschitz non-opposite distances relative to `pos : Λ → Plane2`
with `pos (e l) = squareCorner l`, then `∑ i : Fin 2, f.d (e (i, true)) (e (i, false)) ≤ 32 * s`. -/
theorem quadrilateral_diagonal_sum_le_32_mul {Λ : Type} {pos : Λ → Plane2} {e : CornerIdx → Λ}
    (he : ∀ l, pos (e l) = squareCorner l) (f : CleanMetricVal Λ) {s : ℝ} (hs : 0 ≤ s)
    (h : ∀ p q, NonOppositePair e p q → f.d p q ≤ s * dist (pos p) (pos q)) :
    ∑ i : Fin 2, f.d (e (i, true)) (e (i, false)) ≤ 32 * s := by
  have h_side : ∀ b c : Bool, f.d (e (0, b)) (e (1, c)) ^ 2 ≤ s ^ 2 * 128 := by
    intro b c
    have h1 := pow_le_pow_left₀ (f.d_nonneg _ _) (h _ _ (nonOpposite_cross_corners he b c)) 2
    rwa [mul_pow, he, he, squareCorner_side_dist_sq] at h1
  have hq := f.quad_cat0 (e (0, true)) (e (1, true)) (e (0, false)) (e (1, false))
  rw [f.d_symm (e (1, true)) (e (0, false)), f.d_symm (e (1, false)) (e (0, true))] at hq
  rw [Fin.sum_univ_two]
  have hd0 := f.d_nonneg (e (0, true)) (e (0, false))
  have hd1 := f.d_nonneg (e (1, true)) (e (1, false))
  nlinarith [hs, hd0, hd1, h_side true true, h_side false true, h_side false false,
    h_side true false,
    sq_nonneg (f.d (e (0, true)) (e (0, false)) - f.d (e (1, true)) (e (1, false)))]

/-- **Pythagorean Dyadic Gaussian Emergence (Two-Sided Algebraic Squeeze):**
Planar orthogonal shifts of dyadic scale `√2 * e / 2^(j/2)` against baseline `s > 0`
manufacture quadratic Gaussian increments `e² / (s * 2^j)` directly from the Euclidean metric
without Hilbert spaces: whenever `e ^ 2 ≤ 4 * s ^ 2 * (2 : ℝ) ^ j`,
`e² / (2 * s * 2^j) ≤ √(s² + 2 * e² / 2^j) - s ≤ e² / (s * 2^j)`. -/
theorem pythagorean_dyadic_gaussian_squeeze {s e : ℝ} (hs : 0 < s) (j : ℕ)
    (he : e ^ 2 ≤ 4 * s ^ 2 * (2 : ℝ) ^ j) :
    e ^ 2 / (2 * s * (2 : ℝ) ^ j) ≤ Real.sqrt (s ^ 2 + 2 * e ^ 2 / (2 : ℝ) ^ j) - s ∧
    Real.sqrt (s ^ 2 + 2 * e ^ 2 / (2 : ℝ) ^ j) - s ≤ e ^ 2 / (s * (2 : ℝ) ^ j) := by
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have h_rad_nonneg : 0 ≤ s ^ 2 + 2 * e ^ 2 / (2 : ℝ) ^ j := by positivity
  constructor
  · rw [le_sub_iff_add_le]
    have h_lhs_nonneg : 0 ≤ e ^ 2 / (2 * s * (2 : ℝ) ^ j) + s := by positivity
    rw [Real.le_sqrt h_lhs_nonneg h_rad_nonneg]
    have h_diff : s ^ 2 + 2 * e ^ 2 / (2 : ℝ) ^ j - (e ^ 2 / (2 * s * (2 : ℝ) ^ j) + s) ^ 2 =
        e ^ 2 * (4 * s ^ 2 * (2 : ℝ) ^ j - e ^ 2) / (4 * s ^ 2 * ((2 : ℝ) ^ j) ^ 2) := by
      field_simp [hs.ne', h2j.ne']
      ring
    have h_nonneg : 0 ≤ e ^ 2 * (4 * s ^ 2 * (2 : ℝ) ^ j - e ^ 2) /
        (4 * s ^ 2 * ((2 : ℝ) ^ j) ^ 2) :=
      div_nonneg (mul_nonneg (sq_nonneg e) (sub_nonneg.2 he)) (by positivity)
    linarith
  · rw [sub_le_iff_le_add]
    have h_rhs_nonneg : 0 ≤ e ^ 2 / (s * (2 : ℝ) ^ j) + s := by positivity
    rw [Real.sqrt_le_left h_rhs_nonneg]
    have h_diff : (e ^ 2 / (s * (2 : ℝ) ^ j) + s) ^ 2 - (s ^ 2 + 2 * e ^ 2 / (2 : ℝ) ^ j) =
        (e ^ 2 / (s * (2 : ℝ) ^ j)) ^ 2 := by
      field_simp [hs.ne', h2j.ne']
      ring
    linarith [sq_nonneg (e ^ 2 / (s * (2 : ℝ) ^ j))]

/-- Exact `O(2^{-2j})` second-order Taylor remainder bound for Pythagorean Gaussian emergence:
`0 ≤ e² / (s * 2^j) - (√(s² + 2 * e² / 2^j) - s) ≤ e⁴ / (2 * s³ * (2^j)²)`. -/
theorem pythagorean_dyadic_gaussian_remainder {s e : ℝ} (hs : 0 < s) (j : ℕ) :
    0 ≤ e ^ 2 / (s * (2 : ℝ) ^ j) - (Real.sqrt (s ^ 2 + 2 * e ^ 2 / (2 : ℝ) ^ j) - s) ∧
    e ^ 2 / (s * (2 : ℝ) ^ j) - (Real.sqrt (s ^ 2 + 2 * e ^ 2 / (2 : ℝ) ^ j) - s) ≤
      e ^ 4 / (2 * s ^ 3 * ((2 : ℝ) ^ j) ^ 2) := by
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  set R : ℝ := Real.sqrt (s ^ 2 + 2 * e ^ 2 / (2 : ℝ) ^ j)
  have hR_sq : R ^ 2 = s ^ 2 + 2 * e ^ 2 / (2 : ℝ) ^ j :=
    Real.sq_sqrt (by positivity)
  have hs_le_R : s ≤ R := by
    rw [← Real.sqrt_sq hs.le]
    exact Real.sqrt_le_sqrt (by linarith [div_nonneg (mul_nonneg zero_le_two (sq_nonneg e)) h2j.le])
  have hRs_pos : 0 < R + s := by linarith
  have h_conj : R - s = 2 * e ^ 2 / ((2 : ℝ) ^ j * (R + s)) := by
    rw [eq_div_iff (mul_pos h2j hRs_pos).ne']
    have h1 : (R - s) * (R + s) = 2 * e ^ 2 / (2 : ℝ) ^ j := by nlinarith [hR_sq]
    calc (R - s) * ((2 : ℝ) ^ j * (R + s))
        = ((R - s) * (R + s)) * (2 : ℝ) ^ j := by ring
      _ = (2 * e ^ 2 / (2 : ℝ) ^ j) * (2 : ℝ) ^ j := by rw [h1]
      _ = 2 * e ^ 2 := div_mul_cancel₀ _ h2j.ne'
  constructor
  · rw [h_conj, sub_nonneg, div_le_div_iff₀ (mul_pos h2j hRs_pos) (mul_pos hs h2j)]
    have h_e2j : 0 ≤ e ^ 2 * (2 : ℝ) ^ j := mul_nonneg (sq_nonneg e) h2j.le
    nlinarith [h_e2j, hs_le_R]
  · have h_id : e ^ 2 / (s * (2 : ℝ) ^ j) - (R - s) =
        2 * e ^ 4 / (s * ((2 : ℝ) ^ j) ^ 2 * (R + s) ^ 2) := by
      have h_rs : (R + s) - 2 * s = 2 * e ^ 2 / ((2 : ℝ) ^ j * (R + s)) := by
        linarith [h_conj]
      rw [h_conj]
      calc e ^ 2 / (s * (2 : ℝ) ^ j) - 2 * e ^ 2 / ((2 : ℝ) ^ j * (R + s))
          = e ^ 2 * ((R + s) - 2 * s) / (s * (2 : ℝ) ^ j * (R + s)) := by
              field_simp [hs.ne', h2j.ne', hRs_pos.ne']
        _ = 2 * e ^ 4 / (s * ((2 : ℝ) ^ j) ^ 2 * (R + s) ^ 2) := by
              rw [h_rs]
              field_simp [hs.ne', h2j.ne', hRs_pos.ne']
    rw [h_id]
    have h4s : 4 * s ^ 2 ≤ (R + s) ^ 2 := by nlinarith [hs_le_R, hs]
    have h_denom : 2 * s ^ 3 * ((2 : ℝ) ^ j) ^ 2 * 2 ≤
        s * ((2 : ℝ) ^ j) ^ 2 * (R + s) ^ 2 := by
      nlinarith [h4s, mul_pos hs (sq_pos_of_pos h2j)]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_nonneg (sq_nonneg e) 2, h_denom]

/-- Clean-room planar Euclidean tensor valuation (`Flat` in `P/M82827.lean:15-17`). -/
@[ext]
structure CleanFlat extends CleanMetricVal Plane2 where
  d_eq_dist : ∀ p q : Plane2, d p q = dist p q
  convex_shift : ∀ (arity : ℕ) (dim : Fin arity → ℕ) (T : (∀ v, Fin (dim v)) → ℚ),
    ConvexOn ℝ Set.univ (fun y : Fin arity → Plane2 => val ⟨arity, dim, T, y⟩)

namespace CleanFlat

/-- `1`-homogeneity under positive spatial rescaling (`Flat.w735106` in `P/M82827.lean:23`). -/
def Homogeneous (F : CleanFlat) : Prop :=
  ∀ (x : TensorConfig Plane2) (t : ℝ), 0 ≤ t →
    F.val { x with y := fun v => t • x.y v } = t * F.val x

/-- Clean-room proof of `Flat.v414582` (`P/M51174.lean:59-70`) using `LZ2`:
every `CleanFlat` valuation is invariant under global planar translations `y v ↦ y v + c`. -/
theorem val_translate_const (F : CleanFlat) (x : TensorConfig Plane2) (c : Plane2) :
    F.val { x with y := fun v => x.y v + c } = F.val x := by
  let Φ : (Fin x.arity → Plane2) → ℝ := fun y => F.val ⟨x.arity, x.dim, x.T, y⟩
  have hconv : ConvexOn ℝ Set.univ Φ := F.convex_shift x.arity x.dim x.T
  have hcollapse : ∀ z : Plane2, Φ (fun _ => z) = 0 :=
    fun z => F.val_collapse ⟨x.arity, x.dim, x.T, fun _ => z⟩ z (fun _ => rfl)
  have hlip : ∀ u w : Fin x.arity → Plane2,
      Φ u ≤ Φ w + x.logCard * ∑ v : Fin x.arity, ‖u v - w v‖ := by
    intro u w
    let xw : TensorConfig Plane2 := ⟨x.arity, x.dim, x.T, w⟩
    have h_sup : xw.SupportBound x.logCard := xw.supportBound_logCard
    have h_rad_nonneg : 0 ≤ ∑ v : Fin x.arity, ‖u v - w v‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h_step := F.val_lipschitz xw x.logCard (∑ v : Fin x.arity, ‖u v - w v‖) u
      h_sup h_rad_nonneg fun v => by
        rw [F.d_eq_dist, dist_comm, dist_eq_norm]
        exact Finset.single_le_sum (f := fun i => ‖u i - w i‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ v)
    simpa [Φ, xw, mul_comm] using h_step
  exact shift_valuation_translation_invariant hconv hcollapse hlip x.y c

/-- `1`-homogeneous planar valuations are determined on the unit ball `‖y v‖ ≤ 1`
(clean-room counterpart of `P/M51174.w392974`). -/
theorem le_of_unit_ball_le {F G : CleanFlat} (hF : F.Homogeneous) (hG : G.Homogeneous)
    (h_unit : ∀ l : TensorConfig Plane2, (∀ v, ‖l.y v‖ ≤ 1) → G.val l ≤ F.val l) :
    ∀ x : TensorConfig Plane2, G.val x ≤ F.val x := by
  intro x
  have hs : 0 < 1 + ∑ u : Fin x.arity, ‖x.y u‖ := by
    have : 0 ≤ ∑ u : Fin x.arity, ‖x.y u‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  let l : TensorConfig Plane2 :=
    { x with y := fun v => (1 + ∑ u : Fin x.arity, ‖x.y u‖)⁻¹ • x.y v }
  have hl_ball : ∀ v, ‖l.y v‖ ≤ 1 := by
    intro v
    dsimp [l]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), inv_mul_le_iff₀ hs, mul_one]
    have hv := Finset.single_le_sum (f := fun u : Fin x.arity => ‖x.y u‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ v)
    linarith
  have h_eval := h_unit l hl_ball
  dsimp [l] at h_eval
  rw [hF x _ (inv_nonneg.2 hs.le), hG x _ (inv_nonneg.2 hs.le)] at h_eval
  exact le_of_mul_le_mul_left h_eval (inv_pos.2 hs)

/-- Extensionality of `CleanFlat` purely from `val`: since `d_eq_dist` uniquely pins `d = dist`
and all other fields are `Prop`s, two `CleanFlat` valuations with equal `val` are identical. -/
theorem ext_val {F G : CleanFlat} (h : F.val = G.val) : F = G := by
  have hd : F.d = G.d := by
    funext p q
    rw [F.d_eq_dist, G.d_eq_dist]
  rcases F with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _, _⟩
  rcases G with ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _, _⟩
  dsimp at h hd
  subst h hd
  rfl

lemma logCard_nonneg {P : Type} (x : TensorConfig P) : 0 ≤ x.logCard :=
  Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg (x.dim v)

/-- Every `CleanFlat` valuation on a unit-ball configuration `‖l.y v‖ ≤ 1` lies in `[0, l.logCard]`. -/
lemma val_unit_ball_mem_Icc (F : CleanFlat) (l : TensorConfig Plane2)
    (hl : ∀ v, ‖l.y v‖ ≤ 1) :
    F.val l ∈ Set.Icc 0 l.logCard := by
  refine ⟨F.val_nonneg l, ?_⟩
  let l₀ : TensorConfig Plane2 := { l with y := fun _ => 0 }
  have h0 : F.val l₀ = 0 := F.val_collapse l₀ 0 (fun _ => rfl)
  have h_lip := F.val_lipschitz l₀ l.logCard 1 l.y l₀.supportBound_logCard zero_le_one fun v => by
    dsimp [l₀]
    rw [F.d_eq_dist, dist_zero_left]
    exact hl v
  have h_eq : { l₀ with y := l.y } = l := rfl
  rw [h_eq, h0, zero_add, one_mul] at h_lip
  exact h_lip

/-- Two-sided Lipschitz continuity of `F.val` under anchor perturbation `dist (l.y v) (y' v) ≤ η`. -/
lemma abs_val_sub_le_of_dist (F : CleanFlat) (l : TensorConfig Plane2)
    (y' : Fin l.arity → Plane2) {η : ℝ} (hη : 0 ≤ η)
    (h_dist : ∀ v, dist (l.y v) (y' v) ≤ η) :
    |F.val l - F.val { l with y := y' }| ≤ η * l.logCard := by
  let l' : TensorConfig Plane2 := { l with y := y' }
  have h1 : F.val l' ≤ F.val l + η * l.logCard :=
    F.val_lipschitz l l.logCard η y' l.supportBound_logCard hη fun v => by
      rw [F.d_eq_dist]
      exact h_dist v
  have h2 : F.val l ≤ F.val l' + η * l.logCard := by
    have h_step := F.val_lipschitz l' l.logCard η l.y l'.supportBound_logCard hη fun v => by
      dsimp [l']
      rw [F.d_eq_dist, dist_comm]
      exact h_dist v
    simpa [l'] using h_step
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

end CleanFlat

/-- Clean-room `S`-adic tensor-power congruence condition (`Flat.w684939` in `P/M82827:34-38`),
packaging `(Fin m → Fin (x.dim v))` into canonical `Fin ((x.dim v) ^ m)` coordinates via
`Fintype.equivFin`. -/
def SAdicPrimeCongruence (F : CleanFlat) (x : TensorConfig Plane2)
    (S : Finset ℕ) (s H c : ℝ) : Prop :=
  ∃ᶠ m : ℕ in atTop,
    ∃ (b : ℕ → ℕ) (y : ℕ → (∀ v : Fin x.arity, Fin m → Fin (x.dim v)) → ℚ),
      (∀ p ∈ S,
        TensorIntegral (y p) ∧
        (∀ z, |(y p z : ℝ)| ≤ Real.exp (H * (m : ℝ))) ∧
        (∀ z, ∃ n : ℤ, tensorPow m x.T z - y p z = (p : ℚ) ^ b p * (n : ℚ)) ∧
        (y p ≠ 0 →
          F.val ⟨x.arity, fun v => Fintype.card (Fin m → Fin (x.dim v)),
            fun w => y p (fun v => (Fintype.equivFin (Fin m → Fin (x.dim v))).symm (w v)),
            x.y⟩ ≤ s * (m : ℝ))) ∧
      ∀ z, |(tensorPow m x.T z : ℝ)| * Real.exp (c * (m : ℝ)) ≤
        ∏ p ∈ S, ((p : ℝ) ^ b p)

/-- Sequential closedness of a set of `CleanFlat` valuations without Tychonoff ultrafilters. -/
def SeqClosedFlat (K : Set CleanFlat) : Prop :=
  ∀ (G : ℕ → CleanFlat) (F : CleanFlat),
    (∀ n, G n ∈ K) →
    (∀ x : TensorConfig Plane2, Tendsto (fun n => (G n).val x) atTop (𝓝 (F.val x))) →
    F ∈ K

/-- Clean-room `LiouvilleFlat` (`w039973` in `P/M82827.lean:40-52`), replacing topological
ultrafilter compactness with sequential closedness and Zorn-free pointwise minimality. -/
structure CleanLiouvilleFlat where
  K : Set CleanFlat
  seq_closed : SeqClosedFlat K
  homogeneous : ∀ G ∈ K, G.Homogeneous
  F : CleanFlat
  mem : F ∈ K
  minimal : ∀ G ∈ K, (∀ x, G.val x ≤ F.val x) → G = F
  liouville :
    ∀ (L : List (TensorConfig Plane2)) (δ κ : ℝ),
      (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) → 0 < δ → 0 < κ →
      ∃ C : ℝ, ∀ (x : TensorConfig Plane2) (N v s H : ℝ) (S : Finset ℕ),
        TensorIntegral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N →
        x.SupportBound N → (∀ p ∈ S, p.Prime) →
        (∀ G ∈ K, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
        SAdicPrimeCongruence F x S s H (C * N) →
        v - κ * N ≤ max s 0

/-- Planar square-rigidity transfer hypothesis (`v209279` from `P/M16933.lean:87-94`, built
downstream of `CleanMetricVal.cat0_metric_square_lock` / `P/M94712.w398231` and `P/M95223`'s
`[0, 1]² → P` bilinear geodesic square interpolation `w232456`):
when an admissible valuation `f` on `Λ` has diagonal sum `≥ 32 - γ` across the embedded
`dist² = 128` square `e`, it induces a `1`-homogeneous `CleanFlat` within `κ * M` on unit-ball
configurations. -/
def PlanarSquareRigidity (AdmissibleFlat : CleanFlat → Prop)
    (AdmissibleVal : ∀ {Λ : Type}, CleanMetricVal Λ → Prop) (κ γ : ℝ) : Prop :=
  ∀ (Λ : Type) (pos : Λ → Plane2) (e : CornerIdx → Λ),
    (∀ l, pos (e l) = squareCorner l) →
    ∀ (f : CleanMetricVal Λ), AdmissibleVal f →
      (∀ p q, NonOppositePair e p q → f.d p q ≤ dist (pos p) (pos q)) →
      32 - γ ≤ ∑ i : Fin 2, f.d (e (i, true)) (e (i, false)) →
      ∃ G : CleanFlat, AdmissibleFlat G ∧ G.Homogeneous ∧
        ∀ (z : TensorConfig Λ) (M : ℝ), z.SupportBound M →
          (∀ u, ‖pos (z.y u)‖ ≤ 1) →
          G.val (z.pushPos pos) ≤ f.val z + κ * M

/-- **`P/M66062.w474197` (Upgrading Lower Stability into the Liouville Trichotomy):**
Given a `CleanFlat` `F`, unit-ball test configurations `l : ι → TensorConfig Plane2` with
`4 * (κ * (l i).logCard) ≤ δ`, and planar square-rigidity `(κ, γ)`, any finite-neighborhood
lower-stability bound `(∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x` forces every
admissible non-expanding `f : CleanMetricVal Λ` into the three-way Liouville dichotomy:
1. diagonal sum collapse `∑ i, f.d (e (i, true)) (e (i, false)) ≤ 32 - γ`, OR
2. test-configuration jump `∃ i, F.val ((l i).pushPos (pos ∘ π)) + δ / 4 ≤ f.val ((l i).pushPos π)`, OR
3. target lower bound inheritance `v - 2 * κ * N ≤ f.val (x.pushPos π)`. -/
theorem liouville_dichotomy_of_lower_stability
    {AdmissibleFlat : CleanFlat → Prop}
    {AdmissibleVal : ∀ {Λ : Type}, CleanMetricVal Λ → Prop}
    (F : CleanFlat) {ι : Type} (l : ι → TensorConfig Plane2)
    (hl : ∀ i v, ‖(l i).y v‖ ≤ 1) {δ κ γ : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ)
    (h_rig : PlanarSquareRigidity AdmissibleFlat (@AdmissibleVal) κ γ)
    (hδ : ∀ i, 4 * (κ * (l i).logCard) ≤ δ) :
    0 < γ ∧
    ∀ (Λ : Type) (pos : Λ → Plane2) (e : CornerIdx → Λ) (π : Plane2 → Λ),
      (∀ c, pos (e c) = squareCorner c) →
      (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ ∧ ‖pos (π p)‖ ≤ 1) →
      ∀ (x : TensorConfig Plane2) (N v : ℝ),
        (∀ u, ‖x.y u‖ ≤ 1) → x.logCard ≤ N →
        (∀ G : CleanFlat, AdmissibleFlat G → G.Homogeneous →
          (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∀ f : CleanMetricVal Λ, AdmissibleVal f →
          (∀ p q, NonOppositePair e p q → f.d p q ≤ dist (pos p) (pos q)) →
          (∑ i : Fin 2, f.d (e (i, true)) (e (i, false)) ≤ 32 - γ) ∨
          (∃ i, F.val ((l i).pushPos (pos ∘ π)) + δ / 4 ≤ f.val ((l i).pushPos π)) ∨
          (v - 2 * κ * N ≤ f.val (x.pushPos π)) := by
  refine ⟨hγ, fun Λ pos e π he hπ x N v hx hN h_stab f hf hd => ?_⟩
  by_contra! hc
  obtain ⟨h_diag, h_test, h_target⟩ := hc
  obtain ⟨G, hG_adm, hG_hom, hG_le⟩ :=
    h_rig Λ pos e he f hf hd h_diag.le
  have h_back : ∀ (z : TensorConfig Plane2), (∀ u, ‖z.y u‖ ≤ 1) →
      ∀ (M : ℝ), z.SupportBound M →
        G.val z ≤ f.val (z.pushPos π) + 2 * κ * M := by
    intro z hz M hM
    have h_move : G.val z ≤ G.val (z.pushPos (pos ∘ π)) + κ * M := by
      have h_lip := G.val_lipschitz (z.pushPos (pos ∘ π)) M κ z.y
        (z.supportBound_pushPos (pos ∘ π) hM) hκ.le fun u => by
          rw [G.d_eq_dist, dist_comm]
          exact (hπ (z.y u) (hz u)).1
      simpa [TensorConfig.pushPos] using h_lip
    have h_transfer : G.val (z.pushPos (pos ∘ π)) ≤ f.val (z.pushPos π) + κ * M := by
      have h1 := hG_le (z.pushPos π) M (z.supportBound_pushPos π hM)
        (fun u => (hπ (z.y u) (hz u)).2)
      simpa [TensorConfig.pushPos, Function.comp_def] using h1
    linarith
  have hv_le : v ≤ G.val x := by
    refine h_stab G hG_adm hG_hom fun i => ?_
    have hF_move : F.val ((l i).pushPos (pos ∘ π)) ≤ F.val (l i) + κ * (l i).logCard := by
      have h_lip := F.val_lipschitz (l i) (l i).logCard κ ((pos ∘ π) ∘ (l i).y)
        (l i).supportBound_logCard hκ.le fun u => by
          rw [F.d_eq_dist]
          exact (hπ ((l i).y u) (hl i u)).1
      simpa [TensorConfig.pushPos] using h_lip
    have hG_i := h_back (l i) (hl i) (l i).logCard (l i).supportBound_logCard
    linarith [h_test i, hδ i]
  have hG_x := h_back x hx N (TensorConfig.supportBound_mono x.supportBound_logCard hN)
  linarith

/-- Countable dense unit-ball test skeleton predicate: every anchor of `xSeq k` lies in the
closed unit disk `‖(xSeq k).y v‖ ≤ 1`, and every uncountable unit-ball configuration
`l : TensorConfig Plane2` (`∀ v, ‖l.y v‖ ≤ 1`) can be `η`-approximated in anchor positions while
preserving exact `(arity, dim, T)` tensor data! -/
def IsDenseUnitBallSkeleton (xSeq : ℕ → TensorConfig Plane2) : Prop :=
  (∀ k v, ‖(xSeq k).y v‖ ≤ 1) ∧
  ∀ (l : TensorConfig Plane2), (∀ v, ‖l.y v‖ ≤ 1) →
    ∀ {η : ℝ}, 0 < η →
      ∃ (k : ℕ) (y' : Fin l.arity → Plane2),
        xSeq k = { l with y := y' } ∧
        ∀ v, dist (l.y v) (y' v) ≤ η

/-- Rational closed unit disk `{(q₀, q₁) ∈ ℚ² : q₀² + q₁² ≤ 1}`. -/
abbrev RatUnitDisk : Type :=
  { q : ℚ × ℚ // q.1 ^ 2 + q.2 ^ 2 ≤ 1 }

/-- Embedding of `RatUnitDisk` into `Plane2`. -/
noncomputable def ratDiskToPlane (q : RatUnitDisk) : Plane2 :=
  vec2 (q.1.1 : ℝ) (q.1.2 : ℝ)

lemma ratDiskToPlane_norm_le_one (q : RatUnitDisk) : ‖ratDiskToPlane q‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_one]
  have hq : (q.1.1 : ℝ) ^ 2 + (q.1.2 : ℝ) ^ 2 ≤ 1 := by exact_mod_cast q.2
  simp only [ratDiskToPlane, vec2_zero, vec2_one, Real.norm_eq_abs, sq_abs]
  exact hq

/-- Radial contraction + rational coordinate approximation inside the closed unit disk:
for any `p : Plane2` with `‖p‖ ≤ 1` and `η > 0`, contracting `p` to `(1 - min (η/2) (1/2)) • p`
and picking rationals within `δ / 4` produces `q : RatUnitDisk` with `dist p (ratDiskToPlane q) ≤ η`. -/
lemma exists_ratUnitDisk_approx (p : Plane2) (hp : ‖p‖ ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∃ q : RatUnitDisk, dist p (ratDiskToPlane q) ≤ η := by
  set δ : ℝ := min (η / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_eta : δ ≤ η / 2 := min_le_left _ _
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  have h1_sub_nonneg : 0 ≤ 1 - δ := by linarith
  let p' : Plane2 := (1 - δ) • p
  let r : ℝ := δ / 4
  have hr_pos : 0 < r := by dsimp [r]; positivity
  obtain ⟨q₀, hq₀_lo, hq₀_hi⟩ := exists_rat_btwn (show p' 0 - r < p' 0 + r by linarith)
  obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (show p' 1 - r < p' 1 + r by linarith)
  let w : Plane2 := vec2 (q₀ : ℝ) (q₁ : ℝ)
  have h_dist_p'_w : dist p' w ≤ δ / 2 := by
    have h_sq : dist p' w ^ 2 ≤ (δ / 2) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
      simp only [w, vec2_zero, vec2_one, Real.dist_eq, sq_abs]
      have h0 : (p' 0 - (q₀ : ℝ)) ^ 2 ≤ r ^ 2 := by
        nlinarith [hq₀_lo, hq₀_hi]
      have h1 : (p' 1 - (q₁ : ℝ)) ^ 2 ≤ r ^ 2 := by
        nlinarith [hq₁_lo, hq₁_hi]
      dsimp [r] at h0 h1
      nlinarith [sq_nonneg δ]
    nlinarith [dist_nonneg (x := p') (y := w), hδ_pos]
  have hp'_norm : ‖p'‖ ≤ 1 - δ := by
    dsimp [p']
    rw [norm_smul, Real.norm_of_nonneg h1_sub_nonneg]
    nlinarith [norm_nonneg p]
  have hw_norm : ‖w‖ ≤ 1 := by
    have h_tri : dist (0 : Plane2) w ≤ dist (0 : Plane2) p' + dist p' w :=
      dist_triangle 0 p' w
    rw [dist_zero_left, dist_zero_left] at h_tri
    linarith
  have hq_disk : q₀ ^ 2 + q₁ ^ 2 ≤ (1 : ℚ) := by
    have hw_sq : ‖w‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg w, hw_norm]
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Real.sq_sqrt (by positivity)] at hw_sq
    simp only [w, vec2_zero, vec2_one, Real.norm_eq_abs, sq_abs] at hw_sq
    exact_mod_cast hw_sq
  refine ⟨⟨(q₀, q₁), hq_disk⟩, ?_⟩
  have h_eq_w : ratDiskToPlane ⟨(q₀, q₁), hq_disk⟩ = w := rfl
  rw [h_eq_w]
  have h_dist_p_p' : dist p p' ≤ δ := by
    rw [dist_eq_norm]
    have h_sub : p - p' = δ • p := by
      dsimp [p']
      rw [sub_smul, one_smul, sub_sub_cancel]
    rw [h_sub, norm_smul, Real.norm_of_nonneg hδ_pos.le]
    nlinarith [norm_nonneg p]
  have h_tri : dist p w ≤ dist p p' + dist p' w := dist_triangle p p' w
  linarith

/-- Countable code space for all finite rational tensors anchored in `RatUnitDisk`. -/
abbrev RatSkeletonCode : Type :=
  Σ (arity : ℕ) (dim : Fin arity → ℕ),
    ((∀ v : Fin arity, Fin (dim v)) → ℚ) × (Fin arity → RatUnitDisk)

noncomputable def decodeRatCode (c : RatSkeletonCode) : TensorConfig Plane2 :=
  ⟨c.1, c.2.1, c.2.2.1, fun v => ratDiskToPlane (c.2.2.2 v)⟩

/-- **Existence of Countable Dense Unit-Ball Test Skeleton (`[PATCH-4]`):**
Constructs `xSeq : ℕ → TensorConfig Plane2` satisfying `IsDenseUnitBallSkeleton xSeq` via
`exists_surjective_nat` on `RatSkeletonCode` and radial unit-disk approximation. -/
theorem exists_denseUnitBallSkeleton :
    ∃ xSeq : ℕ → TensorConfig Plane2, IsDenseUnitBallSkeleton xSeq := by
  have : Nonempty RatSkeletonCode :=
    ⟨⟨0, finZeroElim, (fun _ => 0, finZeroElim)⟩⟩
  obtain ⟨codeSeq, h_surj⟩ := exists_surjective_nat RatSkeletonCode
  refine ⟨fun k => decodeRatCode (codeSeq k), ⟨fun k v => ?_, fun l hl η hη => ?_⟩⟩
  · exact ratDiskToPlane_norm_le_one ((codeSeq k).2.2.2 v)
  · choose q hq using fun v => exists_ratUnitDisk_approx (l.y v) (hl v) hη
    let c : RatSkeletonCode := ⟨l.arity, l.dim, (l.T, q)⟩
    obtain ⟨k, hk⟩ := h_surj c
    refine ⟨k, fun v => ratDiskToPlane (q v), ?_, hq⟩
    dsimp only
    rw [hk]
    rfl

/-- **Countable-to-Uncountable Domination Bridge (`[PATCH-4]`):**
If `xSeq` is a dense unit-ball skeleton and `G₁, G₂ : CleanFlat` are `1`-homogeneous, then
`G₁ ≤ G₂` on the countable sequence `xSeq` implies `G₁.val x ≤ G₂.val x` for **ALL** uncountable
`x : TensorConfig Plane2`! -/
theorem CleanFlat.le_of_denseSkeleton_le {xSeq : ℕ → TensorConfig Plane2}
    (hxSeq : IsDenseUnitBallSkeleton xSeq) {G₁ G₂ : CleanFlat}
    (h₁ : G₁.Homogeneous) (h₂ : G₂.Homogeneous)
    (h_skel : ∀ k : ℕ, G₁.val (xSeq k) ≤ G₂.val (xSeq k)) :
    ∀ x : TensorConfig Plane2, G₁.val x ≤ G₂.val x := by
  refine CleanFlat.le_of_unit_ball_le h₂ h₁ fun l hl => ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hL_pos : 0 < l.logCard + 1 := by linarith [CleanFlat.logCard_nonneg l]
  let η : ℝ := ε / (2 * (l.logCard + 1))
  have hη_pos : 0 < η := by dsimp [η]; positivity
  obtain ⟨k, y', hk_eq, h_dist⟩ := hxSeq.2 l hl hη_pos
  have h_diff₁ := G₁.abs_val_sub_le_of_dist l y' hη_pos.le h_dist
  have h_diff₂ := G₂.abs_val_sub_le_of_dist l y' hη_pos.le h_dist
  rw [← hk_eq] at h_diff₁ h_diff₂
  have h₁_le : G₁.val l - G₁.val (xSeq k) ≤ η * l.logCard := (abs_le.1 h_diff₁).2
  have h₂_le : G₂.val (xSeq k) - G₂.val l ≤ η * l.logCard := by
    have := (abs_le.1 h_diff₂).1
    linarith
  have h_eta_bound : 2 * (η * l.logCard) ≤ ε := by
    have h_le : 2 * (η * l.logCard) ≤ 2 * (η * (l.logCard + 1)) := by
      nlinarith [hη_pos]
    have h_eq : 2 * (η * (l.logCard + 1)) = ε := by
      dsimp [η]
      field_simp [hL_pos.ne']
    linarith
  linarith [h_skel k]

/-- Automatic separation of `1`-homogeneous `CleanFlat` valuations by `IsDenseUnitBallSkeleton`
(eliminating any unproved `h_sep` hypothesis!). -/
theorem CleanFlat.eq_of_denseSkeleton_eq {xSeq : ℕ → TensorConfig Plane2}
    (hxSeq : IsDenseUnitBallSkeleton xSeq) {G₁ G₂ : CleanFlat}
    (h₁ : G₁.Homogeneous) (h₂ : G₂.Homogeneous)
    (h_eq : ∀ k : ℕ, G₁.val (xSeq k) = G₂.val (xSeq k)) :
    G₁ = G₂ := by
  refine CleanFlat.ext_val (funext fun x => le_antisymm ?_ ?_)
  · exact CleanFlat.le_of_denseSkeleton_le hxSeq h₁ h₂ (fun k => (h_eq k).le) x
  · exact CleanFlat.le_of_denseSkeleton_le hxSeq h₂ h₁ (fun k => (h_eq k).ge) x

/-- Elementary Cauchy convergence on `[0, M]` proved directly from `bolzano_weierstrass_Icc`
with zero uniform-space or ultrafilter dependencies. -/
private lemma real_tendsto_of_bdd_cauchy {a : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (ha_bdd : ∀ n, a n ∈ Set.Icc 0 M)
    (ha_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, |a m - a n| ≤ ε) :
    ∃ L : ℝ, Tendsto a atTop (𝓝 L) := by
  obtain ⟨L, ψ, _, hψ_mono, hlim⟩ := bolzano_weierstrass_Icc hM a ha_bdd
  refine ⟨L, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N₁, hN₁⟩ := ha_cauchy (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hlim (ε / 3) (by positivity)
  let J : ℕ := max N₁ N₂
  have hψJ_ge : N₁ ≤ ψ J := (le_max_left N₁ N₂).trans (hψ_mono.id_le J)
  have hJ_dist : |a (ψ J) - L| < ε / 3 := by
    simpa only [Real.dist_eq] using hN₂ J (le_max_right N₁ N₂)
  refine ⟨N₁, fun n hn => ?_⟩
  have h_c := hN₁ n hn (ψ J) hψJ_ge
  rw [Real.dist_eq]
  have h_tri : |a n - L| ≤ |a n - a (ψ J)| + |a (ψ J) - L| := abs_sub_le (a n) (a (ψ J)) L
  linarith

/-- Equicontinuous extension of convergence from `xSeq` to ALL uncountable `TensorConfig Plane2`:
if `G : ℕ → CleanFlat` is a sequence of `1`-homogeneous valuations in a `SeqClosedFlat` set
`K_flat` whose evaluations along `xSeq` converge to `f : ℕ → ℝ`, then `(G n).val x` converges
for every `x : TensorConfig Plane2` to a limit `F_lim ∈ K_flat` with `F_lim.val (xSeq k) = f k`! -/
theorem seqClosed_image_of_seqClosedFlat {xSeq : ℕ → TensorConfig Plane2}
    (hxSeq : IsDenseUnitBallSkeleton xSeq) {K_flat : Set CleanFlat}
    (hK_closed : SeqClosedFlat K_flat) (hK_hom : ∀ G ∈ K_flat, G.Homogeneous) :
    SeqClosed ((fun G : CleanFlat => fun k => G.val (xSeq k)) '' K_flat) := by
  rintro gSeq f hg_mem hf_lim
  choose G hGK hg_eq using hg_mem
  have hG_lim_skel : ∀ k : ℕ, Tendsto (fun n => (G n).val (xSeq k)) atTop (𝓝 (f k)) := by
    intro k
    refine (hf_lim k).congr' (Eventually.of_forall fun n => ?_)
    exact congrFun (hg_eq n).symm k
  have h_unit_conv : ∀ (l : TensorConfig Plane2), (∀ v, ‖l.y v‖ ≤ 1) →
      ∃ L : ℝ, Tendsto (fun n => (G n).val l) atTop (𝓝 L) := by
    intro l hl
    refine real_tendsto_of_bdd_cauchy (CleanFlat.logCard_nonneg l)
      (fun n => (G n).val_unit_ball_mem_Icc l hl) fun ε hε => ?_
    have hL_pos : 0 < l.logCard + 1 := by linarith [CleanFlat.logCard_nonneg l]
    let η : ℝ := ε / (3 * (l.logCard + 1))
    have hη_pos : 0 < η := by dsimp [η]; positivity
    obtain ⟨k, y', hk_eq, h_dist⟩ := hxSeq.2 l hl hη_pos
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 (hG_lim_skel k) (ε / 6) (by positivity)
    have h_eta_le : η * l.logCard ≤ ε / 3 := by
      have h1 : η * l.logCard ≤ η * (l.logCard + 1) := by nlinarith [hη_pos]
      have h2 : η * (l.logCard + 1) = ε / 3 := by
        dsimp [η]
        field_simp [hL_pos.ne']
      linarith
    refine ⟨N₀, fun m hm n hn => ?_⟩
    have hm_lip : |(G m).val l - (G m).val (xSeq k)| ≤ ε / 3 := by
      have h1 := (G m).abs_val_sub_le_of_dist l y' hη_pos.le h_dist
      rw [← hk_eq] at h1
      exact h1.trans h_eta_le
    have hn_lip : |(G n).val (xSeq k) - (G n).val l| ≤ ε / 3 := by
      have h1 := (G n).abs_val_sub_le_of_dist l y' hη_pos.le h_dist
      rw [← hk_eq, abs_sub_comm] at h1
      exact h1.trans h_eta_le
    have hm_k : |(G m).val (xSeq k) - f k| < ε / 6 := by
      simpa only [Real.dist_eq] using hN₀ m hm
    have hn_k : |f k - (G n).val (xSeq k)| < ε / 6 := by
      rw [abs_sub_comm]
      simpa only [Real.dist_eq] using hN₀ n hn
    have h_t1 := abs_sub_le ((G m).val l) ((G m).val (xSeq k)) ((G n).val l)
    have h_t2 := abs_sub_le ((G m).val (xSeq k)) (f k) ((G n).val l)
    have h_t3 := abs_sub_le (f k) ((G n).val (xSeq k)) ((G n).val l)
    linarith
  have h_all_conv : ∀ x : TensorConfig Plane2,
      ∃ L : ℝ, Tendsto (fun n => (G n).val x) atTop (𝓝 L) := by
    intro x
    let S : ℝ := 1 + ∑ u : Fin x.arity, ‖x.y u‖
    have hS_pos : 0 < S := by
      have : 0 ≤ ∑ u : Fin x.arity, ‖x.y u‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      dsimp [S]
      linarith
    let x_u : TensorConfig Plane2 := { x with y := fun v => S⁻¹ • x.y v }
    have hx_u_ball : ∀ v, ‖x_u.y v‖ ≤ 1 := by
      intro v
      dsimp [x_u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hS_pos.le), inv_mul_le_iff₀ hS_pos, mul_one]
      have hv := Finset.single_le_sum (f := fun u : Fin x.arity => ‖x.y u‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ v)
      dsimp [S]
      linarith
    obtain ⟨L_u, hL_u⟩ := h_unit_conv x_u hx_u_ball
    refine ⟨S * L_u, ?_⟩
    refine (hL_u.const_mul S).congr' (Eventually.of_forall fun n => ?_)
    have h_scale : { x_u with y := fun v => S • x_u.y v } = x := by
      cases x
      dsimp [x_u]
      congr
      funext v
      exact smul_inv_smul₀ hS_pos.ne' _
    have h_hom := hK_hom (G n) (hGK n) x_u S hS_pos.le
    rw [h_scale] at h_hom
    exact h_hom.symm
  choose L hL using h_all_conv
  let F_lim : CleanFlat :=
    { val := L
      d := dist
      val_nonneg := fun x => ge_of_tendsto' (hL x) fun n => (G n).val_nonneg x
      d_nonneg := fun _ _ => dist_nonneg
      d_symm := dist_comm
      d_self := dist_self
      d_triangle := dist_triangle
      quad_cat0 := fun a b c u => by
        have hq := (G 0).quad_cat0 a b c u
        simpa only [(G 0).d_eq_dist] using hq
      val_collapse := fun x c hc => by
        have h0 : Tendsto (fun n => (G n).val x) atTop (𝓝 0) :=
          tendsto_const_nhds.congr fun n => ((G n).val_collapse x c hc).symm
        exact tendsto_nhds_unique (hL x) h0
      val_lipschitz := fun x N r y' hN hr hd =>
        le_of_tendsto_of_tendsto' (hL { x with y := y' }) ((hL x).add_const (r * N)) fun n =>
          (G n).val_lipschitz x N r y' hN hr fun v => by
            rw [(G n).d_eq_dist]
            exact hd v
      d_eq_dist := fun _ _ => rfl
      convex_shift := fun arity dim T => by
        refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab => ?_⟩
        have h_rhs := ((hL ⟨arity, dim, T, y₁⟩).const_mul a).add
          ((hL ⟨arity, dim, T, y₂⟩).const_mul b)
        simpa only [smul_eq_mul] using
          le_of_tendsto_of_tendsto' (hL ⟨arity, dim, T, a • y₁ + b • y₂⟩) h_rhs fun n => by
            have hc := ((G n).convex_shift arity dim T).2 (Set.mem_univ y₁) (Set.mem_univ y₂)
              ha hb hab
            simpa only [smul_eq_mul] using hc }
  have hF_mem : F_lim ∈ K_flat := hK_closed G F_lim hGK hL
  refine ⟨F_lim, hF_mem, funext fun k => ?_⟩
  exact tendsto_nhds_unique (hL (xSeq k)) (hG_lim_skel k)

/-- **Uncountable Zorn-Free `CleanFlat` Minimality & `w883009` Lower Stability (`[PATCH-4]`):**
From ANY nonempty sequentially closed set `K_flat : Set CleanFlat` of `1`-homogeneous planar
valuations — with ZERO Zorn's Lemma, ZERO Ultrafilters, and ZERO extra separation/bounding
hypotheses — constructs an explicit minimal `F_star ∈ K_flat` across ALL uncountable
`TensorConfig Plane2` together with quantitative finite-list lower stability (`P/M51174.w883009`)
for EVERY uncountable `x : TensorConfig Plane2` (including irrational anchors with `‖x.y v‖ > 1`). -/
theorem exists_zornFree_uncountable_cleanFlat_minimal_and_stable
    {K_flat : Set CleanFlat} (hK_closed : SeqClosedFlat K_flat)
    (hK_ne : K_flat.Nonempty) (hK_hom : ∀ G ∈ K_flat, G.Homogeneous) :
    ∃ F_star ∈ K_flat,
      (∀ G ∈ K_flat, (∀ x : TensorConfig Plane2, G.val x ≤ F_star.val x) → G = F_star) ∧
      ∀ (x : TensorConfig Plane2) {ε : ℝ}, 0 < ε →
        ∃ (L : List (TensorConfig Plane2)) (δ : ℝ),
          (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) ∧
          0 < δ ∧
          ∀ G ∈ K_flat,
            (∀ l ∈ L, G.val l ≤ F_star.val l + δ) →
            F_star.val x - ε ≤ G.val x := by
  obtain ⟨xSeq, hxSeq⟩ := exists_denseUnitBallSkeleton
  let B : ℕ → ℝ := fun k => (xSeq k).logCard
  have hB : ∀ k, 0 ≤ B k := fun k => CleanFlat.logCard_nonneg (xSeq k)
  let evalMap : CleanFlat → (ℕ → ℝ) := fun G k => G.val (xSeq k)
  let K_img : Set (ℕ → ℝ) := evalMap '' K_flat
  have hKB : K_img ⊆ Box B := by
    rintro _ ⟨G, _, rfl⟩ k
    exact G.val_unit_ball_mem_Icc (xSeq k) (hxSeq.1 k)
  have hK_img_closed : SeqClosed K_img :=
    seqClosed_image_of_seqClosedFlat hxSeq hK_closed hK_hom
  obtain ⟨f_star, ⟨F_star, hF_mem, hf_eq⟩, hf_min, hf_stab⟩ :=
    exists_zornFree_liouville_minimal_package hB hKB hK_img_closed (hK_ne.image evalMap)
  subst hf_eq
  have hF_min_uncount : ∀ G ∈ K_flat,
      (∀ x : TensorConfig Plane2, G.val x ≤ F_star.val x) → G = F_star := by
    intro G hG h_le
    have h_fn_eq : evalMap G = evalMap F_star :=
      hf_min (evalMap G) ⟨G, hG, rfl⟩ fun k => h_le (xSeq k)
    exact CleanFlat.eq_of_denseSkeleton_eq hxSeq (hK_hom G hG) (hK_hom F_star hF_mem)
      fun k => congrFun h_fn_eq k
  refine ⟨F_star, hF_mem, hF_min_uncount, fun x ε hε => ?_⟩
  let S : ℝ := 1 + ∑ u : Fin x.arity, ‖x.y u‖
  have hS_pos : 0 < S := by
    have : 0 ≤ ∑ u : Fin x.arity, ‖x.y u‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    dsimp [S]
    linarith
  let x_u : TensorConfig Plane2 := { x with y := fun v => S⁻¹ • x.y v }
  have hx_u_ball : ∀ v, ‖x_u.y v‖ ≤ 1 := by
    intro v
    dsimp [x_u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hS_pos.le), inv_mul_le_iff₀ hS_pos, mul_one]
    have hv := Finset.single_le_sum (f := fun u : Fin x.arity => ‖x.y u‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ v)
    dsimp [S]
    linarith
  have h_scale_x : { x_u with y := fun v => S • x_u.y v } = x := by
    cases x
    dsimp [x_u]
    congr
    funext v
    exact smul_inv_smul₀ hS_pos.ne' _
  let ε_u : ℝ := ε / S
  have hε_u_pos : 0 < ε_u := div_pos hε hS_pos
  have hL_pos : 0 < x_u.logCard + 1 := by linarith [CleanFlat.logCard_nonneg x_u]
  let η : ℝ := ε_u / (3 * (x_u.logCard + 1))
  have hη_pos : 0 < η := by dsimp [η]; positivity
  obtain ⟨k₀, y', hk₀_eq, h_dist⟩ := hxSeq.2 x_u hx_u_ball hη_pos
  have h_eta_le : η * x_u.logCard ≤ ε_u / 3 := by
    have h1 : η * x_u.logCard ≤ η * (x_u.logCard + 1) := by nlinarith [hη_pos]
    have h2 : η * (x_u.logCard + 1) = ε_u / 3 := by
      dsimp [η]
      field_simp [hL_pos.ne']
    linarith
  obtain ⟨N, δ, hδ_pos, h_low⟩ := hf_stab k₀ (show 0 < ε_u / 3 by positivity)
  let L : List (TensorConfig Plane2) := (List.range N).map xSeq
  refine ⟨L, δ, ?_, hδ_pos, fun G hG h_L => ?_⟩
  · intro l hl v
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hl
    exact hxSeq.1 k v
  · have h_pref : ∀ k < N, G.val (xSeq k) ≤ F_star.val (xSeq k) + δ := by
      intro k hk
      exact h_L (xSeq k) (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)
    have h_k0_low : F_star.val (xSeq k₀) - ε_u / 3 ≤ G.val (xSeq k₀) :=
      h_low (evalMap G) ⟨G, hG, rfl⟩ h_pref
    have hF_lip : F_star.val x_u - F_star.val (xSeq k₀) ≤ ε_u / 3 := by
      have h1 := F_star.abs_val_sub_le_of_dist x_u y' hη_pos.le h_dist
      rw [← hk₀_eq] at h1
      exact ((abs_le.1 h1).2).trans h_eta_le
    have hG_lip : G.val (xSeq k₀) - G.val x_u ≤ ε_u / 3 := by
      have h1 := G.abs_val_sub_le_of_dist x_u y' hη_pos.le h_dist
      rw [← hk₀_eq] at h1
      have h2 := (abs_le.1 h1).1
      linarith
    have h_unit_low : F_star.val x_u - ε_u ≤ G.val x_u := by linarith
    have hF_hom : F_star.val x = S * F_star.val x_u := by
      have h1 := hK_hom F_star hF_mem x_u S hS_pos.le
      rwa [h_scale_x] at h1
    have hG_hom : G.val x = S * G.val x_u := by
      have h1 := hK_hom G hG x_u S hS_pos.le
      rwa [h_scale_x] at h1
    have h_mul := mul_le_mul_of_nonneg_left h_unit_low hS_pos.le
    have h_cancel : S * (F_star.val x_u - ε_u) = S * F_star.val x_u - ε := by
      dsimp [ε_u]
      rw [mul_sub, mul_div_cancel₀ _ hS_pos.ne']
    linarith

/-- **Full Uncountable Replacement of `P/M51174.w039973.w883009` (`[PATCH-4]`):**
Every `C : CleanLiouvilleFlat` satisfies uncountable finite-neighborhood lower stability for ALL
`x : TensorConfig Plane2`, proved without `CompactSpace Flat` or `elim_directed_family_closed`! -/
theorem CleanLiouvilleFlat.lower_stability (C : CleanLiouvilleFlat)
    (x : TensorConfig Plane2) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : List (TensorConfig Plane2)) (δ : ℝ),
      (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) ∧
      0 < δ ∧
      ∀ G ∈ C.K, (∀ l ∈ L, G.val l ≤ C.F.val l + δ) → C.F.val x - ε ≤ G.val x := by
  obtain ⟨xSeq, hxSeq⟩ := exists_denseUnitBallSkeleton
  let B : ℕ → ℝ := fun k => (xSeq k).logCard
  have hB : ∀ k, 0 ≤ B k := fun k => CleanFlat.logCard_nonneg (xSeq k)
  let evalMap : CleanFlat → (ℕ → ℝ) := fun G k => G.val (xSeq k)
  let K_img : Set (ℕ → ℝ) := evalMap '' C.K
  have hKB : K_img ⊆ Box B := by
    rintro _ ⟨G, _, rfl⟩ k
    exact G.val_unit_ball_mem_Icc (xSeq k) (hxSeq.1 k)
  have hK_img_closed : SeqClosed K_img :=
    seqClosed_image_of_seqClosedFlat hxSeq C.seq_closed C.homogeneous
  have hF_min_img : ∀ g ∈ K_img, (∀ k, g k ≤ evalMap C.F k) → g = evalMap C.F := by
    rintro _ ⟨G, hG, rfl⟩ h_le
    have h_all : ∀ z, G.val z ≤ C.F.val z :=
      CleanFlat.le_of_denseSkeleton_le hxSeq (C.homogeneous G hG) (C.homogeneous C.F C.mem) h_le
    rw [C.minimal G hG h_all]
  let S : ℝ := 1 + ∑ u : Fin x.arity, ‖x.y u‖
  have hS_pos : 0 < S := by
    have : 0 ≤ ∑ u : Fin x.arity, ‖x.y u‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    dsimp [S]
    linarith
  let x_u : TensorConfig Plane2 := { x with y := fun v => S⁻¹ • x.y v }
  have hx_u_ball : ∀ v, ‖x_u.y v‖ ≤ 1 := by
    intro v
    dsimp [x_u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hS_pos.le), inv_mul_le_iff₀ hS_pos, mul_one]
    have hv := Finset.single_le_sum (f := fun u : Fin x.arity => ‖x.y u‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ v)
    dsimp [S]
    linarith
  have h_scale_x : { x_u with y := fun v => S • x_u.y v } = x := by
    cases x
    dsimp [x_u]
    congr
    funext v
    exact smul_inv_smul₀ hS_pos.ne' _
  let ε_u : ℝ := ε / S
  have hε_u_pos : 0 < ε_u := div_pos hε hS_pos
  have hL_pos : 0 < x_u.logCard + 1 := by linarith [CleanFlat.logCard_nonneg x_u]
  let η : ℝ := ε_u / (3 * (x_u.logCard + 1))
  have hη_pos : 0 < η := by dsimp [η]; positivity
  obtain ⟨k₀, y', hk₀_eq, h_dist⟩ := hxSeq.2 x_u hx_u_ball hη_pos
  have h_eta_le : η * x_u.logCard ≤ ε_u / 3 := by
    have h1 : η * x_u.logCard ≤ η * (x_u.logCard + 1) := by nlinarith [hη_pos]
    have h2 : η * (x_u.logCard + 1) = ε_u / 3 := by
      dsimp [η]
      field_simp [hL_pos.ne']
    linarith
  obtain ⟨N, δ, hδ_pos, h_low⟩ :=
    zornFree_minimal_lower_stability hB hKB hK_img_closed hF_min_img k₀
      (show 0 < ε_u / 3 by positivity)
  let L : List (TensorConfig Plane2) := (List.range N).map xSeq
  refine ⟨L, δ, ?_, hδ_pos, fun G hG h_L => ?_⟩
  · intro l hl v
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hl
    exact hxSeq.1 k v
  · have h_pref : ∀ k < N, G.val (xSeq k) ≤ C.F.val (xSeq k) + δ := by
      intro k hk
      exact h_L (xSeq k) (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)
    have h_k0_low : C.F.val (xSeq k₀) - ε_u / 3 ≤ G.val (xSeq k₀) :=
      h_low (evalMap G) ⟨G, hG, rfl⟩ h_pref
    have hF_lip : C.F.val x_u - C.F.val (xSeq k₀) ≤ ε_u / 3 := by
      have h1 := C.F.abs_val_sub_le_of_dist x_u y' hη_pos.le h_dist
      rw [← hk₀_eq] at h1
      exact ((abs_le.1 h1).2).trans h_eta_le
    have hG_lip : G.val (xSeq k₀) - G.val x_u ≤ ε_u / 3 := by
      have h1 := G.abs_val_sub_le_of_dist x_u y' hη_pos.le h_dist
      rw [← hk₀_eq] at h1
      have h2 := (abs_le.1 h1).1
      linarith
    have h_unit_low : C.F.val x_u - ε_u ≤ G.val x_u := by linarith
    have hF_hom : C.F.val x = S * C.F.val x_u := by
      have h1 := C.homogeneous C.F C.mem x_u S hS_pos.le
      rwa [h_scale_x] at h1
    have hG_hom : G.val x = S * G.val x_u := by
      have h1 := C.homogeneous G hG x_u S hS_pos.le
      rwa [h_scale_x] at h1
    have h_mul := mul_le_mul_of_nonneg_left h_unit_low hS_pos.le
    have h_cancel : S * (C.F.val x_u - ε_u) = S * C.F.val x_u - ε := by
      dsimp [ε_u]
      rw [mul_sub, mul_div_cancel₀ _ hS_pos.ne']
    linarith

/-- **Zorn-Free `CleanLiouvilleFlat` Constructor (`[PATCH-4]`):**
Synthesizes a complete `CleanLiouvilleFlat` structure from any nonempty `SeqClosedFlat` family
`K_flat` of `1`-homogeneous planar valuations whose minimal elements satisfy the catalytic
`S`-adic rate closure, eliminating Zorn #1 and Tychonoff ultrafilters end-to-end. -/
theorem exists_zornFree_cleanLiouvilleFlat
    {K_flat : Set CleanFlat} (hK_closed : SeqClosedFlat K_flat)
    (hK_ne : K_flat.Nonempty) (hK_hom : ∀ G ∈ K_flat, G.Homogeneous)
    (h_rate : ∀ F ∈ K_flat,
      (∀ G ∈ K_flat, (∀ x, G.val x ≤ F.val x) → G = F) →
      ∀ (L : List (TensorConfig Plane2)) (δ κ : ℝ),
        (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) → 0 < δ → 0 < κ →
        ∃ C : ℝ, ∀ (x : TensorConfig Plane2) (N v s H : ℝ) (S : Finset ℕ),
          TensorIntegral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N →
          x.SupportBound N → (∀ p ∈ S, p.Prime) →
          (∀ G ∈ K_flat, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
          SAdicPrimeCongruence F x S s H (C * N) →
          v - κ * N ≤ max s 0) :
    ∃ C : CleanLiouvilleFlat, C.K = K_flat := by
  obtain ⟨F_star, hF_mem, hF_min, _⟩ :=
    exists_zornFree_uncountable_cleanFlat_minimal_and_stable hK_closed hK_ne hK_hom
  exact ⟨{
    K := K_flat
    seq_closed := hK_closed
    homogeneous := hK_hom
    F := F_star
    mem := hF_mem
    minimal := hF_min
    liouville := h_rate F_star hF_mem hF_min
  }, rfl⟩

/-- Legacy skeleton-parameterized bridge (retained for direct finite-prefix compatibility). -/
theorem zornFree_skeleton_to_liouville_dichotomy
    {B : ℕ → ℝ} (hB : ∀ k, 0 ≤ B k)
    (xSeq : ℕ → TensorConfig Plane2) (hxSeq : ∀ k v, ‖(xSeq k).y v‖ ≤ 1)
    {K_flat : Set CleanFlat} (hK_ne : K_flat.Nonempty)
    (h_sep : ∀ G₁ ∈ K_flat, ∀ G₂ ∈ K_flat,
      (∀ k, G₁.val (xSeq k) = G₂.val (xSeq k)) → G₁ = G₂)
    (h_box : ∀ G ∈ K_flat, ∀ k, G.val (xSeq k) ∈ Set.Icc 0 (B k))
    (h_seqClosed : SeqClosed ((fun G : CleanFlat => fun k => G.val (xSeq k)) '' K_flat)) :
    ∃ F_star ∈ K_flat,
      (∀ G ∈ K_flat, (∀ k, G.val (xSeq k) ≤ F_star.val (xSeq k)) → G = F_star) ∧
      ∀ (k₀ : ℕ) {ε : ℝ}, 0 < ε →
        ∃ (N : ℕ) (δ : ℝ),
          0 < δ ∧
          (∀ k : Fin N, ∀ v, ‖(xSeq k.1).y v‖ ≤ 1) ∧
          ∀ G ∈ K_flat,
            (∀ k : Fin N, G.val (xSeq k.1) ≤ F_star.val (xSeq k.1) + δ) →
            F_star.val (xSeq k₀) - ε ≤ G.val (xSeq k₀) := by
  let evalMap : CleanFlat → (ℕ → ℝ) := fun G k => G.val (xSeq k)
  let K_img : Set (ℕ → ℝ) := evalMap '' K_flat
  have hKB : K_img ⊆ Box B := by
    rintro _ ⟨G, hG, rfl⟩ k
    exact h_box G hG k
  obtain ⟨f_star, ⟨F_star, hF_mem, hf_eq⟩, hf_min, hf_stab⟩ :=
    exists_zornFree_liouville_minimal_package hB hKB h_seqClosed (hK_ne.image evalMap)
  subst hf_eq
  refine ⟨F_star, hF_mem, fun G hG hle => ?_, fun k₀ _ hε => ?_⟩
  · have h_eq_fn : evalMap G = evalMap F_star := hf_min (evalMap G) ⟨G, hG, rfl⟩ hle
    exact h_sep G hG F_star hF_mem (fun k => congrFun h_eq_fn k)
  · obtain ⟨N, δ, hδ, h_low⟩ := hf_stab k₀ hε
    exact ⟨N, δ, hδ, fun k v => hxSeq k.1 v, fun G hG h_pref =>
      h_low (evalMap G) ⟨G, hG, rfl⟩ (fun k hk => h_pref ⟨k, hk⟩)⟩

end LZ3

/-!
## Section 4 (`LZ4`): CRT `S`-Adic `(1/2) mod ℤ` Phase Bridge & CAT(0) Midpoint Rigidity
-/

section LZ4

/-- **`LZ4a` (Odd-Product `(1/2) mod ℤ` Exact Half-Integer Shift — `P/M59938`):**
For any finite set `S : Finset ι` of odd moduli `q : ι → ℕ` (e.g. odd primes or odd prime powers
`p ^ b_p`), the product `M_S = ∏ i ∈ S, q i` is odd and coprime to `2`, and `(M_S : ℝ) / 2`
differs from `1 / 2` by an exact integer `m ∈ ℤ`, so scaling any `M_S`-multiple `M_S * a` by
`1 / 2` yields `(1 / 2) * a` modulo `ℤ`! -/
theorem odd_prod_half_phase_mod_int {ι : Type*} (S : Finset ι) (q : ι → ℕ)
    (hq_odd : ∀ i ∈ S, Odd (q i)) :
    Odd (∏ i ∈ S, q i) ∧
    IsCoprime ((∏ i ∈ S, q i : ℕ) : ℤ) 2 ∧
    ∃ m : ℤ,
      ((∏ i ∈ S, q i : ℕ) : ℤ) = 2 * m + 1 ∧
      ((∏ i ∈ S, q i : ℕ) : ℝ) / 2 - 1 / 2 = (m : ℝ) ∧
      ∀ a : ℤ, (((∏ i ∈ S, q i : ℕ) : ℝ) * (a : ℝ)) / 2 - (1 / 2 : ℝ) * (a : ℝ) =
        ((m * a : ℤ) : ℝ) := by
  classical
  have h_odd : Odd (∏ i ∈ S, q i) := by
    induction S using Finset.induction_on with
    | empty => exact odd_one
    | insert i T hi ih =>
      rw [Finset.prod_insert hi]
      exact (hq_odd i (Finset.mem_insert_self i T)).mul
        (ih fun j hj => hq_odd j (Finset.mem_insert_of_mem hj))
  have ⟨k_nat, hk_nat⟩ := h_odd
  let m : ℤ := (k_nat : ℤ)
  have hm_eq : ((∏ i ∈ S, q i : ℕ) : ℤ) = 2 * m + 1 := by
    dsimp [m]
    exact_mod_cast hk_nat
  have h_cop : IsCoprime ((∏ i ∈ S, q i : ℕ) : ℤ) 2 := by
    refine ⟨1, -m, ?_⟩
    rw [hm_eq]
    ring
  refine ⟨h_odd, h_cop, m, hm_eq, ?_, fun a => ?_⟩
  · have hm_real : ((∏ i ∈ S, q i : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by
      exact_mod_cast hm_eq
    rw [hm_real]
    ring
  · have hm_real : ((∏ i ∈ S, q i : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by
      exact_mod_cast hm_eq
    rw [hm_real, Int.cast_mul]
    ring

/-- **`LZ4b` (CRT Partial-Fraction Decomposition — Clean-Room `P/M98293.v407128.w214083`):**
For pairwise coprime positive moduli `q : ι → ℕ` over `S : Finset ι` and any numerator `c : ℤ`,
`c / ∏_{i ∈ S} q_i = ∑_{i ∈ S} (k_i / q_i) + n` with `0 ≤ k_i < q_i` (hence `|k_i| ≤ q_i`). -/
theorem crt_partial_fraction_decomposition {ι : Type*} (S : Finset ι) (q : ι → ℕ)
    (hq_pos : ∀ i ∈ S, 0 < q i)
    (hcop : (S : Set ι).Pairwise fun i j => (q i).Coprime (q j)) (c : ℤ) :
    ∃ (k : ι → ℤ) (n : ℤ),
      (∀ i ∈ S, |k i| ≤ (q i : ℤ)) ∧
      (c : ℚ) / ∏ i ∈ S, (q i : ℚ) = ∑ i ∈ S, (k i : ℚ) / (q i : ℚ) + (n : ℚ) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · exact ⟨fun _ => 0, c, by simp, by simp⟩
  obtain ⟨μ, hμ⟩ :=
    (exists_sum_eq_one_iff_pairwise_coprime hS_ne (s := fun i => ((q i : ℕ) : ℤ))).2
      ((pairwise_subtype_iff_pairwise_finset' IsCoprime fun i => ((q i : ℕ) : ℤ)).2
        (hcop.mono' fun _ _ => Nat.isCoprime_iff_coprime.2))
  refine ⟨fun i => (c * μ i) % (q i : ℤ), ∑ i ∈ S, (c * μ i) / (q i : ℤ), fun i hi => ?_, ?_⟩
  · have hqi : (0 : ℤ) < (q i : ℤ) := Nat.cast_pos.2 (hq_pos i hi)
    rw [abs_of_nonneg (Int.emod_nonneg _ hqi.ne')]
    exact (Int.emod_lt_of_pos _ hqi).le
  · have hμ_rat : ∑ i ∈ S, (μ i : ℚ) * ∏ j ∈ S \ {i}, (q j : ℚ) = 1 := by
      exact_mod_cast hμ
    rw [← mul_one (c : ℚ), ← hμ_rat, Finset.mul_sum, Finset.sum_div,
      Int.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hqi_ne : (q i : ℚ) ≠ 0 := by exact_mod_cast (hq_pos i hi).ne'
    have hprod_ne : (∏ j ∈ S \ {i}, (q j : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j hj =>
        by exact_mod_cast (hq_pos j (Finset.mem_sdiff.1 hj).1).ne'
    have h_div_mod : (((c * μ i) % (q i : ℤ) : ℤ) : ℚ) +
        (q i : ℚ) * (((c * μ i) / (q i : ℤ) : ℤ) : ℚ) = (c * μ i : ℚ) := by
      exact_mod_cast Int.emod_add_mul_ediv (c * μ i) (q i : ℤ)
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hi, ← mul_assoc,
      mul_div_mul_right _ _ hprod_ne, ← h_div_mod, add_div,
      mul_div_cancel_left₀ _ hqi_ne]

/-- Exact `(1 / 2) mod ℤ` CRT phase synthesis for odd pairwise-coprime moduli:
achieves exact residual `1 / (2 * ∏_{i ∈ S} q_i)`. -/
theorem crt_odd_half_phase_approx {ι : Type*} (S : Finset ι) (q : ι → ℕ)
    (hq_odd : ∀ i ∈ S, Odd (q i))
    (hcop : (S : Set ι).Pairwise fun i j => (q i).Coprime (q j)) :
    ∃ (k : ι → ℤ) (n : ℤ),
      (∀ i ∈ S, |k i| ≤ (q i : ℤ)) ∧
      (1 / 2 : ℝ) - ∑ i ∈ S, (k i : ℝ) / (q i : ℝ) - (n : ℝ) =
        1 / (2 * ∏ i ∈ S, (q i : ℝ)) := by
  have hq_pos : ∀ i ∈ S, 0 < q i := fun i hi => (hq_odd i hi).pos
  obtain ⟨_, _, m, hm_eq, _, _⟩ := odd_prod_half_phase_mod_int S q hq_odd
  obtain ⟨k, n, hk, h_crt⟩ := crt_partial_fraction_decomposition S q hq_pos hcop m
  refine ⟨k, n, hk, ?_⟩
  have hQ_pos : (0 : ℝ) < ∏ i ∈ S, (q i : ℝ) :=
    Finset.prod_pos fun i hi => by exact_mod_cast hq_pos i hi
  have h_crt_real : (m : ℝ) / ∏ i ∈ S, (q i : ℝ) =
      ∑ i ∈ S, (k i : ℝ) / (q i : ℝ) + (n : ℝ) := by
    have h1 := congrArg (Rat.cast : ℚ → ℝ) h_crt
    push_cast at h1
    exact h1
  have hm_real : (∏ i ∈ S, (q i : ℝ)) = 2 * (m : ℝ) + 1 := by
    exact_mod_cast hm_eq
  have h_sub : ∑ i ∈ S, (k i : ℝ) / (q i : ℝ) + (n : ℝ) =
      ((∏ i ∈ S, (q i : ℝ)) - 1) / (2 * ∏ i ∈ S, (q i : ℝ)) := by
    rw [← h_crt_real]
    have h_m : (m : ℝ) = ((∏ i ∈ S, (q i : ℝ)) - 1) / 2 := by linarith
    rw [h_m, div_div, mul_comm 2 _]
  have h_lhs : (1 / 2 : ℝ) - ∑ i ∈ S, (k i : ℝ) / (q i : ℝ) - (n : ℝ) =
      (1 / 2 : ℝ) - (∑ i ∈ S, (k i : ℝ) / (q i : ℝ) + (n : ℝ)) := by ring
  rw [h_lhs, h_sub]
  field_simp [hQ_pos.ne']
  ring

/-- Parity-universal `(1 / 2) mod ℤ` CRT phase synthesis (`[PATCH-2]`):
for **ANY** pairwise-coprime positive moduli `q : ι → ℕ` (allowing even moduli such as `2 ^ b_2`!),
splitting on `Nat.even_or_odd (∏ i ∈ S, q i)` achieves exact residual `0` in the even case and
`1 / (2 * ∏ i ∈ S, q i)` in the odd case, hence `≤ 1 / (2 * ∏ i ∈ S, q i)` universally. -/
theorem crt_any_half_phase_approx {ι : Type*} (S : Finset ι) (q : ι → ℕ)
    (hq_pos : ∀ i ∈ S, 0 < q i)
    (hcop : (S : Set ι).Pairwise fun i j => (q i).Coprime (q j)) :
    ∃ (k : ι → ℤ) (n : ℤ),
      (∀ i ∈ S, |k i| ≤ (q i : ℤ)) ∧
      |(1 / 2 : ℝ) - ∑ i ∈ S, (k i : ℝ) / (q i : ℝ) - (n : ℝ)| ≤
        1 / (2 * ∏ i ∈ S, (q i : ℝ)) := by
  have hQ_pos : (0 : ℝ) < ∏ i ∈ S, (q i : ℝ) :=
    Finset.prod_pos fun i hi => by exact_mod_cast hq_pos i hi
  rcases Nat.even_or_odd (∏ i ∈ S, q i) with h_even | h_odd
  · obtain ⟨m_nat, hm_nat⟩ := h_even
    obtain ⟨k, n, hk, h_crt⟩ := crt_partial_fraction_decomposition S q hq_pos hcop (m_nat : ℤ)
    refine ⟨k, n, hk, ?_⟩
    have h_crt_real : (m_nat : ℝ) / ∏ i ∈ S, (q i : ℝ) =
        ∑ i ∈ S, (k i : ℝ) / (q i : ℝ) + (n : ℝ) := by
      have h1 := congrArg (Rat.cast : ℚ → ℝ) h_crt
      push_cast at h1
      exact h1
    have hm_real : (∏ i ∈ S, (q i : ℝ)) = 2 * (m_nat : ℝ) := by
      have h_two : ∏ i ∈ S, q i = 2 * m_nat := by omega
      exact_mod_cast h_two
    have hm_ne : (m_nat : ℝ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hm_real
      linarith
    have h_half : ∑ i ∈ S, (k i : ℝ) / (q i : ℝ) + (n : ℝ) = (1 / 2 : ℝ) := by
      rw [← h_crt_real, hm_real]
      field_simp [hm_ne]
    have h_zero : (1 / 2 : ℝ) - ∑ i ∈ S, (k i : ℝ) / (q i : ℝ) - (n : ℝ) = 0 := by
      linarith
    rw [h_zero, abs_zero]
    positivity
  · have hq_odd : ∀ i ∈ S, Odd (q i) := fun i hi =>
      Odd.of_dvd_nat h_odd (Finset.dvd_prod_of_mem q hi)
    obtain ⟨k, n, hk, h_eq⟩ := crt_odd_half_phase_approx S q hq_odd hcop
    refine ⟨k, n, hk, ?_⟩
    rw [h_eq, abs_of_pos (by positivity)]

/-- **`LZ4c` (`crt_s_adic_half_phase_bridge` — `P/M59938.w672134` + `P/M98293.w848518` at `θ = 1/2`):**
Given an integer-valued tensor `x : Ω → ℚ`, **ANY** finite set `S : Finset ℕ` of primes
(including `p = 2`! Matching `P/M82827.lean:49` and `P/M59938.lean:123`), prime-power exponents
`b : ℕ → ℕ`, and local `p^(b p)`-congruent rational approximations `w p`, CRT synthesizes a
global rational tensor `D : Ω → ℚ` and integer phase tensor `Z : Ω → ℤ` approximating
`(1 / 2) * x` modulo `ℤ` within `δ / 2` (sharpening general `θ` by `1/2`). -/
theorem crt_s_adic_half_phase_bridge {Ω : Type*} (x : Ω → ℚ) (hx : TensorIntegral x)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (b : ℕ → ℕ)
    (w : ℕ → Ω → ℚ) {H δ : ℝ}
    (hw_cong : ∀ p ∈ S, ∀ z : Ω, ∃ l : ℤ, x z - w p z = ((p ^ b p : ℕ) : ℚ) * (l : ℚ))
    (hw_bdd : ∀ p ∈ S, ∀ z : Ω, |(w p z : ℝ)| ≤ H)
    (hx_prod : ∀ z : Ω, |(x z : ℝ)| ≤ δ * ∏ p ∈ S, ((p : ℝ) ^ b p)) :
    ∃ (D : Ω → ℚ) (Z : Ω → ℤ),
      (∀ z : Ω, |(1 / 2 : ℝ) * (x z : ℝ) - (D z : ℝ) - (Z z : ℝ)| ≤ δ / 2) ∧
      (∀ z : Ω, |(D z : ℝ)| ≤ (S.card : ℝ) * H) := by
  let q : ℕ → ℕ := fun p => p ^ b p
  have hq_pos : ∀ p ∈ S, 0 < q p := fun p hp => pow_pos (hS p hp).pos (b p)
  have hcop : (S : Set ℕ).Pairwise fun p₁ p₂ => (q p₁).Coprime (q p₂) :=
    fun p₁ hp₁ p₂ hp₂ hne =>
      Nat.coprime_pow_primes (b p₁) (b p₂) (hS p₁ hp₁) (hS p₂ hp₂) hne
  obtain ⟨k, n, hk, h_phase⟩ := crt_any_half_phase_approx S q hq_pos hcop
  choose x_int hx_int using hx
  choose l_int hl_int using fun (p : S) (z : Ω) => hw_cong p.1 p.2 z
  let D : Ω → ℚ := fun z => ∑ p ∈ S.attach, ((k p.1 : ℚ) / (q p.1 : ℚ)) * w p.1 z
  let Z : Ω → ℤ := fun z => n * x_int z + ∑ p ∈ S.attach, k p.1 * l_int p z
  have hQ_eq : (∏ p ∈ S, (q p : ℝ)) = ∏ p ∈ S, ((p : ℝ) ^ b p) := by
    refine Finset.prod_congr rfl fun p _ => ?_
    dsimp [q]
    exact Nat.cast_pow p (b p)
  have hQ_pos : (0 : ℝ) < ∏ p ∈ S, (q p : ℝ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast hq_pos p hp
  refine ⟨D, Z, fun z => ?_, fun z => ?_⟩
  · have h_term : ∀ p : S,
        ((k p.1 : ℝ) / (q p.1 : ℝ)) * (x z : ℝ) =
        ((k p.1 : ℝ) / (q p.1 : ℝ)) * (w p.1 z : ℝ) + ((k p.1 * l_int p z : ℤ) : ℝ) := by
      intro p
      have hqp_ne : (q p.1 : ℝ) ≠ 0 := by exact_mod_cast (hq_pos p.1 p.2).ne'
      have h_diff : (x z : ℝ) - (w p.1 z : ℝ) = (q p.1 : ℝ) * (l_int p z : ℝ) := by
        dsimp [q]
        exact_mod_cast hl_int p z
      have h_x : (x z : ℝ) = (w p.1 z : ℝ) + (q p.1 : ℝ) * (l_int p z : ℝ) := by linarith
      rw [h_x, Int.cast_mul]
      field_simp [hqp_ne]
    have hD_cast : (D z : ℝ) = ∑ p ∈ S.attach, ((k p.1 : ℝ) / (q p.1 : ℝ)) * (w p.1 z : ℝ) := by
      dsimp [D]
      push_cast
      rfl
    have hZ_cast : (Z z : ℝ) =
        (n : ℝ) * (x z : ℝ) + ∑ p ∈ S.attach, ((k p.1 * l_int p z : ℤ) : ℝ) := by
      dsimp [Z]
      have hx_real : (x z : ℝ) = (x_int z : ℝ) := by exact_mod_cast hx_int z
      rw [hx_real]
      push_cast
      rfl
    have h_sum_x : (∑ p ∈ S, (k p : ℝ) / (q p : ℝ)) * (x z : ℝ) =
        ∑ p ∈ S.attach, ((k p.1 : ℝ) / (q p.1 : ℝ)) * (x z : ℝ) := by
      rw [Finset.sum_mul, ← Finset.sum_attach S]
    have h_comb : (1 / 2 : ℝ) * (x z : ℝ) - (D z : ℝ) - (Z z : ℝ) =
        ((1 / 2 : ℝ) - ∑ p ∈ S, (k p : ℝ) / (q p : ℝ) - (n : ℝ)) * (x z : ℝ) := by
      rw [hD_cast, hZ_cast]
      have h_split : ∑ p ∈ S.attach, ((k p.1 : ℝ) / (q p.1 : ℝ)) * (x z : ℝ) =
          (∑ p ∈ S.attach, ((k p.1 : ℝ) / (q p.1 : ℝ)) * (w p.1 z : ℝ)) +
          ∑ p ∈ S.attach, ((k p.1 * l_int p z : ℤ) : ℝ) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun p _ => h_term p
      linarith [h_sum_x, h_split]
    rw [h_comb, abs_mul]
    have hx_bound : |(x z : ℝ)| ≤ δ * ∏ p ∈ S, (q p : ℝ) := by
      rw [hQ_eq]
      exact hx_prod z
    calc |(1 / 2 : ℝ) - ∑ p ∈ S, (k p : ℝ) / (q p : ℝ) - (n : ℝ)| * |(x z : ℝ)|
        ≤ (1 / (2 * ∏ p ∈ S, (q p : ℝ))) * (δ * ∏ p ∈ S, (q p : ℝ)) :=
          mul_le_mul h_phase hx_bound (abs_nonneg _) (by positivity)
      _ = δ / 2 := by
          field_simp [hQ_pos.ne']
  · have hD_cast : (D z : ℝ) = ∑ p ∈ S.attach, ((k p.1 : ℝ) / (q p.1 : ℝ)) * (w p.1 z : ℝ) := by
      dsimp [D]
      push_cast
      rfl
    rw [hD_cast]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ p ∈ S.attach, |((k p.1 : ℝ) / (q p.1 : ℝ)) * (w p.1 z : ℝ)|
        ≤ ∑ _p ∈ S.attach, H := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [abs_mul, abs_div]
          have hqp_pos : (0 : ℝ) < (q p.1 : ℝ) := by exact_mod_cast hq_pos p.1 p.2
          have h_ratio : |(k p.1 : ℝ)| / |(q p.1 : ℝ)| ≤ 1 := by
            rw [abs_of_pos hqp_pos, div_le_one hqp_pos]
            exact_mod_cast hk p.1 p.2
          calc (|(k p.1 : ℝ)| / |(q p.1 : ℝ)|) * |(w p.1 z : ℝ)|
              ≤ 1 * H := mul_le_mul h_ratio (hw_bdd p.1 p.2 z) (abs_nonneg _) zero_le_one
            _ = H := one_mul H
      _ = (S.card : ℝ) * H := by
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]

/-- Euclidean `L²` norm on `ℝ × ℝ` so literal `((x + y) / 2)` syntax on `ℝ × ℝ` carries
the exact planar `L²` CAT(0) geometry rather than `Prod`'s default `L^∞` sup-norm. -/
noncomputable def euclidNormR2 (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (p.1 ^ 2 + p.2 ^ 2)

lemma euclidNormR2_nonneg (p : ℝ × ℝ) : 0 ≤ euclidNormR2 p :=
  Real.sqrt_nonneg _

lemma euclidNormR2_sq (p : ℝ × ℝ) : euclidNormR2 p ^ 2 = p.1 ^ 2 + p.2 ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma euclidNormR2_eq_zero_iff (p : ℝ × ℝ) : euclidNormR2 p = 0 ↔ p = 0 := by
  constructor
  · intro h
    have hsq : p.1 ^ 2 + p.2 ^ 2 = 0 := by
      have := congrArg (fun t : ℝ => t ^ 2) h
      simpa [euclidNormR2_sq] using this
    ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;>
      nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  · rintro rfl
    simp [euclidNormR2]

/-- **CAT(0) Apollonius Parallelogram Midpoint Law on `ℝ × ℝ` (`P/M95223`, zero ultralimits):**
`2 * ‖((x + y) / 2) - z‖₂² + (1 / 2) * ‖x - y‖₂² = ‖x - z‖₂² + ‖y - z‖₂²`. -/
theorem cat0_apollonius_midpoint_r2 (x y z : ℝ × ℝ) :
    2 * euclidNormR2 (((x + y) / 2) - z) ^ 2 + (1 / 2 : ℝ) * euclidNormR2 (x - y) ^ 2 =
      euclidNormR2 (x - z) ^ 2 + euclidNormR2 (y - z) ^ 2 := by
  have h2_fst : ((2 : ℝ × ℝ).1) = (2 : ℝ) := rfl
  have h2_snd : ((2 : ℝ × ℝ).2) = (2 : ℝ) := rfl
  simp only [euclidNormR2_sq, Prod.fst_sub, Prod.snd_sub, Prod.fst_div, Prod.snd_div,
    Prod.fst_add, Prod.snd_add, h2_fst, h2_snd]
  ring

/-- **Unique Metric Midpoint Determination on `ℝ × ℝ` (`P/M95223`):**
`‖m - x‖₂ = d / 2`, `‖m - y‖₂ = d / 2`, `‖x - y‖₂ = d ⇒ m = (x + y) / 2`. -/
theorem cat0_unique_metric_midpoint_r2 {x y m : ℝ × ℝ} {d : ℝ}
    (hmx : euclidNormR2 (m - x) = d / 2)
    (hmy : euclidNormR2 (m - y) = d / 2)
    (hxy : euclidNormR2 (x - y) = d) :
    m = (x + y) / 2 := by
  have h_ap := cat0_apollonius_midpoint_r2 x y m
  have hxm_sq : euclidNormR2 (x - m) ^ 2 = (d / 2) ^ 2 := by
    rw [← hmx, euclidNormR2_sq, euclidNormR2_sq]
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring
  have hym_sq : euclidNormR2 (y - m) ^ 2 = (d / 2) ^ 2 := by
    rw [← hmy, euclidNormR2_sq, euclidNormR2_sq]
    simp only [Prod.fst_sub, Prod.snd_sub]
    ring
  rw [hxy, hxm_sq, hym_sq] at h_ap
  have h_zero_sq : euclidNormR2 (((x + y) / 2) - m) ^ 2 = 0 := by linarith
  have h_zero : euclidNormR2 (((x + y) / 2) - m) = 0 :=
    pow_eq_zero_iff two_ne_zero |>.mp h_zero_sq
  have h_sub := (euclidNormR2_eq_zero_iff _).1 h_zero
  exact (sub_eq_zero.1 h_sub).symm

/-- **General Inner-Product / `Plane2` CAT(0) Apollonius Midpoint Law (`P/M95223`):**
Holds on every real inner-product space `E` (including `Plane2 = EuclideanSpace ℝ (Fin 2)`). -/
theorem cat0_apollonius_midpoint_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y z : E) :
    2 * ‖(1 / 2 : ℝ) • (x + y) - z‖ ^ 2 + (1 / 2 : ℝ) * ‖x - y‖ ^ 2 =
      ‖x - z‖ ^ 2 + ‖y - z‖ ^ 2 := by
  have h_mid : (1 / 2 : ℝ) • (x + y) - z = (1 / 2 : ℝ) • ((x - z) + (y - z)) := by
    module
  have h_diff : x - y = (x - z) - (y - z) := by abel
  have h_par := parallelogram_law_with_norm ℝ (x - z) (y - z)
  rw [h_mid, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow, h_diff]
  linarith

/-- **Unique Metric Midpoint Rigidity on `Plane2 = EuclideanSpace ℝ (Fin 2)`:**
If `‖m - x‖ = d / 2`, `‖m - y‖ = d / 2`, and `‖x - y‖ = d`, then `m = (1 / 2 : ℝ) • (x + y)`. -/
theorem cat0_unique_metric_midpoint_plane2 {x y m : Plane2} {d : ℝ}
    (hmx : ‖m - x‖ = d / 2) (hmy : ‖m - y‖ = d / 2) (hxy : ‖x - y‖ = d) :
    m = (1 / 2 : ℝ) • (x + y) := by
  have h_ap := cat0_apollonius_midpoint_inner x y m
  rw [norm_sub_rev x m, norm_sub_rev y m, hmx, hmy, hxy] at h_ap
  have h_sq_zero : ‖(1 / 2 : ℝ) • (x + y) - m‖ ^ 2 = 0 := by linarith
  have h_norm_zero : ‖(1 / 2 : ℝ) • (x + y) - m‖ = 0 :=
    pow_eq_zero_iff two_ne_zero |>.mp h_sq_zero
  exact (sub_eq_zero.1 (norm_eq_zero.1 h_norm_zero)).symm

end LZ4

end ShtarkiLiouvilleZornFree

/-!
## Referee Axiom Footprint Audit (`#print axioms`)
-/

#print axioms ShtarkiLiouvilleZornFree.bolzano_weierstrass_Icc
#print axioms ShtarkiLiouvilleZornFree.cantor_diagonal_subseq
#print axioms ShtarkiLiouvilleZornFree.coordMinSlice_nonempty_and_seqClosed
#print axioms ShtarkiLiouvilleZornFree.exists_zornFree_minimal_valuation
#print axioms ShtarkiLiouvilleZornFree.zornFree_minimal_lower_stability
#print axioms ShtarkiLiouvilleZornFree.exists_zornFree_liouville_minimal_package
#print axioms ShtarkiLiouvilleZornFree.convexOn_le_of_bddAbove_nat_ray
#print axioms ShtarkiLiouvilleZornFree.convexOn_const_of_bddAbove_lines
#print axioms ShtarkiLiouvilleZornFree.convexOn_const_of_bddAbove
#print axioms ShtarkiLiouvilleZornFree.shift_valuation_translation_invariant
#print axioms ShtarkiLiouvilleZornFree.squareCorner_injective
#print axioms ShtarkiLiouvilleZornFree.squareCorner_outside_unit_ball
#print axioms ShtarkiLiouvilleZornFree.squareCorner_side_dist_sq
#print axioms ShtarkiLiouvilleZornFree.nonOpposite_cross_corners
#print axioms ShtarkiLiouvilleZornFree.CleanMetricVal.cat0_unique_metric_midpoint
#print axioms ShtarkiLiouvilleZornFree.CleanMetricVal.cat0_unique_metric_midpoint_eq
#print axioms ShtarkiLiouvilleZornFree.CleanMetricVal.cat0_metric_square_lock
#print axioms ShtarkiLiouvilleZornFree.quadrilateral_diagonal_sum_le_32_mul
#print axioms ShtarkiLiouvilleZornFree.pythagorean_dyadic_gaussian_squeeze
#print axioms ShtarkiLiouvilleZornFree.pythagorean_dyadic_gaussian_remainder
#print axioms ShtarkiLiouvilleZornFree.CleanFlat.val_translate_const
#print axioms ShtarkiLiouvilleZornFree.CleanFlat.le_of_unit_ball_le
#print axioms ShtarkiLiouvilleZornFree.CleanFlat.ext_val
#print axioms ShtarkiLiouvilleZornFree.CleanFlat.le_of_denseSkeleton_le
#print axioms ShtarkiLiouvilleZornFree.CleanFlat.eq_of_denseSkeleton_eq
#print axioms ShtarkiLiouvilleZornFree.liouville_dichotomy_of_lower_stability
#print axioms ShtarkiLiouvilleZornFree.exists_denseUnitBallSkeleton
#print axioms ShtarkiLiouvilleZornFree.seqClosed_image_of_seqClosedFlat
#print axioms ShtarkiLiouvilleZornFree.exists_zornFree_uncountable_cleanFlat_minimal_and_stable
#print axioms ShtarkiLiouvilleZornFree.CleanLiouvilleFlat.lower_stability
#print axioms ShtarkiLiouvilleZornFree.exists_zornFree_cleanLiouvilleFlat
#print axioms ShtarkiLiouvilleZornFree.zornFree_skeleton_to_liouville_dichotomy
#print axioms ShtarkiLiouvilleZornFree.odd_prod_half_phase_mod_int
#print axioms ShtarkiLiouvilleZornFree.crt_partial_fraction_decomposition
#print axioms ShtarkiLiouvilleZornFree.crt_odd_half_phase_approx
#print axioms ShtarkiLiouvilleZornFree.crt_any_half_phase_approx
#print axioms ShtarkiLiouvilleZornFree.crt_s_adic_half_phase_bridge
#print axioms ShtarkiLiouvilleZornFree.cat0_apollonius_midpoint_r2
#print axioms ShtarkiLiouvilleZornFree.cat0_unique_metric_midpoint_r2
#print axioms ShtarkiLiouvilleZornFree.cat0_apollonius_midpoint_inner
#print axioms ShtarkiLiouvilleZornFree.cat0_unique_metric_midpoint_plane2

section TransitiveDAGAudit

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let roots : List Name := [
    ``ShtarkiLiouvilleZornFree.bolzano_weierstrass_Icc,
    ``ShtarkiLiouvilleZornFree.cantor_diagonal_subseq,
    ``ShtarkiLiouvilleZornFree.coordMinSlice_nonempty_and_seqClosed,
    ``ShtarkiLiouvilleZornFree.exists_zornFree_minimal_valuation,
    ``ShtarkiLiouvilleZornFree.zornFree_minimal_lower_stability,
    ``ShtarkiLiouvilleZornFree.exists_zornFree_liouville_minimal_package,
    ``ShtarkiLiouvilleZornFree.convexOn_le_of_bddAbove_nat_ray,
    ``ShtarkiLiouvilleZornFree.convexOn_const_of_bddAbove_lines,
    ``ShtarkiLiouvilleZornFree.convexOn_const_of_bddAbove,
    ``ShtarkiLiouvilleZornFree.shift_valuation_translation_invariant,
    ``ShtarkiLiouvilleZornFree.squareCorner_injective,
    ``ShtarkiLiouvilleZornFree.squareCorner_outside_unit_ball,
    ``ShtarkiLiouvilleZornFree.squareCorner_side_dist_sq,
    ``ShtarkiLiouvilleZornFree.nonOpposite_cross_corners,
    ``ShtarkiLiouvilleZornFree.CleanMetricVal.cat0_unique_metric_midpoint,
    ``ShtarkiLiouvilleZornFree.CleanMetricVal.cat0_unique_metric_midpoint_eq,
    ``ShtarkiLiouvilleZornFree.CleanMetricVal.cat0_metric_square_lock,
    ``ShtarkiLiouvilleZornFree.quadrilateral_diagonal_sum_le_32_mul,
    ``ShtarkiLiouvilleZornFree.pythagorean_dyadic_gaussian_squeeze,
    ``ShtarkiLiouvilleZornFree.pythagorean_dyadic_gaussian_remainder,
    ``ShtarkiLiouvilleZornFree.CleanFlat.val_translate_const,
    ``ShtarkiLiouvilleZornFree.CleanFlat.le_of_unit_ball_le,
    ``ShtarkiLiouvilleZornFree.CleanFlat.ext_val,
    ``ShtarkiLiouvilleZornFree.CleanFlat.le_of_denseSkeleton_le,
    ``ShtarkiLiouvilleZornFree.CleanFlat.eq_of_denseSkeleton_eq,
    ``ShtarkiLiouvilleZornFree.liouville_dichotomy_of_lower_stability,
    ``ShtarkiLiouvilleZornFree.exists_denseUnitBallSkeleton,
    ``ShtarkiLiouvilleZornFree.seqClosed_image_of_seqClosedFlat,
    ``ShtarkiLiouvilleZornFree.exists_zornFree_uncountable_cleanFlat_minimal_and_stable,
    ``ShtarkiLiouvilleZornFree.CleanLiouvilleFlat.lower_stability,
    ``ShtarkiLiouvilleZornFree.exists_zornFree_cleanLiouvilleFlat,
    ``ShtarkiLiouvilleZornFree.zornFree_skeleton_to_liouville_dichotomy,
    ``ShtarkiLiouvilleZornFree.odd_prod_half_phase_mod_int,
    ``ShtarkiLiouvilleZornFree.crt_partial_fraction_decomposition,
    ``ShtarkiLiouvilleZornFree.crt_odd_half_phase_approx,
    ``ShtarkiLiouvilleZornFree.crt_any_half_phase_approx,
    ``ShtarkiLiouvilleZornFree.crt_s_adic_half_phase_bridge,
    ``ShtarkiLiouvilleZornFree.cat0_apollonius_midpoint_r2,
    ``ShtarkiLiouvilleZornFree.cat0_unique_metric_midpoint_r2,
    ``ShtarkiLiouvilleZornFree.cat0_apollonius_midpoint_inner,
    ``ShtarkiLiouvilleZornFree.cat0_unique_metric_midpoint_plane2
  ]
  let mut visited : Std.HashSet Name := {}
  let mut parent : Std.HashMap Name Name := {}
  let mut queue : Array Name := roots.toArray
  for r in roots do
    visited := visited.insert r
  let mut idx : Nat := 0
  let patUltra := "ultra" ++ "filter"
  let patZorn := "zo" ++ "rn"
  let patZornFree := patZorn ++ "free"
  let mut hits : Array (Name × List Name) := #[]
  while h : idx < queue.size do
    let curr := queue[idx]
    idx := idx + 1
    let sClean := curr.toString.toLower.replace patZornFree ""
    if (sClean.splitOn patUltra).length > 1 || (sClean.splitOn patZorn).length > 1 then
      let mut path : List Name := [curr]
      let mut pCurr := curr
      while parent.contains pCurr do
        let pNext := parent.getD pCurr Name.anonymous
        path := pNext :: path
        pCurr := pNext
      hits := hits.push (curr, path)
    if let some info := env.find? curr then
      let mut deps := info.type.getUsedConstants
      let valOpt : Option Expr := match info with
        | .thmInfo v => some v.value
        | .defnInfo v => some v.value
        | .opaqueInfo v => some v.value
        | _ => none
      if let some val := valOpt then
        deps := deps ++ val.getUsedConstants
      for d in deps do
        if !visited.contains d then
          visited := visited.insert d
          parent := parent.insert d curr
          queue := queue.push d
  logInfo m!"Transitive DAG audit: visited {visited.size} constants; forbidden hits = {hits.size}"
  for (bad, path) in hits.toList.take 10 do
    logInfo m!"HIT: {bad} via {path}"
  if hits.size > 0 then
    throwError m!"Forbidden transitive DAG dependency detected ({hits.size} hits)"

end TransitiveDAGAudit
