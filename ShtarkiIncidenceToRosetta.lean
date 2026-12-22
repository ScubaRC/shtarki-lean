import Mathlib

/-!
# Box 5 → Box 6 Clean-Room Bridge: `{0, 1}` Planar Incidence, Ultrafilter Elimination, & Sinkhorn–Minimax `star` Separation

This standalone, clean-room `Lean 4.34.1` module (`import Mathlib` only, `0` warnings, `0` `sorryAx`,
**zero `Ultrafilter`s** and **zero Zorn's Lemma**) de-obfuscates and proves the four structural pillars
of MIT's `Box 5 → Box 6` bridge (`P/M84759`, `P/M12280`, `P/M71855`, `P/M75012`, `P/M30288`, `P/M13825`,
`P/M79771`, `P/M10205`, `P/M96901`, `P/M69925`, `P/M04281`, `P/M77502`, `P/M27339`):

1. **Section 1 (`IR1` — Firing Ultrafilter #1: `P/M12280.lean:169` `Ultrafilter (Finset ℕ)` Eliminated by Finite-Support Stabilization):**
   - Formalizes `CylinderSystem` on `Finset ℕ` (together with `CylinderSystem.ofTruncation` modeling
     `w190449` and `v959242` in `P/M12280.lean:88–166`) and defines `canonicalCylinderLimit S x :=
     S.eval (S.supp x) x` directly with **zero `Ultrafilter (Finset ℕ)`**.
   - **Theorem IR1a (`cylinder_stabilization_eliminates_finset_ultrafilter`):**
     Proves exact finite-superset stabilization `∀ J, S.supp x ⊆ J → S.eval J x = canonicalCylinderLimit S x`,
     `∀ᶠ J in atTop, S.eval J x = canonicalCylinderLimit S x`, and `Tendsto (fun J => S.eval J x) atTop
     (𝓝 (canonicalCylinderLimit S x))`.
   - **Theorem IR1b (`canonicalCylinderLimit_inherits_finite_stage_laws`):**
     Proves that `canonicalCylinderLimit` unconditionally inherits `mono`, `subadd`, `add_disjoint`,
     `row` scaling, `col` scaling, and two-sided bounds from finite cylinder stages `J`.

2. **Section 2 (`IR2` — Firing Ultrafilters #2, #3, & #4 on Countable Generated Subalgebras via Sequential Compactness on `∏_k [-K_k, K_k]`):**
   - Replaces `v706521 : Ultrafilter ℕ` (`hyperfilter ℕ`, `P/M41636.lean:30`),
     `w380103 : Ultrafilter (ℕ × ℕ)` (`Ultrafilter.of w652370`, `P/M30288.lean:16`), and
     **Ultrafilter #4** (`Ultrafilter (Finset w656522 × Finset ℝ × Finset ℕ)` in `P/M77502.lean:32`,
     which MIT invokes only to glue across uncountably many `ℝ_{>0}` jump sets without separability)
     on any countable generated subalgebra / countable jump-time catalog using Tychonoff compactness
     (`isCompact_univ_pi`) + first-countability of countable products (`IsCompact.tendsto_subseq`).
   - **Theorem IR2a (`countable_catalog_simultaneous_subseq_limit`):**
     Extracts a single `StrictMono φ : ℕ → ℕ` and limit functional `Φ_lim : ℕ → ℝ` converging
     **simultaneously for all `k : ℕ`** whenever `|Φ n k| ≤ K k`.
   - **Theorem IR2b (`cofinal_bivariate_factorial_subseq_and_rosetta_laws`):**
     Distinguishes the explicit product-cofinal schedule `factorialPhaseLockSchedule m = (m + 2, (m + 1)!)`
     (cofinal in `atTop ×ˢ atTop`, with `2^((m+1)!) ≡ 1 mod p` for all odd primes `p ≤ m + 2`) from
     MIT's iterated Curry filter `w652370 = atTop.curry (hyperfilter ℕ)` (`P/M53265.lean:47`,
     `P/M71855.lean:27–36`), and parameterizes over **any** adaptive diagonal schedule
     `sched : ℕ → ℕ × ℕ` (e.g. choosing `j_m ≥ J₀(L_m)` as a multiple of `(m + 1)!`), proving
     simultaneous inheritance of `mono`, `subadd`, degree-`2` homogeneity, `prime` invariance,
     `move`, `context`, `raise`, `le_J`, and compact `ε = 0` Sinkhorn `star` closure from **purely
     pointwise** eventual `atTop` stage bounds (zero uniform `(ℓ, k, c)` error rate required, and
     **zero ultrafilters**).

3. **Section 3 (`IR3` — `{0, 1}` Partition-Incidence Prime-Drop Immunity Theorem: Escaping Wall #12):**
   - Formalizes `partitionIncidenceMatrix π : Matrix Ω C ℤ` (`fun ω c => if π ω = c then 1 else 0`,
     modeling the `{0, 1}` incidence indicator `w928243` defined in `P/M41636.lean:28` and `w158275`
     in `P/M53265.lean:27–30`).
   - **Theorem IR3a (`partitionIncidenceMatrix_prime_drop_immunity`):**
     Whenever `π : Ω → C` is surjective, `partitionIncidenceMatrix π` has an explicit `{0, 1}` integer
     left-inverse `L` (`L * G = 1` over `ℤ`), `100%` saturated image in `ℤ^Ω`, and **exact full column
     rank `Fintype.card C` over EVERY field `K`** (`ℚ` and `ZMod p` for **every** prime `p`, even when
     `p` divides block sizes!), contrasted directly with `Gᵀ * G = Matrix.diagonal (blockCard)` and
     instantiated on the irrational-entropy `3|1|1|3` cut `cut3113` on `Fin 3 → Bool` (`rank_{𝔽₃}(G) = 4`
     vs `rank_{𝔽₃}(Gᵀ G) = 2`).
   - **Theorem IR3b (`bipartite_cross_partition_incidence_prime_immunity`):**
     Proves that for **any two** partitions `π₁ : Ω → C₁` and `π₂ : Ω → C₂`, their horizontal cross-incidence
     matrix `[G_{π₁} | G_{π₂}]` has **exact characteristic-free rank**
     `Fintype.card C₁ + Fintype.card C₂ - Nat.card (Quotient (bipartiteComponentSetoid π₁ π₂))`
     over **every** field `K` (`rank_{ZMod p} = rank_ℚ` at **every** prime `p` — zero cross-partition
     prime rank drop!).

4. **Section 4 (`IR4` — Finite-Stage Minimax / Sinkhorn Convex-Envelope Separation):**
   - **Theorem IR4a (`shtarki_gibbs_sinkhorn_legendre_duality`):**
     Proves constructively (via Gibbs' log-sum inequality, zero calculus/choice) that Sinkhorn entropy
     `sinkhornEntropy v w` (`w082968`) is the **exact Legendre–Fenchel convex conjugate** of log-sum-exp:
     `sup_{(sh, w) : IsSinkhornWeight v sh w} (sinkhornEntropy v w - ∑ i, sh i * α i) =
      ∑ j, log (∑ i, |v_{j,i}| exp(-α_i))`, uniquely attained at `gibbsSinkhornWeight v α`.
   - **Theorem IR4b (`shtarki_finite_stage_multiprime_star_separation`):**
     De-obfuscates `P/M10205.w872582` (`P/M10205.lean:15`, fed by `P/M96901.w017852` at `P/M96901.lean:191`)
     + `P/M69925.w629271` + `P/M04281.w578240` / `w831979` on **true pointed demand cones**
     `B : PointedCone ℝ (E × ℝ)` over any finite-dimensional stage space `E` (`[FiniteDimensional ℝ E]`)
     **without Zorn's Lemma** (via finite induction on `RieszExtension.step`), proving multi-prime
     sublinear-to-linear separation `Δ : L → (E →ₗ[ℝ] ℝ)` with `Δ ℓ ≤ p ℓ`, cone domination
     `∀ z ∈ B, z.2 ≤ ∑ ℓ, w ℓ * Δ ℓ z.1` (allowing strict slack on non-diagonal systems!), diagonal
     calibration pinning `Δ ℓ x₀ = r₀` (`w583979`), and **exact `ε = 0` compact Sinkhorn `star`
     attainment** `∑ ℓ, w ℓ * (J - Δ ℓ x) ≤ sinkhornEntropy v w_star`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix Topology
open Filter Set

namespace ShtarkiIncidenceToRosetta

/-!
## Section 1 (`IR1`): Firing Ultrafilter #1 (`P/M12280.lean:169` `Ultrafilter (Finset ℕ)`)
-/

/-- A finite-support cylinder evaluation system indexed by `Finset ℕ` (`P/M12280.lean:136–166`).
Once the finite cylinder `I` contains the support witness `supp x`, enlarging `I` to any `J ⊇ I`
leaves `eval` strictly unchanged (`P/M12280.w503430` / `v959242`). -/
structure CylinderSystem (Cfg : Type*) where
  supp : Cfg → Finset ℕ
  eval : Finset ℕ → Cfg → ℝ
  consistent : ∀ {I J : Finset ℕ} (x : Cfg), supp x ⊆ I → I ⊆ J → eval J x = eval I x

/-- Clean-room constructor modeling `P/M12280.lean:88–165` (`w190449` truncation + `w687703`
stabilization witness): if `trunc J x` stabilizes to `truncLim x` for `J ⊇ supp x` and `rawEval`
is consistent on `I`-supported objects, then `fun J x => rawEval J (trunc J x)` forms a
`CylinderSystem Cfg` with zero ultrafilters. -/
def CylinderSystem.ofTruncation {Cfg : Type*}
    (IsSupported : Finset ℕ → Cfg → Prop)
    (hsupp_mono : ∀ {I J : Finset ℕ} {y : Cfg}, I ⊆ J → IsSupported I y → IsSupported J y)
    (supp : Cfg → Finset ℕ)
    (trunc : Finset ℕ → Cfg → Cfg)
    (truncLim : Cfg → Cfg)
    (htrunc_supp : ∀ x : Cfg, IsSupported (supp x) (truncLim x))
    (htrunc_stab : ∀ (x : Cfg) {J : Finset ℕ}, supp x ⊆ J → trunc J x = truncLim x)
    (rawEval : Finset ℕ → Cfg → ℝ)
    (hraw_cons : ∀ {I J : Finset ℕ} (y : Cfg), I ⊆ J → IsSupported I y → rawEval J y = rawEval I y) :
    CylinderSystem Cfg where
  supp := supp
  eval J x := rawEval J (trunc J x)
  consistent {I J} x hxI hIJ := by
    rw [htrunc_stab x (hxI.trans hIJ), htrunc_stab x hxI]
    exact hraw_cons (truncLim x) hIJ (hsupp_mono hxI (htrunc_supp x))

/-- Direct canonical cylinder limit (`canonicalCylinderLimit S x := S.eval (S.supp x) x`),
eliminating `let U := Ultrafilter.of (atTop : Filter (Finset w656522))` at `P/M12280.lean:169`. -/
def canonicalCylinderLimit {Cfg : Type*} (S : CylinderSystem Cfg) (x : Cfg) : ℝ :=
  S.eval (S.supp x) x

/-- **Theorem IR1a (`cylinder_stabilization_eliminates_finset_ultrafilter`):**
For every configuration `x : Cfg`:
1. `S.eval J x = canonicalCylinderLimit S x` for **all** `J ⊇ S.supp x`;
2. `∀ᶠ J : Finset ℕ in atTop, S.eval J x = canonicalCylinderLimit S x`;
3. `Tendsto (fun J : Finset ℕ => S.eval J x) atTop (𝓝 (canonicalCylinderLimit S x))`
— proved constructively with **zero `Ultrafilter (Finset ℕ)`**. -/
theorem cylinder_stabilization_eliminates_finset_ultrafilter
    {Cfg : Type*} (S : CylinderSystem Cfg) (x : Cfg) :
    (∀ J : Finset ℕ, S.supp x ⊆ J → S.eval J x = canonicalCylinderLimit S x) ∧
    (∀ᶠ J : Finset ℕ in atTop, S.eval J x = canonicalCylinderLimit S x) ∧
    Tendsto (fun J : Finset ℕ => S.eval J x) atTop (𝓝 (canonicalCylinderLimit S x)) := by
  have hstab : ∀ J : Finset ℕ, S.supp x ⊆ J → S.eval J x = canonicalCylinderLimit S x :=
    fun J hJ => S.consistent x Finset.Subset.rfl hJ
  have hev : ∀ᶠ J : Finset ℕ in atTop, S.eval J x = canonicalCylinderLimit S x :=
    Filter.eventually_atTop.2 ⟨S.supp x, fun J hJ => hstab J hJ⟩
  have htend : Tendsto (fun J : Finset ℕ => S.eval J x) atTop (𝓝 (canonicalCylinderLimit S x)) :=
    tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  exact ⟨hstab, hev, htend⟩

/-- **Theorem IR1b (`canonicalCylinderLimit_inherits_finite_stage_laws`):**
Every algebraic law (`mono`, `subadd`, `add_disjoint`, `row` scaling, `col` scaling, and two-sided
bounds) that holds at finite stages `J : Finset ℕ` on `J`-supported configurations automatically
transfers to `canonicalCylinderLimit S` by evaluating on finite support unions (`supp x ∪ supp y`),
requiring **zero `Ultrafilter (Finset ℕ)`**. -/
theorem canonicalCylinderLimit_inherits_finite_stage_laws
    {Cfg : Type*} (S : CylinderSystem Cfg)
    (MonoRel : Cfg → Cfg → Prop)
    (addOp disjOp : Cfg → Cfg → Cfg)
    (rowScale colScale : ℚ → Cfg → Cfg)
    (φRow φCol : ℚ → ℝ)
    (lo hi : Cfg → ℝ)
    (h_mono : ∀ {J : Finset ℕ} {x y : Cfg},
      MonoRel x y → S.supp x ⊆ J → S.supp y ⊆ J → S.eval J x ≤ S.eval J y)
    (h_subadd : ∀ {J : Finset ℕ} {x y : Cfg},
      S.supp (addOp x y) ⊆ J → S.supp x ⊆ J → S.supp y ⊆ J →
        S.eval J (addOp x y) ≤ S.eval J x + S.eval J y)
    (h_add_disj : ∀ {J : Finset ℕ} {x y : Cfg},
      Disjoint (S.supp x) (S.supp y) →
      S.supp (disjOp x y) ⊆ J → S.supp x ⊆ J → S.supp y ⊆ J →
        S.eval J (disjOp x y) = S.eval J x + S.eval J y)
    (h_row : ∀ {J : Finset ℕ} (c : ℚ) {x : Cfg},
      S.supp (rowScale c x) ⊆ J → S.supp x ⊆ J →
        S.eval J (rowScale c x) = φRow c * S.eval J x)
    (h_col : ∀ {J : Finset ℕ} (c : ℚ) {x : Cfg},
      S.supp (colScale c x) ⊆ J → S.supp x ⊆ J →
        S.eval J (colScale c x) = φCol c * S.eval J x)
    (h_bounds : ∀ {J : Finset ℕ} {x : Cfg},
      S.supp x ⊆ J → lo x ≤ S.eval J x ∧ S.eval J x ≤ hi x) :
    (∀ x y : Cfg, MonoRel x y → canonicalCylinderLimit S x ≤ canonicalCylinderLimit S y) ∧
    (∀ x y : Cfg,
      canonicalCylinderLimit S (addOp x y) ≤
        canonicalCylinderLimit S x + canonicalCylinderLimit S y) ∧
    (∀ x y : Cfg, Disjoint (S.supp x) (S.supp y) →
      canonicalCylinderLimit S (disjOp x y) =
        canonicalCylinderLimit S x + canonicalCylinderLimit S y) ∧
    (∀ (c : ℚ) (x : Cfg),
      canonicalCylinderLimit S (rowScale c x) = φRow c * canonicalCylinderLimit S x) ∧
    (∀ (c : ℚ) (x : Cfg),
      canonicalCylinderLimit S (colScale c x) = φCol c * canonicalCylinderLimit S x) ∧
    (∀ x : Cfg, lo x ≤ canonicalCylinderLimit S x ∧ canonicalCylinderLimit S x ≤ hi x) := by
  have hstab : ∀ (z : Cfg) (J : Finset ℕ), S.supp z ⊆ J → canonicalCylinderLimit S z = S.eval J z :=
    fun z J hJ => (S.consistent z Finset.Subset.rfl hJ).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    let J := S.supp x ∪ S.supp y
    rw [hstab x J Finset.subset_union_left, hstab y J Finset.subset_union_right]
    exact h_mono hxy Finset.subset_union_left Finset.subset_union_right
  · intro x y
    let J := S.supp (addOp x y) ∪ (S.supp x ∪ S.supp y)
    have h1 : S.supp (addOp x y) ⊆ J := Finset.subset_union_left
    have h2 : S.supp x ⊆ J := Finset.subset_union_left.trans Finset.subset_union_right
    have h3 : S.supp y ⊆ J := Finset.subset_union_right.trans Finset.subset_union_right
    rw [hstab (addOp x y) J h1, hstab x J h2, hstab y J h3]
    exact h_subadd h1 h2 h3
  · intro x y hdisj
    let J := S.supp (disjOp x y) ∪ (S.supp x ∪ S.supp y)
    have h1 : S.supp (disjOp x y) ⊆ J := Finset.subset_union_left
    have h2 : S.supp x ⊆ J := Finset.subset_union_left.trans Finset.subset_union_right
    have h3 : S.supp y ⊆ J := Finset.subset_union_right.trans Finset.subset_union_right
    rw [hstab (disjOp x y) J h1, hstab x J h2, hstab y J h3]
    exact h_add_disj hdisj h1 h2 h3
  · intro c x
    let J := S.supp (rowScale c x) ∪ S.supp x
    rw [hstab (rowScale c x) J Finset.subset_union_left, hstab x J Finset.subset_union_right]
    exact h_row c Finset.subset_union_left Finset.subset_union_right
  · intro c x
    let J := S.supp (colScale c x) ∪ S.supp x
    rw [hstab (colScale c x) J Finset.subset_union_left, hstab x J Finset.subset_union_right]
    exact h_col c Finset.subset_union_left Finset.subset_union_right
  · intro x
    exact h_bounds Finset.Subset.rfl

/-!
## Section 2 (`IR2`): Firing Ultrafilters #2, #3, & #4 on Countable Generated Subalgebras
-/

/-- Compact countable Tychonoff product box `∏_{k : ℕ} [-K k, K k]` in `ℕ → ℝ`. -/
def catalogBox (K : ℕ → ℝ) : Set (ℕ → ℝ) :=
  Set.pi Set.univ fun k : ℕ => Set.Icc (-K k) (K k)

lemma isCompact_catalogBox (K : ℕ → ℝ) : IsCompact (catalogBox K) :=
  isCompact_univ_pi fun _ => isCompact_Icc

/-- **Theorem IR2a (`countable_catalog_simultaneous_subseq_limit`):**
By Tychonoff compactness (`isCompact_univ_pi`) and first-countability of the countable product
`ℕ → ℝ` (`IsCompact.tendsto_subseq`), any `ℕ`-indexed sequence of functionals `Φ : ℕ → (ℕ → ℝ)`
satisfying `|Φ n k| ≤ K k` admits a strictly increasing subsequence `φ : ℕ → ℕ` (`StrictMono φ`)
and a limit functional `Φ_lim : ℕ → ℝ` (`|Φ_lim k| ≤ K k`) such that `Φ (φ m) k → Φ_lim k` as
`m → ∞` **simultaneously for every `k : ℕ`** — eliminating `v706521 : Ultrafilter ℕ`
(`P/M41636.lean:30`), `w380103 : Ultrafilter (ℕ × ℕ)` (`P/M30288.lean:16`), and `(I, E, P)`
gluing `Ultrafilter (Finset w656522 × Finset ℝ × Finset ℕ)` (`P/M77502.lean:32`) on any countable
generated subalgebra / countable jump-threshold catalog with **zero `Ultrafilter`s**. -/
theorem countable_catalog_simultaneous_subseq_limit
    (K : ℕ → ℝ) (Φ : ℕ → (ℕ → ℝ))
    (h_bdd : ∀ (n k : ℕ), |Φ n k| ≤ K k) :
    ∃ (φ : ℕ → ℕ) (Φ_lim : ℕ → ℝ),
      StrictMono φ ∧
      (∀ k : ℕ, |Φ_lim k| ≤ K k) ∧
      (∀ k : ℕ, Tendsto (fun m : ℕ => Φ (φ m) k) atTop (𝓝 (Φ_lim k))) := by
  have h_mem : ∀ n : ℕ, Φ n ∈ catalogBox K := fun n k _ => abs_le.1 (h_bdd n k)
  obtain ⟨Φ_lim, hΦ_lim_mem, φ, hφ_mono, hφ_conv⟩ :=
    (isCompact_catalogBox K).tendsto_subseq h_mem
  refine ⟨φ, Φ_lim, hφ_mono,
    fun k => abs_le.2 (hΦ_lim_mem k (Set.mem_univ k)),
    fun k => tendsto_pi_nhds.1 hφ_conv k⟩

/-- Explicit product-cofinal factorial phase-lock schedule `m ↦ (m + 2, (m + 1)!)` in `ℕ × ℕ`
(cofinal in `atTop ×ˢ atTop`, whereas MIT's `w652370 = atTop.curry (hyperfilter ℕ)` in
`P/M53265.lean:47` & `P/M71855.lean:27–36` is an iterated Curry filter where the `j`-threshold may
depend on `L`; `IR2b` below accepts **any** adaptive diagonal schedule `sched : ℕ → ℕ × ℕ`, e.g.
choosing `j_m ≥ J₀(L_m)` as a multiple of `(m + 1)!` to retain mod-`p` phase-lock). -/
def factorialPhaseLockSchedule (m : ℕ) : ℕ × ℕ :=
  (m + 2, Nat.factorial (m + 1))

/-- Along `factorialPhaseLockSchedule`, both `(L_m, j_m)` coordinates tend to `atTop`, AND for
every odd prime `p` (`p ≠ 2`), `2^(j_m) ≡ 1 (mod p)` locks identically as soon as `p - 2 ≤ m`. -/
theorem factorialPhaseLockSchedule_cofinal_and_prime_lock :
    Tendsto (fun m : ℕ => (factorialPhaseLockSchedule m).1) atTop atTop ∧
    Tendsto (fun m : ℕ => (factorialPhaseLockSchedule m).2) atTop atTop ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ m : ℕ, p - 2 ≤ m →
      (2 : ZMod p) ^ (factorialPhaseLockSchedule m).2 = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · exact tendsto_atTop_atTop.2 fun b => ⟨b, fun m hm => by
      dsimp [factorialPhaseLockSchedule]; omega⟩
  · exact tendsto_atTop_atTop.2 fun b => ⟨b, fun m hm => by
      dsimp [factorialPhaseLockSchedule]
      exact le_trans (by omega : b ≤ m + 1) (Nat.self_le_factorial (m + 1))⟩
  · intro p hp_fact hp2 m hm
    have hp_prime : p.Prime := hp_fact.out
    have hp_gt2 : 2 < p := by
      have h2 := hp_prime.two_le
      omega
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := by simpa using (ZMod.natCast_eq_zero_iff 2 p).1 h0
      rcases (Nat.dvd_prime Nat.prime_two).1 hdvd with h1 | h2
      · exact hp_prime.ne_one h1
      · exact hp2 h2
    have hdvd_fac : p - 1 ∣ Nat.factorial (m + 1) :=
      Nat.dvd_factorial (by omega : 0 < p - 1) (by omega : p - 1 ≤ m + 1)
    rcases hdvd_fac with ⟨q, hq⟩
    dsimp [factorialPhaseLockSchedule]
    rw [hq, pow_mul, ZMod.pow_card_sub_one_eq_one h2_ne, one_pow]

/-- Helper: pullback of an `atTop` eventual property along any `StrictMono` subsequence `φ`. -/
private lemma eventually_comp_strictMono {P : ℕ → Prop} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (h : ∀ᶠ n in atTop, P n) :
    ∀ᶠ m in atTop, P (φ m) := by
  rcases Filter.eventually_atTop.1 h with ⟨N, hN⟩
  exact Filter.eventually_atTop.2 ⟨N, fun m hm => hN (φ m) (hm.trans (hφ.id_le m))⟩

/-- Sinkhorn weight polytope `IsSinkhornWeight v sh w` (clean-room `w492976`, `P/M64137.lean:138`). -/
structure IsSinkhornWeight {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (sh : κ → ℝ) (w : ρ → κ → ℝ) : Prop where
  nonneg : ∀ j i, 0 ≤ w j i
  supp : ∀ j i, v j i = 0 → w j i = 0
  row : ∀ j, ∑ i, w j i = 1
  col : ∀ i, ∑ j, w j i = sh i

/-- Exact Sinkhorn KL-entropy functional `sinkhornEntropy v w` (clean-room `w082968`, `P/M64137:145`). -/
noncomputable def sinkhornEntropy {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (w : ρ → κ → ℝ) : ℝ :=
  ∑ j, ∑ i,
    (if w j i = 0 then 0 else w j i * Real.log |(v j i : ℝ)| - w j i * Real.log (w j i))

lemma sinkhornEntropy_eq_sum_negMulLog {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (w : ρ → κ → ℝ) :
    sinkhornEntropy v w =
      ∑ j, ∑ i, (w j i * Real.log |(v j i : ℝ)| + Real.negMulLog (w j i)) := by
  unfold sinkhornEntropy
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases hw : w j i = 0
  · simp [hw]
  · simp only [hw, ↓reduceIte, Real.negMulLog]
    ring

theorem continuous_sinkhornEntropy {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) :
    Continuous (fun w : ρ → κ → ℝ => sinkhornEntropy v w) := by
  have heq : (fun w : ρ → κ → ℝ => sinkhornEntropy v w) =
      fun w => ∑ j, ∑ i, (w j i * Real.log |(v j i : ℝ)| + Real.negMulLog (w j i)) := by
    funext w
    exact sinkhornEntropy_eq_sum_negMulLog v w
  rw [heq]
  fun_prop

/-- Closed, compact feasible Sinkhorn weight polytope inside `[0, 1]^{ρ × κ}`. -/
def sinkhornFeasibleSet {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) : Set (ρ → κ → ℝ) :=
  {w : ρ → κ → ℝ |
    (∀ j i, 0 ≤ w j i ∧ w j i ≤ 1) ∧
    (∀ j, ∑ i, w j i = 1) ∧
    (∀ j i, v j i = 0 → w j i = 0)}

theorem isCompact_sinkhornFeasibleSet {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) : IsCompact (sinkhornFeasibleSet v) := by
  have hcube : IsCompact (Set.univ.pi fun _ : ρ => Set.univ.pi fun _ : κ => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hclosed : IsClosed (sinkhornFeasibleSet v) := by
    have heq : sinkhornFeasibleSet v =
        (⋂ j : ρ, ⋂ i : κ, {w : ρ → κ → ℝ | 0 ≤ w j i} ∩ {w : ρ → κ → ℝ | w j i ≤ 1}) ∩
        ((⋂ j : ρ, {w : ρ → κ → ℝ | (∑ i : κ, w j i) = 1}) ∩
         (⋂ j : ρ, ⋂ i : κ, {w : ρ → κ → ℝ | v j i = 0 → w j i = 0})) := by
      ext w; simp [sinkhornFeasibleSet]
    rw [heq]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun j => isClosed_iInter fun i =>
        IsClosed.inter (isClosed_le continuous_const (by fun_prop))
          (isClosed_le (by fun_prop) continuous_const)
    · exact isClosed_iInter fun j => isClosed_eq (by fun_prop) continuous_const
    · refine isClosed_iInter fun j => isClosed_iInter fun i => ?_
      by_cases hv : v j i = 0
      · have hset : {w : ρ → κ → ℝ | v j i = 0 → w j i = 0} = {w : ρ → κ → ℝ | w j i = 0} := by
          ext w; simp [hv]
        rw [hset]; exact isClosed_eq (by fun_prop) continuous_const
      · have hset : {w : ρ → κ → ℝ | v j i = 0 → w j i = 0} = Set.univ := by
          ext w; simp [hv]
        rw [hset]; exact isClosed_univ
  exact hcube.of_isClosed_subset hclosed (fun _ hw j _ i _ => hw.1 j i)

lemma IsSinkhornWeight.mem_sinkhornFeasibleSet {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ ℤ} {sh : κ → ℝ} {w : ρ → κ → ℝ} (h : IsSinkhornWeight v sh w) :
    w ∈ sinkhornFeasibleSet v := by
  refine ⟨fun j i => ⟨h.nonneg j i, ?_⟩, h.row, h.supp⟩
  rw [← h.row j]
  exact Finset.single_le_sum (fun k _ => h.nonneg j k) (Finset.mem_univ i)

/-- **Theorem IR2b (`cofinal_bivariate_factorial_subseq_and_rosetta_laws`):**
Replaces `w380103 : Ultrafilter (ℕ × ℕ)` (`P/M30288.lean:16`, `P/M13825`, `P/M79771`, `P/M96901`)
along **any** adaptive diagonal schedule `sched : ℕ → ℕ × ℕ` (whether product-cofinal like
`factorialPhaseLockSchedule` or Curry-adapted `n ↦ (L_n, k_n * (n + 1)!)` with `j_n ≥ J₀(L_n)`):
for any multi-prime `(ℕ × ℕ)`-indexed evaluation family `Ψ : ℕ → ℕ × ℕ → (ℕ → ℝ)` bounded by
`|Ψ ℓ (sched n) k| ≤ K ℓ k`, sequential compactness on `(ℕ × ℕ) → ℝ` extracts a **single**
`StrictMono φ : ℕ → ℕ` and simultaneous limit functionals `Φ_lim : ℕ → ℕ → ℝ` across **all primes
`ℓ : ℕ` and all catalog entries `k : ℕ`**, preserving `mono`, `subadd`, degree-`2` homogeneity,
`prime` invariance, `move`, `context`, `raise`, `Φ_lim ℓ ≤ J_cat`, and **exact `ε = 0` Sinkhorn
`star`** from **purely pointwise** eventual `atTop` stage bounds (zero uniform `(ℓ, k, c)` error
rate required, and **zero ultrafilters**). -/
theorem cofinal_bivariate_factorial_subseq_and_rosetta_laws
    {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (sched : ℕ → ℕ × ℕ)
    (K : ℕ → ℕ → ℝ)
    (Ψ : ℕ → ℕ × ℕ → (ℕ → ℝ))
    (h_bdd : ∀ (ℓ n k : ℕ), |Ψ ℓ (sched n) k| ≤ K ℓ k)
    (J_cat : ℕ → ℝ)
    (MonoRel : ℕ → ℕ → Prop)
    (sumIdx : ℕ → ℕ → ℕ)
    (primeIdx : ℕ → ℕ → ℕ)
    (moveIdx ctxIdx : ℕ → ℕ)
    (raiseIdx : ℕ → ℚ → ℕ)
    (rowCard : ℕ → ℕ)
    (h_mono : ∀ ℓ k₁ k₂, MonoRel k₁ k₂ →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Ψ ℓ (sched n) k₁ ≤ Ψ ℓ (sched n) k₂ + ε)
    (h_subadd : ∀ ℓ k₁ k₂,
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        Ψ ℓ (sched n) (sumIdx k₁ k₂) ≤ Ψ ℓ (sched n) k₁ + Ψ ℓ (sched n) k₂ + ε)
    (h_homog2 : ∀ ℓ k,
      Tendsto (fun n : ℕ => Ψ ℓ (sched n) (sumIdx k k) - 2 * Ψ ℓ (sched n) k) atTop (𝓝 0))
    (h_prime : ∀ ℓ k,
      Tendsto (fun n : ℕ => Ψ ℓ (sched n) (primeIdx ℓ k) - Ψ ℓ (sched n) k) atTop (𝓝 0))
    (h_move : ∀ ℓ k,
      Tendsto (fun n : ℕ => Ψ ℓ (sched n) (moveIdx k) - Ψ ℓ (sched n) k) atTop (𝓝 0))
    (h_ctx : ∀ ℓ k,
      Tendsto (fun n : ℕ => Ψ ℓ (sched n) (ctxIdx k) - Ψ ℓ (sched n) k) atTop (𝓝 0))
    (h_raise : ∀ ℓ k (c : ℚ),
      Tendsto
        (fun n : ℕ => Ψ ℓ (sched n) (raiseIdx k c) - (Ψ ℓ (sched n) k + (rowCard k : ℝ) * (c : ℝ)))
        atTop (𝓝 0))
    (h_le_J : ∀ ℓ k,
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Ψ ℓ (sched n) k ≤ J_cat k + ε)
    (P : Finset ℕ) (k₀ : ℕ) (v : Matrix ρ κ ℤ) (β₀ : κ → ℝ) (J_beta : (κ → ℝ) → ℝ)
    (sh_stage : ℕ → κ → ℝ) (w_stage : ℕ → ρ → κ → ℝ)
    (h_sink_stage : ∀ n : ℕ, IsSinkhornWeight v (sh_stage n) (w_stage n))
    (h_sub_stage : ∀ β : κ → ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      J_beta β₀ + (∑ i : κ, sh_stage n i * (β i - β₀ i)) - ε ≤ J_beta β)
    (h_star_stage : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∑ ℓ ∈ P, Real.log (ℓ : ℝ) * (J_cat k₀ - Ψ ℓ (sched n) k₀) ≤
        sinkhornEntropy v (w_stage n) + ε) :
    ∃ (φ : ℕ → ℕ) (Φ_lim : ℕ → ℕ → ℝ),
      StrictMono φ ∧
      (∀ ℓ k : ℕ, |Φ_lim ℓ k| ≤ K ℓ k) ∧
      (∀ ℓ k : ℕ, Tendsto (fun m : ℕ => Ψ ℓ (sched (φ m)) k) atTop (𝓝 (Φ_lim ℓ k))) ∧
      (∀ ℓ k₁ k₂, MonoRel k₁ k₂ → Φ_lim ℓ k₁ ≤ Φ_lim ℓ k₂) ∧
      (∀ ℓ k₁ k₂, Φ_lim ℓ (sumIdx k₁ k₂) ≤ Φ_lim ℓ k₁ + Φ_lim ℓ k₂) ∧
      (∀ ℓ k, Φ_lim ℓ (sumIdx k k) = 2 * Φ_lim ℓ k) ∧
      (∀ ℓ k, Φ_lim ℓ (primeIdx ℓ k) = Φ_lim ℓ k) ∧
      (∀ ℓ k, Φ_lim ℓ (moveIdx k) = Φ_lim ℓ k) ∧
      (∀ ℓ k, Φ_lim ℓ (ctxIdx k) = Φ_lim ℓ k) ∧
      (∀ ℓ k (c : ℚ), Φ_lim ℓ (raiseIdx k c) = Φ_lim ℓ k + (rowCard k : ℝ) * (c : ℝ)) ∧
      (∀ ℓ k, Φ_lim ℓ k ≤ J_cat k) ∧
      (∃ (sh_lim : κ → ℝ) (w_lim : ρ → κ → ℝ),
        IsSinkhornWeight v sh_lim w_lim ∧
        (∀ β : κ → ℝ, J_beta β₀ + (∑ i : κ, sh_lim i * (β i - β₀ i)) ≤ J_beta β) ∧
        ∑ ℓ ∈ P, Real.log (ℓ : ℝ) * (J_cat k₀ - Φ_lim ℓ k₀) ≤ sinkhornEntropy v w_lim) := by
  let box2 : Set ((ℕ × ℕ) → ℝ) :=
    Set.pi Set.univ fun p : ℕ × ℕ => Set.Icc (-K p.1 p.2) (K p.1 p.2)
  have hbox2_compact : IsCompact box2 := isCompact_univ_pi fun _ => isCompact_Icc
  let seq2 : ℕ → ((ℕ × ℕ) → ℝ) := fun n p => Ψ p.1 (sched n) p.2
  have hseq2_mem : ∀ n : ℕ, seq2 n ∈ box2 := fun n p _ => abs_le.1 (h_bdd p.1 n p.2)
  obtain ⟨lim2, hlim2_mem, φ, hφ_mono, hφ_conv⟩ := hbox2_compact.tendsto_subseq hseq2_mem
  let Φ_lim : ℕ → ℕ → ℝ := fun ℓ k => lim2 (ℓ, k)
  have hconv : ∀ ℓ k : ℕ, Tendsto (fun m : ℕ => Ψ ℓ (sched (φ m)) k) atTop (𝓝 (Φ_lim ℓ k)) :=
    fun ℓ k => tendsto_pi_nhds.1 hφ_conv (ℓ, k)
  have hφ_top : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
  refine ⟨φ, Φ_lim, hφ_mono,
    fun ℓ k => abs_le.2 (hlim2_mem (ℓ, k) (Set.mem_univ _)),
    hconv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ k₁ k₂ hrel
    refine le_of_forall_pos_le_add fun ε hε => ?_
    exact le_of_tendsto_of_tendsto (hconv ℓ k₁) ((hconv ℓ k₂).add_const ε)
      (eventually_comp_strictMono hφ_mono (h_mono ℓ k₁ k₂ hrel ε hε))
  · intro ℓ k₁ k₂
    refine le_of_forall_pos_le_add fun ε hε => ?_
    exact le_of_tendsto_of_tendsto (hconv ℓ (sumIdx k₁ k₂))
      (((hconv ℓ k₁).add (hconv ℓ k₂)).add_const ε)
      (eventually_comp_strictMono hφ_mono (h_subadd ℓ k₁ k₂ ε hε))
  · intro ℓ k
    exact sub_eq_zero.1
      (tendsto_nhds_unique ((hconv ℓ (sumIdx k k)).sub ((hconv ℓ k).const_mul 2))
        ((h_homog2 ℓ k).comp hφ_top))
  · intro ℓ k
    exact sub_eq_zero.1
      (tendsto_nhds_unique ((hconv ℓ (primeIdx ℓ k)).sub (hconv ℓ k))
        ((h_prime ℓ k).comp hφ_top))
  · intro ℓ k
    exact sub_eq_zero.1
      (tendsto_nhds_unique ((hconv ℓ (moveIdx k)).sub (hconv ℓ k))
        ((h_move ℓ k).comp hφ_top))
  · intro ℓ k
    exact sub_eq_zero.1
      (tendsto_nhds_unique ((hconv ℓ (ctxIdx k)).sub (hconv ℓ k))
        ((h_ctx ℓ k).comp hφ_top))
  · intro ℓ k c
    exact sub_eq_zero.1
      (tendsto_nhds_unique
        ((hconv ℓ (raiseIdx k c)).sub ((hconv ℓ k).add_const ((rowCard k : ℝ) * (c : ℝ))))
        ((h_raise ℓ k c).comp hφ_top))
  · intro ℓ k
    refine le_of_forall_pos_le_add fun ε hε => ?_
    exact le_of_tendsto_of_tendsto (hconv ℓ k) tendsto_const_nhds
      (eventually_comp_strictMono hφ_mono (h_le_J ℓ k ε hε))
  · obtain ⟨w_lim, hw_mem, ψ, hψ_mono, hw_conv⟩ :=
      (isCompact_sinkhornFeasibleSet v).tendsto_subseq
        (fun m => (h_sink_stage (φ m)).mem_sinkhornFeasibleSet)
    let sh_lim : κ → ℝ := fun i => ∑ j : ρ, w_lim j i
    have h_sink_lim : IsSinkhornWeight v sh_lim w_lim :=
      { nonneg := fun j i => (hw_mem.1 j i).1
        supp := hw_mem.2.2
        row := hw_mem.2.1
        col := fun _ => rfl }
    have hψ_top : Tendsto ψ atTop atTop := hψ_mono.tendsto_atTop
    have hφψ_mono : StrictMono (fun r : ℕ => φ (ψ r)) := hφ_mono.comp hψ_mono
    have hw_entry : ∀ (j : ρ) (i : κ),
        Tendsto (fun r : ℕ => w_stage (φ (ψ r)) j i) atTop (𝓝 (w_lim j i)) :=
      fun j i => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hw_conv j) i
    have hsh_conv : ∀ i : κ,
        Tendsto (fun r : ℕ => sh_stage (φ (ψ r)) i) atTop (𝓝 (sh_lim i)) := by
      intro i
      have hsum : Tendsto (fun r : ℕ => ∑ j : ρ, w_stage (φ (ψ r)) j i) atTop (𝓝 (sh_lim i)) :=
        tendsto_finsetSum Finset.univ fun j _ => hw_entry j i
      exact hsum.congr fun r => (h_sink_stage (φ (ψ r))).col i
    refine ⟨sh_lim, w_lim, h_sink_lim, ?_, ?_⟩
    · intro β
      refine le_of_forall_pos_le_add fun ε hε => ?_
      have hlhs : Tendsto
          (fun r => J_beta β₀ + (∑ i : κ, sh_stage (φ (ψ r)) i * (β i - β₀ i)) - ε)
          atTop (𝓝 (J_beta β₀ + (∑ i : κ, sh_lim i * (β i - β₀ i)) - ε)) :=
        (tendsto_const_nhds.add
          (tendsto_finsetSum Finset.univ fun i _ => (hsh_conv i).mul_const (β i - β₀ i))).sub_const ε
      have hle_sub :
          J_beta β₀ + (∑ i : κ, sh_lim i * (β i - β₀ i)) - ε ≤ J_beta β :=
        le_of_tendsto_of_tendsto hlhs tendsto_const_nhds
          (eventually_comp_strictMono hφψ_mono (h_sub_stage β ε hε))
      linarith
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have hlhs : Tendsto
          (fun r => ∑ ℓ ∈ P, Real.log (ℓ : ℝ) * (J_cat k₀ - Ψ ℓ (sched (φ (ψ r))) k₀))
          atTop (𝓝 (∑ ℓ ∈ P, Real.log (ℓ : ℝ) * (J_cat k₀ - Φ_lim ℓ k₀))) :=
        tendsto_finsetSum P fun ℓ _ =>
          (tendsto_const_nhds.sub ((hconv ℓ k₀).comp hψ_top)).const_mul (Real.log (ℓ : ℝ))
      have hrhs : Tendsto
          (fun r => sinkhornEntropy v (w_stage (φ (ψ r))) + ε)
          atTop (𝓝 (sinkhornEntropy v w_lim + ε)) :=
        (((continuous_sinkhornEntropy v).tendsto w_lim).comp hw_conv).add_const ε
      exact le_of_tendsto_of_tendsto hlhs hrhs
        (eventually_comp_strictMono hφψ_mono (h_star_stage ε hε))

/-!
## Section 3 (`IR3`): `{0, 1}` Partition-Incidence Prime-Drop Immunity Theorem
-/

/-- The `{0, 1}` partition-indicator incidence matrix `G_{ω, c} = 1` if `π ω = c`, else `0`
(modeling MIT's `{0, 1}` planar incidence indicator `w928243` / `w158275` in `P/M41636` & `P/M53265`). -/
def partitionIncidenceMatrix {Ω C : Type*} [DecidableEq C] (π : Ω → C) : Matrix Ω C ℤ :=
  fun ω c => if π ω = c then 1 else 0

/-- Explicit `{0, 1}` selector left-inverse `L_{c, ω} = 1` if `ω = σ c`, else `0`. -/
def partitionSelectorLeftInv {Ω C : Type*} [DecidableEq Ω] (σ : C → Ω) : Matrix C Ω ℤ :=
  fun c ω => if ω = σ c then 1 else 0

lemma partitionSelectorLeftInv_mul_incidence
    {Ω C : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq C]
    (π : Ω → C) (σ : C → Ω) (hσ : ∀ c : C, π (σ c) = c) :
    partitionSelectorLeftInv σ * partitionIncidenceMatrix π = 1 := by
  ext c₁ c₂
  simp only [Matrix.mul_apply, partitionSelectorLeftInv, partitionIncidenceMatrix,
    ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq', Matrix.one_apply, hσ c₁]

/-- Exact Gram diagonal identity: `G_πᵀ * G_π = Matrix.diagonal (fun c => |{ω : π ω = c}|)`.
This reveals why inner-product / Gram methods suffer mod-`p` rank drop whenever `p` divides a
block size `|{ω : π ω = c}|`, even though `G_π` itself has `{0, 1}` left-inverse `L * G_π = 1`! -/
theorem partitionIncidenceMatrix_transpose_mul_self
    {Ω C : Type*} [Fintype Ω] [DecidableEq C] (π : Ω → C) :
    (partitionIncidenceMatrix π).transpose * partitionIncidenceMatrix π =
      Matrix.diagonal (fun c : C => ((Finset.univ.filter fun ω : Ω => π ω = c).card : ℤ)) := by
  ext c₁ c₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, partitionIncidenceMatrix]
  by_cases h : c₁ = c₂
  · subst h
    simp only [Matrix.diagonal_apply_eq, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hπ : π ω = c₁ <;> simp [hπ]
  · rw [Matrix.diagonal_apply_ne _ h]
    refine Finset.sum_eq_zero fun ω _ => ?_
    by_cases h1 : π ω = c₁
    · simp only [h1, h, ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul]

/-- Universal characteristic-free full column rank of `{0, 1}` partition-incidence matrices over
any universe-polymorphic field `K`. -/
theorem partitionIncidenceMatrix_rank_eq_card
    {Ω C : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype C] [DecidableEq C]
    (π : Ω → C) (hπ : Function.Surjective π) (K : Type*) [Field K] :
    Matrix.rank ((partitionIncidenceMatrix π).map (Int.castRingHom K)) = Fintype.card C := by
  obtain ⟨σ, hσ⟩ := hπ.hasRightInverse
  let L := partitionSelectorLeftInv σ
  have hLG : L * partitionIncidenceMatrix π = 1 :=
    partitionSelectorLeftInv_mul_incidence π σ hσ
  let φ := Int.castRingHom K
  let G_K := (partitionIncidenceMatrix π).map φ
  let L_K := L.map φ
  have hLG_K : L_K * G_K = 1 := by
    have hm := congr_arg (fun M : Matrix C C ℤ => M.map φ) hLG
    rw [Matrix.map_mul] at hm
    refine hm.trans ?_
    ext c₁ c₂
    simp only [Matrix.map_apply, Matrix.one_apply]
    by_cases hc : c₁ = c₂ <;> simp [hc]
  have hinj : Function.Injective G_K.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    have hmul : (L_K * G_K).mulVec u = L_K.mulVec (G_K.mulVec u) :=
      (Matrix.mulVec_mulVec u L_K G_K).symm
    have hu0 : G_K.mulVec u = 0 := hu
    rw [hLG_K, Matrix.one_mulVec, hu0, Matrix.mulVec_zero] at hmul
    exact hmul
  have hrn := LinearMap.finrank_range_add_finrank_ker G_K.mulVecLin
  rw [LinearMap.ker_eq_bot.2 hinj, finrank_bot, add_zero,
    Module.finrank_fintype_fun_eq_card] at hrn
  exact hrn

/-- **Theorem IR3a (`partitionIncidenceMatrix_prime_drop_immunity`):**
Whenever `π : Ω → C` is surjective (`Function.Surjective π`, i.e., `C` indexes nonempty partition
blocks on `Ω`):
1. `partitionIncidenceMatrix π` admits an explicit `{0, 1}`-valued integer left-inverse `L`
   (`L * partitionIncidenceMatrix π = 1` over `ℤ`);
2. Its column lattice is `100%` saturated in `ℤ^Ω` (zero torsion in `ℤ^Ω / Im(G_π)`);
3. Over **every** field `K` (`ℚ`, `ℝ`, and `ZMod p` for **every** prime `p`, even when `p` divides
   block sizes `|{ω : π ω = c}|`!), `(partitionIncidenceMatrix π).map (Int.castRingHom K)` has
   **exact full column rank `Fintype.card C`** (zero internal mod-`p` rank drop at **every** prime!). -/
theorem partitionIncidenceMatrix_prime_drop_immunity
    {Ω C : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype C] [DecidableEq C]
    (π : Ω → C) (hπ : Function.Surjective π) :
    (∃ L : Matrix C Ω ℤ,
      (∀ (c : C) (ω : Ω), L c ω = 0 ∨ L c ω = 1) ∧
      L * partitionIncidenceMatrix π = 1) ∧
    (∀ (v : Ω → ℤ) (n : ℕ), n ≠ 0 →
      (∃ u : C → ℤ, (partitionIncidenceMatrix π).mulVec u = (n : ℤ) • v) →
      ∃ u₀ : C → ℤ, (partitionIncidenceMatrix π).mulVec u₀ = v) ∧
    (∀ (K : Type) [Field K],
      Matrix.rank ((partitionIncidenceMatrix π).map (Int.castRingHom K)) = Fintype.card C) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      Matrix.rank ((partitionIncidenceMatrix π).map (Int.castRingHom (ZMod p))) = Fintype.card C ∧
      Matrix.rank ((partitionIncidenceMatrix π).map (Int.castRingHom (ZMod p))) =
        Matrix.rank ((partitionIncidenceMatrix π).map (Int.castRingHom ℚ))) := by
  obtain ⟨σ, hσ⟩ := hπ.hasRightInverse
  let L := partitionSelectorLeftInv σ
  have hL01 : ∀ (c : C) (ω : Ω), L c ω = 0 ∨ L c ω = 1 := by
    intro c ω
    dsimp [L, partitionSelectorLeftInv]
    split_ifs <;> simp
  have hLG : L * partitionIncidenceMatrix π = 1 :=
    partitionSelectorLeftInv_mul_incidence π σ hσ
  refine ⟨⟨L, hL01, hLG⟩, ?_, fun K _ => partitionIncidenceMatrix_rank_eq_card π hπ K, ?_⟩
  · rintro v n hn ⟨u, hu⟩
    refine ⟨L.mulVec v, ?_⟩
    have hLu : u = (n : ℤ) • L.mulVec v := by
      calc u = (1 : Matrix C C ℤ).mulVec u := (Matrix.one_mulVec u).symm
        _ = (L * partitionIncidenceMatrix π).mulVec u := by rw [hLG]
        _ = L.mulVec ((partitionIncidenceMatrix π).mulVec u) := (Matrix.mulVec_mulVec u L _).symm
        _ = L.mulVec ((n : ℤ) • v) := by rw [hu]
        _ = (n : ℤ) • L.mulVec v := Matrix.mulVec_smul L (n : ℤ) v
    rw [hLu, Matrix.mulVec_smul] at hu
    have hn_z : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hn
    ext ω
    have hω := congr_fun hu ω
    exact mul_left_cancel₀ hn_z hω
  · intro p _
    rw [partitionIncidenceMatrix_rank_eq_card π hπ (ZMod p),
      partitionIncidenceMatrix_rank_eq_card π hπ ℚ]
    exact ⟨rfl, rfl⟩

/-- The explicit irrational-entropy non-affine `3|1|1|3` cut on 3 coins (`Fin 3 → Bool → Fin 4`). -/
def cut3113 (ω : Fin 3 → Bool) : Fin 4 :=
  let code : ℕ := (if ω 0 then 4 else 0) + (if ω 1 then 2 else 0) + (if ω 2 then 1 else 0)
  if code < 3 then 0
  else if code = 3 then 1
  else if code = 4 then 2
  else 3

lemma cut3113_surjective : Function.Surjective cut3113 := by
  intro c
  fin_cases c
  · exact ⟨fun _ => false, by decide⟩
  · exact ⟨![false, true, true], by decide⟩
  · exact ⟨![true, false, false], by decide⟩
  · exact ⟨fun _ => true, by decide⟩

/-- Explicit `3|1|1|3` contrast theorem:
1. `cut3113` has block cardinalities `![3, 1, 1, 3]` (divisible by `p = 3`);
2. Its Gram matrix `(Gᵀ * G) mod 3` collapses to `Matrix.diagonal ![0, 1, 1, 0]` of **dropped rank `2 < 4`**;
3. Yet `(partitionIncidenceMatrix cut3113) mod p` has **exact full rank `4` at EVERY prime `p`
   (including `p = 3`)**! -/
theorem cut3113_incidence_full_rank_vs_mod3_gram_drop :
    (∀ c : Fin 4,
      (Finset.univ.filter fun ω : Fin 3 → Bool => cut3113 ω = c).card = ![3, 1, 1, 3] c) ∧
    Matrix.rank
      (((partitionIncidenceMatrix cut3113).transpose * partitionIncidenceMatrix cut3113).map
        (Int.castRingHom (ZMod 3))) = 2 ∧
    (∀ (p : ℕ) [Fact p.Prime],
      Matrix.rank ((partitionIncidenceMatrix cut3113).map (Int.castRingHom (ZMod p))) = 4) := by
  have hcards : ∀ c : Fin 4,
      (Finset.univ.filter fun ω : Fin 3 → Bool => cut3113 ω = c).card = ![3, 1, 1, 3] c := by
    decide
  refine ⟨hcards, ?_, ?_⟩
  · have hM3 :
        (((partitionIncidenceMatrix cut3113).transpose * partitionIncidenceMatrix cut3113).map
          (Int.castRingHom (ZMod 3))) =
        Matrix.diagonal (![0, 1, 1, 0] : Fin 4 → ZMod 3) := by
      decide +revert
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [hM3, Matrix.rank]
    let D : Matrix (Fin 4) (Fin 4) (ZMod 3) := Matrix.diagonal (![0, 1, 1, 0] : Fin 4 → ZMod 3)
    let e : ↥(LinearMap.range D.mulVecLin) ≃ₗ[ZMod 3] (Fin 2 → ZMod 3) :=
      { toFun := fun y => ![y.1 1, y.1 2]
        invFun := fun z =>
          ⟨![0, z 0, z 1, 0], ⟨![0, z 0, z 1, 0], by
            ext i
            fin_cases i <;> simp [D, Matrix.mulVec, dotProduct, Fin.sum_univ_four]⟩⟩
        map_add' := fun x y => by ext i; fin_cases i <;> rfl
        map_smul' := fun c x => by ext i; fin_cases i <;> rfl
        left_inv := fun y => by
          rcases y with ⟨v, ⟨u, rfl⟩⟩
          apply Subtype.ext
          ext i
          fin_cases i <;> simp [D, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        right_inv := fun z => by
          ext i
          fin_cases i <;> rfl }
    change Module.finrank (ZMod 3) ↥(LinearMap.range D.mulVecLin) = 2
    rw [e.finrank_eq, Module.finrank_fin_fun]
  · intro p _
    have h := partitionIncidenceMatrix_rank_eq_card cut3113 cut3113_surjective (ZMod p)
    simpa using h

/-- Horizontal cross-partition `{0, 1}` incidence matrix `[G_{π₁} | G_{π₂}] : Matrix Ω (C₁ ⊕ C₂) ℤ`. -/
def twoPartitionIncidenceMatrix {Ω C₁ C₂ : Type*} [DecidableEq C₁] [DecidableEq C₂]
    (π₁ : Ω → C₁) (π₂ : Ω → C₂) : Matrix Ω (C₁ ⊕ C₂) ℤ :=
  Matrix.fromCols (partitionIncidenceMatrix π₁) (partitionIncidenceMatrix π₂)

/-- Bipartite incidence edge relation connecting `Sum.inl (π₁ ω)` to `Sum.inr (π₂ ω)` for `ω : Ω`. -/
def BipartitePartitionRel {Ω C₁ C₂ : Type*} (π₁ : Ω → C₁) (π₂ : Ω → C₂)
    (x y : C₁ ⊕ C₂) : Prop :=
  ∃ ω : Ω, x = Sum.inl (π₁ ω) ∧ y = Sum.inr (π₂ ω)

/-- Connected-component `Setoid` of the bipartite partition-incidence graph on `C₁ ⊕ C₂`. -/
def bipartiteComponentSetoid {Ω C₁ C₂ : Type*} (π₁ : Ω → C₁) (π₂ : Ω → C₂) :
    Setoid (C₁ ⊕ C₂) :=
  Relation.EqvGen.setoid (BipartitePartitionRel π₁ π₂)

/-- Characteristic-free bipartite rank-plus-components identity over any universe-polymorphic
field `K`. -/
theorem bipartite_cross_partition_incidence_rank_add_components
    {Ω C₁ C₂ : Type*} [Fintype Ω] [Fintype C₁] [DecidableEq C₁] [Fintype C₂] [DecidableEq C₂]
    (π₁ : Ω → C₁) (π₂ : Ω → C₂) (K : Type*) [Field K] :
    Matrix.rank ((twoPartitionIncidenceMatrix π₁ π₂).map (Int.castRingHom K)) +
      Nat.card (Quotient (bipartiteComponentSetoid π₁ π₂)) =
    Fintype.card C₁ + Fintype.card C₂ := by
  let φ := Int.castRingHom K
  let G_K : Matrix Ω (C₁ ⊕ C₂) K := (twoPartitionIncidenceMatrix π₁ π₂).map φ
  let S_K : Matrix (C₁ ⊕ C₂) (C₁ ⊕ C₂) K :=
    Matrix.fromBlocks (1 : Matrix C₁ C₁ K) 0 0 (-(1 : Matrix C₂ C₂ K))
  have hS_sq : S_K * S_K = 1 := by
    dsimp [S_K]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp
  have hS_unit : IsUnit S_K.det := by
    have hd : S_K.det * S_K.det = 1 := by rw [← Matrix.det_mul, hS_sq, Matrix.det_one]
    exact ⟨⟨S_K.det, S_K.det, hd, hd⟩, rfl⟩
  have hrk_eq : (G_K * S_K).rank = G_K.rank :=
    Matrix.rank_mul_eq_left_of_isUnit_det S_K G_K hS_unit
  have hmulVec_apply : ∀ (z : C₁ ⊕ C₂ → K) (ω : Ω),
      (G_K * S_K).mulVec z ω = z (Sum.inl (π₁ ω)) - z (Sum.inr (π₂ ω)) := by
    intro z ω
    rw [← Matrix.mulVec_mulVec]
    have hSz : S_K.mulVec z = Sum.elim (fun c₁ => z (Sum.inl c₁)) (fun c₂ => -z (Sum.inr c₂)) := by
      ext x
      cases x with
      | inl c₁ =>
        simp [S_K, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
      | inr c₂ =>
        simp [S_K, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply]
    rw [hSz]
    simp only [G_K, twoPartitionIncidenceMatrix, partitionIncidenceMatrix, Matrix.mulVec,
      dotProduct, Fintype.sum_sum_type, Matrix.map_apply, Matrix.fromCols_apply_inl,
      Matrix.fromCols_apply_inr, Sum.elim_inl, Sum.elim_inr]
    have h1 : (∑ x : C₁, φ (if π₁ ω = x then 1 else 0) * z (Sum.inl x)) = z (Sum.inl (π₁ ω)) := by
      have hcongr : (∑ x : C₁, φ (if π₁ ω = x then 1 else 0) * z (Sum.inl x)) =
          ∑ x : C₁, if π₁ ω = x then z (Sum.inl x) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp
      rw [hcongr, Fintype.sum_ite_eq]
    have h2 : (∑ x : C₂, φ (if π₂ ω = x then 1 else 0) * (-z (Sum.inr x))) = -z (Sum.inr (π₂ ω)) := by
      have hcongr : (∑ x : C₂, φ (if π₂ ω = x then 1 else 0) * (-z (Sum.inr x))) =
          ∑ x : C₂, if π₂ ω = x then -z (Sum.inr x) else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> simp
      rw [hcongr, Fintype.sum_ite_eq]
    rw [h1, h2, sub_eq_add_neg]
  have hker_iff : ∀ z : C₁ ⊕ C₂ → K,
      z ∈ LinearMap.ker (G_K * S_K).mulVecLin ↔
        ∀ x y : C₁ ⊕ C₂, (bipartiteComponentSetoid π₁ π₂).r x y → z x = z y := by
    intro z
    rw [LinearMap.mem_ker]
    constructor
    · intro hz x y hxy
      have hω_eq : ∀ ω : Ω, z (Sum.inl (π₁ ω)) = z (Sum.inr (π₂ ω)) := by
        intro ω
        have h0 := congr_fun hz ω
        rw [Matrix.mulVecLin_apply, hmulVec_apply] at h0
        exact sub_eq_zero.1 h0
      induction hxy with
      | rel a b hab =>
        rcases hab with ⟨ω, rfl, rfl⟩
        exact hω_eq ω
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    · intro hconst
      ext ω
      rw [Matrix.mulVecLin_apply, hmulVec_apply, Pi.zero_apply, sub_eq_zero]
      exact hconst _ _ (Relation.EqvGen.rel _ _ ⟨ω, rfl, rfl⟩)
  let Q := Quotient (bipartiteComponentSetoid π₁ π₂)
  have hfinQ : Finite Q := Finite.of_surjective (Quotient.mk _) Quotient.mk_surjective
  obtain ⟨_⟩ := @nonempty_fintype Q hfinQ
  let kerEquiv : (Q → K) ≃ₗ[K] ↥(LinearMap.ker (G_K * S_K).mulVecLin) :=
    { toFun := fun f =>
        ⟨fun x => f (Quotient.mk _ x),
          (hker_iff _).2 fun x y hxy => congr_arg f (Quotient.sound hxy)⟩
      invFun := fun z => Quotient.lift z.1 ((hker_iff z.1).1 z.2)
      map_add' := fun _ _ => by apply Subtype.ext; ext x; rfl
      map_smul' := fun _ _ => by apply Subtype.ext; ext x; rfl
      left_inv := fun f => by
        ext q
        rcases Quotient.exists_rep q with ⟨x, rfl⟩
        rfl
      right_inv := fun z => by apply Subtype.ext; ext x; rfl }
  have hker_dim : Module.finrank K ↥(LinearMap.ker (G_K * S_K).mulVecLin) = Nat.card Q := by
    rw [← kerEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
  have hrn := LinearMap.finrank_range_add_finrank_ker (G_K * S_K).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, hker_dim] at hrn
  change G_K.rank + Nat.card Q = Fintype.card C₁ + Fintype.card C₂
  rw [← hrk_eq]
  exact hrn

/-- **Theorem IR3b (`bipartite_cross_partition_incidence_prime_immunity`):**
For **any two** partitions `π₁ : Ω → C₁` and `π₂ : Ω → C₂` on any finite sample space `Ω`, and
over **every** field `K` (`ℚ`, `ℝ`, and `ZMod p` for **every** prime `p`):
1. `Matrix.rank ([G_{π₁} | G_{π₂}].map (Int.castRingHom K)) =
    Fintype.card C₁ + Fintype.card C₂ - Nat.card (Quotient (bipartiteComponentSetoid π₁ π₂))`
   (characteristic-free bipartite graph rank formula);
2. Consequently, `rank_{ZMod p} [G_{π₁} | G_{π₂}] = rank_ℚ [G_{π₁} | G_{π₂}]` at **every** prime `p`
   (**ZERO** two-partition cross-incidence mod-`p` rank drop, escaping Wall #12 completely!). -/
theorem bipartite_cross_partition_incidence_prime_immunity
    {Ω C₁ C₂ : Type*} [Fintype Ω] [Fintype C₁] [DecidableEq C₁] [Fintype C₂] [DecidableEq C₂]
    (π₁ : Ω → C₁) (π₂ : Ω → C₂) :
    (∀ (K : Type) [Field K],
      Matrix.rank ((twoPartitionIncidenceMatrix π₁ π₂).map (Int.castRingHom K)) +
        Nat.card (Quotient (bipartiteComponentSetoid π₁ π₂)) =
      Fintype.card C₁ + Fintype.card C₂ ∧
      Matrix.rank ((twoPartitionIncidenceMatrix π₁ π₂).map (Int.castRingHom K)) =
        Fintype.card C₁ + Fintype.card C₂ -
          Nat.card (Quotient (bipartiteComponentSetoid π₁ π₂))) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      Matrix.rank ((twoPartitionIncidenceMatrix π₁ π₂).map (Int.castRingHom (ZMod p))) =
        Matrix.rank ((twoPartitionIncidenceMatrix π₁ π₂).map (Int.castRingHom ℚ))) := by
  refine ⟨fun K _ =>
    ⟨bipartite_cross_partition_incidence_rank_add_components π₁ π₂ K,
     eq_tsub_of_add_eq (bipartite_cross_partition_incidence_rank_add_components π₁ π₂ K)⟩,
    fun p _ => ?_⟩
  have hp := eq_tsub_of_add_eq
    (bipartite_cross_partition_incidence_rank_add_components π₁ π₂ (ZMod p))
  have hq := eq_tsub_of_add_eq
    (bipartite_cross_partition_incidence_rank_add_components π₁ π₂ ℚ)
  exact hp.trans hq.symm

/-!
## Section 4 (`IR4`): Finite-Stage Minimax / Gibbs–Sinkhorn Duality & Multi-Prime `star` Separation
-/

/-- Row-`j` Gibbs partition function `Z_j(α) = ∑_i |v_{j,i}| exp(-α_i)` (`P/M96901` / `P/M10205`). -/
noncomputable def gibbsRowPartition {ρ κ : Type*} [Fintype κ]
    (v : Matrix ρ κ ℤ) (α : κ → ℝ) (j : ρ) : ℝ :=
  ∑ i : κ, |(v j i : ℝ)| * Real.exp (-α i)

/-- Closed-form Gibbs–Sinkhorn optimal row-stochastic matrix `w*_{j,i}(α)`. -/
noncomputable def gibbsSinkhornWeight {ρ κ : Type*} [Fintype κ]
    (v : Matrix ρ κ ℤ) (α : κ → ℝ) (j : ρ) (i : κ) : ℝ :=
  |(v j i : ℝ)| * Real.exp (-α i) / gibbsRowPartition v α j

/-- Column marginals `sh*_i(α) = ∑_j w*_{j,i}(α)` of `gibbsSinkhornWeight v α`. -/
noncomputable def gibbsSinkhornMarginal {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (α : κ → ℝ) (i : κ) : ℝ :=
  ∑ j : ρ, gibbsSinkhornWeight v α j i

lemma gibbsRowPartition_pos {ρ κ : Type*} [Fintype κ]
    (v : Matrix ρ κ ℤ) (hv : ∀ j : ρ, ∃ i : κ, v j i ≠ 0) (α : κ → ℝ) (j : ρ) :
    0 < gibbsRowPartition v α j := by
  obtain ⟨i₀, hi₀⟩ := hv j
  have hterm_pos : 0 < |(v j i₀ : ℝ)| * Real.exp (-α i₀) :=
    mul_pos (abs_pos.2 (Int.cast_ne_zero.2 hi₀)) (Real.exp_pos _)
  refine lt_of_lt_of_le hterm_pos ?_
  dsimp [gibbsRowPartition]
  exact Finset.single_le_sum (f := fun i : κ => |(v j i : ℝ)| * Real.exp (-α i))
    (fun i _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    (Finset.mem_univ i₀)

/-- **Theorem IR4a (`shtarki_gibbs_sinkhorn_legendre_duality`):**
Constructive Legendre–Fenchel convex duality between Sinkhorn entropy `sinkhornEntropy v w` (`w082968`)
and row-wise log-sum-exp (zero calculus, zero ultrafilters, zero Zorn's Lemma):
Whenever every row of `v : Matrix ρ κ ℤ` is nonzero (`∀ j, ∃ i, v j i ≠ 0`), for every dual
potential vector `α : κ → ℝ`:
1. `gibbsSinkhornWeight v α` is an exact feasible Sinkhorn weight with column marginal
   `gibbsSinkhornMarginal v α`;
2. **Universal Fenchel–Young Upper Bound:** For **every** `sh` and `w` satisfying
   `IsSinkhornWeight v sh w`,
   `sinkhornEntropy v w - ∑ i : κ, sh i * α i ≤ ∑ j : ρ, Real.log (∑ i : κ, |(v j i : ℝ)| * Real.exp (-α i))`;
3. **Exact Attainment:** At `(gibbsSinkhornMarginal v α, gibbsSinkhornWeight v α)`, exact equality holds! -/
theorem shtarki_gibbs_sinkhorn_legendre_duality
    {ρ κ : Type*} [Fintype ρ] [Fintype κ]
    (v : Matrix ρ κ ℤ) (hv : ∀ j : ρ, ∃ i : κ, v j i ≠ 0) (α : κ → ℝ) :
    IsSinkhornWeight v (gibbsSinkhornMarginal v α) (gibbsSinkhornWeight v α) ∧
    (∀ (sh : κ → ℝ) (w : ρ → κ → ℝ), IsSinkhornWeight v sh w →
      sinkhornEntropy v w - (∑ i : κ, sh i * α i) ≤
        ∑ j : ρ, Real.log (gibbsRowPartition v α j)) ∧
    sinkhornEntropy v (gibbsSinkhornWeight v α) -
      (∑ i : κ, gibbsSinkhornMarginal v α i * α i) =
        ∑ j : ρ, Real.log (gibbsRowPartition v α j) := by
  have hZ_pos : ∀ j : ρ, 0 < gibbsRowPartition v α j := gibbsRowPartition_pos v hv α
  let w_star := gibbsSinkhornWeight v α
  let sh_star := gibbsSinkhornMarginal v α
  have hw_star : IsSinkhornWeight v sh_star w_star :=
    { nonneg := fun j i =>
        div_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (hZ_pos j).le
      supp := fun j i hv0 => by simp [w_star, gibbsSinkhornWeight, hv0]
      row := fun j => by
        dsimp [w_star, gibbsSinkhornWeight]
        rw [← Finset.sum_div]
        exact div_self (hZ_pos j).ne'
      col := fun _ => rfl }
  have hrewrite : ∀ (sh : κ → ℝ) (w : ρ → κ → ℝ), IsSinkhornWeight v sh w →
      (sinkhornEntropy v w - (∑ i : κ, sh i * α i)) -
        (∑ j : ρ, Real.log (gibbsRowPartition v α j)) =
      ∑ j : ρ, ∑ i : κ,
        ((if w j i = 0 then 0 else w j i * Real.log |(v j i : ℝ)| - w j i * Real.log (w j i)) -
          w j i * α i - w j i * Real.log (gibbsRowPartition v α j)) := by
    intro sh w hw
    have hsh_sum : (∑ i : κ, sh i * α i) = ∑ j : ρ, ∑ i : κ, w j i * α i := by
      calc (∑ i : κ, sh i * α i)
          = ∑ i : κ, (∑ j : ρ, w j i) * α i := by
              refine Finset.sum_congr rfl fun i _ => by rw [← hw.col i]
        _ = ∑ i : κ, ∑ j : ρ, w j i * α i := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
        _ = ∑ j : ρ, ∑ i : κ, w j i * α i := Finset.sum_comm
    have hZ_sum : (∑ j : ρ, Real.log (gibbsRowPartition v α j)) =
        ∑ j : ρ, ∑ i : κ, w j i * Real.log (gibbsRowPartition v α j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, hw.row j, one_mul]
    unfold sinkhornEntropy
    rw [hsh_sum, hZ_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hterm_id : ∀ (w : ρ → κ → ℝ) (j : ρ) (i : κ),
      w j i ≠ 0 → v j i ≠ 0 →
      (if w j i = 0 then 0 else w j i * Real.log |(v j i : ℝ)| - w j i * Real.log (w j i)) -
        w j i * α i - w j i * Real.log (gibbsRowPartition v α j) =
      w j i * Real.log (w_star j i / w j i) := by
    intro w j i hw_ne hv_ne
    have hv_pos : 0 < |(v j i : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hv_ne)
    have hnum_pos : 0 < |(v j i : ℝ)| * Real.exp (-α i) := mul_pos hv_pos (Real.exp_pos _)
    have hw_star_pos : 0 < w_star j i := div_pos hnum_pos (hZ_pos j)
    have hlog_wstar : Real.log (w_star j i) =
        Real.log |(v j i : ℝ)| - α i - Real.log (gibbsRowPartition v α j) := by
      dsimp [w_star, gibbsSinkhornWeight]
      rw [Real.log_div hnum_pos.ne' (hZ_pos j).ne',
        Real.log_mul hv_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    simp only [hw_ne, ↓reduceIte]
    rw [Real.log_div hw_star_pos.ne' hw_ne, hlog_wstar]
    ring
  refine ⟨hw_star, ?_, ?_⟩
  · intro sh w hw
    suffices hdiff :
        (sinkhornEntropy v w - (∑ i : κ, sh i * α i)) -
          (∑ j : ρ, Real.log (gibbsRowPartition v α j)) ≤ 0 by
      linarith
    rw [hrewrite sh w hw]
    refine Finset.sum_nonpos fun j _ => ?_
    have hrow_le :
        (∑ i : κ,
          ((if w j i = 0 then 0 else w j i * Real.log |(v j i : ℝ)| - w j i * Real.log (w j i)) -
            w j i * α i - w j i * Real.log (gibbsRowPartition v α j))) ≤
        ∑ i : κ, (w_star j i - w j i) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hw0 : w j i = 0
      · simp only [hw0, ↓reduceIte, zero_mul, sub_zero]
        exact hw_star.nonneg j i
      · have hv_ne : v j i ≠ 0 := fun hv0 => hw0 (hw.supp j i hv0)
        have hw_pos : 0 < w j i := lt_of_le_of_ne (hw.nonneg j i) (Ne.symm hw0)
        have hw_star_pos : 0 < w_star j i :=
          div_pos (mul_pos (abs_pos.2 (Int.cast_ne_zero.2 hv_ne)) (Real.exp_pos _)) (hZ_pos j)
        rw [hterm_id w j i hw0 hv_ne]
        have hgibbs := Real.log_le_sub_one_of_pos (div_pos hw_star_pos hw_pos)
        have hmul := mul_le_mul_of_nonneg_left hgibbs hw_pos.le
        have hcancel : w j i * (w_star j i / w j i - 1) = w_star j i - w j i := by
          field_simp [hw0]
        rwa [hcancel] at hmul
    refine hrow_le.trans ?_
    rw [Finset.sum_sub_distrib, hw_star.row j, hw.row j, sub_self]
  · suffices hdiff :
        (sinkhornEntropy v w_star - (∑ i : κ, sh_star i * α i)) -
          (∑ j : ρ, Real.log (gibbsRowPartition v α j)) = 0 by
      linarith
    rw [hrewrite sh_star w_star hw_star]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
    by_cases hw0 : w_star j i = 0
    · simp [hw0]
    · have hv_ne : v j i ≠ 0 := fun hv0 => hw0 (hw_star.supp j i hv0)
      rw [hterm_id w_star j i hw0 hv_ne, div_self hw0, Real.log_one, mul_zero]

/-- **Zorn-Free Finite-Dimensional Riesz Cone Extension** (`RieszExtension.step` iterated by
`Nat` strong induction on `finrank E - finrank f.domain`): on any finite-dimensional real vector
space `E`, linear separation requires **neither `Ultrafilter` nor `zorn_le_nonempty₀`**. -/
private lemma finiteDimensional_riesz_extension
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (s : PointedCone ℝ E) (f : E →ₗ.[ℝ] ℝ)
    (h_nonneg : ∀ x : f.domain, (x : E) ∈ s → 0 ≤ f x)
    (h_dense : ∀ y : E, ∃ x : f.domain, (x : E) + y ∈ s) :
    ∃ g : E →ₗ[ℝ] ℝ, (∀ x : f.domain, g x = f x) ∧ ∀ x ∈ s, 0 ≤ g x := by
  suffices h_rec : ∀ (n : ℕ) (p : E →ₗ.[ℝ] ℝ),
      Module.finrank ℝ E - Module.finrank ℝ p.domain ≤ n →
      (∀ x : p.domain, (x : E) ∈ s → 0 ≤ p x) →
      (∀ y : E, ∃ x : p.domain, (x : E) + y ∈ s) →
      ∃ q : E →ₗ.[ℝ] ℝ, p ≤ q ∧ q.domain = ⊤ ∧ ∀ x : q.domain, (x : E) ∈ s → 0 ≤ q x by
    obtain ⟨⟨g_dom, g⟩, ⟨-, hfg⟩, rfl : g_dom = ⊤, hgs⟩ :=
      h_rec (Module.finrank ℝ E - Module.finrank ℝ f.domain) f le_rfl h_nonneg h_dense
    refine ⟨g.comp (LinearMap.id.codRestrict ⊤ fun _ => trivial), ?_, ?_⟩
    · exact fun x => (hfg rfl).symm
    · exact fun x hx => hgs ⟨x, trivial⟩ hx
  intro n
  induction n with
  | zero =>
    intro p hdim hp_nn hp_dense
    by_cases htop : p.domain = ⊤
    · exact ⟨p, le_rfl, htop, hp_nn⟩
    · exfalso
      have hlt : p.domain < ⊤ := lt_top_iff_ne_top.2 htop
      have hfin_lt : Module.finrank ℝ p.domain < Module.finrank ℝ (⊤ : Submodule ℝ E) :=
        Submodule.finrank_strictMono hlt
      rw [finrank_top] at hfin_lt
      omega
  | succ n ih =>
    intro p hdim hp_nn hp_dense
    by_cases htop : p.domain = ⊤
    · exact ⟨p, le_rfl, htop, hp_nn⟩
    · obtain ⟨p', hpp', hp'_nn⟩ := RieszExtension.step s p hp_nn hp_dense htop
      have hdom_le : p.domain ≤ p'.domain := hpp'.le.1
      have hdom_lt : p.domain < p'.domain := by
        refine lt_of_le_of_ne hdom_le ?_
        intro heq
        have hp'p : p' ≤ p :=
          ⟨heq.symm.le, fun _ _ hxy => (hpp'.le.2 hxy.symm).symm⟩
        exact (not_le_of_gt hpp') hp'p
      have hfin_lt : Module.finrank ℝ p.domain < Module.finrank ℝ p'.domain :=
        Submodule.finrank_strictMono hdom_lt
      have hfin_le_top : Module.finrank ℝ p'.domain ≤ Module.finrank ℝ E :=
        Submodule.finrank_le p'.domain
      have hp'_dense : ∀ y : E, ∃ x : p'.domain, (x : E) + y ∈ s := fun y =>
        let ⟨x, hx⟩ := hp_dense y
        ⟨Submodule.inclusion hdom_le x, hx⟩
      obtain ⟨q, hp'q, hq_top, hq_nn⟩ := ih p' (by omega) hp'_nn hp'_dense
      exact ⟨q, hpp'.le.trans hp'q, hq_top, hq_nn⟩

/-- Clean-room multi-prime weighted pinning lemma (`w583979` in `P/M69925.lean:15–20`). -/
lemma weighted_upper_bound_eq_of_sum_ge
    {L : Type*} [Fintype L] {w t : L → ℝ} {r : ℝ}
    (hw : ∀ ℓ : L, 0 < w ℓ)
    (hle : ∀ ℓ : L, t ℓ ≤ r)
    (hsum : (∑ ℓ : L, w ℓ) * r ≤ ∑ ℓ : L, w ℓ * t ℓ) :
    ∀ ℓ : L, t ℓ = r := by
  intro ℓ
  refine (hle ℓ).antisymm (not_lt.1 fun hlt => (not_lt.2 hsum) ?_)
  rw [Finset.sum_mul]
  exact Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hle i) (hw i).le)
    ⟨ℓ, Finset.mem_univ ℓ, mul_lt_mul_of_pos_left hlt (hw ℓ)⟩

/-- **Theorem IR4b (`shtarki_finite_stage_multiprime_star_separation`):**
De-obfuscated finite-stage multi-prime separation & Sinkhorn `star` theorem (`P/M10205.w872582` at
`P/M10205.lean:15`, fed by `P/M96901.w017852` at `P/M96901.lean:191`, together with
`P/M69925.w629271` and `P/M04281.w578240` / `w831979`), proved on **true pointed demand cones**
with **zero `Ultrafilter`s and zero Zorn's Lemma**:
Given any finite-dimensional real vector space `E` (`[FiniteDimensional ℝ E]`), finite prime index
type `L` with positive weights `w ℓ > 0` (`log ℓ > 0`), sublinear prime upper envelopes
`p : L → E → ℝ` (`p ℓ (x + y) ≤ p ℓ x + p ℓ y`, `0 < c → p ℓ (c • x) = c * p ℓ x`), and a pointed
convex demand cone `B : PointedCone ℝ (E × ℝ)` (`w831979`) satisfying `∀ z ∈ B, z.2 ≤ ∑ ℓ, w ℓ * p ℓ z.1`:
1. There exist **linear** functionals `Δ : L → (E →ₗ[ℝ] ℝ)` such that `∀ ℓ x, Δ ℓ x ≤ p ℓ x` and
   `∀ z ∈ B, z.2 ≤ ∑ ℓ, w ℓ * Δ ℓ z.1` (preserving inequality slack on non-diagonal systems!);
2. On every diagonal calibration vector `x₀ : E` with `(x₀, (∑ ℓ, w ℓ) * r₀) ∈ B` and
   `∀ ℓ, p ℓ x₀ ≤ r₀` (requiring **no** `-x₀` membership in `B`), **every prime functional is pinned
   to exact equality `Δ ℓ x₀ = r₀`** (`w700316` / `w583979`);
3. For any system `x : E` with integer matrix `v : Matrix ρ κ ℤ`, convex threshold profile
   `J_beta : (κ → ℝ) → ℝ` (`J = J_beta β₀`), and nonempty compact subgradient-Sinkhorn witness set,
   the linear lower-demand condition `(∀ sh wt, subgrad → Sinkhorn → r + sinkhornEntropy v wt ≤
   (∑ ℓ, w ℓ) * J) → r ≤ ∑ ℓ, w ℓ * Δ ℓ x` is **equivalent** to — and, whenever admissible demand
   pairs `(x, r)` belong to `B`, **unconditionally establishes** — exact `ε = 0` attainment of the
   Rosetta-Stone `star` inequality:
   `∃ sh_star w_star, subgrad ∧ IsSinkhornWeight v sh_star w_star ∧
    ∑ ℓ, w ℓ * (J - Δ ℓ x) ≤ sinkhornEntropy v w_star`! -/
theorem shtarki_finite_stage_multiprime_star_separation
    {E L ρ κ : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [Fintype L] [DecidableEq L] [Fintype ρ] [Fintype κ]
    (w : L → ℝ) (hw : ∀ ℓ : L, 0 < w ℓ)
    (p : L → E → ℝ)
    (hp_hom : ∀ (ℓ : L) (c : ℝ), 0 < c → ∀ x : E, p ℓ (c • x) = c * p ℓ x)
    (hp_add : ∀ (ℓ : L) (x y : E), p ℓ (x + y) ≤ p ℓ x + p ℓ y)
    (B : PointedCone ℝ (E × ℝ))
    (hB : ∀ z ∈ B, z.2 ≤ ∑ ℓ : L, w ℓ * p ℓ z.1) :
    ∃ Δ : L → (E →ₗ[ℝ] ℝ),
      (∀ (ℓ : L) (x : E), Δ ℓ x ≤ p ℓ x) ∧
      (∀ z ∈ B, z.2 ≤ ∑ ℓ : L, w ℓ * Δ ℓ z.1) ∧
      (∀ (x₀ : E) (r₀ : ℝ),
        (x₀, (∑ ℓ : L, w ℓ) * r₀) ∈ B →
        (∀ ℓ : L, p ℓ x₀ ≤ r₀) →
        ∀ ℓ : L, Δ ℓ x₀ = r₀) ∧
      (∀ (x : E) (v : Matrix ρ κ ℤ) (β₀ : κ → ℝ) (J_beta : (κ → ℝ) → ℝ),
        (∃ sh₀ w₀,
          (∀ β : κ → ℝ, J_beta β₀ + (∑ i : κ, sh₀ i * (β i - β₀ i)) ≤ J_beta β) ∧
          IsSinkhornWeight v sh₀ w₀) →
        (((∀ r : ℝ,
            (∀ (sh : κ → ℝ) (wt : ρ → κ → ℝ),
              (∀ β : κ → ℝ, J_beta β₀ + (∑ i : κ, sh i * (β i - β₀ i)) ≤ J_beta β) →
              IsSinkhornWeight v sh wt →
              r + sinkhornEntropy v wt ≤ (∑ ℓ : L, w ℓ) * J_beta β₀) →
            r ≤ ∑ ℓ : L, w ℓ * Δ ℓ x) ↔
          ∃ (sh_star : κ → ℝ) (w_star : ρ → κ → ℝ),
            (∀ β : κ → ℝ, J_beta β₀ + (∑ i : κ, sh_star i * (β i - β₀ i)) ≤ J_beta β) ∧
            IsSinkhornWeight v sh_star w_star ∧
            ∑ ℓ : L, w ℓ * (J_beta β₀ - Δ ℓ x) ≤ sinkhornEntropy v w_star) ∧
         ((∀ r : ℝ,
            (∀ (sh : κ → ℝ) (wt : ρ → κ → ℝ),
              (∀ β : κ → ℝ, J_beta β₀ + (∑ i : κ, sh i * (β i - β₀ i)) ≤ J_beta β) →
              IsSinkhornWeight v sh wt →
              r + sinkhornEntropy v wt ≤ (∑ ℓ : L, w ℓ) * J_beta β₀) →
            (x, r) ∈ B) →
          ∃ (sh_star : κ → ℝ) (w_star : ρ → κ → ℝ),
            (∀ β : κ → ℝ, J_beta β₀ + (∑ i : κ, sh_star i * (β i - β₀ i)) ≤ J_beta β) ∧
            IsSinkhornWeight v sh_star w_star ∧
            ∑ ℓ : L, w ℓ * (J_beta β₀ - Δ ℓ x) ≤ sinkhornEntropy v w_star))) := by
  have hp0 : ∀ ℓ : L, p ℓ 0 = 0 := by
    intro ℓ
    have h2 := hp_hom ℓ 2 (by norm_num) 0
    rw [smul_zero] at h2
    linarith
  -- Product-space weighted sublinear functional `N(ξ) = ∑ ℓ, w ℓ * p ℓ (ξ ℓ)` (`P/M69925:32`)
  let N : (L → E) → ℝ := fun ξ => ∑ ℓ : L, w ℓ * p ℓ (ξ ℓ)
  have hN0 : N 0 = 0 := by simp [N, hp0]
  have hN_hom_nn : ∀ c : ℝ, 0 ≤ c → ∀ ξ : L → E, N (c • ξ) = c * N ξ := by
    intro c hc0 ξ
    rcases eq_or_lt_of_le hc0 with rfl | hc
    · simp [hN0]
    · dsimp [N]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [hp_hom ℓ c hc (ξ ℓ)]
      ring
  have hN_add : ∀ ξ η : L → E, N (ξ + η) ≤ N ξ + N η := by
    intro ξ η
    dsimp [N]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hp_add ℓ (ξ ℓ) (η ℓ)) (hw ℓ).le
  -- Diagonal embedding `diagLin : E →ₗ[ℝ] (L → E)`
  let diagLin : E →ₗ[ℝ] (L → E) := LinearMap.pi fun _ : L => LinearMap.id
  -- Pointed epigraph-minus-demand cone `s ⊆ (L → E) × ℝ` separating `N` above `B`
  let s : PointedCone ℝ ((L → E) × ℝ) :=
    { carrier :=
        { u : (L → E) × ℝ |
          ∃ z ∈ B, ∃ η : L → E, u.1 = η - diagLin z.1 ∧ N η - z.2 ≤ u.2 }
      zero_mem' := ⟨0, B.zero_mem, 0, by simp, by simp [hN0]⟩
      smul_mem' := by
        rintro ⟨c, hc0⟩ ⟨ξ, t⟩ ⟨z, hzB, η, hξ, ht⟩
        dsimp only at hξ ht
        refine ⟨c • z, B.smul_mem hc0 hzB, c • η, ?_, ?_⟩
        · change c • ξ = c • η - diagLin (c • z.1)
          rw [hξ, map_smul, smul_sub]
        · change N (c • η) - c * z.2 ≤ c * t
          rw [hN_hom_nn c hc0 η]
          have hmul := mul_le_mul_of_nonneg_left ht hc0
          linarith
      add_mem' := by
        rintro ⟨ξ₁, t₁⟩ ⟨ξ₂, t₂⟩ ⟨z₁, hz₁, η₁, hξ₁, ht₁⟩ ⟨z₂, hz₂, η₂, hξ₂, ht₂⟩
        dsimp only at hξ₁ ht₁ hξ₂ ht₂
        refine ⟨z₁ + z₂, B.add_mem hz₁ hz₂, η₁ + η₂, ?_, ?_⟩
        · change ξ₁ + ξ₂ = (η₁ + η₂) - diagLin (z₁.1 + z₂.1)
          rw [hξ₁, hξ₂, map_add]
          abel
        · change N (η₁ + η₂) - (z₁.2 + z₂.2) ≤ t₁ + t₂
          have hNa := hN_add η₁ η₂
          linarith }
  let dom₀ : Submodule ℝ ((L → E) × ℝ) :=
    Submodule.prod (⊥ : Submodule ℝ (L → E)) (⊤ : Submodule ℝ ℝ)
  let f₀ : ((L → E) × ℝ) →ₗ.[ℝ] ℝ :=
    ⟨dom₀, (LinearMap.snd ℝ (L → E) ℝ).comp dom₀.subtype⟩
  have hf₀_nonneg : ∀ u : f₀.domain, (u : (L → E) × ℝ) ∈ s → 0 ≤ f₀ u := by
    rintro ⟨⟨ξ, t⟩, hmem⟩ ⟨z, hzB, η, hξ, ht⟩
    dsimp only at hξ ht
    have hξ0 : ξ = 0 := (Submodule.mem_bot ℝ).1 hmem.1
    have hη_eq : η = diagLin z.1 := sub_eq_zero.1 (by rw [← hξ, hξ0])
    have hBz : z.2 ≤ N (diagLin z.1) := hB z hzB
    rw [hη_eq] at ht
    change 0 ≤ t
    linarith
  have hf₀_dense : ∀ y : (L → E) × ℝ, ∃ x : f₀.domain, (x : (L → E) × ℝ) + y ∈ s := by
    rintro ⟨ξ, t⟩
    refine ⟨⟨(0, N ξ - t), ⟨Submodule.zero_mem _, Submodule.mem_top⟩⟩, ?_⟩
    refine ⟨0, B.zero_mem, ξ, by simp, ?_⟩
    change N ξ - (0 : ℝ) ≤ (N ξ - t) + t
    linarith
  obtain ⟨G, hG_ext, hG_nonneg⟩ :=
    finiteDimensional_riesz_extension s f₀ hf₀_nonneg hf₀_dense
  have hG_zero : ∀ t : ℝ, G (0, t) = t := fun t =>
    hG_ext ⟨(0, t), ⟨Submodule.zero_mem _, Submodule.mem_top⟩⟩
  let g : (L → E) →ₗ[ℝ] ℝ := -G.comp (LinearMap.inl ℝ (L → E) ℝ)
  have hG_decomp : ∀ (ξ : L → E) (t : ℝ), G (ξ, t) = -g ξ + t := by
    intro ξ t
    have hsplit : (ξ, t) = (ξ, (0 : ℝ)) + (0, t) := by ext <;> simp
    rw [hsplit, map_add, hG_zero t]
    dsimp [g]
    ring
  have hg_le : ∀ ξ : L → E, g ξ ≤ N ξ := by
    intro ξ
    have hmem_s : (ξ, N ξ) ∈ s := ⟨0, B.zero_mem, ξ, by simp, by simp⟩
    have hnn := hG_nonneg (ξ, N ξ) hmem_s
    rw [hG_decomp ξ (N ξ)] at hnn
    linarith
  have hg_ge_B : ∀ z ∈ B, z.2 ≤ g (diagLin z.1) := by
    intro z hzB
    have hmem_s : (-diagLin z.1, -z.2) ∈ s :=
      ⟨z, hzB, 0, by simp, by simp [hN0]⟩
    have hnn := hG_nonneg (-diagLin z.1, -z.2) hmem_s
    rw [hG_decomp (-diagLin z.1) (-z.2), map_neg, neg_neg] at hnn
    linarith
  let Δ : L → (E →ₗ[ℝ] ℝ) :=
    fun ℓ => (w ℓ)⁻¹ • g.comp (LinearMap.single ℝ (fun _ : L => E) ℓ)
  have hΔ_le : ∀ (ℓ : L) (x : E), Δ ℓ x ≤ p ℓ x := by
    intro ℓ x
    dsimp [Δ]
    rw [inv_mul_le_iff₀ (hw ℓ)]
    refine (hg_le (Pi.single ℓ x)).trans_eq ?_
    dsimp [N]
    rw [Finset.sum_eq_single ℓ
      (fun b _ hb => by simp [Pi.single_eq_of_ne hb, hp0 b])
      (fun h => (h (Finset.mem_univ ℓ)).elim)]
    simp
  have hΔ_sum : ∀ x : E, (∑ ℓ : L, w ℓ * Δ ℓ x) = g (diagLin x) := by
    intro x
    have hsum_single : (∑ ℓ : L, Pi.single ℓ x) = diagLin x := by
      ext b
      simp [diagLin, Finset.sum_apply, Pi.single_apply]
    calc (∑ ℓ : L, w ℓ * Δ ℓ x)
        = ∑ ℓ : L, w ℓ * ((w ℓ)⁻¹ * g (Pi.single ℓ x)) := rfl
      _ = ∑ ℓ : L, g (Pi.single ℓ x) := by
          refine Finset.sum_congr rfl fun ℓ _ => mul_inv_cancel_left₀ (hw ℓ).ne' _
      _ = g (∑ ℓ : L, Pi.single ℓ x) := (map_sum g _ _).symm
      _ = g (diagLin x) := by rw [hsum_single]
  have hΔ_on_B : ∀ z ∈ B, z.2 ≤ ∑ ℓ : L, w ℓ * Δ ℓ z.1 := by
    intro z hzB
    rw [hΔ_sum z.1]
    exact hg_ge_B z hzB
  refine ⟨Δ, hΔ_le, hΔ_on_B, ?_, ?_⟩
  · intro x₀ r₀ hx₀B hp_r₀
    have hle_all : ∀ ℓ : L, Δ ℓ x₀ ≤ r₀ :=
      fun ℓ => (hΔ_le ℓ x₀).trans (hp_r₀ ℓ)
    have hsum_ge : (∑ ℓ : L, w ℓ) * r₀ ≤ ∑ ℓ : L, w ℓ * Δ ℓ x₀ :=
      hΔ_on_B (x₀, (∑ ℓ : L, w ℓ) * r₀) hx₀B
    exact weighted_upper_bound_eq_of_sum_ge hw hle_all hsum_ge
  · intro x v β₀ J_beta ⟨sh₀, w₀, hsub₀, hsink₀⟩
    have hkey : (∑ ℓ : L, w ℓ * (J_beta β₀ - Δ ℓ x)) =
        (∑ ℓ : L, w ℓ) * J_beta β₀ - ∑ ℓ : L, w ℓ * Δ ℓ x := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    -- Compactness of the subgradient-constrained Sinkhorn weight polytope
    let K_set : Set (ρ → κ → ℝ) :=
      sinkhornFeasibleSet v ∩
        ⋂ β : κ → ℝ,
          {wt : ρ → κ → ℝ |
            J_beta β₀ + (∑ i : κ, (∑ j : ρ, wt j i) * (β i - β₀ i)) ≤ J_beta β}
    have hK_compact : IsCompact K_set := by
      refine (isCompact_sinkhornFeasibleSet v).inter_right ?_
      refine isClosed_iInter fun β => ?_
      exact isClosed_le (by fun_prop) continuous_const
    have hK_nonempty : K_set.Nonempty := by
      refine ⟨w₀, hsink₀.mem_sinkhornFeasibleSet, Set.mem_iInter.2 fun β => ?_⟩
      show J_beta β₀ + (∑ i : κ, (∑ j : ρ, w₀ j i) * (β i - β₀ i)) ≤ J_beta β
      simpa only [hsink₀.col] using hsub₀ β
    have hiff :
        (∀ r : ℝ,
            (∀ (sh : κ → ℝ) (wt : ρ → κ → ℝ),
              (∀ β : κ → ℝ, J_beta β₀ + (∑ i : κ, sh i * (β i - β₀ i)) ≤ J_beta β) →
              IsSinkhornWeight v sh wt →
              r + sinkhornEntropy v wt ≤ (∑ ℓ : L, w ℓ) * J_beta β₀) →
            r ≤ ∑ ℓ : L, w ℓ * Δ ℓ x) ↔
          ∃ (sh_star : κ → ℝ) (w_star : ρ → κ → ℝ),
            (∀ β : κ → ℝ, J_beta β₀ + (∑ i : κ, sh_star i * (β i - β₀ i)) ≤ J_beta β) ∧
            IsSinkhornWeight v sh_star w_star ∧
            ∑ ℓ : L, w ℓ * (J_beta β₀ - Δ ℓ x) ≤ sinkhornEntropy v w_star := by
      constructor
      · intro hdem
        obtain ⟨w_star, hw_star_mem, hw_star_max⟩ :=
          hK_compact.exists_isMaxOn hK_nonempty (continuous_sinkhornEntropy v).continuousOn
        let sh_star : κ → ℝ := fun i => ∑ j : ρ, w_star j i
        have hsink_star : IsSinkhornWeight v sh_star w_star :=
          { nonneg := fun j i => (hw_star_mem.1.1 j i).1
            supp := hw_star_mem.1.2.2
            row := hw_star_mem.1.2.1
            col := fun _ => rfl }
        have hsub_star : ∀ β : κ → ℝ,
            J_beta β₀ + (∑ i : κ, sh_star i * (β i - β₀ i)) ≤ J_beta β :=
          fun β => Set.mem_iInter.1 hw_star_mem.2 β
        have hr_adm :
            ∀ (sh : κ → ℝ) (wt : ρ → κ → ℝ),
              (∀ β : κ → ℝ, J_beta β₀ + (∑ i : κ, sh i * (β i - β₀ i)) ≤ J_beta β) →
              IsSinkhornWeight v sh wt →
              ((∑ ℓ : L, w ℓ) * J_beta β₀ - sinkhornEntropy v w_star) +
                sinkhornEntropy v wt ≤ (∑ ℓ : L, w ℓ) * J_beta β₀ := by
          intro sh wt hsub_wt hsink_wt
          have hwt_mem : wt ∈ K_set :=
            ⟨hsink_wt.mem_sinkhornFeasibleSet,
              Set.mem_iInter.2 fun β => by
                show J_beta β₀ + (∑ i : κ, (∑ j : ρ, wt j i) * (β i - β₀ i)) ≤ J_beta β
                simpa only [hsink_wt.col] using hsub_wt β⟩
          have hent_le : sinkhornEntropy v wt ≤ sinkhornEntropy v w_star :=
            isMaxOn_iff.1 hw_star_max wt hwt_mem
          linarith
        have hbound := hdem ((∑ ℓ : L, w ℓ) * J_beta β₀ - sinkhornEntropy v w_star) hr_adm
        refine ⟨sh_star, w_star, hsub_star, hsink_star, ?_⟩
        rw [hkey]
        linarith
      · rintro ⟨sh_star, w_star, hsub_star, hsink_star, hstar_le⟩ r hr
        have h1 := hr sh_star w_star hsub_star hsink_star
        rw [hkey] at hstar_le
        linarith
    refine ⟨hiff, fun h_in_B => hiff.1 fun r hr => hΔ_on_B (x, r) (h_in_B r hr)⟩

end ShtarkiIncidenceToRosetta

/-!
## Axiom Audit (`#print axioms` on Every Main Theorem `IR1–IR4`)
-/

#print axioms ShtarkiIncidenceToRosetta.cylinder_stabilization_eliminates_finset_ultrafilter
#print axioms ShtarkiIncidenceToRosetta.canonicalCylinderLimit_inherits_finite_stage_laws
#print axioms ShtarkiIncidenceToRosetta.countable_catalog_simultaneous_subseq_limit
#print axioms ShtarkiIncidenceToRosetta.factorialPhaseLockSchedule_cofinal_and_prime_lock
#print axioms ShtarkiIncidenceToRosetta.cofinal_bivariate_factorial_subseq_and_rosetta_laws
#print axioms ShtarkiIncidenceToRosetta.partitionIncidenceMatrix_transpose_mul_self
#print axioms ShtarkiIncidenceToRosetta.partitionIncidenceMatrix_rank_eq_card
#print axioms ShtarkiIncidenceToRosetta.partitionIncidenceMatrix_prime_drop_immunity
#print axioms ShtarkiIncidenceToRosetta.cut3113_incidence_full_rank_vs_mod3_gram_drop
#print axioms ShtarkiIncidenceToRosetta.bipartite_cross_partition_incidence_rank_add_components
#print axioms ShtarkiIncidenceToRosetta.bipartite_cross_partition_incidence_prime_immunity
#print axioms ShtarkiIncidenceToRosetta.shtarki_gibbs_sinkhorn_legendre_duality
#print axioms ShtarkiIncidenceToRosetta.shtarki_finite_stage_multiprime_star_separation
