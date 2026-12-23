# Shtarki — Ultralimit-Free Arithmetic Gaussian Geometry, Twelve Formal Impossibility Walls, and a Kernel-Verified $Q^{179}$ Effective Mordell Tightening in Lean 4

## Mark XI release candidate · `v2.0.0-rc`

[Modules 20–24 and proof architecture](MARK_XI.md) · [Release check](CheckRelease.lean) · [CI for this branch](https://github.com/ScubaRC/shtarki-lean/actions/workflows/verify.yml?query=branch%3Av2.0.0-rc)

Mark XI adds the integral bi-prime Witt square, cross-leg derivations, continuous ranks and Gaussian selection. The master verifies the carry refinement for 269 → 5, the quadratic selection for 5 → 13 and the depth refinement for 5 → 29. The release check walks the kernel dependencies of all five modules and all four bridges.

The inventory, metrics and single-leg scope below describe the frozen [v1.0.1 release](https://github.com/ScubaRC/shtarki-lean/tree/v1.0.1). See [the RC checks](MARK_XI.md#reproduce-the-checks) for the updated counts and the v2-only finite-rank change.

## Frozen v1.0.1 reference

[![DOI](https://zenodo.org/badge/github/1507480662.svg)](https://doi.org/10.5281/zenodo.25541566)
[![Lean 4.34.1 Kernel & Zero-Sorry Audit](https://github.com/ScubaRC/shtarki-lean/actions/workflows/verify.yml/badge.svg)](https://github.com/ScubaRC/shtarki-lean/actions/workflows/verify.yml)

**Author:** Timothy E. Herbin ([ORCID `0009-0003-3707-1216`](https://orcid.org/0009-0003-3707-1216))  
**Affiliation:** Scuba Research Collective (`ScubaRC`)  
**Concept DOI (Latest Version):** [`10.5281/zenodo.25541566`](https://doi.org/10.5281/zenodo.25541566) (`v1.0.0` DOI: [`10.5281/zenodo.25541567`](https://doi.org/10.5281/zenodo.25541567))  
**Toolchain:** `Lean 4.34.1` (`Mathlib4` commit `d13f23b723b8a846827a245b89c10fc7d3f11612`)  
**Verification Bar:** `19` clean-room `.lean` modules (`29,711` lines, `1,023` explicit `theorem`/`lemma` declarations; **`4,141 / 4,141` owned kernel constants (`2,795` `thmInfo`) audited at compile time via `Lean.collectAxioms`** + `378` `#print axioms` checks reporting **`0` `sorryAx`**, **`0` custom axioms**, **`0` compiler warnings**) + `15` zero-dependency Python probes (`exit 0`) + `Q^{200} \to Q^{179}` Effective Mordell tightening (**`11.80%`** inner superelliptic exponent cut combined with **`22.50%`** unrounded `10f + 200` plane-curve transfer = **`31.65%`** reduction vs printed $4 \times 10^{16}[K:\mathbb{Q}]$ under unchanged hypotheses).

> **Scope Note:** This release is a clean-room `1`-leg / hub-and-spoke arithmetic Gaussian geometry formalization, obstruction atlas, and $Q^{200} \to Q^{179}$ Effective Mordell tightening; it does **not** claim to construct a two-leg absolute shtuka over $\operatorname{Spec}\mathbb{Z} \times_{\mathbb{F}_1} \operatorname{Spec}\mathbb{Z}$.

---

## 1. Attribution, Provenance, & Verified Dependency Scope

| Component | Credit & Provenance | Verified Formal Status & Scope |
| :--- | :--- | :--- |
| **Underlying Planar `{0, 1}` 4-Cycle Arithmetic Geometry Discovery & Downstream `abc` / `Mordell` / `ERH` Architecture** | **Levent Alpöge / MIT (December 2026 Lean Release)** (upstream archive manifest `AndrewVSutherland/alpoge-anon-claude`, `Apache-2.0`; community exposition in Luke Sernau's `lsernau/abc-lean`; see [`NOTICE`](NOTICE)) | Clean-room reconstructed across `19` human-readable `Lean 4.34.1` modules (`0` imports from `P.*`/`Q.*` files). |
| **Elimination of Project-Level Zorn Calls (`#1–#3`) & All `5` Ultrafilters (`Boxes 1 → 8`) + `0`-Zorn/`0`-Ultrafilter Chebyshev Sieve** | **Timothy E. Herbin (`Shtarki` / ScubaRC)** | **Two distinct audit denominators:** (1) `Lean.collectAxioms` over **100% of the `4,141` kernel constants defined across the `19` `Shtarki*` modules** (`getModuleIdxFor?`) certifies `0` `sorryAx` and only `[propext, Classical.choice, Quot.sound]`. (2) Transitive Mathlib expression-DAG walks (`getUsedConstants`, needed because Mathlib's `zorn_subset` is a theorem proved from `Classical.choice`, not an axiom) certify **`0` `Ultrafilter` and `0` unpruned `zorn` constants** across `ShtarkiChebyshevPrimeSieve` (`17,253` constants), `ShtarkiCycle4Rigidity` (`18,495` constants), `ShtarkiLiouvilleZornFree` (`20,105` constants), and the `34` pure Wronskian/schedule engines (`23,435` constants) of `ShtarkiAbcUpperWaistAndWitt`. **Narrowed `Box 9` boundary:** the `9` declarations in `ShtarkiAbcUpperWaistAndWitt.lean` (`:4144–4172`) that import Mathlib's `WittVector` have `0` `Ultrafilter` and `0` `AlgebraicClosure` hits, while inheriting Mathlib's upstream `WittVector.wittStructureInt → ZMod.pow_card → Nat.card → Cardinal.toNat → zorn_subset` theorem. |
| **12-Wall Source-Indexed Formal Obstruction & Boundary Atlas + Concrete `B = 2` & `B = 16` (`M₈(ℤ)` `GL₃(𝔽₂)`) Fano Models** | **Timothy E. Herbin (`Shtarki` / ScubaRC)** | Kernel-proved across `ShtarkiCoreSpec`, `ShtarkiTrackAlpha`, `ShtarkiCycle4Rigidity`, `ShtarkiMatroidCNOTWall`, `ShtarkiFanoBlockEngine`, `ShtarkiMultiCoinTowerVerdict`, and `ShtarkiSylvesterFunctor`. Section 3 below records the exact Lean signature and formal-vs-prose scope boundary for each of `Walls #1–#12`. |
| **`AlgebraicClosure`-Free Witt-Coordinate Wronskian Elimination Over Finite `ZMod p` & Catalan `(1, 8, 9)` Threshold Sharpness** | **Timothy E. Herbin (`Shtarki` / ScubaRC)** | Kernel-proved in `ShtarkiAbcUpperWaistAndWitt.lean` (`25,966` transitive constants: `0` `Ultrafilter`, `0` `AlgebraicClosure`) and `ShtarkiAbcElementaryBridge.lean`. **Explicit `Box 9` sockets:** `shtarki_effective_rational_abc_tower3` and `shtarki_quantitative_triple_log_abc` (`:4024–4028`) take the two disclosed `ZMod p` interfaces `Stage1SiegelEliminationCert` and `UniformVanishingBudget` as explicit hypotheses; in `ShtarkiCycle4Rigidity.lean`, unbounded-`Z` modulo-`ℤ` expander closure (`P/M91195`) is likewise documented as external scope outside `Z = 0`. |
| **`Q^{200} \to Q^{179}` Effective Mordell Exponent Tightening (`11.80%` Ladder Cut + `22.50%` Unrounded Transfer = `31.65%` Combined)** | **Timothy E. Herbin (`Shtarki` / ScubaRC)** | Tightens stock `project-11`'s `Q^{200}` scale exponent (`w257939` / `w062365`) to the sharp `28`-module ladder floor **`Q^{179}`** (`122 ≤ 179 ≤ 200`, `10.5%` scale-exponent cut; refuting an isolated-module `Q^9` preflight candidate at `P/M35315.lean:34` → `P/M29632.lean:114`). The new mathematical cut reduces the superelliptic stage exponent `f` (`v406768` in `P/M10611`) by **`11.80%`** (`31 × 10^{14} d → 2,734,192,623,052,800 d + 1,552,523,700`); propagating `f' = 10 * f + 200` without stock `P/M00823`'s presentational `3.1 × 10^{16} → 4 × 10^{16}` rounding slack (`22.50%`) yields the combined **`31.65%`** (`1.463×`) reduction against stock `Statements/MordellPlaneCurves.lean`. Distributed as [`patches/mordell_q179.patch`](patches/mordell_q179.patch) (`27,651` B, SHA-256 `7ccb11a19c803c69492f8e10c8febed0652245b731e939f40ec1d3d6476c93fc`); see Section 4. |

### Methodology & AI-Assistance Disclosure
Authored and directed by **Timothy E. Herbin** (Scuba Research Collective / `ScubaRC`, ORCID `0009-0003-3707-1216`) using an adversarial multi-agent mathematical falsification, formalization, and red-team refereeing workflow in Google Antigravity (Gemini Carbon). Every definition, lemma, and theorem is deterministically checked by the `Lean 4.34.1` kernel with `0` `sorryAx`, `0` custom axioms, and standard axioms `[propext, Classical.choice, Quot.sound]`.

---

## 2. Clean-Room Lean 4.34.1 Module Inventory (`29,711` Lines)

| Module | Lines | SHA-256 Prefix |
| :--- | ---: | :--- |
| `ShtarkiCoreSpec.lean` | `599` | `9f83b47df2ddc95b…` |
| `ShtarkiWaist.lean` | `662` | `70ca60fd40c07a77…` |
| `ShtarkiTrackAlpha.lean` | `328` | `4c07009e9b8ad6d9…` |
| `ShtarkiZornFreeDegree.lean` | `882` | `9da40fb9ab5c5684…` |
| `ShtarkiCastelnuovoSeveri.lean` | `949` | `5303c7899fdba962…` |
| `ShtarkiAbcElementaryBridge.lean` | `1,539` | `33c860249c012191…` |
| `ShtarkiNoPositiveCycle.lean` | `638` | `815c9e70a0779a23…` |
| `ShtarkiMatroidCNOTWall.lean` | `540` | `5feb26953c4c4cdd…` |
| `ShtarkiFanoBlockEngine.lean` | `1,931` | `fd02f1d23d5883bd…` |
| `ShtarkiLimitAndSylvesterBridge.lean` | `1,461` | `a1e1cd16e9b4504e…` |
| `ShtarkiMultiCoinTowerVerdict.lean` | `1,522` | `763667f3aef3969b…` |
| `ShtarkiSylvesterFunctor.lean` | `2,280` | `f29090e126e0d679…` |
| `ShtarkiIncidenceToRosetta.lean` | `1,346` | `0b155e615ab8a015…` |
| `ShtarkiLiouvilleZornFree.lean` | `2,063` | `40012893006701a0…` |
| `ShtarkiCycle4Rigidity.lean` | `2,590` | `5a12ef33c5510485…` |
| `ShtarkiCompletedGeometry.lean` | `4,810` | `04bca61c2345ef4b…` |
| `ShtarkiChebyshevPrimeSieve.lean` | `753` | `1bbb44b1bc9342ce…` |
| `ShtarkiAbcUpperWaistAndWitt.lean` | `4,174` | `37c68d0aef0321e3…` |
| `ShtarkiMaster.lean` | `644` | `d7be0a3b0cb876f6…` |

---

## 3. Canonical `Walls #1–#12` Declaration & Formal-Scope Index

Each entry below specifies the **exact compiled `Lean 4.34.1` declaration(s) and signature** separately from the **external / prose boundary** (any model-reduction step or probe computation sitting outside the Lean theorem).

### Untagged Early Obstructions (`Walls #1–#5` in Source)

1. **Wall #1 — Walsh–Hadamard Dimension Ratio Inequality** *(`ShtarkiCoreSpec.lean:31, 236`)*
   - **Declaration:** `ShtarkiCore.walsh_hadamard_bessel_blowup` (`ShtarkiCoreSpec.lean:250`, `#print axioms` `:591`)
   - **Exact Lean Signature:** `∀ {k : ℕ}, 2 ≤ k → (1 : ℝ) < ((2 ^ k - 1 : ℕ) : ℝ) / (k : ℝ)`.
   - **External / Prose Boundary:** Proves solely `1 < (2^k - 1)/k` for `k ≥ 2`; the model-theoretic deduction linking `2^k - 1` nonzero Walsh parities to classical $L^2(\Omega,\mu)$ Boolean event rank sits in prose / `probes/probe_shtarki_4cycle.py`.
2. **Wall #2 — Bounded-Weight `{0, 1}` Inner-Product & Cosine Quantization** *(`ShtarkiTrackAlpha.lean:247`)*
   - **Declaration:** `TrackAlpha.zero_one_distinct_cosine_quantization_wall` (`ShtarkiTrackAlpha.lean:258`, `#print axioms` `:328`)
   - **Exact Lean Signature:** For `{N D : ℕ}` and `u v : Fin N → ℤ` with `(hu : ∀ i, u i = 0 ∨ u i = 1)`, `(hv : ∀ i, v i = 0 ∨ v i = 1)`, `(huv : u ≠ v)`, `1 ≤ w₁ ≤ D`, `1 ≤ w₂ ≤ D` (`w₁ = ∑ (u i)^2`, `w₂ = ∑ (v i)^2`, `ip = ∑ u i * v i`), proves `ip ^ 2 + 1 ≤ w₁ * w₂ ∧ (ip : ℝ) ^ 2 / ((w₁ : ℝ) * (w₂ : ℝ)) ≤ 1 - 1 / ((D : ℝ) ^ 2)`.
   - **External / Prose Boundary:** Exact universal theorem on bounded-weight `{0, 1}` integer vectors; inferring `D → ∞` as correlation approaches `1` in `normal` is calculus commentary.
3. **Wall #3 — Pythagorean Odd-Prime `5^(2e)` `arakelovDegBlock` Crossing**
   - **Declaration:** `TrackAlpha.pythagorean_odd_prime_violates_step` (`ShtarkiTrackAlpha.lean:183`, `#print axioms` `:326`; companion identity `TrackAlpha.orthogonal_subspace_gram_saturation_identity` at `:159`, `#print axioms` `:325`)
   - **Exact Lean Signature:** `∀ {k e : ℕ}, 1 ≤ k → 2 ^ (k - 1) ≤ e → arakelovDegBlock (2 ^ k) ((5 : ℝ) ^ (2 * e)) < -binEntropyNat (1 / 2 : ℝ)` (while `:159` proves `(B_sat.transpose * B_sat).det * H.det ^ 2 = D ^ (2 * r)` from `A = B_sat * H` and `A.transpose * A = (D ^ 2) • 1`).
   - **External / Prose Boundary:** Proves the `arakelovDegBlock` inequality once the saturated Gram determinant is `5^(2e)` with `e ≥ 2^(k - 1)`; deriving `e ≥ 2^(k - 1)` for half-spaces of `((1/5)[[3,-4],[4,3]])^{⊗ k}` is in `probes/track_alpha_covolume_probe.py`.
4. **Wall #4 — Dyadic Hadamard `k = 13` Central-Binomial `arakelovDegBlock` Crossing**
   - **Declaration:** `TrackAlpha.dyadic_hadamard_k13_violates_step` (`ShtarkiTrackAlpha.lean:227`, `#print axioms` `:327`)
   - **Exact Lean Signature:** `arakelovDegBlock (4 ^ 13) ((2 : ℝ) ^ (13 * centralBinomFact 13)) < -binEntropyNat (1 / 2 : ℝ)`.
   - **External / Prose Boundary:** Proves the `k = 13` crossing (`2 * 4^13 < 13 * centralBinomFact 13` at `:218`); reducing the generic half-space saturated Gram determinant of `(H_4 / 2)^{⊗ 13}` to `2^(13 * C(26, 13))` is in `probes/track_alpha_covolume_probe.py`.
5. **Wall #5 — Real (`Z = 0`) Regime & Endpoint-Split Exponential Lower Bounds on `cycle4Target N`**
   - **Declarations (`ShtarkiCycle4Rigidity.lean:676–948`, `#print axioms` `:2469–2472`; matched upper witness `cycle4Target_exact_two_pow_terms` at `:1527`, `#print axioms` `:2479`):**
     - `ShtarkiCycle4Rigidity.real_vertical_regime_exp_lower_bound` (`:676`): given `(t : Fin J → SplitCycleTerm N)`, regime `(hp : ∀ j, 2 * (t j).p ≤ N)`, `(hApprox : ∀ x, |θ * cycle4Target N x - ∑ j, (t j).eval x| ≤ acc)`, and `(hAcc : acc * (4 : ℝ) ^ N < |θ|)`, proves `2 ^ N ≤ J`.
     - `ShtarkiCycle4Rigidity.real_horizontal_regime_exp_lower_bound` (`:738`): given `(hp : ∀ j, N ≤ 2 * (t j).p)` and the same `hApprox`, `hAcc`, proves `2 ^ N ≤ J`.
     - `ShtarkiCycle4Rigidity.real_mixed_dual_cut_exp_lower_bound` (`:822`): given `R₁` vertical rank-1 terms `U r (x 0, x 3) * V r (x 1, x 2)` and `R₂` horizontal rank-1 terms `A s (x 0, x 1) * B s (x 2, x 3)` satisfying `hApprox` within `acc` and `acc * (4 : ℝ) ^ N < |θ|`, proves `4 ^ N ≤ R₁ * 4 ^ (N / 2) + R₂ * 4 ^ (N - N / 2) ∧ 2 ^ (N - 1) ≤ R₁ + R₂`.
     - `ShtarkiCycle4Rigidity.real_bipartite_split_cone_exp_lower_bound` (`:944`): restricted strictly to **endpoint splits** `(hbip : ∀ j, (t j).p = 0 ∨ (t j).p = N)` under `hApprox` and `acc * (4 : ℝ) ^ N < |θ|`, proves `2 ^ (N - 1) ≤ J`.
   - **External / Prose Boundary:** Requires the stated cut-regime (`2*p_j ≤ N`, `N ≤ 2*p_j`, or endpoint `p_j ∈ {0, N}`), real (`Z = 0`) approximation, and accuracy `acc * 4^N < |θ|` hypotheses; arbitrary mixed interior `0 < p_j < N` `SplitCycleTerm` sums without a common regime and unbounded-`Z` modulo-`ℤ` decompositions (`P/M91195`) lie outside these theorems.

### Explicitly Tagged Obstructions (`Walls #6–#12` in Source)

6. **Wall #6 — Additive Cut-Sum vs. Tropical `max` Equal-Branch Arithmetic Inequality** *(`ShtarkiCoreSpec.lean:22, 166`)*
   - **Declaration:** `ShtarkiCore.crofton_cut_sum_fails_tropical` (`ShtarkiCoreSpec.lean:173`, `#print axioms` `:589`)
   - **Exact Lean Signature:** `∀ {N : ℕ} {cGHZ : ℝ}, cGHZ < (N : ℝ) * Real.log 2 → max ((N : ℝ) * Real.log 2) ((N : ℝ) * Real.log 2) + cGHZ < (N : ℝ) * Real.log 2 + (N : ℝ) * Real.log 2`.
   - **External / Prose Boundary:** Because equal branch scores `(N log 2, 0)` and `(0, N log 2)` are substituted prior to `max`, `max x x = x` reduces the compiled inequality to the elementary equal-branch instance `x + cGHZ < x + x` of `cGHZ < min a b ↔ max a b + cGHZ < a + b`; tropicalized Crofton and 4-leg CVZ tests are computational only (`probes/lane1_strassen_tropical_probe.py`).
7. **Wall #7 (`#7A–#7C`) — 1D Directional Projection Inequalities & `(2 + 2√2) log 2` Fork** *(`ShtarkiCoreSpec.lean:420, 441, 476`)*
   - **Declarations (`#print axioms` `:594–596`):**
     - `ShtarkiCore.directional_sup_orthogonal_epr_deficit` (`:424`): `(hv : v₁ ^ 2 + v₂ ^ 2 ≤ 1) → (|v₁| + |v₂|) * Real.log 2 ≤ Real.sqrt 2 * Real.log 2 ∧ Real.sqrt 2 * Real.log 2 < 2 * Real.log 2`.
     - `ShtarkiCore.directional_projection_four_epr_gap` (`:444`): `∀ (v₁ v₂ : ℝ), Real.sqrt 2 ≤ |(|v₁| - 1)| + |(|v₂| - 1)| + |(|v₁ + v₂| - Real.sqrt 2)| + |(|v₁ - v₂| - Real.sqrt 2)|`.
     - `ShtarkiCore.jensen_strassen_directional_fork` (`:481`): for `v : Θ → ℝ × ℝ`, proves the two pointwise implications around `(2 + 2 * √2) * Real.log 2`:
       1. `∀ θ : Θ, |(v θ).1| ≤ 1 ∧ |(v θ).2| ≤ 1 ∧ |(v θ).1 + (v θ).2| ≤ √2 ∧ |(v θ).1 - (v θ).2| ≤ √2 → (|(v θ).1| + |(v θ).2| + |(v θ).1 + (v θ).2| + |(v θ).1 - (v θ).2|) * log 2 ≤ (2 + √2) * log 2`;
       2. `∀ θ : Θ, 1 ≤ |(v θ).1| ∧ 1 ≤ |(v θ).2| ∧ √2 ≤ |(v θ).1 + (v θ).2| ∧ √2 ≤ |(v θ).1 - (v θ).2| → (2 + 3 * √2) * log 2 ≤ (|(v θ).1| + |(v θ).2| + |(v θ).1 + (v θ).2| + |(v θ).1 - (v θ).2|) * log 2`.
   - **External / Prose Boundary:** Retains the pointwise 4-direction domination hypotheses on `v θ`, separating the sum from `(2 + 2√2) log 2` by `√2 log 2` on each side; does not quantify over abstract `AdmissiblePlanarFlat`.
8. **Wall #8 — Conditional Steiner Lower-Bound Inequality** *(`ShtarkiCoreSpec.lean:501`)*
   - **Declaration:** `ShtarkiCore.steiner_cut_dominates_crofton_violates_add` (`ShtarkiCoreSpec.lean:507`, `#print axioms` `:597`)
   - **Exact Lean Signature:** `∀ {N : ℕ}, 2 ≤ N → ∀ {V_N : ℝ}, (1 - Real.sqrt 2 / 2) * ((N : ℝ) + 1) * Real.log 2 + Real.sqrt 2 * Real.log ((2 : ℝ) ^ N + 1) ≤ V_N → ((N : ℝ) + (1 + Real.sqrt 2 / 2)) * Real.log 2 < V_N`.
   - **External / Prose Boundary:** Takes the Cauchy–Crofton lower bound `hdom` as an explicit hypothesis (the scalar inequality itself holds strictly for `N ≥ 1` with equality at `N = 0` via margin `√2 · log((2^N + 1) / 2^((N + 2) / 2))`, so `2 ≤ N` is sufficient rather than minimal, while the `+ 1` inside `log(2^N + 1)` is load-bearing); geometric integration deriving `hdom` for planar Steiner networks is in `probes/lane2_planar_flow_probe.py`, not Lean.
9. **Wall #9 — 1D Subspace Diagonal Slope-Slice Collapse** *(`ShtarkiCoreSpec.lean:562, 565`)*
   - **Declaration:** `ShtarkiCore.fiberwise_1d_slope_collapse` (`ShtarkiCoreSpec.lean:570`, `#print axioms` `:599`; with `def slopeSlice1D {K : Type*} [Field K] (U₁ U₂ : Submodule K K) (p : K) : Set K := {x : K | x ∈ U₁ ∧ -p * x ∈ U₂}` at `:562`)
   - **Exact Lean Signature:** `∀ {K : Type*} [Field K] (U₁ U₂ : Submodule K K) {p : K}, p ≠ 0 → slopeSlice1D U₁ U₂ p = (U₁ ⊓ U₂ : Set K)`.
   - **External / Prose Boundary:** Exact identity for 1D subspaces `U₁, U₂ ≤ K¹`; extension to product/measurable fiberwise models and Castelnuovo–Severi (`P/M99299`) is architectural commentary.
10. **Wall #10 — 2-Coin CNOT Gram Determinant & Real Inner-Product-Space No-Go** *(`ShtarkiMatroidCNOTWall.lean:273, 332`, `#print axioms` `:538–539`)*
    - **Declarations:** `ShtarkiMatroidCNOTWall.cnot_gram_matrix_det_eq_neg_one` (`:273`) & `ShtarkiMatroidCNOTWall.w887255_classical_hilbert_cnot_nogo` (`:332`)
    - **Exact Lean Signature:** `cnotGramMatrix.det = -1`, and `∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H], ¬ ∃ (v a b d : H)` satisfying the 10 norm/inner-product equations (`:335–344`).
    - **External / Prose Boundary:** Deriving those 10 moment equations from `w887255`'s `pair + context + CNOT/SWAP move` axioms sits in Section 3 prose / `probes/mountain4_w887255_probe.py`.
11. **Wall #11 (`#11A-1..3, #11B-Star, #11C-1..2`) — Multi-Coin Fixed-Block-Size Obstructions** *(`ShtarkiFanoBlockEngine.lean:921–1881`, `#print axioms` `:1922–1931`)*
    - `#11A-1` (`:921, :982`): `mod2_partial_spread_card_le` & `multicoin_parity_forces_block_dim_ge_two_mul` — requires `hr : 1 ≤ r`, `U : Fin m → Submodule (ZMod 2) (Fin (2 * r) → ZMod 2)`, `(hdim : ∀ i, Module.finrank (ZMod 2) (U i) = r)`, and pairwise disjointness `(hdisj : Pairwise fun i j => U i ⊓ U j = ⊥)`; proves `m ≤ 2 ^ r + 1` (and `n ≤ r` when `3 ≤ n` and `2 ^ n - 1 ≤ m`).
    - `#11A-2` (`:1048`): `odd_rank_gl3_f2_cross_ratio_det_nogo` — for `{K : Type*} [Field K] (hchar : (2 : K) ≠ 0) {r : ℕ} (hodd : Odd r)`, proves `¬ ∃ (N₃ N₄ : (Matrix (Fin r) (Fin r) K)ˣ)` satisfying `(1 - X).det = (1 - X⁻¹).det = X.det` for `X ∈ {N₃, N₄, N₃⁻¹ * N₄}`.
    - `#11A-3` (`:1367, :1571`): `even_rank4_clifford_cl04_nogo_real` & `_rat` — proves `¬ ∃ (N : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ)` (and `ℚ`) satisfying `(∀ i, N i * N i = N i - 1)` and `(∀ i j, i ≠ j → N i * N j + N j * N i = N i + N j - 1)`. *(Rules out `4 × 4` solutions to those semisimple quadratic relations only; makes no formal claim excluding non-semisimple `4 × 4` matrix families dropping `N_i² = N_i - 1`.)*
    - `#11B-Star` (`:1624, :1699`): `block_sinkhorn_hadamard8_star_nogo` (`:1624`) **fixes both weights at `1 / 2`** (`hcol0 : (∑ j : Fin 1, w j 0) = 1 / 2`, `hcol1 : (∑ j : Fin 1, w j 1) = 1 / 2`) against `(1 / 8) * Real.log |hadamard8.det|`; `primitive_block_sinkhorn_det400_star_nogo` (`:1699`) quantifies over **all feasible nonneg weights** `(hw0 : 0 ≤ w 0 0) (hw1 : 0 ≤ w 0 1) (hrow : (∑ i : Fin 2, w 0 i) = 1)` for `primMat400` (`primFrame0.det = primFrame1.det = 1`, `primMat400.det = 400`).
    - `#11C-1` (`:1778`): `s8_balanced35_hilbert_gram_nogo` — universal `¬ ∃ (v_bot : H) (u : Idx35 → H) (α : ℝ)` over any real `InnerProductSpace ℝ H` satisfying `‖v_bot‖² = 3`, `‖u s‖² = ⟪v_bot, u s⟫ = 1`, and `s ≠ t → ⟪u s, u t⟫ = if adj3113 s t then α else 0`.
    - `#11C-2` (`:1873`): `modular_lattice_3113_intersection_gt_quarter` — assumes `[Lattice L] (val : L → ℝ) (hmono : Monotone val) (hmod : ∀ x y : L, val (x ⊔ y) + val (x ⊓ y) = val x + val y) (A₁ A₃ C : L)`; proves `val (A₁ ⊓ C) + val (A₃ ⊓ C) - val C ≤ val (A₁ ⊓ A₃)` and `1 / 4 < (1 / π) * arctan √(log 2 / (2 * log 2 - (3 / 4) * log 3))`.
12. **Wall #12 (`#12A-1..2, #12B-1..2` + Decoupling Comparison)** *(`ShtarkiMultiCoinTowerVerdict.lean:799–1440`, `#print axioms` `:1518–1522`; `ShtarkiSylvesterFunctor.lean:2190`, `#print axioms` `:2279`)*
    - **Separate Definitions (`modPrimeRankDropGen` vs. `TV5` vs. Sylvester `J - Δ`):** `ShtarkiMultiCoinTowerVerdict.lean:937–940` defines the concrete normalized matrix rank deficit `modPrimeRankDropGen p M := ((Fintype.card n : ℝ) - (Matrix.rank (M.map (Int.castRingHom (ZMod p))) : ℝ)) / (Fintype.card n : ℝ)` on `M : Matrix n n ℤ`, **distinct** from Sylvester's functional difference `J(s) - Δ_p(s)`. Separately, `TV5` (`bruhat_tits_snf_dilation_unification`, `:908–914`) operates purely on nonzero natural tuples `d : Fin B → ℕ` (`∀ k, d k ≠ 0`), proving `(∑_k min(1, padicValNat ℓ (d k))) / B = #{k : ℓ ∣ d k} / B` and saturation for `padicValNat ℓ (d k) ≤ ξ`, without formalizing the matrix-to-SNF equivalence itself.
    - `#12A-1` (`:799`): `clifford_fano_neg_def_gram_and_mod8_period` — proves `-2 * ∑ (x i)^2 - (∑ x i)^2 < 0` (`x ≠ 0`), `(2^n - 4) % 8 = 4` (`n ≥ 3`), and `2^(2^(n-1))` values `16, 256, 65536, 4294967296` *(Morita/Bott dimension theorem for `Cl_{0, 2^n-4}(ℝ)` is external prose)*.
    - `#12A-2` (`:874`): `disjoint_coin_add_comparability_and_haar_gap` — proves `coin0Setoid ⊓ coin1Setoid ≤ coin0Setoid, coin1Setoid` and `(√2 + 1)√(log 2 / (2π)) - √(log 2 / (2π)) = √(log 2 / π) > 0` *(Haar-Grassmannian expectation limit is external probe `probes/row4_phase2_bm_tower_referee.py`)*.
    - `#12B-1` (`:1314`): `mersenne31_hadamard64_xi1_saturated_star_nogo` — for `M64 = [[1, 1], [-1, had32]]` (`frameNeg1.det = frameH32.det = 1`, `M64.det ≠ 0`) and all feasible weights `w`, proves `Matrix.rank (M64 mod 31) = 48`, `modPrimeRankDropGen 31 M64 = 1 / 4`, and two-column entropy `≤ log 2 < modPrimeRankDropGen 31 M64 * log 31`.
    - `#12B-2` (`:1416`): `coprime_slope_replication_invariant_star_nogo` — for all `r ≥ 1`, `u * a + v * b = 1` (`a + b ≠ 0`), prime sets `P` dividing `a + b` with `4 < ∏_{p ∈ P} p`, and all feasible weights `w`, proves `M2r.det = (a + b)^r ≠ 0`, `modPrimeRankDropGen p M2r = 1 / 2` (`p ∈ P`), and two-column entropy `≤ log 2 < ∑_{p ∈ P} modPrimeRankDropGen p M2r * log p`.
    - **Companion Decoupling Split (`ShtarkiSylvesterFunctor.lean:2190`, `wall12_prime_slope_naive_vs_sylvester_decoupling`):** Contrasts `(1, P)` vs `(1, 0)` join drop in `(ZMod P)²` (`finrank = 1 < 2`, `log 2 < log P` for prime `P ≥ 3`) with `canonicalDyadicLocalizedSystem.defect P ⟨v_join, g, β⟩ = 0` on the specific **all-ones join `v_join = !![1, 1]`** (whose entries satisfy `padicValNat P 1 = 0`, while `defect` ignores generator labels `g`). **Explicit boundary:** generator independence alone does **not** make `defect = 0` when `s.v` carries `P`-divisible entries, and decoupled localization does **not** establish identity-preserving cross-prime mark/place transfer.

---

## 4. Reproducing Verification & $Q^{200} \to Q^{179}$ Mordell Build Provenance

### Build All 19 Clean-Room Modules & Run All 15 Python Probes
```bash
lake exe cache get
lake build ShtarkiMaster
for f in probes/*.py; do python3 "$f"; done
```

### Reproduce the $Q^{200} \to Q^{179}$ Effective Mordell Tightening (`patches/mordell_q179.patch`)
1. Unpack the upstream `Arithmetic/project-11` directory slices from `AndrewVSutherland/alpoge-anon-claude` commit `91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14` (`original/tarballs.sha256` — independent directory-slice `.tar.gz` archives: `part1` `da4b01cf…`, `part9` `2b7d50fa…`, `part10` `2806b4b5…`, `part11` `d2cef27a…`, `part12` `824760f2…`, `part13` `5ceffdf3…`, `part14` `9b63fb31…`).
2. Apply `patches/mordell_q179.patch` (`patch -p1 < patches/mordell_q179.patch`; modifies strictly `15` files, leaving `src/Statements/MordellPlaneCurves.lean` untouched at SHA-256 `054db6496b3217dd2dca3cfe5888795d76998dc26bc5b979099887438673d3c8`; `P/M00823.lean` also swaps `generalize` for `let` + `clear_value` to avoid unary `Nat.add` recursion on `+ 1552523700`) and run `python3 scripts/build_mordell_q9_fast.py /path/to/project-11`.
3. Under **100% unchanged hypotheses**, `Lean 4.34.1` verifies `w363960.w765667_q179 : MordellPlaneCurves.StatementQ179` (`[propext, Classical.choice, Quot.sound]`): the `Q^{200} \to Q^{179}` cut tightens the superelliptic exponent `f` by **$11.80\%$** ($31 \times 10^{14} d \to 2{,}734{,}192{,}623{,}052{,}800\,d + 1{,}552{,}523{,}700$), and applying `f' = 10f + 200` without stock `P/M00823`'s $3.1 \times 10^{16} \to 4 \times 10^{16}$ rounding slack ($22.50\%$) yields **$27{,}341{,}926{,}230{,}528{,}000[K : \mathbb{Q}] + 15{,}525{,}237{,}200$** ($31.65\%$ / $1.463\times$ combined reduction vs printed $4 \times 10^{16}[K : \mathbb{Q}]$ for all $[K : \mathbb{Q}] \ge 1$; verified locally via a `5`-stage `0 → 2,698` build chain comprising `2,251` cold-built upstream modules + `447` downstream modules rebuilt onto the `Q^{179}` tree in `267.7 min` active build time across a `286 min` wall-clock window).
