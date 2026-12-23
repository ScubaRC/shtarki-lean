# Shtarki v2.0.0 (`Mark XI`) — Two-Prime Truncated Big-Witt Shtarki, Oriented Gaussian Place Selection & 3-Leg Quadratic Holonomy Obstruction, Sixteen Source-Indexed Formal Impossibility Walls, and a Fixed-DAG $Q^{179}$ Effective Mordell Audit in Lean 4

[![DOI](https://zenodo.org/badge/github/1507480662.svg)](https://doi.org/10.5281/zenodo.25541566)
[![Lean 4.34.1 Kernel & Zero-Sorry Audit](https://github.com/ScubaRC/shtarki-lean/actions/workflows/verify.yml/badge.svg)](https://github.com/ScubaRC/shtarki-lean/actions/workflows/verify.yml)

**Author:** Timothy E. Herbin ([ORCID `0009-0003-3707-1216`](https://orcid.org/0009-0003-3707-1216))  
**Affiliation:** Scuba Research Collective (`ScubaRC`)  
**Concept DOI (Latest Software Version):** [`10.5281/zenodo.25541566`](https://doi.org/10.5281/zenodo.25541566) (`v1.0.1` Software DOI: [`10.5281/zenodo.25544616`](https://doi.org/10.5281/zenodo.25544616); `v1.0.0` DOI: [`10.5281/zenodo.25541567`](https://doi.org/10.5281/zenodo.25541567))  
**Referenced [v1.0.1 preprint](https://doi.org/10.5281/zenodo.25545648)** documents the Mark X baseline ([source](paper/shtarki_v101_preprint.tex)).<br>
**Toolchain:** `Lean 4.34.1` (`Mathlib4` commit `d13f23b723b8a846827a245b89c10fc7d3f11612`)  
**Verification Bar (`v2.0.0`):**
- The **31 library modules** contain 34,205 lines of Lean, 4,999 owned kernel constants and 3,387 theorems. Eight standalone verification scripts add 335 lines. Together the 39 files contain 34,540 lines. See the [proof walkthrough](MARK_XI.md).
  - **`Mark X` (`19` modules, `29,758` lines):** `4,149 / 4,149` owned kernel constants (`2,801` `thmInfo`; `+8` `basisCount` helpers from [`patches/mark-xi-finite-rank.patch`](patches/mark-xi-finite-rank.patch)) audited at compile time via `Lean.collectAxioms` + `378` `#print axioms` checks reporting **`0` `sorryAx`**, **`0` custom axioms**;
  - **Mark XI** has 12 library modules and 4,447 lines. [CheckRelease](CheckRelease.lean) audits 687 roots and 27,240 reachable declarations. [CheckCoverage](CheckCoverage.lean) audits 688 roots and 27,241 reachable declarations, checks 62 public theorems and traces all four examples. [CheckExtensions](CheckExtensions.lean) audits 828 mathematical roots and 27,778 reachable declarations across 11 modules. It checks 18 named results, pins the full `53 → 13` conclusion and counts the 22 non-theorem [audit helpers](TwoLegAudit.lean) separately. All three audits require **zero `sorryAx`, `Ultrafilter`, `AlgebraicClosure` and `zorn` hits** throughout their transitive dependency graphs.
- **`16` zero-dependency Python falsification & Gearbox sweep probes** (`probes/*.py`, `exit 0`);
- **`Q^{200} \to Q^{179}` fixed-DAG `project-11` Effective Mordell ladder-floor audit** ([`patches/mordell_q179.patch`](patches/mordell_q179.patch): **`11.80%`** inner superelliptic exponent cut combined with **`22.50%`** unrounded `10f + 200` plane-curve transfer = **`31.65%`** reduction vs stock printed $4 \times 10^{16}[K:\mathbb{Q}]$ under unchanged hypotheses).

> **Terminology and mathematical scope**
> Mark XI combines an integral Witt polynomial on $\{1,p,q,pq\}$ with normalized ghost differentials and oriented Gaussian place selection at split primes. The triangle $\{5,13,37\}$ obstructs transitivity for the primary quadratic matching rule. With the same lift and selector held fixed, `completedPrimeDefect` certifies the chosen alignment with gaps $0$ and $\min(\log p,\log q)>0$.
> While "legs" borrows analogy from function-field shtukas (**Drinfeld**, **V. Lafforgue**, **Scholze–Weinstein**), this repository does **not** construct a moduli stack of geometric shtukas or a non-trivial geometric curve product $\operatorname{Spec}\mathbb{Z} \times_{\mathbb{F}_1} \operatorname{Spec}\mathbb{Z}$. Moreover, **"zorn = 0"** in `TwoLegAudit` denotes **zero Mathlib Zorn constants** (such as `zorn_subset`) in the transitive kernel expression DAG; standard `Classical.choice` remains permitted alongside `propext` and `Quot.sound`.

---

## 1. What Is New in `v2.0.0` (`Mark XI`: Two-Prime Truncated Big-Witt Shtarki)

### Upfront Architectural Fact: Global-over-$\mathbb{Z}$ Coupling vs. Universal Local Splitting

A central finding formalized in `Mark XI` (`ShtarkiBiPrimeBigWitt.lean` and `ShtarkiTwoLegExtensions.lean`) is **where** two-prime $\{1, p, q, pq\}$ big-Witt coupling lives and where it vanishes:

1. **Rational & Local Decoupling (`ShtarkiTwoLegExtensions.lean:177–256`):** Over any $\mathbb{Q}$-algebra, the ghost map trivializes $W_{\{1,p,q,pq\}}(R) \cong R^4$. Whenever $p \in R^\times$, `biPrimeWitt_splitEquiv_of_isUnit_p_apply` gives an explicit ring isomorphism $(\operatorname{Short.map}\;\operatorname{Short.first}, F_p) : W_{\{1,p,q,pq\}}(R) \xrightarrow{\sim} W_{\{1,q\}}(R) \times W_{\{1,q\}}(R)$; symmetrically, whenever $q \in R^\times$, `biPrimeWitt_splitEquiv_of_isUnit_q_apply` gives $(\operatorname{Short.first}, F_q) : W_{\{1,p,q,pq\}}(R) \xrightarrow{\sim} W_{\{1,p\}}(R) \times W_{\{1,p\}}(R)$ (`exists_nontrivial_idempotent_of_isUnit_p` / `_q`). Over $\mathbb{Z}/pq\mathbb{Z}$, Chinese Remainder splits the ring (`orthogonal`, `Wall #13A` — a structural property of coprime reduction). Because $ap + bq = 1$, every local ring inverts $p$ or $q$, so **$p$–$q$ Witt coupling is invisible in any single local ring or residue field**.
2. **Global $\mathbb{Z}$-Connectedness & Joint Carry Obstruction (`ShtarkiTwoLegExtensions.lean:258–361`):** Over $\mathbb{Z}$ (where neither $p$ nor $q$ is a unit), $W_{\{1,p,q,pq\}}(\mathbb{Z})$ admits **no nontrivial idempotents** (`biPrimeWitt_int_idempotent_trivial`). Furthermore, while a triangular polynomial shift of the top coordinate $w_{pq}$ can eliminate either one of $(F_p w)_q$ or $(F_q w)_p$ over $\mathbb{Z}$, **no common translation of $w_{pq}$ eliminates both Frobenius carries simultaneously** (`single_leg_straightening_vs_no_common_top_translation`).

### Summary of the Five `Mark XI` Implementation Modules, Four Bridges, & Referee Extensions

| Module(s) | Lines | Formalized Mathematics & Explicit Scope Boundaries |
| :--- | ---: | :--- |
| **`ShtarkiBiPrimeBigWitt.lean`** + **`...Bridge.lean`** *(Pillar 20)* | `453` + `253` | The iterated truncated big-Witt ring `BiPrimeWitt R p q := Short q (Short p R)` has an integral coordinate correction matching the ghosts $(\Phi_1,\Phi_p,\Phi_q,\Phi_{pq})$. The truncation-shifting Frobenius homomorphisms `Fp : BiPrimeWitt R p q →+* Short q R` and `Fq : BiPrimeWitt R p q →+* Short p R` have different target rings. Their composites with `Short.ghost` agree in `R` by [`ShtarkiBiPrimeBigWitt.commute`](ShtarkiBiPrimeBigWitt.lean#L210). On constant-ghost lifts the off-diagonal coordinate realizes Buium’s $q$-derivation. The triangular Jacobian minor in $(w_p,w_{pq})$ has determinant $p^2$. Other results include `tensor_zero`, `orthogonal` and `wieferich_1093`. |
| **`ShtarkiCrossLegWittWronskian.lean`** + **`...Bridge.lean`** *(Pillar 21)* | `374` + `71` | Formalizes the normalized ghost differential $D(\Phi_1)=1$, $D(\Phi_p)=D(\Phi_q)=D(\Phi_{pq})=0$ (`ghosts`) and the **elementary** characteristic-$p$ derivation and Wilson's-theorem identities: $D^{[p]} = E_p \pmod p$ (`D_power`), $D^{[p^2]} = 0 \pmod p$ (`blind_D`), $E_p^{[p]} = 0 \pmod p$ (`Wall #13B`, vanishing of $p-1$ consecutive integers / $\partial^p = 0$), and $E_p^{[q]}(w_{pq}) = -(q-1)! \equiv 1 \pmod q$ (`cross_power`). Links $\mathbb{F}_p$ and $\mathbb{F}_q$ readings explicitly through the shared integral polynomial certificate `lift_certificate` (`:360`), without claiming $D^{[p]}$ is a derivation over $\mathbb{Z}$. |
| **`ShtarkiTwoLegContinuousBundle.lean`** + **`...Bridge.lean`** *(Pillar 22)* | `235` + `71` | Symmetric two-leg normalization $L = \min(\log p, \log q)$, $(r_p, r_q) = (L/\log p, L/\log q) \in (0, 1]^2$ for all $p \neq q$ (`normalized`), modeling continuous `[0, 1]` dimension (**Murray–von Neumann**, **Connes–Consani**). Proves `Wall #15` (`slope_wall`, restricted strictly to the replicated `TV6b` coprime slope-matrix family via explicit `0`-`zorn` bases; matched to `modPrimeRankDropGen` in `CheckSlopeCompatibility.lean`), `Wall #16` (`integer_wall` / `irrational_ratio`, linear independence of $\log p, \log q$ over $\mathbb{Q}$ from unique factorization), and **nearest-integer** dyadic rounding `dyadic` ($\le \log p / 2^{n+1}$, contrasted with `ShtarkiCompletedGeometry`'s floor rounding $\le \log p / 2^n$). |
| **`ShtarkiArtinReciprocityOrientation.lean`** + **`...Bridge.lean`** *(Pillar 23)* | `253` + `152` | Unique primary Gaussian generator `primary_associate` ($\alpha \equiv 1 \pmod{2+2i}$), conjugation obstruction `wall14` (`Wall #14`: rational $(p, q)$ alone cannot orient a place), and **oriented-source relative canonical matching** $\{P_p, \bar P_p\} \leftrightarrow \{P_q, \bar P_q\}$ on unlabeled target residue maps (`split_maps`, `strict_swap`, `frobenius_on_sqrt` — local Euler factor only, not global Artin reciprocity). Proves consistency of higher 2-Sylow squaring depths (`consistent`) and evaluates the algebraic geometric series `depth_model = 9 / 14` for the **independent uniform cyclic 2-Sylow model** (making **no** unproved Chebotarev natural-density claim over prime pairs). |
| **`ShtarkiTwoLegMaster.lean`** + **`BridgeClient.lean`** + **`TwoLegAudit.lean`** *(Pillar 24)* | `1,305` + `43` + `135` | `ring_realization` and `frobenius_component` give the integral polynomial $P=a B_0+d A_0^q$ with $a^q+qd=a$. Its normalized iterated derivative and value recover the source and carry (`source_actual`, `observations`). `Carry269.first_blind` proves that every function of the source alone ties for $269\to5$. For a fixed selector represented by a `Frame`, `Frame.profile`, `Frame.lift_invariance`, `Frame.exact_mirror_gap` and `Frame.unique_balance` certify the aligned destination at normalized ranks. The [four examples](MARK_XI.md#closed-examples) include three core proofs and one extension. |
| **`ShtarkiTwoLegExtensions.lean`** | `1,102` | `CheckExtensions.lean` checks 18 named results among 140 declarations (121 theorems). They cover local ring splittings, integral idempotents, the common translation obstruction, Wieferich carries, canonical differentials, the Jacobian criterion and the $B=16$ unimodular construction. Wall 16 gives $\lvert a\log p-b\log q\rvert \ge 1/\max(p^a,q^b)$ for $a\ge1$, $b\ge0$. The [boundary witnesses](ShtarkiTwoLegExtensions.lean#L981) include $5\to61$, $5\to101$, $53\to13$ and $2549\to5$. The extension proves rational Legendre reciprocity and the specific $\{5,13,37\}$ quadratic obstruction. [`power_tied_carry_bridge`](ShtarkiTwoLegExtensions.lean#L1015) and [`carry_53_13_wired`](ShtarkiTwoLegExtensions.lean#L1053) apply the carry criterion after equal powered residues at one exponent. [Probe 16](probes/mark11_biprime_lambda_gluing_probe.py) checks 18,295 nonsquare edges through 4,000 and, in a separate sweep, 88 unique carry zeros among 1,543 pairs. |

### What Probe 16 establishes

Probe 16 checks the original 420 ordered pairs below 200, including 224 directed nonsquare pairs. A separate loop now reproduces the scope of DELTA’s external `matching_edges.csv` sweep directly in CI. It covers 269 split primes through 4,000 and verifies Gaussian matching symmetry on all 18,295 unordered nonsquare edges. The probe also checks the unit twist against the [modulo 8 criterion](ShtarkiTwoLegExtensions.lean#L866), including the [asymmetry at 5 and 17](ShtarkiTwoLegExtensions.lean#L909). The general Gaussian identity remains unproved in this development. [`split_prime_quadratic_reciprocity_symmetry`](ShtarkiTwoLegExtensions.lean#L845) proves ordinary rational Legendre reciprocity via Eisenstein’s lemma when at least one of the two distinct odd primes is 1 modulo 4.

For distinct split primes $p\le 3{,}000$ and $q\le 200$, **1,543 of 4,410 ordered pairs** give the same yes/no answer to $x^k=1$ at every tested depth. The tie hypothesis proves the equality of the power scores. The carry conditions $q\mid N(g)$ and $q\nmid g$ determine the destination. This unique-zero rule selects a place in **88** pairs, including 18 with equal source residues and 70 with unequal ones. All 88 have equal powered values at the quadratic exponent. Only 53 have equal values at every tested exponent. The [carry survey](MARK_XI.md#carry-survey) explains the other 35.

The **unique-zero rule** leaves 1,455 pairs (94.3%) unresolved. Three have two zero carries and 1,452 have two nonzero carries. Of the latter, 30 are equal and 1,422 are distinct. Only four pairs have identical source and carry observations at both places.

### Canonical `Walls #13–#16` Declaration & Formal-Scope Index (`Mark XI`)

13. **Wall #13 (`#13A–#13B`) — Coprime CRT Ring Decoupling & Characteristic-$p$ Iterated Derivation Vanishing**
    - [Wall 13A](ShtarkiBiPrimeBigWitt.lean#L333) uses `ShtarkiBiPrimeBigWitt.tensor_zero` and `ShtarkiBiPrimeBigWitt.orthogonal`. [Wall 13B](ShtarkiCrossLegWittWronskian.lean#L290) uses `ShtarkiCrossLegWittWronskian.blind_E` and `ShtarkiCrossLegWittWronskian.blind_D`.
    - **Scope Boundary:** `#13A` records standard CRT orthogonality on $(\mathbb{Z}/p\mathbb{Z}) \otimes_{\mathbb{Z}} (\mathbb{Z}/q\mathbb{Z}) = 0$ and $\mathbb{Z}/pq\mathbb{Z}$ (complemented by the local Witt splittings `biPrimeWitt_splitEquiv_of_isUnit_p_apply` / `_q_apply`); `#13B` is the elementary characteristic-$p$ vanishing $E_p^{[p]} = 0$ and $D^{[p^2]} = 0$ over $\mathbb{F}_p$.
14. **Wall #14 — Unoriented Rational-Prime Conjugation Symmetry & 3-Leg Quadratic-Rule Non-Coboundary Holonomy**
    - [`ShtarkiArtinReciprocityOrientation.wall14`](ShtarkiArtinReciprocityOrientation.lean#L101) gives the conjugation obstruction. [`ShtarkiTwoLegExtensions.triangle_5_13_37_holonomy_and_non_coboundary`](ShtarkiTwoLegExtensions.lean#L939) gives the three-edge obstruction.
    - Conjugation preserves primarity, so selection requires an oriented source. The triangle $\{5,13,37\}$ refutes three-leg transitivity **for the primary-normalized quadratic Euler-character matching rule**. Other transport rules remain possible. Scalar degree ratios still compose. Probe 16 finds 208,865 negative sign products among 417,239 nonsquare triangles (50.06%). Both signs occur in each of the eight residue triples modulo 8 for increasing primes. These are finite counts.
15. **Wall #15 — Replicated `TV6b` Bi-Prime Coprime Slope-Matrix Entropy Deficit**
    - [`ShtarkiTwoLegContinuousBundle.slope_wall`](ShtarkiTwoLegContinuousBundle.lean#L103) uses the rank statistic checked against `modPrimeRankDropGen` in [CheckSlopeCompatibility](CheckSlopeCompatibility.lean).
    - **Scope Boundary:** Quantifies **strictly over the replicated `TV6b` $2r \times 2r$ slope-matrix family** when distinct primes $p, q$ both divide $a + b$ ($\log 2 < \frac{1}{2}\log p + \frac{1}{2}\log q$ since $pq \ge 6 > 4$). Does **not** exclude unimodular integer block geometries such as `wall15_b16_gl3_f2_simultaneous_biprime_unimodular` ($\det = \pm 1$ over $\mathbb{Z}$, hence invertible modulo every prime).
16. **Wall #16 — Discrete Integer-Dimension Impossibility & Effective Two-Prime Logarithm Separation**
    - See [`ShtarkiTwoLegContinuousBundle.integer_wall`](ShtarkiTwoLegContinuousBundle.lean#L141), [`ShtarkiTwoLegContinuousBundle.irrational_ratio`](ShtarkiTwoLegContinuousBundle.lean#L153) and [`ShtarkiTwoLegExtensions.wall16_quantitative_effective_lower_bound`](ShtarkiTwoLegExtensions.lean#L511).
    - **Scope Boundary:** `integer_wall` / `irrational_ratio` reflect linear independence of $\log p$ and $\log q$ over $\mathbb{Q}$ from unique prime factorization (`p^a ≠ q^b` for $(a, b) \neq (0, 0)$); `wall16_quantitative_effective_lower_bound` adds the elementary mean-value lower bound $|a \log p - b \log q| \ge 1 / \max(p^a, q^b) > 0$ for $a \ge 1$ and all $b \ge 0$ (including $b = 0$).

---

## 2. Attribution, Provenance, & Verified Dependency Scope (`Mark X` + `Mark XI`)

| Component | Credit & Provenance | Verified Formal Status & Scope |
| :--- | :--- | :--- |
| **Underlying Planar `{0, 1}` 4-Cycle Arithmetic Geometry Discovery & Downstream `abc` / `Mordell` / `ERH` Architecture** | **Levent Alpöge / MIT (December 2026 Lean Release)** (upstream archive manifest `AndrewVSutherland/alpoge-anon-claude`, `Apache-2.0`; community exposition in Luke Sernau's `lsernau/abc-lean`; see [`NOTICE`](NOTICE)) | Clean-room reconstructed across `19` `Mark X` human-readable `Lean 4.34.1` modules (`0` imports from `P.*`/`Q.*` files). |
| **Two-Prime Truncated Big-Witt Shtarki (`Mark XI`), Oriented Place Selection & 3-Leg Quadratic Holonomy Obstruction, Alignment Certificates, & `0`-Zorn `basisCount` Finite-Stage Patch** | **Timothy E. Herbin (`Shtarki` / ScubaRC)** *(prior-art foundations: **Hesselholt** big Witt vectors, **Borger** $\Lambda$-rings, **Buium** $p$-derivations, **Murray–von Neumann** / **Connes–Consani** continuous `[0, 1]` rank)* | Kernel-proved across `11` mathematical `Mark XI` modules (`828` audited roots / `586` `thmInfo`, plus `22` metaprogramming inventory helpers in `TwoLegAudit.lean` outside the `828`-root sweep) + [`patches/mark-xi-finite-rank.patch`](patches/mark-xi-finite-rank.patch) on `ShtarkiCompletedGeometry.lean` (verified equivalent to `Module.finrank` in [`CheckRankCompatibility.lean`](CheckRankCompatibility.lean)). Certified at **`0` `sorryAx`, `0` `Ultrafilter`, `0` `AlgebraicClosure`, and `0` Mathlib `zorn` constants** across `27,778` reachable kernel declarations. |
| **Elimination of Project-Level Zorn Calls (`#1–#3`) & All `5` Ultrafilters (`Boxes 1 → 8`) + `0`-Zorn/`0`-Ultrafilter Chebyshev Sieve** | **Timothy E. Herbin (`Shtarki` / ScubaRC)** | **Two distinct audit denominators:** (1) `Lean.collectAxioms` over **100% of the `4,149` kernel constants defined across the `19` `Mark X` `Shtarki*` modules** (`getModuleIdxFor?`) certifies `0` `sorryAx` and only `[propext, Classical.choice, Quot.sound]`. (2) Transitive Mathlib expression-DAG walks (`getUsedConstants`, needed because Mathlib's `zorn_subset` is a theorem proved from `Classical.choice`, not an axiom) certify **`0` `Ultrafilter` and `0` Mathlib `zorn` constants** across `ShtarkiChebyshevPrimeSieve`, `ShtarkiCycle4Rigidity`, `ShtarkiLiouvilleZornFree`, the `v2`-patched `ShtarkiCompletedGeometry`, and the `34` pure Wronskian/schedule engines of `ShtarkiAbcUpperWaistAndWitt`. **Narrowed `Box 9` boundary:** the `9` `WittVector`-importing root declarations in `ShtarkiAbcUpperWaistAndWitt.lean` (enumerated at `:4145–4153` inside the `TransitiveDAGAudit` block `:4144–4172`) have `0` `Ultrafilter` and `0` `AlgebraicClosure` hits, while inheriting Mathlib's upstream `WittVector.wittStructureInt → ZMod.pow_card → Nat.card → Cardinal.toNat → zorn_subset` theorem. |
| **16-Wall Source-Indexed Formal Obstruction & Boundary Atlas (`Walls #1–#12` in `Mark X` + `Walls #13–#16` in `Mark XI`) + Concrete `B = 2` & `B = 16` (`M₈(ℤ)` `GL₃(𝔽₂)`) Fano Models** | **Timothy E. Herbin (`Shtarki` / ScubaRC)** | Kernel-proved across `Mark X` and `Mark XI`. Sections 1 and 4 record the exact Lean signature and formal-vs-prose scope boundary for all `16` walls. |
| **`AlgebraicClosure`-Free Witt-Coordinate Wronskian Elimination Over Finite `ZMod p` & Catalan `(1, 8, 9)` Threshold Sharpness** | **Timothy E. Herbin (`Shtarki` / ScubaRC)** | Kernel-proved in `ShtarkiAbcUpperWaistAndWitt.lean` (`25,966` transitive constants: `0` `Ultrafilter`, `0` `AlgebraicClosure`) and `ShtarkiAbcElementaryBridge.lean`. **Explicit `Box 9` sockets:** `shtarki_effective_rational_abc_tower3` and `shtarki_quantitative_triple_log_abc` (`:4024–4028`) take the two disclosed `ZMod p` interfaces `Stage1SiegelEliminationCert` and `UniformVanishingBudget` as explicit hypotheses; in `ShtarkiCycle4Rigidity.lean`, unbounded-`Z` modulo-`ℤ` expander closure (`P/M91195`) is likewise documented as external scope outside `Z = 0`. |
| **`Q^{200} \to Q^{179}` Fixed-DAG `project-11` Effective Mordell Audit (`11.80%` Ladder Cut + `22.50%` Unrounded Transfer = `31.65%` Combined)** | **Timothy E. Herbin (`Shtarki` / ScubaRC)** | Measures the sharp `28`-module ladder floor **`Q^{179}`** (`122 ≤ 179 ≤ 200`, `10.5%` scale-exponent cut; refuting an isolated-module `Q^9` preflight candidate at `P/M35315.lean:34` → `P/M29632.lean:114`) of stock `project-11` without refactoring its DAG. Unrounded `f' = 10 * f + 200` transfer (`22.50%`) plus the `11.80%` inner `f` cut yields $27{,}341{,}926{,}230{,}528{,}000[K:\mathbb{Q}] + 15{,}525{,}237{,}200$ vs printed $4 \times 10^{16}[K:\mathbb{Q}]$ (explicitly noting that Alpöge et al.'s `project-03` reaches $4 \times 10^{15}[K:\mathbb{Q}]$ and Sernau's refactored `lsernau/abc-lean` reaches $(15N(1+\log d))^{10^{15}}$). Distributed as [`patches/mordell_q179.patch`](patches/mordell_q179.patch) (`27,651` B, SHA-256 `7ccb11a19c803c69492f8e10c8febed0652245b731e939f40ec1d3d6476c93fc`). |

### Methodology & AI-Assistance Disclosure
Authored and directed by **Timothy E. Herbin** (Scuba Research Collective / `ScubaRC`, ORCID `0009-0003-3707-1216`) using a multi-model AI-assisted mathematical falsification, formalization, and adversarial three-lane refereeing workflow (`ZULU` / Gemini, `CHARLIE` / GPT, and `DELTA` / Claude). Every definition, lemma, and theorem is deterministically checked by the `Lean 4.34.1` kernel with `0` `sorryAx`, `0` custom axioms, and standard axioms `[propext, Classical.choice, Quot.sound]`.

---

## 3. Clean-Room Lean 4.34.1 Module Inventory (`31` Library Modules / `34,205` Lines + `8` Audit Scripts / `335` Lines)

### `Mark X` Foundation & 12-Wall Atlas (`19` Library Modules, `29,758` Lines, `4,149` Owned Constants)

| Module | Lines | SHA-256 Prefix | Status vs. `v1.0.1` |
| :--- | ---: | :--- | :--- |
| `ShtarkiCoreSpec.lean` | `599` | `9f83b47df2ddc95b…` | Unchanged |
| `ShtarkiWaist.lean` | `662` | `70ca60fd40c07a77…` | Unchanged |
| `ShtarkiTrackAlpha.lean` | `328` | `4c07009e9b8ad6d9…` | Unchanged |
| `ShtarkiZornFreeDegree.lean` | `882` | `9da40fb9ab5c5684…` | Unchanged |
| `ShtarkiCastelnuovoSeveri.lean` | `949` | `5303c7899fdba962…` | Unchanged |
| `ShtarkiAbcElementaryBridge.lean` | `1,539` | `33c860249c012191…` | Unchanged |
| `ShtarkiNoPositiveCycle.lean` | `638` | `815c9e70a0779a23…` | Unchanged |
| `ShtarkiMatroidCNOTWall.lean` | `540` | `5feb26953c4c4cdd…` | Unchanged |
| `ShtarkiFanoBlockEngine.lean` | `1,931` | `fd02f1d23d5883bd…` | Unchanged |
| `ShtarkiLimitAndSylvesterBridge.lean` | `1,461` | `a1e1cd16e9b4504e…` | Unchanged |
| `ShtarkiMultiCoinTowerVerdict.lean` | `1,522` | `763667f3aef3969b…` | Unchanged |
| `ShtarkiSylvesterFunctor.lean` | `2,280` | `f29090e126e0d679…` | Unchanged |
| `ShtarkiIncidenceToRosetta.lean` | `1,346` | `0b155e615ab8a015…` | Unchanged |
| `ShtarkiLiouvilleZornFree.lean` | `2,063` | `40012893006701a0…` | Unchanged |
| `ShtarkiCycle4Rigidity.lean` | `2,590` | `5a12ef33c5510485…` | Unchanged |
| `ShtarkiCompletedGeometry.lean` | `4,857` | `90ed99fea79a8b79…` | [`patches/mark-xi-finite-rank.patch`](patches/mark-xi-finite-rank.patch) (`basisCount` `0`-`zorn` finite rank) |
| `ShtarkiChebyshevPrimeSieve.lean` | `753` | `1bbb44b1bc9342ce…` | Unchanged |
| `ShtarkiAbcUpperWaistAndWitt.lean` | `4,174` | `37c68d0aef0321e3…` | Unchanged |
| `ShtarkiMaster.lean` | `644` | `d7be0a3b0cb876f6…` | Unchanged |

### `Mark XI` Two-Leg Core, Bridges, Referee Extensions, & Certification Scripts (`12` Library Modules / `4,447` Lines + `8` Scripts / `335` Lines)

| File | Role | Lines | Owned Decls (`thmInfo`) | SHA-256 Prefix |
| :--- | :--- | ---: | ---: | :--- |
| `ShtarkiBiPrimeBigWitt.lean` | Module 20: Integral $\{1,p,q,pq\}$ big-Witt ring | `453` | `104` (`66`) | `d1733af3c1c555d5…` |
| `ShtarkiCrossLegWittWronskian.lean` | Module 21: Dual ghost derivations & Wronskian lift | `374` | `53` (`44`) | `040eaf063a445442…` |
| `ShtarkiTwoLegContinuousBundle.lean` | Module 22: Symmetric `[0, 1]` rank balance & `Walls #15–#16` | `235` | `34` (`29`) | `eac17c2f3f9a27e3…` |
| `ShtarkiArtinReciprocityOrientation.lean` | Module 23: Primary Gaussian orientation & `9/14` cyclic series | `253` | `53` (`48`) | `6fec6363124a996e…` |
| `ShtarkiTwoLegMaster.lean` | Module 24: Integral Witt polynomial, mirror gap & 3 wired examples | `1,305` | `293` (`190`) | `f5ad6a0633bf45a4…` |
| `ShtarkiBiPrimeBigWittBridge.lean` | Bridge 20 interface & universal Witt laws | `253` | `58` (`31`) | `0ac666a16318bc86…` |
| `ShtarkiCrossLegWittWronskianBridge.lean` | Bridge 21 permutation & residual transport | `71` | `17` (`12`) | `37a748a3ee56c0aa…` |
| `ShtarkiTwoLegContinuousBundleBridge.lean` | Bridge 22 normalized weights & completed rank defects | `71` | `42` (`22`) | `e59db4c6194e963b…` |
| `ShtarkiArtinReciprocityOrientationBridge.lean` | Bridge 23 Gaussian primarity & Euler-sign product | `152` | `33` (`22`) | `3ad52713d448bed1…` |
| `BridgeClient.lean` | Combined upstream caller for coverage audit | `43` | `1` (`1`) | `7f685898853fa7f1…` |
| `ShtarkiTwoLegExtensions.lean` | `18` referee & Gearbox extension theorems (`CHARLIE` + `DELTA`, including `power_tied_carry_bridge` & `carry_53_13_wired`) | `1,102` | `140` (`121`) | `af7e2cd497f26662…` |
| `TwoLegAudit.lean` | Metaprogramming `0/0/0/0` transitive DAG & wiring verifier *(library inventory outside `828`-root sweep)* | `135` | `22` (`0`) | `83372cd0b9c16680…` |
| `CheckRelease.lean` / `CheckCoverage.lean` / `CheckExtensions.lean` / `CheckClient.lean` / `CheckRankCompatibility.lean` / `CheckSlopeCompatibility.lean` / `PrintBridgeSignatures.lean` / `PrintRelease.lean` | Standalone `-DwarningAsError=true` CI release, coverage (`62` public + `18` extension theorems and four proof traces), compatibility (`basisCount = Module.finrank`, `slope_basis = modPrimeRankDropGen`), and signature (`ci/*.txt`) verifiers | `335` | *(commands)* | *(all enforced in CI)* |

---

## 4. Canonical `Walls #1–#12` Declaration & Formal-Scope Index (`Mark X`, Preserved Unchanged)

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
     - `ShtarkiCore.directional_projection_four_epr_gap` (`:444`): `∀ (v₁ v₂ : ℝ), Real.sqrt 2 ≤ |(|v₁| - 1)| + |(|v₂| - 1)| + |(|v₁ + v₂| - Real.sqrt 2)| + |(|v₁ - v₂| - Real.sqrt 2)|` *(attained exactly along the segments $b = a - \sqrt{2}$, $0 \le a \le \sqrt{2}-1$, and their eight dihedral images)*.
     - `ShtarkiCore.jensen_strassen_directional_fork` (`:481`): for `v : Θ → ℝ × ℝ`, proves the two pointwise implications around `(2 + 2 * √2) * Real.log 2`:
       1. `∀ θ : Θ, |(v θ).1| ≤ 1 ∧ |(v θ).2| ≤ 1 ∧ |(v θ).1 + (v θ).2| ≤ √2 ∧ |(v θ).1 - (v θ).2| ≤ √2 → (|(v θ).1| + |(v θ).2| + |(v θ).1 + (v θ).2| + |(v θ).1 - (v θ).2|) * log 2 ≤ (2 + √2) * log 2`;
       2. `∀ θ : Θ, 1 ≤ |(v θ).1| ∧ 1 ≤ |(v θ).2| ∧ √2 ≤ |(v θ).1 + (v θ).2| ∧ √2 ≤ |(v θ).1 - (v θ).2| → (2 + 3 * √2) * log 2 ≤ (|(v θ).1| + |(v θ).2| + |(v θ).1 + (v θ).2| + |(v θ).1 - (v θ).2|) * log 2`.
   - **External / Prose Boundary:** Retains the pointwise 4-direction domination hypotheses on `v θ`, separating the sum from `(2 + 2√2) log 2` by `√2 log 2` on each side; does not quantify over abstract `AdmissiblePlanarFlat`.
8. **Wall #8 — Conditional Steiner Lower-Bound Inequality** *(`ShtarkiCoreSpec.lean:501`)*
   - **Declaration:** `ShtarkiCore.steiner_cut_dominates_crofton_violates_add` (`ShtarkiCoreSpec.lean:507`, `#print axioms` `:597`)
   - **Exact Lean Signature:** `∀ {N : ℕ}, 2 ≤ N → ∀ {V_N : ℝ}, (1 - Real.sqrt 2 / 2) * ((N : ℝ) + 1) * Real.log 2 + Real.sqrt 2 * Real.log ((2 : ℝ) ^ N + 1) ≤ V_N → ((N : ℝ) + (1 + Real.sqrt 2 / 2)) * Real.log 2 < V_N`.
   - **External / Prose Boundary:** Takes the Cauchy–Crofton lower bound `hdom` as an explicit hypothesis (the scalar inequality itself holds strictly for `N ≥ 1` with equality at `N = 0` via margin `√2 · log((2^N + 1) / 2^((N + 2) / 2))`, so `2 ≤ N` is sufficient rather than minimal, while the `+ 1` inside `log(2^N + 1)` is load-bearing for `N ≤ 2`); geometric integration deriving `hdom` for planar Steiner networks is in `probes/lane2_planar_flow_probe.py`, not Lean.
9. **Wall #9 — 1D Subspace Diagonal Slope-Slice Collapse** *(`ShtarkiCoreSpec.lean:562, 565`)*
   - **Declaration:** `ShtarkiCore.fiberwise_1d_slope_collapse` (`ShtarkiCoreSpec.lean:570`, `#print axioms` `:599`; with `def slopeSlice1D {K : Type*} [Field K] (U₁ U₂ : Submodule K K) (p : K) : Set K := {x : K | x ∈ U₁ ∧ -p * x ∈ U₂}` at `:562`)
   - **Exact Lean Signature:** `∀ {K : Type*} [Field K] (U₁ U₂ : Submodule K K) {p : K}, p ≠ 0 → slopeSlice1D U₁ U₂ p = (U₁ ⊓ U₂ : Set K)`.
   - **External / Prose Boundary:** Exact identity for 1D subspaces `U₁, U₂ ≤ K¹`; extension to product/measurable fiberwise models and Castelnuovo–Severi (`P/M99299`) is architectural commentary.
10. **Wall #10 — 2-Coin CNOT Gram Determinant & Real Inner-Product-Space No-Go** *(`ShtarkiMatroidCNOTWall.lean:273, 332`, `#print axioms` `:538–539`)*
    - **Declarations:** `ShtarkiMatroidCNOTWall.cnot_gram_matrix_det_eq_neg_one` (`:273`) & `ShtarkiMatroidCNOTWall.w887255_classical_hilbert_cnot_nogo` (`:332`)
    - **Exact Lean Signature:** `cnotGramMatrix.det = -1`, and `∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H], ¬ ∃ (v a b d : H)` satisfying the 10 norm/inner-product equations (`:335–344`).
    - **External / Prose Boundary:** Deriving those 10 moment equations from `w887255`'s `pair + context + CNOT/SWAP move` axioms sits in prose / `probes/mountain4_w887255_probe.py`.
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

## 5. Reproducing Verification (`Mark X` + `Mark XI`) & $Q^{200} \to Q^{179}$ Mordell Provenance

### Build All `31` Clean-Room Library Modules, Run All `Mark XI` Kernel Audits, & Execute All `16` Python Probes
```bash
bash scripts/check_mark_xi_base.sh
lake exe cache get
LEAN_NUM_THREADS=2 lake build ShtarkiMaster --no-ansi --wfail
lake env lean -DwarningAsError=true CheckRelease.lean
lake env lean -DwarningAsError=true CheckCoverage.lean
lake env lean -DwarningAsError=true CheckExtensions.lean
lake env lean -DwarningAsError=true CheckRankCompatibility.lean
lake env lean -DwarningAsError=true CheckSlopeCompatibility.lean
for f in probes/*.py; do python3 "$f"; done
```

### Reproduce the $Q^{200} \to Q^{179}$ Effective Mordell Ladder-Floor Audit (`patches/mordell_q179.patch`)
1. Unpack the upstream `Arithmetic/project-11` directory slices from `AndrewVSutherland/alpoge-anon-claude` commit `91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14` (`original/tarballs.sha256` — `7` of the `14` upstream `.tar.gz` directory slices cover `project-11` among the `15` Lean projects: `part1` `da4b01cf…`, `part9` `2b7d50fa…`, `part10` `2806b4b5…`, `part11` `d2cef27a…`, `part12` `824760f2…`, `part13` `5ceffdf3…`, `part14` `9b63fb31…`).
2. Apply `patches/mordell_q179.patch` (`patch -p1 < patches/mordell_q179.patch`; modifies strictly `15` files, leaving `src/Statements/MordellPlaneCurves.lean` untouched at SHA-256 `054db6496b3217dd2dca3cfe5888795d76998dc26bc5b979099887438673d3c8`; `P/M00823.lean` swaps `generalize` for `let` + `clear_value` to avoid unary `Nat.add` recursion on `+ 1552523700`) and run `python3 scripts/build_mordell_q9_fast.py /path/to/project-11`.
3. Under **100% unchanged hypotheses**, `Lean 4.34.1` verifies `w363960.w765667_q179 : MordellPlaneCurves.StatementQ179` (`[propext, Classical.choice, Quot.sound]`): the `Q^{200} \to Q^{179}` cut tightens the superelliptic exponent `f` by **$11.80\%$** ($31 \times 10^{14} d \to 2{,}734{,}192{,}623{,}052{,}800\,d + 1{,}552{,}523{,}700$), and applying `f' = 10f + 200` without stock `P/M00823`'s $3.1 \times 10^{16} \to 4 \times 10^{16}$ rounding slack ($22.50\%$) yields **$27{,}341{,}926{,}230{,}528{,}000[K : \mathbb{Q}] + 15{,}525{,}237{,}200$** ($31.65\%$ / $1.463\times$ combined reduction vs printed $4 \times 10^{16}[K : \mathbb{Q}]$ for all $[K : \mathbb{Q}] \ge 1$; verified locally via a `5`-stage `0 → 2,698` build chain comprising `2,251` cold-built upstream modules + `447` downstream modules rebuilt onto the `Q^{179}` tree in `267.7 min` active build time across a `286 min` wall-clock window).

---

## 6. Key References & Prior Art

- **Levent Alpöge et al.** (December 2026), Lean 4 archive of planar `{0, 1}` arithmetic Gaussian geometry and effective Diophantine consequences; archived in **Andrew V. Sutherland**, [`AndrewVSutherland/alpoge-anon-claude`](https://github.com/AndrewVSutherland/alpoge-anon-claude), and simplified in **Luke Sernau**, [`lsernau/abc-lean`](https://github.com/lsernau/abc-lean).
- **James Borger**, *$\Lambda$-rings and the field with one element* (arXiv:0906.3146), and *The basic geometry of Witt vectors, I–II* (Algebra & Number Theory, 2011) — commuting prime Frobenius lifts as $\Lambda$-structures.
- **Lars Hesselholt**, *The big de Rham–Witt complex* (Acta Math. 214, 2015) — truncated big Witt rings $W_S(R)$ on divisor-closed truncation sets such as $S = \{1, p, q, pq\}$.
- **Alexandru Buium**, *Arithmetic Differential Equations* (AMS Math. Surveys and Monographs 118, 2005) — $p$-derivations $\delta_p(a) = (a - a^p)/p$ and arithmetic jet coordinates.
- **Francis J. Murray & John von Neumann**, *On rings of operators* (Ann. of Math. 37, 1936), and **Alain Connes & Caterina Consani**, *Geometry of the arithmetic site* (Adv. Math. 291, 2016) — continuous `[0, 1]` dimension functions on modular ortholattices / completed rank spaces.
- **Vladimir Drinfeld** (1987), **Vincent Lafforgue** (2018), and **Peter Scholze & Jared Weinstein** (*Berkeley Lectures on $p$-adic Geometry*, 2020) — multi-leg geometric shtukas (cited to contrast full moduli-stack shtukas with the present truncated big-Witt / completed-defect `Shtarki` construction).
