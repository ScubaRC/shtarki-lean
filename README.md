# Shtarki — Ultralimit-Free Arithmetic Gaussian Geometry, Twelve Formal Impossibility Walls, and a Kernel-Verified $Q^{179}$ Effective Mordell Tightening in Lean 4

[![DOI](https://zenodo.org/badge/github/1507480662.svg)](https://doi.org/10.5281/zenodo.25541566)
[![Lean 4.34.1 Kernel & Zero-Sorry Audit](https://github.com/ScubaRC/shtarki-lean/actions/workflows/verify.yml/badge.svg)](https://github.com/ScubaRC/shtarki-lean/actions/workflows/verify.yml)

**Author:** Timothy E. Herbin ([ORCID `0009-0003-3707-1216`](https://orcid.org/0009-0003-3707-1216))  
**Affiliation:** Scuba Research Collective (`ScubaRC`)  
**DOI (`v1.0.0`):** [`10.5281/zenodo.25541567`](https://doi.org/10.5281/zenodo.25541567) (Concept DOI: [`10.5281/zenodo.25541566`](https://doi.org/10.5281/zenodo.25541566))  
**Toolchain:** `Lean 4.34.1` (`Mathlib4` commit `d13f23b723b8a846827a245b89c10fc7d3f11612`)  
**Verification Bar:** `19` clean-room `.lean` modules (`29,654` lines, `1,023` theorems & lemmas, `378` `#print axioms` audits, **`0` `sorry`**, **`0` custom axioms**, **`0` compiler warnings**) + `15` zero-dependency Python probes (`exit 0`) + full `2,698 / 2,698`-module native Linux kernel verification of the sharp $Q^{179}$ Effective Mordell tightening.

---

## 1. Attribution & Provenance

| Component | Credit & Provenance | Status |
| :--- | :--- | :--- |
| **Underlying Planar `{0, 1}` 4-Cycle Arithmetic Geometry Discovery & Downstream `abc` / `Mordell` / `ERH` Architecture** | **Levent Alpöge / MIT (December 2026 Lean Release)** (and community exposition in Luke Sernau's `lsernau/abc-lean`) | Clean-room reconstructed across `19` human-readable `Lean 4.34.1` modules (`0` imports from obfuscated `P.*`/`Q.*` files). |
| **Elimination of All 3 Zorn's Lemma Calls & All 5 Ultrafilters (`Boxes 1 → 8`) + `0`-Zorn/`0`-Ultrafilter Chebyshev Sieve** | **Timothy E. Herbin (`Shtarki` / ScubaRC)** | Certified by compile-time `Lean.Environment` proof-DAG audits over `17,253`–`20,105` transitive kernel constants (`0` `Ultrafilter`, `0` `zorn`). |
| **12-Wall Formal Impossibility Atlas + Concrete `B = 2` & `B = 16` (`M₈(ℤ)` `GL₃(𝔽₂)`) Fano Models** | **Timothy E. Herbin (`Shtarki` / ScubaRC)** | Kernel-proved across `ShtarkiCoreSpec`, `ShtarkiTrackAlpha`, `ShtarkiMatroidCNOTWall`, `ShtarkiFanoBlockEngine`, and `ShtarkiMultiCoinTowerVerdict`. |
| **`AlgebraicClosure`-Free Witt-Coordinate Wronskian Elimination Over Finite `ZMod p` & Catalan `(1, 8, 9)` Threshold Sharpness** | **Timothy E. Herbin (`Shtarki` / ScubaRC)** | Kernel-proved in `ShtarkiAbcUpperWaistAndWitt.lean` (`25,966` constants audited: `0` `Ultrafilter`, `0` `AlgebraicClosure`) and `ShtarkiAbcElementaryBridge.lean`. |
| **Sharp $Q^{179}$ Effective Mordell Exponent Tightening (`31.65%` Reduction) & Kernel Refutation of $Q^9$ Mirage** | **Timothy E. Herbin (`Shtarki` / ScubaRC)** | Verified end-to-end across all `2,698 / 2,698` `project-11` modules (`patches/mordell_q179.patch`; zero MIT source files redistributed). |

### Methodology & AI-Assistance Disclosure
Authored and directed by **Timothy E. Herbin** (Scuba Research Collective / `ScubaRC`, ORCID `0009-0003-3707-1216`) using an adversarial multi-agent mathematical falsification, formalization, and red-team refereeing workflow in Google Antigravity (Gemini Carbon). Every definition, lemma, and theorem is deterministically checked by the `Lean 4.34.1` kernel with `0` `sorry`, `0` custom axioms, and standard axioms `[propext, Classical.choice, Quot.sound]`.

---

## 2. Clean-Room Lean 4.34.1 Module Inventory (`29,654` Lines)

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
| `ShtarkiMaster.lean` | `587` | `7090a0ffb2d557f8…` |

---

## 3. Reproducing Verification

### Build All 19 Clean-Room Modules
```bash
lake exe cache get
lake build ShtarkiMaster
```

### Run All 15 Zero-Dependency Python Falsification Probes
```bash
for f in probes/*.py; do python3 "$f"; done
```

### Reproduce the $Q^{179}$ Effective Mordell Kernel Tightening (`patches/mordell_q179.patch`)
Apply `patches/mordell_q179.patch` on top of Alpöge/MIT's `Arithmetic/project-11` root directory (`patch -p1 < patches/mordell_q179.patch`): under **100% unchanged hypotheses** (`Statements/MordellPlaneCurves.lean` unmodified), Lean 4.34.1 kernel-verifies `w363960.w765667_q179 : MordellPlaneCurves.StatementQ179`, tightening the published additive height exponent from $4 \times 10^{16}[K : \mathbb{Q}]$ to **$27{,}341{,}926{,}230{,}528{,}000[K : \mathbb{Q}] + 15{,}525{,}237{,}200$** ($31.65\%$ reduction).
