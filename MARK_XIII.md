# Mark XIII RC4 · Cycle holonomy, Frobenius and Witt descent

[Two-field note](paper/two_field_cycle_holonomy_note.pdf) ·
[Verification case study](paper/adversarial_multi_agent_math_verification.pdf) ·
[Probe 18](probes/mark13_two_field_cycle_holonomy_probe.py) ·
[Lean audit](CheckMarkXIII.lean) · [Mathlib staging guide](mathlib4_pr/MATHLIB4_PR_GUIDE.md)

The `v4.0.0-rc` branch adds three Lean 4.34.1 modules to the
[frozen v3.0.0 library](https://doi.org/10.5281/zenodo.25555458).
The [base check](scripts/check_mark_xiii_base.py) verifies the tag and ancestry at
`d849ddf05286239f4d570c4a509b8aac2e1ae602`, the list of 36 old and three new roots,
and the bytes of all 36 old modules, `lean-toolchain` and `lake-manifest.json`.

| New module | Declarations | Theorems | Checked signatures |
| --- | ---: | ---: | ---: |
| [30 · Frobenius descent](ShtarkiFrobeniusDescent.lean) | 27 | 17 | 6 |
| [31 · Gaussian and Eisenstein walks](ShtarkiEisensteinCubicHolonomy.lean) | 279 | 206 | 20 |
| [32 · Witt coordinates and monodromy](ShtarkiMultiLegLambdaAndMonodromy.lean) | 265 | 161 | 21 |
| **Total** | **571** | **384** | **47** |

The `Declarations` and `Theorems` columns report the post-elaboration `.olean` counts printed by
`TwoLegAudit.check` from `env.header.moduleData[idx]!.constants` (`data.constants.size` and
the number of `.thmInfo` entries), which include compiler-generated equational, matcher,
projection and structural-recursion auxiliaries alongside surface source declarations (for
comparison, surface declaration/theorem headers in the `.lean` source are `20 / 9` in Module 30,
`137 / 86` — or `146 / 95` counting local instances and auxiliary blocks — in Module 31, and
`114 / 65` in Module 32).

## What the theorems say

### Frobenius on lines and integral blocks

The matrix image theorem assumes a ring automorphism and a subset invariant in both
directions. The line criterion uses a field endomorphism. At an inert prime, keeping
the line fixed and twisting the row changes the image from zero to the entire field.
At 7 a witness gives `2i`. The split calculation takes a root in the prime field.

On `GaussianMod p × GaussianMod p` both integral blocks commute with coordinatewise
Frobenius at every prime and satisfy `J² = −I` and `Jω² + Jω + I = 0`. The eigensheet
decomposition concerns Gaussian `J` for `p ≠ 2`. Its positive oriented line has
eigenvalue `−i`. There is no general splitting assertion here for the companion block.

### Two kinds of closed walk

**Adjacent primes must be distinct, including the closing edge.** Generators may
depend on the visit. Nonadjacent repetitions are allowed.

* In the Gaussian case, `gaussian_all_cycle_score_product` regroups factors directly in
  `ℤ[i]`. On square edges the two places tie. On nonsquare edges the matching is
  reversible, and the frozen Mark XII theorem gives the rational quartic product.
  The endpoint laws and `repeated_walk_5_13_5_41_5_invariant` are formal.
  The note deduces that conjugating every visit to one prime multiplies the product
  by `(−1)^d`, counting nonsquare incidences with multiplicity. On simple cycles,
  invariance under all prime flips forces constant edge labels. Flipping one visit
  can differ from flipping all visits to that prime.
* For supplied primary Eisenstein generators of distinct split prime norms,
  `jacobi3E_eq_gen` fixes the sign `J = +π` by convolution and reduction modulo 3.
  Cubic reciprocity yields the matching criterion in both directions. On mutual
  cubic nonresidue edges the sign is `−μₚ(q)μ_q(p)`. The cycle proof invokes
  `abstract_signed_cycle_regroup`, an integer product identity. A vertex contributes
  `+1` exactly when the product of its neighbors is a cube. The character tests here
  apply to units. The checker includes the adjacent-7 counterexample to omitting
  distinctness.
* Lean certifies the witnesses `(13,19,43)` and `7 → 37 → 13 → 61 → 7`.
  Probe 18 establishes minimality by finite search. The negative triangle uniquely
  minimizes maximum and sum. The negative chordless quadrilateral uniquely minimizes
  maximum, up to rotation and reversal.

### Witt coordinates and the direction of transport

`MultiPrimeWitt ps R` iterates `Short` for any finite prime list. Its ghosts use
Boolean selections. For `[p,p]` there are four selections but three divisors of `p²`.
The divisor-set interpretation requires `ps.Nodup`. An all-length comparison with a
separate divisor-set functor and order independence remain outside the proof.

`multi_leg_frobenius_commute` commutes the first two projections over an arbitrary
tail. `frobAfter_map` gives naturality at a specified position.
`fourLegHypercube_equiv_and_ghosts` assumes pairwise distinct `p,q,r` and `s`
coprime to `pqr`. For the order `[s,r,q,p]` it gives a type equivalence and all 16
ghost formulas over any commutative ring. Coordinate operations need not be
pointwise. The top shift evaluates a classically chosen integral polynomial without
division in the base ring. Ghost injectivity is proved for Gaussian integers.

`relayWalk` determines whether `twistedWittTransport` applies identity or conjugation;
one-way coupling therefore holds by definition of `twistedWittTransport`.
The transport theorem gives composition and Frobenius equivariance. Restriction
compatibility follows separately from `resAfter_map`. No prediction of the edge sign
from Witt carries is needed or ruled out in general.

`moebius_galois_descent_multiPrimeWitt` assumes the relay outcome. The walk may be
open and its vertices need have no relation to the prime list. A preserved sheet fixes
the full Gaussian fiber. Because a flip negates the `Bool` component by construction,
no pair `(sheet,w)` is fixed on the total product. The substantive algebraic content is
the standard Galois-descent characterization on the Witt fiber: a vector is fixed by
conjugation if and only if it has a unique integral preimage in `MultiPrimeWitt ps ℤ`,
equivalently if every Boolean-indexed ghost has zero imaginary part.

For `5 → 13 → 41 → 17 → 5` the computed edges give a flip, and the fixed fiber is
also characterized by the 16 Witt coordinates having zero imaginary part. One lap
moves a base ghost from `1+i` to `1−i`. The trace is fixed and two laps restore the
vector. The four-step vertex-coboundary clause is a definitional telescoping identity
valid for arbitrary equivalences on any type (recorded as a boundary rather than a
property of Witt carries); on `ps4 = [17,41,13,5]` it rules out writing the nontrivial
one-lap map in vertex-coboundary form.

## Reproducing the papers

Run `python3 probes/mark13_two_field_cycle_holonomy_probe.py`. The standard-library
probe evaluates the two directions separately, checks 542 cubic Jacobi sums, exercises
repeated visits and enumerates simple cycles of lengths 3 through 7 up to rotation
and reversal. It checks every row in Table 1 of the [note](paper/two_field_cycle_holonomy_note.tex).

| Sample | Negative | Total |
| --- | ---: | ---: |
| Nonsquare triangles through 4,000 | 208,865 | 417,239 |
| Nonsquare simple cycles through 97 | 1,599 | 3,267 |
| Mutual cubic triangles through 4,000 | 148,638 | 298,544 |
| Mutual cubic simple cycles through 103 | 1,315 | 2,614 |

The observed mutual cubic fraction is 16,483 of 36,585 pairs. The note's `4/9`
density argument fixes one split prime. The two-variable asymptotic remains open.
Opposite signs with the same residues modulo 8 disprove determination by those residues.

The controls specify edge conditions, generator choices, candidate functions and both
directions. Reversible quadratic matching occurs in the Eisenstein sample.
The Gaussian quartic control changes sign on reversal for 2,895 of 5,453 triangles.
RC3 replaces the undocumented 208-triangle relative sample with a deterministic
minimum-height lift search for all 129 primes congruent to 1 modulo 8 through 4,000.
It yields 43,543 triangles, with 16,266 sign changes under reversal.

The [retrospective case study](paper/adversarial_multi_agent_math_verification.tex)
distinguishes source evidence from the author's account of the review. Probe 18
recounts the carry predicates and the bounded carrier search with and without the
fixed place. It also reproduces the quadratic control at both prime bounds, 600
and 4,000.

Build the PDFs with `bash scripts/build_mark_xiii_papers.sh`. Use `--check` for a
byte comparison on the same TeX distribution and fonts (pdfTeX 1.40.25, TeX Live
2023/Debian on Ubuntu 24.04, Latin Modern and microtype). Each paper builds in three passes.

## Transitive kernel audits

[CI](.github/workflows/verify.yml) checks 47 distinct theorem names, their module
owners and the [signature snapshot](ci/MarkXIIISignatures.txt). It follows proof
dependencies from the Gaussian score product, the cubic cycle formula and the
four-prime descent theorem. The full audit separately follows declaration types
and values, including private proofs. Allowed axioms are `Quot.sound`,
`Classical.choice` and `propext`. The four tests below match reachable names
case-insensitively. They cannot detect an equivalent argument under other names.

| Transitive Kernel Audit | Audited Modules | Owned Roots (`thmInfo`) | Reachable Kernel Decls | `sorryAx` / `Ultrafilter` / `AlgebraicClosure` / `zorn` |
| :--- | ---: | ---: | ---: | :---: |
| `CheckRelease.lean` (`Mark XI` core) | `9` | `687` (`464`) | `27,240` | `0 / 0 / 0 / 0` |
| `CheckExtensions.lean` (`+ ShtarkiTwoLegExtensions`) | `11` | `828` (`586`) | `27,778` | `0 / 0 / 0 / 0` |
| `CheckMarkXII.lean` (`+ 5 Mark XII modules`, `42` checks) | `16` | `1,423` (`1,015`) | `29,807` | `0 / 0 / 0 / 0` |
| **`CheckMarkXIII.lean` (`+ 3 Mark XIII modules`, `47` new checks)** | **`19`** | **`1,994` (`1,399`)** | **`30,425`** | **`0 / 0 / 0 / 0`** |

The [standalone proof](mathlib4_pr/RationalQuarticReciprocityAndHolonomy.lean)
and its three staged modules compile in isolation from Shtarki. The direct
convolution argument uses finite rings. Standard Mathlib reciprocity dependencies
reach algebraic closures, cyclotomic constructions and Zorn's lemma. These
standalone roots are outside the table.

To reproduce the RC4 checks with full Git history, tags, Python 3.11+ and the pinned
Lean dependencies, run the following from the repository root.

```bash
set -euo pipefail
python3 scripts/check_mark_xiii_base.py
lake build ShtarkiMaster --wfail
lake env lean -DwarningAsError=true CheckMarkXIII.lean | tee CheckMarkXIII.log
sed -n '/^BEGIN MARK XIII SIGNATURES$/,/^END MARK XIII SIGNATURES$/p' CheckMarkXIII.log |
  diff -u ci/MarkXIIISignatures.txt -
lake env python3 mathlib4_pr/check_standalone.py
python3 probes/mark13_two_field_cycle_holonomy_probe.py
```
