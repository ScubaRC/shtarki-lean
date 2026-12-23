# Mark XI · Two prime legs in Lean 4.34.1

[Master](ShtarkiTwoLegMaster.lean) · [Public signatures](ci/ReleaseSignatures.txt) · [Bridge signatures](ci/BridgeSignatures.txt) · [Release audit](CheckRelease.lean) · [CI workflow](.github/workflows/verify.yml)

The master constructs a single integral Witt polynomial. Its normalized iterated derivative recovers the evaluated source and its value recovers the carry. A unique zero of a score determines one of the two target places. With both places measured on the same completed steps, the selected gap is zero and the reflected gap is $\min(\log p,\log q)>0$.

## Closed examples

Each proof begins with the conjugate of the recovered destination. In the table, $i\mapsto t$ describes the selected residue map and $r-1\equiv t\bmod q$.

| Proof | Test | Selected $t$ | Destination | $r$ | Gaps |
|---|---|---:|---|---:|---|
| [`CarryExample.wired`](ShtarkiTwoLegMaster.lean#L1207) · $269\to5$ | Zero of the carry | 2 | $-1-2i$ | $-187$ | $0,\log 5$ |
| [`QuadraticExample.wired`](ShtarkiTwoLegMaster.lean#L1241) · $5\to13$ | Quadratic residue | 5 | $3+2i$ | $-7$ | $0,\log 5$ |
| [`DepthExample.wired`](ShtarkiTwoLegMaster.lean#L1294) · $5\to29$ | Fourth power after a quadratic tie | 12 | $-5-2i$ | $13$ | $0,\log 5$ |
| [`carry_53_13_wired`](ShtarkiTwoLegExtensions.lean#L1053) · $53\to13$ | Zero of the carry after equal cubes | 5 | $3+2i$ | $-189$ | $0,\log 13$ |

For $269\to5$, the source is $a=-13+10i$ and $a^5+5d=a$ with $d=-235144+32392i$. The roots $2,3$ give **source values $(2,2)$**, **carry values $(0,2)$**, and **conjugated carry values $(2,0)$**. [`first_blind`](ShtarkiTwoLegMaster.lean#L740) quantifies over every function of the first observation alone. [`split`](ShtarkiTwoLegMaster.lean#L1189) evaluates the two observations from the same polynomial. The representative $g=1+2i$ is congruent to $d$ modulo 5. [`measured_gap`](ShtarkiTwoLegMaster.lean#L1221) gives the exact gaps on ranks $(\log 5/\log269,1)$.

For $53\to13$, the source $7+2i$ gives **distinct source values $(4,10)$** at roots $5,8$. Both cubes are $12$ and both sixth powers are $1$. The carry values $(0,1)$ select the first root. The [extension proof](ShtarkiTwoLegExtensions.lean#L1053) uses the equality at exponent 3 and identifies the lift $-189$.

## Reproduce the checks

Use Lean 4.34.1 and the pinned Mathlib revision in [the manifest](lake-manifest.json). From a checkout with the [v1.0.1 tag](https://github.com/ScubaRC/shtarki-lean/tree/v1.0.1) available, run

```sh
bash scripts/check_mark_xi_base.sh
lake exe cache get
LEAN_NUM_THREADS=2 lake build ShtarkiMaster --no-ansi --wfail
lake env lean -DwarningAsError=true CheckRelease.lean
lake env lean -DwarningAsError=true CheckCoverage.lean
lake env lean -DwarningAsError=true CheckExtensions.lean
lake env lean -DwarningAsError=true CheckClient.lean
lake env lean -DwarningAsError=true CheckRankCompatibility.lean
lake env lean -DwarningAsError=true CheckSlopeCompatibility.lean
python3 probes/mark11_biprime_lambda_gluing_probe.py
```

The [base check](scripts/check_mark_xi_base.sh) pins commit `952b4a94c0161f6b14a9c81d5d09706bf1523268`, checks all [19 source hashes](ci/v1.0.1.sha256), applies the versioned patch in a temporary directory and compares the results to the RC tree. It also checks the toolchain and dependency lockfile. The branch already contains the patch.

The original 19-module kernel sweep covers 4,149 constants with the v2 geometry, including 2,801 theorems. The workflow retains all 378 printed axiom checks and runs all 16 Python probes (including `probes/mark11_biprime_lambda_gluing_probe.py`). It compares the printed bridge and release signatures with the reports under [ci](ci). The separate Mark XI audit has its own root set and dependency graph.

## What the audit establishes

[`CheckRelease.lean`](CheckRelease.lean) and [`TwoLegAudit.lean`](TwoLegAudit.lean) are unchanged from the bridge draft. Each of the five implementation modules and four bridges must be present and contain theorems. Every declaration owned by them is a root, including private and compiler-generated declarations. The audit checks axioms and walks kernel dependencies of types and bodies. It rejects case-insensitive occurrences of `sorryAx`, `Ultrafilter`, `AlgebraicClosure` and `zorn` in reachable names. Only `propext`, `Classical.choice` and `Quot.sound` are permitted axioms.

| Check | Root declarations | Reachable declarations | Four forbidden counts |
|---|---:|---:|---|
| `CheckRelease` | 687 | 27,240 | 0 / 0 / 0 / 0 |
| [`CheckCoverage`](CheckCoverage.lean) including [`BridgeClient`](BridgeClient.lean) | 688 | 27,241 | 0 / 0 / 0 / 0 |
| [`CheckExtensions`](CheckExtensions.lean) including [`ShtarkiTwoLegExtensions`](ShtarkiTwoLegExtensions.lean) | 828 | 27,778 | 0 / 0 / 0 / 0 |

`CheckExtensions` verifies the separate inventory of 22 constants and zero theorems from `TwoLegAudit.lean`. These helpers are outside the 828 mathematical roots.

`CheckRelease` requires each of the two original endpoints to reach a theorem in **each** of Modules 20–23 and each of the four bridges. `CheckCoverage` checks 62 public theorems and traces named dependencies from the proof bodies of all four examples. The transitive audit in that script retains its 688 core and client roots.

`CheckExtensions` checks 18 named theorems and type-checks the complete `carry_53_13_wired` conclusion, including exponent 3, the destination and the CRT lift. The [proof trace](CheckCoverage.lean#L116) requires 16 named results. They include `power_tied_carry_bridge`, `build_readout`, `ring_realization`, `carry_separates`, `assemble`, `identify`, `measure`, `Frame.profile` and `Frame.exact_mirror_gap`. CI requires the trace to succeed.

### Compatibility with the frozen geometry

Only [`ShtarkiCompletedGeometry.lean`](ShtarkiCompletedGeometry.lean) differs among the 19 v2 copies. The [v2 patch](patches/mark-xi-finite-rank.patch) replaces the cardinal-based dimension used at finite stages by `basisCount`, supplies the finite basis comparisons and avoids an indirect local-ring instance during field synthesis. The unmodified path from `Module.finrank` to `zorn_subset` violates the literal name constraint. The v2 copy retains the public completed geometry and defect interfaces. Some lower-level rank lemmas now use `basisCount`.

[`CheckRankCompatibility`](CheckRankCompatibility.lean) compares `basisCount` with `Module.finrank` for finite-coordinate subspaces. [`CheckSlopeCompatibility`](CheckSlopeCompatibility.lean) checks the explicit bases against the TV6b statistic `modPrimeRankDropGen`. These separate importers mention the conventional cardinal-based rank, so neither is imported by the nine audited files.

## How the proofs connect

### [20 · Integral Witt square](ShtarkiBiPrimeBigWitt.lean)

`Short p R` has the two coordinates indexed by $1,p$. The proof establishes the ring laws using universal polynomials over $\mathbb Z$ and transports them to arbitrary commutative coefficient rings. [`coordinates`](ShtarkiBiPrimeBigWitt.lean#L175) adds an integral correction to the fourth coordinate of `Short q (Short p R)`. The [ghost map](ShtarkiBiPrimeBigWitt.lean#L245) then has the four specified components in order $(1,p,q,pq)$. [`Fp` and `Fq`](ShtarkiBiPrimeBigWitt.lean#L205) are truncation-shifting ring homomorphisms to `Short q R` and `Short p R`, respectively. [`ShtarkiBiPrimeBigWitt.commute`](ShtarkiBiPrimeBigWitt.lean#L210) proves `Short.ghost (Fp p q x) = Short.ghost (Fq p q x)` in `R`.

The [Jacobian](ShtarkiBiPrimeBigWitt.lean#L362) is the $2\times2$ minor in the $p,pq$ variables with $1,q$ held fixed. Its determinant is $p^2$. Exchanging the primes and the two middle slots gives determinant $q^2$ in the $q,pq$ variables. [`wieferich_1093`](ShtarkiBiPrimeBigWitt.lean#L440) checks all pure inputs $(0,y,0,0)$ and the mixed input $(1,1,0,0)$. The latter gives $157\ne0$. [`tensor_zero` and `orthogonal`](ShtarkiBiPrimeBigWitt.lean#L333) establish the separate tensor and CRT obstructions.

[`ring_realization`](ShtarkiTwoLegMaster.lean#L996) constructs a constant-ghost lift $c$ with $c_q=d$. It multiplies $c$ by the universal input $w$ in the ring and applies $F_p$. For $A_0=\Phi_p(w)$ and $B_0=(F_p w)_q$, the second coordinate of the result is

$$
P=a B_0+d A_0^q,\qquad a^q+qd=a.
$$

[`frobenius_component`](ShtarkiTwoLegMaster.lean#L817) identifies this polynomial by coefficientwise cancellation over $\mathbb Z[i]$ before reduction at either target place. The [bridge](ShtarkiBiPrimeBigWittBridge.lean) and the actual multiplication both provide witnesses to these ghost laws. The construction requires no injectivity of the ghost map on rings with torsion.

### [21 · Derivations on four variables](ShtarkiCrossLegWittWronskian.lean)

[`ghosts`](ShtarkiCrossLegWittWronskian.lean#L141) proves $D(\Phi_1)=1$ and the other three values zero. The prime-iterate Leibniz identity makes $D^{[p]}$ a derivation in characteristic $p$. Its value on the fourth generator follows from the opposite Frobenius coordinate, which $D$ annihilates integrally. [`D_power`](ShtarkiCrossLegWittWronskian.lean#L268) proves $D^{[p]}=E_p$ on all four-variable polynomials there. [`blind_D`](ShtarkiCrossLegWittWronskian.lean#L309) gives $D^{[p^2]}=0$. The exchanged versions cover the other leg.

[`lift_certificate`](ShtarkiCrossLegWittWronskian.lean#L360) reduces an integral residual formula separately at $p$ and $q$. At $q$ its $q$-fold iterate is $\partial_{w_{pq}}$. [`source_actual`](ShtarkiTwoLegMaster.lean#L867) applies the result to $P$ with the [bridge's variable permutation](ShtarkiCrossLegWittWronskianBridge.lean). For $e_t(x+yi)=x+ty$, $t^2=-1$, and $\mathbf{u}=(1,0,0,0)$, the [observations](ShtarkiTwoLegMaster.lean#L876) are

$$
p^{-1} (E_p^{[q]}P_t)(\mathbf{u})=e_t(a),\qquad P_t(\mathbf{u})=e_t(d).
$$

The two reductions share the integral formula. No coefficient map from $\mathbb F_p$ to $\mathbb F_q$ is required.

### [22 · Normalization and completed steps](ShtarkiTwoLegContinuousBundle.lean)

[`slope_wall`](ShtarkiTwoLegContinuousBundle.lean#L103) covers the replicated TV6b slope matrix when both primes divide $a+b$. Projection to the first block gives explicit bases of size $r$ for the two images in $2r$ rows. Each drop is $1/2$, and the sum of the two weighted losses exceeds the feasible two-column entropy. This conclusion concerns that slope family. The signed two-leg gap uses a difference of weighted defects.

[`integer_wall` and `irrational_ratio`](ShtarkiTwoLegContinuousBundle.lean#L141) rule out nonzero integer balance. For a [normalized pair](ShtarkiTwoLegContinuousBundleBridge.lean), let $m=\min(\log p,\log q)$. The unique ranks are $(m/\log p,m/\log q)$. [`dyadic`](ShtarkiTwoLegContinuousBundle.lean#L190) rounds $2^n\log q/\log p$ to the nearest natural number, proves the exact logarithmic error and bounds it by $\log p/2^{n+1}$. The rounded numerator fits the rank interval when $q\le p$. For the other ordering exchange the primes.

### [23 · Gaussian selection](ShtarkiArtinReciprocityOrientation.lean)

`primary_associate` proves uniqueness within an odd-norm associate class. Conjugation preserves primarity. [`wall14`](ShtarkiArtinReciprocityOrientation.lean#L101) gives the obstruction for a conjugation-fixed seed. The input includes an oriented source. The [two residue maps](ShtarkiArtinReciprocityOrientation.lean#L86) may be presented in either order. The [product of Euler signs](ShtarkiArtinReciprocityOrientationBridge.lean#L113) equals the sign of the norm. The value $-1$ forces a unique winner. [`strict_swap`](ShtarkiArtinReciprocityOrientation.lean#L152) proves the winner reverses under source conjugation. [`frobenius_on_sqrt`](ShtarkiArtinReciprocityOrientation.lean#L142) identifies the Euler factor acting on a square root locally. A global Artin reciprocity theorem is outside this claim.

[`consistent`](ShtarkiArtinReciprocityOrientation.lean#L184) shows any two successful squaring depths choose the same place. Some pairs remain tied. [`depth_model`](ShtarkiArtinReciprocityOrientation.lean#L239) sums the independent cyclic model with weights $2^{-(s-1)}$ for $s\ge2$, obtaining $9/14$. The formal result evaluates that series. It makes no distribution assertion for prime pairs.

[Ordinary rational reciprocity](ShtarkiTwoLegExtensions.lean#L845) follows from Eisenstein’s lemma under the stated congruence hypothesis. General symmetry of the primary Gaussian matching signs remains unproved in this development. The [triangle theorem](ShtarkiTwoLegExtensions.lean#L939) shows that the primary-normalized quadratic Euler-character rule is non-transitive on $\{5,13,37\}$. The same proof checks that the degree ratios compose.

[Probe 16](probes/mark11_biprime_lambda_gluing_probe.py) checks both directions on 18,295 unordered nonsquare edges among 269 split primes through 4,000. It counts each triangle once in increasing order. Of 417,239 triangles with all three edges nonsquare, 208,865 have sign $-1$ and 208,374 have sign $+1$. Both signs occur for each of the eight residue triples modulo 8. The negative share ranges from 49.439% to 50.570% across those groups. These finite observations establish neither statistical independence nor a limiting density.

### [24 · Selection, lift and measurement](ShtarkiTwoLegMaster.lean#L1033)

[`carry_bridge`](ShtarkiTwoLegMaster.lean#L1087), [`quadratic_bridge`](ShtarkiTwoLegMaster.lean#L1142) and [`depth_bridge`](ShtarkiTwoLegMaster.lean#L1130) use the same `Readout`. The carry has a unique zero if its representative $g$ satisfies $q\mid N(g)$ and $q\nmid g$ in $\mathbb Z[i]$. [`assemble`](ShtarkiTwoLegMaster.lean#L1058) chooses the destination by the score and constructs a common CRT lift. The proof holds the representative and lift fixed when comparing the two places. [`measure`](ShtarkiTwoLegMaster.lean#L938) gives profiles $(u,v)$ and $(u,0)$ at $(p,q)$ and zero elsewhere. At the normalized ranks, [`Frame.exact_mirror_gap`](ShtarkiTwoLegMaster.lean#L423) certifies the alignment of that choice. [`Frame.unique_balance`](ShtarkiTwoLegMaster.lean#L431) characterizes zero gap for positive source rank and maximum rank one.

## Carry survey

The [carry sweep](probes/mark11_biprime_lambda_gluing_probe.py) uses all 4,410 ordered pairs of distinct split primes $p\le 3{,}000$ and $q\le 200$. Write $x,y$ for the two source residues. At each depth $j\ge1$ with $2^j\mid q-1$, set $k=(q-1)/2^j$. The survey compares the **predicates** $x^k=1$ and $y^k=1$. The [power-tied bridge](ShtarkiTwoLegExtensions.lean#L1015) requires **equal values** $x^k=y^k$ at a specified exponent. That hypothesis proves the power-score tie. The norm and nondivisibility conditions on the carry determine the unique zero.

| Among pairs whose predicates agree at every depth | Ordered pairs | Exactly one carry zero |
|---|---:|---:|
| Powered values agree at every depth | 755 | 53 |
| Powered values differ at some depth | 788 | 35 |
| Total | 1,543 | 88 |

Because $xy\equiv p\not\equiv0\pmod q$, both quadratic powers are signs. At $k=(q-1)/2$ agreement of the predicates implies equal values. Probe 16 verifies this exponent for all 88 successes, including 18 with equal source residues and 70 with unequal ones. For $373\to13$, the source values $6,8$ have sixth powers $12,12$ and cubes $8,5$. Both cubes fail the test for 1. The bridge applies at exponent 6, and the carries are $5,0$.

The **unique-zero carry rule** leaves 1,455 pairs (94.3%) unresolved. Three have two zero carries. Of the 1,452 pairs with two nonzero carries, 30 have equal values and 1,422 have distinct values. For example, $101\to5$ gives source values $4,4$ and carries $1,4$. Only four pairs have identical observations at both stages. Different observations alone do not specify a canonical selection rule.

## Source provenance

The original [license](LICENSE) and [notices](NOTICE) accompany the pinned sources. The v2 geometry changes the finite-dimensional calculations as recorded in the patch. The v2 Lake file adds the new build targets. Module 21 adapts the private restricted Leibniz calculation from `ShtarkiAbcUpperWaistAndWitt.lean`. The four bridge files, the audit, its release entry point and the supplied-data client match the preceding verified draft byte for byte.
