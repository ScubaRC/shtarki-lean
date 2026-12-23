import ShtarkiThreePrimeBigWittCube
import ShtarkiQuarticTriangleHolonomy
import ShtarkiFrobeniusDescent

/-!
# `ShtarkiMultiLegLambdaAndMonodromy` (`Mark XIII` Multi-Leg $\Lambda$-Hypercube & Galois Monodromy)

Clean-room `0`-`sorryAx`, `0`-`Ultrafilter`, `0`-`AlgebraicClosure` `Lean 4.34.1` formalization of
`CHARLIE`'s `Mark XIII` multi-leg iterated big-Witt $\Lambda$-hypercube and Galois-twisted
monodromy bridge on top of `ShtarkiThreePrimeBigWittCube`, `ShtarkiQuarticTriangleHolonomy`, and
`ShtarkiFrobeniusDescent`:

1. **General Finite-Prime-List $2^n$-Coordinate Iterated Big-Witt $\Lambda$-Hypercube
   (`MultiPrimeWitt`, `multiPrimeWitt_map`, `multiPrimeWitt_ghostTuple`,
   `multi_leg_frobenius_commute`, `fourLegHypercube_equiv_and_ghosts`):**
   - Defines `MultiPrimeWitt ps R` inductively over any prime list `ps : List ℕ` via iterated
     length-2 truncations `Short p` (realizing Hesselholt's divisor-set truncated big-Witt ring
     $W_{D(\prod_{p \in ps} p)}(R)$ whenever the primes in `ps` are pairwise distinct, `ps.Nodup`,
     as enforced in `fourLegHypercube_equiv_and_ghosts`), equipping `MultiPrimeWitt ps R` with a
     `CommRing` structure over every `CommRing R` without divisions in `R`;
   - Builds functorial ring homomorphisms `multiPrimeWittMap ps φ`, recursive $2^{|ps|}$-slot
     ghost ring homomorphisms `multiGhostHom ps`, and arbitrary-depth Frobenius leg maps
     `frobAfter pre p rest` (`frobHead`, `frobSecond`), proving universal Frobenius commutativity
     (`multi_leg_frobenius_commute`) and definitional 3-prime cube face recovery;
   - Constructs division-free 16-slot integral polynomial coordinates
     `fourPrimeCoordinates : FourPrimeWitt R p q r s ≃ (Fin 16 → R)` reproducing all 16 divisor
     ghost polynomials `{1, p, q, r, s, pq, pr, ps, qr, qs, rs, pqr, pqs, prs, qrs, pqrs}` on top
     of `cubeCoordinates` without duplicating 3-prime faces.
2. **Galois-Twisted Multi-Leg Witt Monodromy on the 16-Slot Chordless 4-Cycle `5 → 13 → 41 → 17 → 5`
   (`wittGaloisConj`, `wittGaloisConj_commutes_with_frobenius`, `twistedWittTransport`,
   `chordless_four_leg_hypercube_monodromy_5_13_41_17`):**
   - Lifts `galoisConjG = starRingEnd G` on `G = ℤ[i]` functorially to a strict ring involution
     `wittGaloisConj ps` on `MultiPrimeWitt ps G` that commutes identically with all restriction
     maps, all Frobenius leg operators, and `star` on all $2^{|ps|}$ ghost components;
   - Defines the one-way sheet-driven `ℤ/2ℤ` Galois-twisted transport `twistedWittTransport`
     along signed graph walks via `relayWalk` (explicit scope boundary: `relayWalk` drives
     `wittGaloisConj` on negative-holonomy loops — the commuting Witt coordinates do **not**
     predict or flatten `m(p,q)` holonomy), proving walk-concatenation functoriality,
     ring-structure preservation, and Frobenius equivariance at every hop;
   - Proves **Möbius Galois Descent & Multi-Leg Non-Flattening**
     (`multiGhost_injective_gaussian`, `intToMultiPrimeWitt_injective`,
     `moebius_galois_descent_multiPrimeWitt`,
     `fourLeg_moebius_descent_and_non_flattening_5_13_41_17`): around any negative-holonomy closed
     walk (such as `5 → 13 → 41 → 17 → 5`), no total-space single-sheet fixed point exists, a
     Witt fiber `w : MultiPrimeWitt ps ℤ[i]` is 1-loop monodromy-invariant **if and only if** it
     descends uniquely to the rational big-Witt subring `MultiPrimeWitt ps ℤ` (equivalently, all
     16 division-free Witt coordinates and all 16 divisor ghosts have `.im = 0`), and no vertex
     coboundary on any $2^{|ps|}$-slot Witt hypercube can flatten negative-loop monodromy;
   - Instantiates on `CHARLIE`'s chordless 4-cycle `5 → 13 → 41 → 17 → 5` (`ps = [17, 41, 13, 5]`,
     16 ghost slots, zero induced nonsquare triangles, holonomy `-1`), certifying nontrivial 1-loop
     `wittGaloisConj` sheet-flip monodromy (`1 + i ↦ 1 - i ≠ 1 + i` on the base ghost while
     commuting with `F_5, F_13, F_41, F_17`), exact 2-loop identity restoration, 4-leg `[0, 1]`
     continuous scalar balance, and all-prime `{0, ±1}` `J`-block Frobenius descent.
-/

set_option autoImplicit false
noncomputable section

namespace ShtarkiMultiLegLambdaAndMonodromy

open Finset MvPolynomial ShtarkiBiPrimeBigWitt ShtarkiThreePrimeBigWittCube
  ShtarkiQuarticTriangleHolonomy ShtarkiFrobeniusDescent
  ShtarkiCarrierAndLocalPrimeAlgebra MarkXI.Witt MarkXI.Orientation
  ShtarkiGaussianQuadraticReciprocity

/-! ## Section 1: Finite-Prime-List $2^n$-Slot Iterated Big-Witt $\Lambda$-Hypercube -/

/-- Typeclass asserting that every entry of `ps : List ℕ` is prime. -/
class PrimeList (ps : List ℕ) : Prop where
  out : ∀ p ∈ ps, Nat.Prime p

instance instPrimeListNil : PrimeList [] :=
  ⟨fun _ h => nomatch h⟩

instance instPrimeListCons {p : ℕ} {rest : List ℕ} [hp : Fact p.Prime] [hr : PrimeList rest] :
    PrimeList (p :: rest) :=
  ⟨fun q hq => by
    rcases List.mem_cons.mp hq with rfl | hm
    · exact hp.out
    · exact hr.out q hm⟩

theorem PrimeList.headFact {p : ℕ} {rest : List ℕ} (h : PrimeList (p :: rest)) :
    Fact p.Prime :=
  ⟨h.out p List.mem_cons_self⟩

theorem PrimeList.tail {p : ℕ} {rest : List ℕ} (h : PrimeList (p :: rest)) :
    PrimeList rest :=
  ⟨fun q hq => h.out q (List.mem_cons_of_mem p hq)⟩

instance instPrimeListAppend {ps qs : List ℕ} [hp : PrimeList ps] [hq : PrimeList qs] :
    PrimeList (ps ++ qs) :=
  ⟨fun r hr => by
    rcases List.mem_append.mp hr with h1 | h2
    · exact hp.out r h1
    · exact hq.out r h2⟩

instance instPrimeListListAppend {ps qs : List ℕ} [PrimeList ps] [PrimeList qs] :
    PrimeList (List.append ps qs) :=
  instPrimeListAppend

/-- Iterated multi-prime big-Witt $\Lambda$-hypercube over a prime list `ps : List ℕ`:
    `MultiPrimeWitt [] R = R` and `MultiPrimeWitt (p :: rest) R = Short p (MultiPrimeWitt rest R)`. -/
def MultiPrimeWitt : List ℕ → Type → Type
  | [], R => R
  | p :: rest, R => Short p (MultiPrimeWitt rest R)

/-- Division-free `CommRing` instance on `MultiPrimeWitt ps R` over every `CommRing R`
    (structurally recursive over `ps` so `[]` and `p :: rest` unfold definitionally). -/
instance instCommRingMultiPrimeWitt {R : Type} [inst : CommRing R] :
    (ps : List ℕ) → [PrimeList ps] → CommRing (MultiPrimeWitt ps R)
  | [], _ => inst
  | p :: rest, h =>
    @Short.ring p (MultiPrimeWitt rest R)
      (@instCommRingMultiPrimeWitt R inst rest h.tail) h.headFact

/-- Definitional face recovery: `MultiPrimeWitt [r, q, p] R` is definitionally
    `ThreePrimeWitt R p q r = Short r (Short q (Short p R))`. -/
theorem multiPrimeWitt_three_defeq (R : Type) (p q r : ℕ) :
    MultiPrimeWitt [r, q, p] R = ThreePrimeWitt R p q r :=
  rfl

/-- Functorial ring homomorphism `MultiPrimeWitt ps R →+* MultiPrimeWitt ps S` induced by
    `φ : R →+* S`. -/
def multiPrimeWittMap :
    (ps : List ℕ) → [PrimeList ps] → {R S : Type} → [CommRing R] → [CommRing S] →
      (R →+* S) → (MultiPrimeWitt ps R →+* MultiPrimeWitt ps S)
  | [], _, _, _, _, _, φ => φ
  | p :: rest, h, R, S, _, _, φ =>
    letI : Fact p.Prime := h.headFact
    letI : PrimeList rest := h.tail
    Short.map (multiPrimeWittMap rest (R := R) (S := S) φ)

theorem multiPrimeWittMap_id :
    (ps : List ℕ) → [PrimeList ps] → (R : Type) → [CommRing R] →
      multiPrimeWittMap ps (RingHom.id R) = RingHom.id (MultiPrimeWitt ps R)
  | [], _, _, _ => rfl
  | p :: rest, h, R, _ => by
    have : Fact p.Prime := h.headFact
    have : PrimeList rest := h.tail
    apply RingHom.ext
    intro x
    change Short.change (multiPrimeWittMap rest (RingHom.id R)) x = x
    rw [multiPrimeWittMap_id rest R]
    cases x
    rfl

theorem multiPrimeWittMap_comp :
    (ps : List ℕ) → [PrimeList ps] →
      {R S T : Type} → [CommRing R] → [CommRing S] → [CommRing T] →
      (φ : R →+* S) → (ψ : S →+* T) →
      multiPrimeWittMap ps (ψ.comp φ) =
        (multiPrimeWittMap ps ψ).comp (multiPrimeWittMap ps φ)
  | [], _, _, _, _, _, _, _, _, _ => rfl
  | p :: rest, h, _, _, _, _, _, _, φ, ψ => by
    have : Fact p.Prime := h.headFact
    have : PrimeList rest := h.tail
    apply RingHom.ext
    intro x
    change Short.change (multiPrimeWittMap rest (ψ.comp φ)) x =
      Short.change (multiPrimeWittMap rest ψ) (Short.change (multiPrimeWittMap rest φ) x)
    rw [multiPrimeWittMap_comp rest φ ψ]
    rfl

/-- **Functoriality of `MultiPrimeWitt` (`multiPrimeWitt_map`):**
    `multiPrimeWittMap ps` preserves identity ring homomorphisms and covariant composition. -/
theorem multiPrimeWitt_map (ps : List ℕ) [PrimeList ps]
    {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (φ : R →+* S) (ψ : S →+* T) :
    multiPrimeWittMap ps (RingHom.id R) = RingHom.id (MultiPrimeWitt ps R) ∧
    multiPrimeWittMap ps (ψ.comp φ) =
      (multiPrimeWittMap ps ψ).comp (multiPrimeWittMap ps φ) :=
  ⟨multiPrimeWittMap_id ps R, multiPrimeWittMap_comp ps φ ψ⟩

/-- Recursive $2^{|ps|}$-component ghost evaluation on `MultiPrimeWitt ps R`:
    at `p :: rest`, `sel 0 = false` projects via `Short.first` (`Φ₁`) and `sel 0 = true` projects
    via `Short.ghost` (`Φ_p`), then recurses on `rest`. -/
def multiGhost : (ps : List ℕ) → [PrimeList ps] → {R : Type} → [CommRing R] →
    MultiPrimeWitt ps R → (Fin ps.length → Bool) → R
  | [], _, _, _, x, _ => x
  | p :: rest, h, _, _, x, sel =>
    letI : Fact p.Prime := h.headFact
    letI : PrimeList rest := h.tail
    match sel 0 with
    | false => multiGhost rest x.a (fun i => sel i.succ)
    | true  => multiGhost rest (Short.gh x) (fun i => sel i.succ)

private theorem multiGhost_one :
    (ps : List ℕ) → [PrimeList ps] → {R : Type} → [CommRing R] →
      multiGhost ps (1 : MultiPrimeWitt ps R) = 1
  | [], _, _, _ => rfl
  | p :: rest, h, R, _ => by
    have : Fact p.Prime := h.headFact
    have : PrimeList rest := h.tail
    funext sel
    change multiGhost (p :: rest) (1 : Short p (MultiPrimeWitt rest R)) sel = 1
    cases h0 : sel 0
    · simp only [multiGhost, h0]
      exact congrFun (multiGhost_one rest (R := R)) _
    · simp only [multiGhost, h0]
      have hgh1 : Short.gh (1 : Short p (MultiPrimeWitt rest R)) = 1 :=
        map_one (Short.ghost (p := p) (R := MultiPrimeWitt rest R))
      rw [hgh1]
      exact congrFun (multiGhost_one rest (R := R)) _

private theorem multiGhost_zero :
    (ps : List ℕ) → [PrimeList ps] → {R : Type} → [CommRing R] →
      multiGhost ps (0 : MultiPrimeWitt ps R) = 0
  | [], _, _, _ => rfl
  | p :: rest, h, R, _ => by
    have : Fact p.Prime := h.headFact
    have : PrimeList rest := h.tail
    funext sel
    change multiGhost (p :: rest) (0 : Short p (MultiPrimeWitt rest R)) sel = 0
    cases h0 : sel 0
    · simp only [multiGhost, h0]
      exact congrFun (multiGhost_zero rest (R := R)) _
    · simp only [multiGhost, h0]
      have hgh0 : Short.gh (0 : Short p (MultiPrimeWitt rest R)) = 0 :=
        map_zero (Short.ghost (p := p) (R := MultiPrimeWitt rest R))
      rw [hgh0]
      exact congrFun (multiGhost_zero rest (R := R)) _

private theorem multiGhost_add :
    (ps : List ℕ) → [PrimeList ps] → {R : Type} → [CommRing R] →
      (x y : MultiPrimeWitt ps R) →
      multiGhost ps (x + y) = multiGhost ps x + multiGhost ps y
  | [], _, _, _, _, _ => rfl
  | p :: rest, h, R, _, x, y => by
    have : Fact p.Prime := h.headFact
    have : PrimeList rest := h.tail
    let x' : Short p (MultiPrimeWitt rest R) := x
    let y' : Short p (MultiPrimeWitt rest R) := y
    funext sel
    change multiGhost (p :: rest) (x' + y') sel =
      multiGhost (p :: rest) x' sel + multiGhost (p :: rest) y' sel
    cases h0 : sel 0
    · simp only [multiGhost, h0]
      exact congrFun (multiGhost_add rest x'.a y'.a) _
    · simp only [multiGhost, h0]
      rw [Short.gh_add x' y']
      exact congrFun (multiGhost_add rest (Short.gh x') (Short.gh y')) _

private theorem multiGhost_mul :
    (ps : List ℕ) → [PrimeList ps] → {R : Type} → [CommRing R] →
      (x y : MultiPrimeWitt ps R) →
      multiGhost ps (x * y) = multiGhost ps x * multiGhost ps y
  | [], _, _, _, _, _ => rfl
  | p :: rest, h, R, _, x, y => by
    have : Fact p.Prime := h.headFact
    have : PrimeList rest := h.tail
    let x' : Short p (MultiPrimeWitt rest R) := x
    let y' : Short p (MultiPrimeWitt rest R) := y
    funext sel
    change multiGhost (p :: rest) (x' * y') sel =
      multiGhost (p :: rest) x' sel * multiGhost (p :: rest) y' sel
    cases h0 : sel 0
    · simp only [multiGhost, h0]
      exact congrFun (multiGhost_mul rest x'.a y'.a) _
    · simp only [multiGhost, h0]
      rw [Short.gh_mul x' y']
      exact congrFun (multiGhost_mul rest (Short.gh x') (Short.gh y')) _

/-- The $2^{|ps|}$-component ghost evaluation as a ring homomorphism
    `MultiPrimeWitt ps R →+* ((Fin ps.length → Bool) → R)`. -/
def multiGhostHom (ps : List ℕ) [PrimeList ps] {R : Type} [CommRing R] :
    MultiPrimeWitt ps R →+* ((Fin ps.length → Bool) → R) where
  toFun := multiGhost ps
  map_one' := multiGhost_one ps
  map_zero' := multiGhost_zero ps
  map_add' := multiGhost_add ps
  map_mul' := multiGhost_mul ps

theorem multiGhost_map :
    (ps : List ℕ) → [PrimeList ps] →
      {R S : Type} → [CommRing R] → [CommRing S] → (φ : R →+* S) →
      (x : MultiPrimeWitt ps R) → (sel : Fin ps.length → Bool) →
      multiGhost ps (multiPrimeWittMap ps φ x) sel = φ (multiGhost ps x sel)
  | [], _, _, _, _, _, _, _, _ => rfl
  | p :: rest, h, _, _, _, _, φ, x, sel => by
    have : Fact p.Prime := h.headFact
    have : PrimeList rest := h.tail
    cases h0 : sel 0
    · simp only [multiGhost, h0]
      exact multiGhost_map rest φ x.a _
    · simp only [multiGhost, h0]
      have hnat : Short.gh (multiPrimeWittMap (p :: rest) φ x) =
          multiPrimeWittMap rest φ (Short.gh x) :=
        Short.natural (multiPrimeWittMap rest φ) x
      rw [hnat]
      exact multiGhost_map rest φ (Short.gh x) _

/-- Prime-drop head restriction `MultiPrimeWitt (p :: rest) R →+* MultiPrimeWitt rest R` (`Φ₁`). -/
def resHead (p : ℕ) (rest : List ℕ) [Fact p.Prime] [PrimeList rest]
    {R : Type} [CommRing R] :
    MultiPrimeWitt (p :: rest) R →+* MultiPrimeWitt rest R :=
  Short.first

/-- Head Frobenius leg projection `MultiPrimeWitt (p :: rest) R →+* MultiPrimeWitt rest R` (`Φ_p`). -/
def frobHead (p : ℕ) (rest : List ℕ) [Fact p.Prime] [PrimeList rest]
    {R : Type} [CommRing R] :
    MultiPrimeWitt (p :: rest) R →+* MultiPrimeWitt rest R :=
  Short.ghost

/-- Second-leg Frobenius projection `MultiPrimeWitt (p :: q :: rest) R →+* MultiPrimeWitt (p :: rest) R`. -/
def frobSecond (p q : ℕ) (rest : List ℕ) [Fact p.Prime] [Fact q.Prime] [PrimeList rest]
    {R : Type} [CommRing R] :
    MultiPrimeWitt (p :: q :: rest) R →+* MultiPrimeWitt (p :: rest) R :=
  Short.map Short.ghost

/-- Arbitrary-depth restriction dropping `p` after prefix `pre`. -/
def resAfter : (pre : List ℕ) → (p : ℕ) → (rest : List ℕ) →
    [PrimeList pre] → [Fact p.Prime] → [PrimeList rest] →
    {R : Type} → [CommRing R] →
    MultiPrimeWitt (pre ++ p :: rest) R →+* MultiPrimeWitt (pre ++ rest) R
  | [], _, _, _, _, _, _, _ => Short.first
  | q :: pre', p, rest, hpre, _, _, R, _ =>
    letI : Fact q.Prime := hpre.headFact
    letI : PrimeList pre' := hpre.tail
    Short.map (resAfter pre' p rest (R := R))

/-- Arbitrary-depth `p`-Frobenius leg operator dropping `p` after prefix `pre`. -/
def frobAfter : (pre : List ℕ) → (p : ℕ) → (rest : List ℕ) →
    [PrimeList pre] → [Fact p.Prime] → [PrimeList rest] →
    {R : Type} → [CommRing R] →
    MultiPrimeWitt (pre ++ p :: rest) R →+* MultiPrimeWitt (pre ++ rest) R
  | [], _, _, _, _, _, _, _ => Short.ghost
  | q :: pre', p, rest, hpre, _, _, R, _ =>
    letI : Fact q.Prime := hpre.headFact
    letI : PrimeList pre' := hpre.tail
    Short.map (frobAfter pre' p rest (R := R))

/-- **$2^{|ps|}$-Tuple Ghost Homomorphism & Naturality (`multiPrimeWitt_ghostTuple`):**
    `multiGhostHom` is a ring homomorphism satisfying recursive `resHead`/`frobHead` branching
    and functorial naturality under `multiPrimeWittMap`. -/
theorem multiPrimeWitt_ghostTuple {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) :
    (∀ (ps : List ℕ) [PrimeList ps] (x y : MultiPrimeWitt ps R),
      multiGhostHom ps (x + y) = multiGhostHom ps x + multiGhostHom ps y ∧
      multiGhostHom ps (x * y) = multiGhostHom ps x * multiGhostHom ps y) ∧
    (∀ (p : ℕ) (rest : List ℕ) [Fact p.Prime] [PrimeList rest]
        (x : MultiPrimeWitt (p :: rest) R) (sel : Fin (rest.length + 1) → Bool),
      (sel 0 = false →
        multiGhost (p :: rest) x sel = multiGhost rest (resHead p rest x) (fun i => sel i.succ)) ∧
      (sel 0 = true →
        multiGhost (p :: rest) x sel = multiGhost rest (frobHead p rest x) (fun i => sel i.succ))) ∧
    (∀ (ps : List ℕ) [PrimeList ps] (x : MultiPrimeWitt ps R) (sel : Fin ps.length → Bool),
      multiGhost ps (multiPrimeWittMap ps φ x) sel = φ (multiGhost ps x sel)) := by
  refine ⟨fun ps _ x y => ⟨map_add (multiGhostHom ps) x y, map_mul (multiGhostHom ps) x y⟩,
    fun p rest _ _ x sel => ⟨fun hf => ?_, fun ht => ?_⟩,
    fun ps _ x sel => multiGhost_map ps φ x sel⟩
  · simp only [multiGhost, hf]
    rfl
  · simp only [multiGhost, ht]
    rfl

/-- **General Multi-Leg Frobenius Commutativity & 3-Prime Cube Face Recovery
    (`multi_leg_frobenius_commute`):**
    For every tail `rest : List ℕ` and primes `p, q`, `frobHead p rest ∘ frobSecond p q rest =
    frobHead q rest ∘ frobHead p (q :: rest)` on `MultiPrimeWitt (p :: q :: rest) R`, and
    `MultiPrimeWitt [r, q, p] R` recovers `ThreePrimeWitt R p q r` definitionally. -/
theorem multi_leg_frobenius_commute (p q r : ℕ) (rest : List ℕ)
    [Fact p.Prime] [Fact q.Prime] [PrimeList rest] (R : Type) [CommRing R] :
    (frobHead p rest (R := R)).comp (frobSecond p q rest) =
      (frobHead q rest).comp (frobHead p (q :: rest)) ∧
    (∀ x : MultiPrimeWitt (p :: q :: rest) R,
      frobHead p rest (frobSecond p q rest x) = frobHead q rest (frobHead p (q :: rest) x)) ∧
    MultiPrimeWitt [r, q, p] R = ThreePrimeWitt R p q r := by
  have hhom : (frobHead p rest (R := R)).comp (frobSecond p q rest) =
      (frobHead q rest).comp (frobHead p (q :: rest)) := by
    apply RingHom.ext
    intro x
    exact Short.natural (Short.ghost (p := q) (R := MultiPrimeWitt rest R)) x
  exact ⟨hhom, fun x => congrFun (congrArg DFunLike.coe hhom) x, rfl⟩

/-- Exact 16-slot cardinality of the 4-leg boolean ghost index space `Fin 4 → Bool`
    (computed via `Fintype.card` with zero cardinal arithmetic). -/
theorem fourLeg_ghost_slots_card : Fintype.card (Fin 4 → Bool) = 16 := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rfl

/-! ## Section 1B: 16-Slot Division-Free Integral Coordinates for `FourPrimeWitt` -/

/-- 16-slot truncated 4-prime big-Witt hypercube `Short s (ThreePrimeWitt R p q r)`,
    definitionally equal to `MultiPrimeWitt [s, r, q, p] R`. -/
abbrev FourPrimeWitt (R : Type) (p q r s : ℕ) := Short s (ThreePrimeWitt R p q r)

abbrev FourPrimeVec (R : Type) := Fin 16 → R

theorem fourPrimeWitt_defeq (R : Type) (p q r s : ℕ) :
    MultiPrimeWitt [s, r, q, p] R = FourPrimeWitt R p q r s :=
  rfl

/-- Equivalence between `Nat.Coprime s (p * q * r)` and pairwise distinctness `p ≠ s, q ≠ s, r ≠ s`
    for primes `p, q, r, s`. -/
theorem coprime_s_pqr_iff_ne {p q r s : ℕ}
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact s.Prime] :
    Nat.Coprime s (p * q * r) ↔ (p ≠ s ∧ q ≠ s ∧ r ≠ s) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hr : r.Prime := Fact.out
  have hs : s.Prime := Fact.out
  rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right,
      Nat.coprime_primes hs hp, Nat.coprime_primes hs hq, Nat.coprime_primes hs hr]
  tauto

/-- Pattern-matched 16-slot vector constructor (zero `Matrix.vecCons` WHNF overhead). -/
def vec16 {T : Type*}
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : T) (i : Fin 16) : T :=
  match i.val with
  | 0 => w0   | 1 => w1   | 2 => w2   | 3 => w3
  | 4 => w4   | 5 => w5   | 6 => w6   | 7 => w7
  | 8 => w8   | 9 => w9   | 10 => w10 | 11 => w11
  | 12 => w12 | 13 => w13 | 14 => w14 | _ => w15

@[simp] theorem vec16_0 {T : Type*} (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : T) :
    vec16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 0 = w0 := rfl
@[simp] theorem vec16_1 {T : Type*} (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : T) :
    vec16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 1 = w1 := rfl
@[simp] theorem vec16_2 {T : Type*} (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : T) :
    vec16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 2 = w2 := rfl
@[simp] theorem vec16_3 {T : Type*} (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : T) :
    vec16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 3 = w3 := rfl
@[simp] theorem vec16_4 {T : Type*} (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : T) :
    vec16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 4 = w4 := rfl
@[simp] theorem vec16_5 {T : Type*} (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : T) :
    vec16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 5 = w5 := rfl
@[simp] theorem vec16_6 {T : Type*} (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : T) :
    vec16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 6 = w6 := rfl
@[simp] theorem vec16_7 {T : Type*} (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : T) :
    vec16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 7 = w7 := rfl
@[simp] theorem vec16_8 {T : Type*} (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : T) :
    vec16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 8 = w8 := rfl
@[simp] theorem vec16_9 {T : Type*} (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : T) :
    vec16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 9 = w9 := rfl
@[simp] theorem vec16_10 {T : Type*} (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : T) :
    vec16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 10 = w10 := rfl
@[simp] theorem vec16_11 {T : Type*} (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : T) :
    vec16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 11 = w11 := rfl
@[simp] theorem vec16_12 {T : Type*} (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : T) :
    vec16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 12 = w12 := rfl
@[simp] theorem vec16_13 {T : Type*} (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : T) :
    vec16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 13 = w13 := rfl
@[simp] theorem vec16_14 {T : Type*} (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : T) :
    vec16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 14 = w14 := rfl
@[simp] theorem vec16_15 {T : Type*} (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : T) :
    vec16 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 15 = w15 := rfl

/-- Pattern-matched 15-slot vector constructor for the universal top-hypercube shift polynomial. -/
def vec15 {T : Type*}
    (u0 u1 u2 u3 u4 u5 u6 u7 v0 v1 v2 v3 v4 v5 v6 : T) (i : Fin 15) : T :=
  match i.val with
  | 0 => u0  | 1 => u1  | 2 => u2  | 3 => u3
  | 4 => u4  | 5 => u5  | 6 => u6  | 7 => u7
  | 8 => v0  | 9 => v1  | 10 => v2 | 11 => v3
  | 12 => v4 | 13 => v5 | _ => v6

/-- The 16-component ghost ring homomorphism on `FourPrimeWitt R p q r s` ordered by divisor slots
    `(1, p, q, r, s, pq, pr, ps, qr, qs, rs, pqr, pqs, prs, qrs, pqrs)`. -/
def ghostFourPrime {R : Type} [CommRing R] (p q r s : ℕ)
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact s.Prime] :
    FourPrimeWitt R p q r s →+* FourPrimeVec R :=
  let gFirst : FourPrimeWitt R p q r s →+* CubeVec R := (ghostCube p q r).comp Short.first
  let gFrobS : FourPrimeWitt R p q r s →+* CubeVec R := (ghostCube p q r).comp Short.ghost
  let ev (k : Fin 8) : CubeVec R →+* R := Pi.evalRingHom (fun _ : Fin 8 => R) k
  RingHom.pi
    (vec16
      ((ev 0).comp gFirst) ((ev 1).comp gFirst) ((ev 2).comp gFirst) ((ev 3).comp gFirst)
      ((ev 0).comp gFrobS) ((ev 4).comp gFirst) ((ev 5).comp gFirst) ((ev 1).comp gFrobS)
      ((ev 6).comp gFirst) ((ev 2).comp gFrobS) ((ev 3).comp gFrobS) ((ev 7).comp gFirst)
      ((ev 4).comp gFrobS) ((ev 5).comp gFrobS) ((ev 6).comp gFrobS) ((ev 7).comp gFrobS))

/-- Standard 16-divisor big-Witt ghost polynomials on
    `{1, p, q, r, s, pq, pr, ps, qr, qs, rs, pqr, pqs, prs, qrs, pqrs}`. -/
def standardFourPrimeGhosts {R : Type} [CommRing R] (p q r s : ℕ)
    (w : FourPrimeVec R) : FourPrimeVec R :=
  vec16
    (w 0)
    (w 0 ^ p + (p : R) * w 1)
    (w 0 ^ q + (q : R) * w 2)
    (w 0 ^ r + (r : R) * w 3)
    (w 0 ^ s + (s : R) * w 4)
    (w 0 ^ (p * q) + (p : R) * w 1 ^ q + (q : R) * w 2 ^ p + (p : R) * (q : R) * w 5)
    (w 0 ^ (p * r) + (p : R) * w 1 ^ r + (r : R) * w 3 ^ p + (p : R) * (r : R) * w 6)
    (w 0 ^ (p * s) + (p : R) * w 1 ^ s + (s : R) * w 4 ^ p + (p : R) * (s : R) * w 7)
    (w 0 ^ (q * r) + (q : R) * w 2 ^ r + (r : R) * w 3 ^ q + (q : R) * (r : R) * w 8)
    (w 0 ^ (q * s) + (q : R) * w 2 ^ s + (s : R) * w 4 ^ q + (q : R) * (s : R) * w 9)
    (w 0 ^ (r * s) + (r : R) * w 3 ^ s + (s : R) * w 4 ^ r + (r : R) * (s : R) * w 10)
    (w 0 ^ (p * q * r) + (p : R) * w 1 ^ (q * r) + (q : R) * w 2 ^ (p * r) +
      (r : R) * w 3 ^ (p * q) + (p : R) * (q : R) * w 5 ^ r +
      (p : R) * (r : R) * w 6 ^ q + (q : R) * (r : R) * w 8 ^ p +
      (p : R) * (q : R) * (r : R) * w 11)
    (w 0 ^ (p * q * s) + (p : R) * w 1 ^ (q * s) + (q : R) * w 2 ^ (p * s) +
      (s : R) * w 4 ^ (p * q) + (p : R) * (q : R) * w 5 ^ s +
      (p : R) * (s : R) * w 7 ^ q + (q : R) * (s : R) * w 9 ^ p +
      (p : R) * (q : R) * (s : R) * w 12)
    (w 0 ^ (p * r * s) + (p : R) * w 1 ^ (r * s) + (r : R) * w 3 ^ (p * s) +
      (s : R) * w 4 ^ (p * r) + (p : R) * (r : R) * w 6 ^ s +
      (p : R) * (s : R) * w 7 ^ r + (r : R) * (s : R) * w 10 ^ p +
      (p : R) * (r : R) * (s : R) * w 13)
    (w 0 ^ (q * r * s) + (q : R) * w 2 ^ (r * s) + (r : R) * w 3 ^ (q * s) +
      (s : R) * w 4 ^ (q * r) + (q : R) * (r : R) * w 8 ^ s +
      (q : R) * (s : R) * w 9 ^ r + (r : R) * (s : R) * w 10 ^ q +
      (q : R) * (r : R) * (s : R) * w 14)
    (w 0 ^ (p * q * r * s) +
      (p : R) * w 1 ^ (q * r * s) + (q : R) * w 2 ^ (p * r * s) +
      (r : R) * w 3 ^ (p * q * s) + (s : R) * w 4 ^ (p * q * r) +
      (p : R) * (q : R) * w 5 ^ (r * s) + (p : R) * (r : R) * w 6 ^ (q * s) +
      (p : R) * (s : R) * w 7 ^ (q * r) + (q : R) * (r : R) * w 8 ^ (p * s) +
      (q : R) * (s : R) * w 9 ^ (p * r) + (r : R) * (s : R) * w 10 ^ (p * q) +
      (p : R) * (q : R) * (r : R) * w 11 ^ s + (p : R) * (q : R) * (s : R) * w 12 ^ r +
      (p : R) * (r : R) * (s : R) * w 13 ^ q + (q : R) * (r : R) * (s : R) * w 14 ^ p +
      (p : R) * (q : R) * (r : R) * (s : R) * w 15)

section TopHypercubePolynomial

private abbrev P15 := MvPolynomial (Fin 15) ℤ

private theorem map_topCubeShift {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (φ : R₁ →+* R₂) (a b c : ℕ) [Fact a.Prime] [Fact b.Prime] [Fact c.Prime]
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (v : Fin 7 → R₁) :
    φ (topCubeShift a b c hab hac hbc v) =
      topCubeShift a b c hab hac hbc (fun i => φ (v i)) := by
  rw [topCubeShift_def, topCubeShift_def, MvPolynomial.hom_eval₂]
  have hcomp : φ.comp (Int.castRingHom R₁) = Int.castRingHom R₂ :=
    Subsingleton.elim _ _
  rw [hcomp]

private def topHypercubeDeltaPoly (p q r s : ℕ)
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact s.Prime]
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s) : P15 :=
  let u0 : P15 := X 0;  let u1 : P15 := X 1;  let u2 : P15 := X 2;  let u3 : P15 := X 3
  let u4 : P15 := X 4;  let u5 : P15 := X 5;  let u6 : P15 := X 6;  let u7 : P15 := X 7
  let v0 : P15 := X 8;  let v1 : P15 := X 9;  let v2 : P15 := X 10; let v3 : P15 := X 11
  let v4 : P15 := X 12; let v5 : P15 := X 13; let v6 : P15 := X 14
  let wps  : P15 := v1 + ShtarkiBiPrimeBigWitt.shift p s u0 u1
  let wqs  : P15 := v2 + ShtarkiBiPrimeBigWitt.shift q s u0 u2
  let wrs  : P15 := v3 + ShtarkiBiPrimeBigWitt.shift r s u0 u3
  let wpqs : P15 := v4 + topCubeShift p q s hpq hps hqs (vec7 u0 u1 u2 u4 v0 v1 v2)
  let wprs : P15 := v5 + topCubeShift p r s hpr hps hrs (vec7 u0 u1 u3 u5 v0 v1 v3)
  let wqrs : P15 := v6 + topCubeShift q r s hqr hqs hrs (vec7 u0 u2 u3 u6 v0 v2 v3)
  (u0 ^ (p * q * r) + (p : P15) * u1 ^ (q * r) + (q : P15) * u2 ^ (p * r) +
    (r : P15) * u3 ^ (p * q) + (p : P15) * (q : P15) * u4 ^ r +
    (p : P15) * (r : P15) * u5 ^ q + (q : P15) * (r : P15) * u6 ^ p +
    (p : P15) * (q : P15) * (r : P15) * u7) ^ s +
  (s : P15) *
    (v0 ^ (p * q * r) + (p : P15) * v1 ^ (q * r) + (q : P15) * v2 ^ (p * r) +
      (r : P15) * v3 ^ (p * q) + (p : P15) * (q : P15) * v4 ^ r +
      (p : P15) * (r : P15) * v5 ^ q + (q : P15) * (r : P15) * v6 ^ p) -
  (u0 ^ (p * q * r * s) +
    (p : P15) * u1 ^ (q * r * s) + (q : P15) * u2 ^ (p * r * s) +
    (r : P15) * u3 ^ (p * q * s) + (s : P15) * v0 ^ (p * q * r) +
    (p : P15) * (q : P15) * u4 ^ (r * s) + (p : P15) * (r : P15) * u5 ^ (q * s) +
    (p : P15) * (s : P15) * wps ^ (q * r) + (q : P15) * (r : P15) * u6 ^ (p * s) +
    (q : P15) * (s : P15) * wqs ^ (p * r) + (r : P15) * (s : P15) * wrs ^ (p * q) +
    (p : P15) * (q : P15) * (r : P15) * u7 ^ s +
    (p : P15) * (q : P15) * (s : P15) * wpqs ^ r +
    (p : P15) * (r : P15) * (s : P15) * wprs ^ q +
    (q : P15) * (r : P15) * (s : P15) * wqrs ^ p)

private theorem dvd_mvpoly15_of_map_zmod_eq_zero {ℓ : ℕ} (P : P15)
    (h0 : MvPolynomial.map (Int.castRingHom (ZMod ℓ)) P = 0) :
    (ℓ : P15) ∣ P := by
  let Q : P15 := ∑ m ∈ P.support, monomial m (P.coeff m / (ℓ : ℤ))
  refine ⟨Q, ?_⟩
  rw [← map_natCast (C : ℤ →+* P15) ℓ]
  ext m : 1
  rw [coeff_C_mul]
  dsimp [Q]
  rw [coeff_sum]
  by_cases hm : m ∈ P.support
  · rw [Finset.sum_eq_single m
      (fun b _ hbm => by rw [coeff_monomial]; simp [hbm])
      (fun hnot => (hnot hm).elim)]
    rw [coeff_monomial]
    simp only [↓reduceIte]
    have hm0 : (P.coeff m : ZMod ℓ) = 0 := by
      have hc := congrArg (fun f => f.coeff m) h0
      simpa [coeff_map] using hc
    have hdvd : (ℓ : ℤ) ∣ P.coeff m := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hm0
    exact (Int.mul_ediv_cancel' hdvd).symm
  · rw [Finset.sum_eq_zero (fun b hb => by
      have hbm : b ≠ m := fun he => hm (he ▸ hb)
      rw [coeff_monomial]; simp [hbm])]
    rw [mul_zero, notMem_support_iff.mp hm]

private theorem frob_add_zmod_poly15 {ℓ : ℕ} [Fact ℓ.Prime]
    (A B : MvPolynomial (Fin 15) (ZMod ℓ)) :
    (A + B) ^ ℓ = A ^ ℓ + B ^ ℓ := by
  have h1 := crossTerm_spec ℓ A B
  have h0 : (ℓ : MvPolynomial (Fin 15) (ZMod ℓ)) = 0 := by
    rw [← map_natCast (C : ZMod ℓ →+* MvPolynomial (Fin 15) (ZMod ℓ)) ℓ,
        ZMod.natCast_self, map_zero]
  rw [h1, h0, zero_mul, add_zero]

private theorem nat_pow_frob_zmod_poly15 {ℓ : ℕ} [Fact ℓ.Prime] (n : ℕ) :
    ((n : MvPolynomial (Fin 15) (ZMod ℓ)) ^ ℓ) = (n : MvPolynomial (Fin 15) (ZMod ℓ)) := by
  rw [← map_natCast (C : ZMod ℓ →+* MvPolynomial (Fin 15) (ZMod ℓ)) n, ← map_pow,
      MarkXI.Witt.frobenius_fixed (n : ZMod ℓ)]

private theorem two_prime_shift_id4 {T : Type} [CommRing T] {a b : ℕ}
    [Fact a.Prime] [Fact b.Prime] (hab : a ≠ b) (x y z : T) :
    (x ^ a + (a : T) * y) ^ b + (b : T) * (z ^ a) =
      x ^ (a * b) + (a : T) * y ^ b + (b : T) * z ^ a +
        (a : T) * (b : T) * ShtarkiBiPrimeBigWitt.shift a b x y := by
  let w : Square T := ![x, y, z, 0]
  have hg := ghost_frobenius hab w
  have hs := shift_spec a b w
  have hw0 : w 0 = x := rfl
  have hw1 : w 1 = y := rfl
  have hw2 : w 2 = z := rfl
  have hw3 : w 3 = 0 := rfl
  unfold lower upper offDiagonal at hg
  rw [hw0, hw1, hw2, hw3] at hg
  rw [hw0, hw1] at hs
  linear_combination hg - (b : T) * hs

private theorem map_shift_hom {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (φ : R₁ →+* R₂) (a b : ℕ) (x y : R₁) :
    φ (ShtarkiBiPrimeBigWitt.shift a b x y) = ShtarkiBiPrimeBigWitt.shift a b (φ x) (φ y) := by
  simp only [ShtarkiBiPrimeBigWitt.shift, map_add, map_mul, map_natCast, map_pow, map_sum]

private theorem map_vec7_comp {R₁ R₂ : Type} (f : R₁ → R₂) (a0 a1 a2 a3 b0 b1 b2 : R₁) :
    (fun i => f (vec7 a0 a1 a2 a3 b0 b1 b2 i)) =
      vec7 (f a0) (f a1) (f a2) (f a3) (f b0) (f b1) (f b2) := by
  funext i; fin_cases i <;> rfl

private theorem topHypercubeDeltaPoly_dvd_pqrs {p q r s : ℕ}
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact s.Prime]
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s) :
    ((p * q * r * s : ℕ) : P15) ∣ topHypercubeDeltaPoly p q r s hpq hpr hqr hps hqs hrs := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hr : r.Prime := Fact.out
  have hs : s.Prime := Fact.out
  -- 1. Divisibility by p
  have hdvd_p : (p : P15) ∣ topHypercubeDeltaPoly p q r s hpq hpr hqr hps hqs hrs := by
    apply dvd_mvpoly15_of_map_zmod_eq_zero
    let φ : P15 →+* MvPolynomial (Fin 15) (ZMod p) := MvPolynomial.map (Int.castRingHom (ZMod p))
    change φ (topHypercubeDeltaPoly p q r s hpq hpr hqr hps hqs hrs) = 0
    have hp0 : (p : MvPolynomial (Fin 15) (ZMod p)) = 0 := by
      rw [← map_natCast (C : ZMod p →+* MvPolynomial (Fin 15) (ZMod p)) p,
          ZMod.natCast_self, map_zero]
    unfold topHypercubeDeltaPoly
    simp only [map_sub, map_add, map_mul, map_pow, map_natCast]
    rw [map_shift_hom φ q s, map_shift_hom φ r s,
        map_topCubeShift φ q r s hqr hqs hrs, map_vec7_comp]
    simp only [φ, map_X, hp0, zero_mul, add_zero]
    let U0 : MvPolynomial (Fin 15) (ZMod p) := X 0
    let U2 : MvPolynomial (Fin 15) (ZMod p) := X 2
    let U3 : MvPolynomial (Fin 15) (ZMod p) := X 3
    let U6 : MvPolynomial (Fin 15) (ZMod p) := X 6
    let V0 : MvPolynomial (Fin 15) (ZMod p) := X 8
    let V2 : MvPolynomial (Fin 15) (ZMod p) := X 10
    let V3 : MvPolynomial (Fin 15) (ZMod p) := X 11
    let V6 : MvPolynomial (Fin 15) (ZMod p) := X 14
    let Tqrs := topCubeShift q r s hqr hqs hrs (vec7 U0 U2 U3 U6 V0 V2 V3)
    have hbase : U0 ^ (p * q * r) + (q : MvPolynomial (Fin 15) (ZMod p)) * U2 ^ (p * r) +
        (r : MvPolynomial (Fin 15) (ZMod p)) * U3 ^ (p * q) +
        (q : MvPolynomial (Fin 15) (ZMod p)) * (r : MvPolynomial (Fin 15) (ZMod p)) * U6 ^ p =
        (U0 ^ (q * r) + (q : MvPolynomial (Fin 15) (ZMod p)) * U2 ^ r +
          (r : MvPolynomial (Fin 15) (ZMod p)) * U3 ^ q +
          (q : MvPolynomial (Fin 15) (ZMod p)) * (r : MvPolynomial (Fin 15) (ZMod p)) * U6) ^ p := by
      rw [frob_add_zmod_poly15, frob_add_zmod_poly15, frob_add_zmod_poly15,
          mul_pow, mul_pow, mul_pow, mul_pow,
          nat_pow_frob_zmod_poly15 q, nat_pow_frob_zmod_poly15 r,
          ← pow_mul, ← pow_mul, ← pow_mul]
      have e1 : q * r * p = p * q * r := by ring
      have e2 : r * p = p * r := by ring
      have e3 : q * p = p * q := by ring
      rw [e1, e2, e3]
    have hpow_comm :
        ((U0 ^ (q * r) + (q : MvPolynomial (Fin 15) (ZMod p)) * U2 ^ r +
          (r : MvPolynomial (Fin 15) (ZMod p)) * U3 ^ q +
          (q : MvPolynomial (Fin 15) (ZMod p)) * (r : MvPolynomial (Fin 15) (ZMod p)) * U6) ^ p) ^ s =
        ((U0 ^ (q * r) + (q : MvPolynomial (Fin 15) (ZMod p)) * U2 ^ r +
          (r : MvPolynomial (Fin 15) (ZMod p)) * U3 ^ q +
          (q : MvPolynomial (Fin 15) (ZMod p)) * (r : MvPolynomial (Fin 15) (ZMod p)) * U6) ^ s) ^ p := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm p s]
    have hid := congrArg (fun z => z ^ p) (topCubeShift_spec hqr hqs hrs U0 U2 U3 U6 V0 V2 V3)
    repeat rw [frob_add_zmod_poly15] at hid
    repeat rw [mul_pow] at hid
    repeat rw [frob_add_zmod_poly15] at hid
    repeat rw [mul_pow] at hid
    rw [nat_pow_frob_zmod_poly15 q, nat_pow_frob_zmod_poly15 r, nat_pow_frob_zmod_poly15 s] at hid
    repeat rw [← pow_mul] at hid
    change (U0 ^ (p * q * r) + (q : MvPolynomial (Fin 15) (ZMod p)) * U2 ^ (p * r) +
        (r : MvPolynomial (Fin 15) (ZMod p)) * U3 ^ (p * q) +
        (q : MvPolynomial (Fin 15) (ZMod p)) * (r : MvPolynomial (Fin 15) (ZMod p)) * U6 ^ p) ^ s +
      (s : MvPolynomial (Fin 15) (ZMod p)) *
        (V0 ^ (p * q * r) + (q : MvPolynomial (Fin 15) (ZMod p)) * V2 ^ (p * r) +
          (r : MvPolynomial (Fin 15) (ZMod p)) * V3 ^ (p * q) +
          (q : MvPolynomial (Fin 15) (ZMod p)) * (r : MvPolynomial (Fin 15) (ZMod p)) * V6 ^ p) -
      (U0 ^ (p * q * r * s) + (q : MvPolynomial (Fin 15) (ZMod p)) * U2 ^ (p * r * s) +
        (r : MvPolynomial (Fin 15) (ZMod p)) * U3 ^ (p * q * s) +
        (s : MvPolynomial (Fin 15) (ZMod p)) * V0 ^ (p * q * r) +
        (q : MvPolynomial (Fin 15) (ZMod p)) * (r : MvPolynomial (Fin 15) (ZMod p)) * U6 ^ (p * s) +
        (q : MvPolynomial (Fin 15) (ZMod p)) * (s : MvPolynomial (Fin 15) (ZMod p)) *
          (V2 + ShtarkiBiPrimeBigWitt.shift q s U0 U2) ^ (p * r) +
        (r : MvPolynomial (Fin 15) (ZMod p)) * (s : MvPolynomial (Fin 15) (ZMod p)) *
          (V3 + ShtarkiBiPrimeBigWitt.shift r s U0 U3) ^ (p * q) +
        (q : MvPolynomial (Fin 15) (ZMod p)) * (r : MvPolynomial (Fin 15) (ZMod p)) *
          (s : MvPolynomial (Fin 15) (ZMod p)) * (V6 + Tqrs) ^ p) = 0
    rw [hbase, hpow_comm, frob_add_zmod_poly15 V6 Tqrs]
    have he1 : q * r * p = p * q * r := by ring
    have he2 : r * p = p * r := by ring
    have he3 : q * p = p * q := by ring
    have he4 : q * r * s * p = p * q * r * s := by ring
    have he5 : r * s * p = p * r * s := by ring
    have he6 : q * s * p = p * q * s := by ring
    have he7 : s * p = p * s := by ring
    rw [he1, he2, he3, he4, he5, he6, he7] at hid
    linear_combination hid
  -- 2. Divisibility by q
  have hdvd_q : (q : P15) ∣ topHypercubeDeltaPoly p q r s hpq hpr hqr hps hqs hrs := by
    apply dvd_mvpoly15_of_map_zmod_eq_zero
    let φ : P15 →+* MvPolynomial (Fin 15) (ZMod q) := MvPolynomial.map (Int.castRingHom (ZMod q))
    change φ (topHypercubeDeltaPoly p q r s hpq hpr hqr hps hqs hrs) = 0
    have hq0 : (q : MvPolynomial (Fin 15) (ZMod q)) = 0 := by
      rw [← map_natCast (C : ZMod q →+* MvPolynomial (Fin 15) (ZMod q)) q,
          ZMod.natCast_self, map_zero]
    unfold topHypercubeDeltaPoly
    simp only [map_sub, map_add, map_mul, map_pow, map_natCast]
    rw [map_shift_hom φ p s, map_shift_hom φ r s,
        map_topCubeShift φ p r s hpr hps hrs, map_vec7_comp]
    simp only [φ, map_X, hq0, zero_mul, mul_zero, add_zero]
    let U0 : MvPolynomial (Fin 15) (ZMod q) := X 0
    let U1 : MvPolynomial (Fin 15) (ZMod q) := X 1
    let U3 : MvPolynomial (Fin 15) (ZMod q) := X 3
    let U5 : MvPolynomial (Fin 15) (ZMod q) := X 5
    let V0 : MvPolynomial (Fin 15) (ZMod q) := X 8
    let V1 : MvPolynomial (Fin 15) (ZMod q) := X 9
    let V3 : MvPolynomial (Fin 15) (ZMod q) := X 11
    let V5 : MvPolynomial (Fin 15) (ZMod q) := X 13
    let Tprs := topCubeShift p r s hpr hps hrs (vec7 U0 U1 U3 U5 V0 V1 V3)
    have hbase : U0 ^ (p * q * r) + (p : MvPolynomial (Fin 15) (ZMod q)) * U1 ^ (q * r) +
        (r : MvPolynomial (Fin 15) (ZMod q)) * U3 ^ (p * q) +
        (p : MvPolynomial (Fin 15) (ZMod q)) * (r : MvPolynomial (Fin 15) (ZMod q)) * U5 ^ q =
        (U0 ^ (p * r) + (p : MvPolynomial (Fin 15) (ZMod q)) * U1 ^ r +
          (r : MvPolynomial (Fin 15) (ZMod q)) * U3 ^ p +
          (p : MvPolynomial (Fin 15) (ZMod q)) * (r : MvPolynomial (Fin 15) (ZMod q)) * U5) ^ q := by
      rw [frob_add_zmod_poly15, frob_add_zmod_poly15, frob_add_zmod_poly15,
          mul_pow, mul_pow, mul_pow, mul_pow,
          nat_pow_frob_zmod_poly15 p, nat_pow_frob_zmod_poly15 r,
          ← pow_mul, ← pow_mul, ← pow_mul]
      have e1 : p * r * q = p * q * r := by ring
      have e2 : r * q = q * r := by ring
      rw [e1, e2]
    have hpow_comm :
        ((U0 ^ (p * r) + (p : MvPolynomial (Fin 15) (ZMod q)) * U1 ^ r +
          (r : MvPolynomial (Fin 15) (ZMod q)) * U3 ^ p +
          (p : MvPolynomial (Fin 15) (ZMod q)) * (r : MvPolynomial (Fin 15) (ZMod q)) * U5) ^ q) ^ s =
        ((U0 ^ (p * r) + (p : MvPolynomial (Fin 15) (ZMod q)) * U1 ^ r +
          (r : MvPolynomial (Fin 15) (ZMod q)) * U3 ^ p +
          (p : MvPolynomial (Fin 15) (ZMod q)) * (r : MvPolynomial (Fin 15) (ZMod q)) * U5) ^ s) ^ q := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm q s]
    have hid := congrArg (fun z => z ^ q) (topCubeShift_spec hpr hps hrs U0 U1 U3 U5 V0 V1 V3)
    repeat rw [frob_add_zmod_poly15] at hid
    repeat rw [mul_pow] at hid
    repeat rw [frob_add_zmod_poly15] at hid
    repeat rw [mul_pow] at hid
    rw [nat_pow_frob_zmod_poly15 p, nat_pow_frob_zmod_poly15 r, nat_pow_frob_zmod_poly15 s] at hid
    repeat rw [← pow_mul] at hid
    change (U0 ^ (p * q * r) + (p : MvPolynomial (Fin 15) (ZMod q)) * U1 ^ (q * r) +
        (r : MvPolynomial (Fin 15) (ZMod q)) * U3 ^ (p * q) +
        (p : MvPolynomial (Fin 15) (ZMod q)) * (r : MvPolynomial (Fin 15) (ZMod q)) * U5 ^ q) ^ s +
      (s : MvPolynomial (Fin 15) (ZMod q)) *
        (V0 ^ (p * q * r) + (p : MvPolynomial (Fin 15) (ZMod q)) * V1 ^ (q * r) +
          (r : MvPolynomial (Fin 15) (ZMod q)) * V3 ^ (p * q) +
          (p : MvPolynomial (Fin 15) (ZMod q)) * (r : MvPolynomial (Fin 15) (ZMod q)) * V5 ^ q) -
      (U0 ^ (p * q * r * s) + (p : MvPolynomial (Fin 15) (ZMod q)) * U1 ^ (q * r * s) +
        (r : MvPolynomial (Fin 15) (ZMod q)) * U3 ^ (p * q * s) +
        (s : MvPolynomial (Fin 15) (ZMod q)) * V0 ^ (p * q * r) +
        (p : MvPolynomial (Fin 15) (ZMod q)) * (r : MvPolynomial (Fin 15) (ZMod q)) * U5 ^ (q * s) +
        (p : MvPolynomial (Fin 15) (ZMod q)) * (s : MvPolynomial (Fin 15) (ZMod q)) *
          (V1 + ShtarkiBiPrimeBigWitt.shift p s U0 U1) ^ (q * r) +
        (r : MvPolynomial (Fin 15) (ZMod q)) * (s : MvPolynomial (Fin 15) (ZMod q)) *
          (V3 + ShtarkiBiPrimeBigWitt.shift r s U0 U3) ^ (p * q) +
        (p : MvPolynomial (Fin 15) (ZMod q)) * (r : MvPolynomial (Fin 15) (ZMod q)) *
          (s : MvPolynomial (Fin 15) (ZMod q)) * (V5 + Tprs) ^ q) = 0
    rw [hbase, hpow_comm, frob_add_zmod_poly15 V5 Tprs]
    have he1 : p * r * q = p * q * r := by ring
    have he2 : r * q = q * r := by ring
    have he4 : p * r * s * q = p * q * r * s := by ring
    have he5 : r * s * q = q * r * s := by ring
    have he6 : p * s * q = p * q * s := by ring
    have he7 : s * q = q * s := by ring
    rw [he1, he2, he4, he5, he6, he7] at hid
    linear_combination hid
  -- 3. Divisibility by r
  have hdvd_r : (r : P15) ∣ topHypercubeDeltaPoly p q r s hpq hpr hqr hps hqs hrs := by
    apply dvd_mvpoly15_of_map_zmod_eq_zero
    let φ : P15 →+* MvPolynomial (Fin 15) (ZMod r) := MvPolynomial.map (Int.castRingHom (ZMod r))
    change φ (topHypercubeDeltaPoly p q r s hpq hpr hqr hps hqs hrs) = 0
    have hr0 : (r : MvPolynomial (Fin 15) (ZMod r)) = 0 := by
      rw [← map_natCast (C : ZMod r →+* MvPolynomial (Fin 15) (ZMod r)) r,
          ZMod.natCast_self, map_zero]
    unfold topHypercubeDeltaPoly
    simp only [map_sub, map_add, map_mul, map_pow, map_natCast]
    rw [map_shift_hom φ p s, map_shift_hom φ q s,
        map_topCubeShift φ p q s hpq hps hqs, map_vec7_comp]
    simp only [φ, map_X, hr0, zero_mul, mul_zero, add_zero]
    let U0 : MvPolynomial (Fin 15) (ZMod r) := X 0
    let U1 : MvPolynomial (Fin 15) (ZMod r) := X 1
    let U2 : MvPolynomial (Fin 15) (ZMod r) := X 2
    let U4 : MvPolynomial (Fin 15) (ZMod r) := X 4
    let V0 : MvPolynomial (Fin 15) (ZMod r) := X 8
    let V1 : MvPolynomial (Fin 15) (ZMod r) := X 9
    let V2 : MvPolynomial (Fin 15) (ZMod r) := X 10
    let V4 : MvPolynomial (Fin 15) (ZMod r) := X 12
    let Tpqs := topCubeShift p q s hpq hps hqs (vec7 U0 U1 U2 U4 V0 V1 V2)
    have hbase : U0 ^ (p * q * r) + (p : MvPolynomial (Fin 15) (ZMod r)) * U1 ^ (q * r) +
        (q : MvPolynomial (Fin 15) (ZMod r)) * U2 ^ (p * r) +
        (p : MvPolynomial (Fin 15) (ZMod r)) * (q : MvPolynomial (Fin 15) (ZMod r)) * U4 ^ r =
        (U0 ^ (p * q) + (p : MvPolynomial (Fin 15) (ZMod r)) * U1 ^ q +
          (q : MvPolynomial (Fin 15) (ZMod r)) * U2 ^ p +
          (p : MvPolynomial (Fin 15) (ZMod r)) * (q : MvPolynomial (Fin 15) (ZMod r)) * U4) ^ r := by
      rw [frob_add_zmod_poly15, frob_add_zmod_poly15, frob_add_zmod_poly15,
          mul_pow, mul_pow, mul_pow, mul_pow,
          nat_pow_frob_zmod_poly15 p, nat_pow_frob_zmod_poly15 q,
          ← pow_mul, ← pow_mul, ← pow_mul]
    have hpow_comm :
        ((U0 ^ (p * q) + (p : MvPolynomial (Fin 15) (ZMod r)) * U1 ^ q +
          (q : MvPolynomial (Fin 15) (ZMod r)) * U2 ^ p +
          (p : MvPolynomial (Fin 15) (ZMod r)) * (q : MvPolynomial (Fin 15) (ZMod r)) * U4) ^ r) ^ s =
        ((U0 ^ (p * q) + (p : MvPolynomial (Fin 15) (ZMod r)) * U1 ^ q +
          (q : MvPolynomial (Fin 15) (ZMod r)) * U2 ^ p +
          (p : MvPolynomial (Fin 15) (ZMod r)) * (q : MvPolynomial (Fin 15) (ZMod r)) * U4) ^ s) ^ r := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm r s]
    have hid := congrArg (fun z => z ^ r) (topCubeShift_spec hpq hps hqs U0 U1 U2 U4 V0 V1 V2)
    repeat rw [frob_add_zmod_poly15] at hid
    repeat rw [mul_pow] at hid
    repeat rw [frob_add_zmod_poly15] at hid
    repeat rw [mul_pow] at hid
    rw [nat_pow_frob_zmod_poly15 p, nat_pow_frob_zmod_poly15 q, nat_pow_frob_zmod_poly15 s] at hid
    repeat rw [← pow_mul] at hid
    change (U0 ^ (p * q * r) + (p : MvPolynomial (Fin 15) (ZMod r)) * U1 ^ (q * r) +
        (q : MvPolynomial (Fin 15) (ZMod r)) * U2 ^ (p * r) +
        (p : MvPolynomial (Fin 15) (ZMod r)) * (q : MvPolynomial (Fin 15) (ZMod r)) * U4 ^ r) ^ s +
      (s : MvPolynomial (Fin 15) (ZMod r)) *
        (V0 ^ (p * q * r) + (p : MvPolynomial (Fin 15) (ZMod r)) * V1 ^ (q * r) +
          (q : MvPolynomial (Fin 15) (ZMod r)) * V2 ^ (p * r) +
          (p : MvPolynomial (Fin 15) (ZMod r)) * (q : MvPolynomial (Fin 15) (ZMod r)) * V4 ^ r) -
      (U0 ^ (p * q * r * s) + (p : MvPolynomial (Fin 15) (ZMod r)) * U1 ^ (q * r * s) +
        (q : MvPolynomial (Fin 15) (ZMod r)) * U2 ^ (p * r * s) +
        (s : MvPolynomial (Fin 15) (ZMod r)) * V0 ^ (p * q * r) +
        (p : MvPolynomial (Fin 15) (ZMod r)) * (q : MvPolynomial (Fin 15) (ZMod r)) * U4 ^ (r * s) +
        (p : MvPolynomial (Fin 15) (ZMod r)) * (s : MvPolynomial (Fin 15) (ZMod r)) *
          (V1 + ShtarkiBiPrimeBigWitt.shift p s U0 U1) ^ (q * r) +
        (q : MvPolynomial (Fin 15) (ZMod r)) * (s : MvPolynomial (Fin 15) (ZMod r)) *
          (V2 + ShtarkiBiPrimeBigWitt.shift q s U0 U2) ^ (p * r) +
        (p : MvPolynomial (Fin 15) (ZMod r)) * (q : MvPolynomial (Fin 15) (ZMod r)) *
          (s : MvPolynomial (Fin 15) (ZMod r)) * (V4 + Tpqs) ^ r) = 0
    rw [hbase, hpow_comm, frob_add_zmod_poly15 V4 Tpqs]
    have he4 : p * q * s * r = p * q * r * s := by ring
    have he5 : q * s * r = q * r * s := by ring
    have he6 : p * s * r = p * r * s := by ring
    have he7 : s * r = r * s := by ring
    rw [he4, he5, he6, he7] at hid
    linear_combination hid
  -- 4. Divisibility by s
  have hdvd_s : (s : P15) ∣ topHypercubeDeltaPoly p q r s hpq hpr hqr hps hqs hrs := by
    apply dvd_mvpoly15_of_map_zmod_eq_zero
    let φ : P15 →+* MvPolynomial (Fin 15) (ZMod s) := MvPolynomial.map (Int.castRingHom (ZMod s))
    change φ (topHypercubeDeltaPoly p q r s hpq hpr hqr hps hqs hrs) = 0
    have hs0 : (s : MvPolynomial (Fin 15) (ZMod s)) = 0 := by
      rw [← map_natCast (C : ZMod s →+* MvPolynomial (Fin 15) (ZMod s)) s,
          ZMod.natCast_self, map_zero]
    unfold topHypercubeDeltaPoly
    simp only [φ, map_sub, map_add, map_mul, map_pow, map_natCast, map_X,
      hs0, mul_zero, zero_mul, add_zero]
    repeat rw [frob_add_zmod_poly15]
    repeat rw [mul_pow]
    rw [nat_pow_frob_zmod_poly15 p, nat_pow_frob_zmod_poly15 q, nat_pow_frob_zmod_poly15 r]
    repeat rw [← pow_mul]
    ring
  -- Combine coprime prime factors p, q, r, s in P15
  have hcop_pq : IsCoprime (p : P15) (q : P15) := ((Nat.coprime_primes hp hq).mpr hpq).cast
  have hdvd_pq : ((p * q : ℕ) : P15) ∣ topHypercubeDeltaPoly p q r s hpq hpr hqr hps hqs hrs := by
    rw [Nat.cast_mul]; exact hcop_pq.mul_dvd hdvd_p hdvd_q
  have hcop_pqr_nat : (p * q).Coprime r :=
    Nat.Coprime.mul_left ((Nat.coprime_primes hp hr).mpr hpr) ((Nat.coprime_primes hq hr).mpr hqr)
  have hdvd_pqr : ((p * q * r : ℕ) : P15) ∣ topHypercubeDeltaPoly p q r s hpq hpr hqr hps hqs hrs := by
    rw [Nat.cast_mul]; exact hcop_pqr_nat.cast.mul_dvd hdvd_pq hdvd_r
  have hcop_pqrs_nat : (p * q * r).Coprime s :=
    Nat.Coprime.mul_left
      (Nat.Coprime.mul_left ((Nat.coprime_primes hp hs).mpr hps) ((Nat.coprime_primes hq hs).mpr hqs))
      ((Nat.coprime_primes hr hs).mpr hrs)
  rw [Nat.cast_mul]
  exact hcop_pqrs_nat.cast.mul_dvd hdvd_pqr hdvd_s

/-- Universal integer-coefficient top-corner 4-prime Witt shift polynomial over any `CommRing R`. -/
irreducible_def topHypercubeShift {R : Type} [CommRing R] (p q r s : ℕ)
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact s.Prime]
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s) (v : Fin 15 → R) : R :=
  MvPolynomial.eval₂ (Int.castRingHom R) v
    (Classical.choose (topHypercubeDeltaPoly_dvd_pqrs hpq hpr hqr hps hqs hrs))

theorem topHypercubeShift_spec {R : Type} [CommRing R] {p q r s : ℕ}
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact s.Prime]
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s)
    (u0 u1 u2 u3 u4 u5 u6 u7 v0 v1 v2 v3 v4 v5 v6 : R) :
    let wps  := v1 + ShtarkiBiPrimeBigWitt.shift p s u0 u1
    let wqs  := v2 + ShtarkiBiPrimeBigWitt.shift q s u0 u2
    let wrs  := v3 + ShtarkiBiPrimeBigWitt.shift r s u0 u3
    let wpqs := v4 + topCubeShift p q s hpq hps hqs (vec7 u0 u1 u2 u4 v0 v1 v2)
    let wprs := v5 + topCubeShift p r s hpr hps hrs (vec7 u0 u1 u3 u5 v0 v1 v3)
    let wqrs := v6 + topCubeShift q r s hqr hqs hrs (vec7 u0 u2 u3 u6 v0 v2 v3)
    (u0 ^ (p * q * r) + (p : R) * u1 ^ (q * r) + (q : R) * u2 ^ (p * r) +
      (r : R) * u3 ^ (p * q) + (p : R) * (q : R) * u4 ^ r +
      (p : R) * (r : R) * u5 ^ q + (q : R) * (r : R) * u6 ^ p +
      (p : R) * (q : R) * (r : R) * u7) ^ s +
    (s : R) *
      (v0 ^ (p * q * r) + (p : R) * v1 ^ (q * r) + (q : R) * v2 ^ (p * r) +
        (r : R) * v3 ^ (p * q) + (p : R) * (q : R) * v4 ^ r +
        (p : R) * (r : R) * v5 ^ q + (q : R) * (r : R) * v6 ^ p) =
    u0 ^ (p * q * r * s) +
      (p : R) * u1 ^ (q * r * s) + (q : R) * u2 ^ (p * r * s) +
      (r : R) * u3 ^ (p * q * s) + (s : R) * v0 ^ (p * q * r) +
      (p : R) * (q : R) * u4 ^ (r * s) + (p : R) * (r : R) * u5 ^ (q * s) +
      (p : R) * (s : R) * wps ^ (q * r) + (q : R) * (r : R) * u6 ^ (p * s) +
      (q : R) * (s : R) * wqs ^ (p * r) + (r : R) * (s : R) * wrs ^ (p * q) +
      (p : R) * (q : R) * (r : R) * u7 ^ s +
      (p : R) * (q : R) * (s : R) * wpqs ^ r +
      (p : R) * (r : R) * (s : R) * wprs ^ q +
      (q : R) * (r : R) * (s : R) * wqrs ^ p +
      (p : R) * (q : R) * (r : R) * (s : R) *
        topHypercubeShift p q r s hpq hpr hqr hps hqs hrs
          (vec15 u0 u1 u2 u3 u4 u5 u6 u7 v0 v1 v2 v3 v4 v5 v6) := by
  let vec := vec15 u0 u1 u2 u3 u4 u5 u6 u7 v0 v1 v2 v3 v4 v5 v6
  let φ : P15 →+* R := eval₂Hom (Int.castRingHom R) vec
  let Q : P15 := Classical.choose (topHypercubeDeltaPoly_dvd_pqrs hpq hpr hqr hps hqs hrs)
  have hQ : topHypercubeDeltaPoly p q r s hpq hpr hqr hps hqs hrs = ((p * q * r * s : ℕ) : P15) * Q :=
    Classical.choose_spec (topHypercubeDeltaPoly_dvd_pqrs hpq hpr hqr hps hqs hrs)
  have heval := congrArg φ hQ
  have hφ_rhs : φ (((p * q * r * s : ℕ) : P15) * Q) =
      (p : R) * (q : R) * (r : R) * (s : R) *
        topHypercubeShift p q r s hpq hpr hqr hps hqs hrs vec := by
    rw [map_mul, map_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, topHypercubeShift_def]
    rfl
  rw [hφ_rhs] at heval
  have hX (i : Fin 15) : φ (X i) = vec i := eval₂Hom_X' _ _ i
  unfold topHypercubeDeltaPoly at heval
  simp only [map_sub, map_add, map_mul, map_pow, map_natCast] at heval
  rw [map_shift_hom φ p s, map_shift_hom φ q s, map_shift_hom φ r s,
      map_topCubeShift φ p q s hpq hps hqs, map_topCubeShift φ p r s hpr hps hrs,
      map_topCubeShift φ q r s hqr hqs hrs,
      map_vec7_comp, map_vec7_comp, map_vec7_comp] at heval
  simp only [hX, vec, vec15] at heval
  dsimp only
  linear_combination heval

end TopHypercubePolynomial

/-- **Division-Free Integral 16-Slot 4-Prime Big-Witt Coordinate Equivalence
    (`fourPrimeCoordinates`):**
    Identifies `FourPrimeWitt R p q r s = Short s (ThreePrimeWitt R p q r)` with `(Fin 16 → R)`
    over **every** commutative ring `R` via unit-diagonal triangular polynomial shifts on top of
    `cubeCoordinates p q r`. -/
def fourPrimeCoordinates (p q r s : ℕ)
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact s.Prime]
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s) (R : Type) [CommRing R] :
    FourPrimeWitt R p q r s ≃ FourPrimeVec R where
  toFun x :=
    let u := cubeCoordinates p q r hpq hpr hqr R x.a
    let v := cubeCoordinates p q r hpq hpr hqr R x.b
    vec16
      (u 0) (u 1) (u 2) (u 3) (v 0) (u 4) (u 5)
      (v 1 + ShtarkiBiPrimeBigWitt.shift p s (u 0) (u 1))
      (u 6)
      (v 2 + ShtarkiBiPrimeBigWitt.shift q s (u 0) (u 2))
      (v 3 + ShtarkiBiPrimeBigWitt.shift r s (u 0) (u 3))
      (u 7)
      (v 4 + topCubeShift p q s hpq hps hqs (vec7 (u 0) (u 1) (u 2) (u 4) (v 0) (v 1) (v 2)))
      (v 5 + topCubeShift p r s hpr hps hrs (vec7 (u 0) (u 1) (u 3) (u 5) (v 0) (v 1) (v 3)))
      (v 6 + topCubeShift q r s hqr hqs hrs (vec7 (u 0) (u 2) (u 3) (u 6) (v 0) (v 2) (v 3)))
      (v 7 + topHypercubeShift p q r s hpq hpr hqr hps hqs hrs
        (vec15 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7)
          (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)))
  invFun w :=
    let u0 := w 0;  let u1 := w 1;  let u2 := w 2;  let u3 := w 3
    let u4 := w 5;  let u5 := w 6;  let u6 := w 8;  let u7 := w 11
    let v0 := w 4
    let v1 := w 7 - ShtarkiBiPrimeBigWitt.shift p s u0 u1
    let v2 := w 9 - ShtarkiBiPrimeBigWitt.shift q s u0 u2
    let v3 := w 10 - ShtarkiBiPrimeBigWitt.shift r s u0 u3
    let v4 := w 12 - topCubeShift p q s hpq hps hqs (vec7 u0 u1 u2 u4 v0 v1 v2)
    let v5 := w 13 - topCubeShift p r s hpr hps hrs (vec7 u0 u1 u3 u5 v0 v1 v3)
    let v6 := w 14 - topCubeShift q r s hqr hqs hrs (vec7 u0 u2 u3 u6 v0 v2 v3)
    let v7 := w 15 - topHypercubeShift p q r s hpq hpr hqr hps hqs hrs
      (vec15 u0 u1 u2 u3 u4 u5 u6 u7 v0 v1 v2 v3 v4 v5 v6)
    ⟨(cubeCoordinates p q r hpq hpr hqr R).symm (vec8 u0 u1 u2 u3 u4 u5 u6 u7),
     (cubeCoordinates p q r hpq hpr hqr R).symm (vec8 v0 v1 v2 v3 v4 v5 v6 v7)⟩
  left_inv x := by
    let u := cubeCoordinates p q r hpq hpr hqr R x.a
    let v := cubeCoordinates p q r hpq hpr hqr R x.b
    have hu : vec8 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) = u := by
      funext i; fin_cases i <;> rfl
    have hv : vec8 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) = v := by
      funext i; fin_cases i <;> rfl
    apply Short.ext
    · simp only [vec16_0, vec16_1, vec16_2, vec16_3, vec16_5, vec16_6, vec16_8, vec16_11]
      rw [hu, Equiv.symm_apply_apply]
    · simp only [vec16_0, vec16_1, vec16_2, vec16_3, vec16_4, vec16_5, vec16_6, vec16_7,
        vec16_8, vec16_9, vec16_10, vec16_11, vec16_12, vec16_13, vec16_14, vec16_15,
        add_sub_cancel_right]
      rw [hv, Equiv.symm_apply_apply]
  right_inv w := by
    funext i
    simp only [Equiv.apply_symm_apply,
      vec8_0, vec8_1, vec8_2, vec8_3, vec8_4, vec8_5, vec8_6, vec8_7, sub_add_cancel]
    fin_cases i <;> rfl

/-- **Exact 16-Slot 4-Prime Big-Witt Ghost Theorem (`ghostFourPrime_spec`):**
    Under `fourPrimeCoordinates`, `ghostFourPrime p q r s` reproduces all 16 standard divisor
    big-Witt ghost polynomials `standardFourPrimeGhosts p q r s`. -/
theorem ghostFourPrime_spec {R : Type} [CommRing R] {p q r s : ℕ}
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact s.Prime]
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hps : p ≠ s) (hqs : q ≠ s) (hrs : r ≠ s)
    (x : FourPrimeWitt R p q r s) :
    ghostFourPrime p q r s x =
      standardFourPrimeGhosts p q r s
        (fourPrimeCoordinates p q r s hpq hpr hqr hps hqs hrs R x) := by
  let u := cubeCoordinates p q r hpq hpr hqr R x.a
  let v := cubeCoordinates p q r hpq hpr hqr R x.b
  have hga := ghostCube_spec hpq hpr hqr x.a
  have hgb := ghostCube_spec hpq hpr hqr x.b
  have hgh_s : ∀ k : Fin 8,
      ghostCube p q r (Short.ghost x) k =
        (ghostCube p q r x.a k) ^ s + (s : R) * (ghostCube p q r x.b k) := by
    intro k
    change ghostCube p q r (x.a ^ s + (s : ThreePrimeWitt R p q r) * x.b) k = _
    rw [map_add, map_pow, map_mul, map_natCast]
    rfl
  funext i
  fin_cases i
  · change ghostCube p q r x.a 0 = u 0; rw [hga]; rfl
  · change ghostCube p q r x.a 1 = _; rw [hga]; rfl
  · change ghostCube p q r x.a 2 = _; rw [hga]; rfl
  · change ghostCube p q r x.a 3 = _; rw [hga]; rfl
  · change ghostCube p q r (Short.ghost x) 0 = _
    rw [hgh_s 0, hga, hgb]; rfl
  · change ghostCube p q r x.a 4 = _; rw [hga]; rfl
  · change ghostCube p q r x.a 5 = _; rw [hga]; rfl
  · change ghostCube p q r (Short.ghost x) 1 = _
    rw [hgh_s 1, hga, hgb]
    change (u 0 ^ p + (p : R) * u 1) ^ s + (s : R) * (v 0 ^ p + (p : R) * v 1) =
      u 0 ^ (p * s) + (p : R) * u 1 ^ s + (s : R) * v 0 ^ p +
        (p : R) * (s : R) * (v 1 + ShtarkiBiPrimeBigWitt.shift p s (u 0) (u 1))
    have h2 := two_prime_shift_id4 hps (u 0) (u 1) (v 0)
    linear_combination h2
  · change ghostCube p q r x.a 6 = _; rw [hga]; rfl
  · change ghostCube p q r (Short.ghost x) 2 = _
    rw [hgh_s 2, hga, hgb]
    change (u 0 ^ q + (q : R) * u 2) ^ s + (s : R) * (v 0 ^ q + (q : R) * v 2) =
      u 0 ^ (q * s) + (q : R) * u 2 ^ s + (s : R) * v 0 ^ q +
        (q : R) * (s : R) * (v 2 + ShtarkiBiPrimeBigWitt.shift q s (u 0) (u 2))
    have h2 := two_prime_shift_id4 hqs (u 0) (u 2) (v 0)
    linear_combination h2
  · change ghostCube p q r (Short.ghost x) 3 = _
    rw [hgh_s 3, hga, hgb]
    change (u 0 ^ r + (r : R) * u 3) ^ s + (s : R) * (v 0 ^ r + (r : R) * v 3) =
      u 0 ^ (r * s) + (r : R) * u 3 ^ s + (s : R) * v 0 ^ r +
        (r : R) * (s : R) * (v 3 + ShtarkiBiPrimeBigWitt.shift r s (u 0) (u 3))
    have h2 := two_prime_shift_id4 hrs (u 0) (u 3) (v 0)
    linear_combination h2
  · change ghostCube p q r x.a 7 = _; rw [hga]; rfl
  · change ghostCube p q r (Short.ghost x) 4 = _
    rw [hgh_s 4, hga, hgb]
    change (u 0 ^ (p * q) + (p : R) * u 1 ^ q + (q : R) * u 2 ^ p + (p : R) * (q : R) * u 4) ^ s +
        (s : R) * (v 0 ^ (p * q) + (p : R) * v 1 ^ q + (q : R) * v 2 ^ p + (p : R) * (q : R) * v 4) =
      u 0 ^ (p * q * s) + (p : R) * u 1 ^ (q * s) + (q : R) * u 2 ^ (p * s) +
        (s : R) * v 0 ^ (p * q) + (p : R) * (q : R) * u 4 ^ s +
        (p : R) * (s : R) * (v 1 + ShtarkiBiPrimeBigWitt.shift p s (u 0) (u 1)) ^ q +
        (q : R) * (s : R) * (v 2 + ShtarkiBiPrimeBigWitt.shift q s (u 0) (u 2)) ^ p +
        (p : R) * (q : R) * (s : R) *
          (v 4 + topCubeShift p q s hpq hps hqs (vec7 (u 0) (u 1) (u 2) (u 4) (v 0) (v 1) (v 2)))
    have h3 := topCubeShift_spec hpq hps hqs (u 0) (u 1) (u 2) (u 4) (v 0) (v 1) (v 2)
    linear_combination h3
  · change ghostCube p q r (Short.ghost x) 5 = _
    rw [hgh_s 5, hga, hgb]
    change (u 0 ^ (p * r) + (p : R) * u 1 ^ r + (r : R) * u 3 ^ p + (p : R) * (r : R) * u 5) ^ s +
        (s : R) * (v 0 ^ (p * r) + (p : R) * v 1 ^ r + (r : R) * v 3 ^ p + (p : R) * (r : R) * v 5) =
      u 0 ^ (p * r * s) + (p : R) * u 1 ^ (r * s) + (r : R) * u 3 ^ (p * s) +
        (s : R) * v 0 ^ (p * r) + (p : R) * (r : R) * u 5 ^ s +
        (p : R) * (s : R) * (v 1 + ShtarkiBiPrimeBigWitt.shift p s (u 0) (u 1)) ^ r +
        (r : R) * (s : R) * (v 3 + ShtarkiBiPrimeBigWitt.shift r s (u 0) (u 3)) ^ p +
        (p : R) * (r : R) * (s : R) *
          (v 5 + topCubeShift p r s hpr hps hrs (vec7 (u 0) (u 1) (u 3) (u 5) (v 0) (v 1) (v 3)))
    have h3 := topCubeShift_spec hpr hps hrs (u 0) (u 1) (u 3) (u 5) (v 0) (v 1) (v 3)
    linear_combination h3
  · change ghostCube p q r (Short.ghost x) 6 = _
    rw [hgh_s 6, hga, hgb]
    change (u 0 ^ (q * r) + (q : R) * u 2 ^ r + (r : R) * u 3 ^ q + (q : R) * (r : R) * u 6) ^ s +
        (s : R) * (v 0 ^ (q * r) + (q : R) * v 2 ^ r + (r : R) * v 3 ^ q + (q : R) * (r : R) * v 6) =
      u 0 ^ (q * r * s) + (q : R) * u 2 ^ (r * s) + (r : R) * u 3 ^ (q * s) +
        (s : R) * v 0 ^ (q * r) + (q : R) * (r : R) * u 6 ^ s +
        (q : R) * (s : R) * (v 2 + ShtarkiBiPrimeBigWitt.shift q s (u 0) (u 2)) ^ r +
        (r : R) * (s : R) * (v 3 + ShtarkiBiPrimeBigWitt.shift r s (u 0) (u 3)) ^ q +
        (q : R) * (r : R) * (s : R) *
          (v 6 + topCubeShift q r s hqr hqs hrs (vec7 (u 0) (u 2) (u 3) (u 6) (v 0) (v 2) (v 3)))
    have h3 := topCubeShift_spec hqr hqs hrs (u 0) (u 2) (u 3) (u 6) (v 0) (v 2) (v 3)
    linear_combination h3
  · change ghostCube p q r (Short.ghost x) 7 = _
    rw [hgh_s 7, hga, hgb]
    change (u 0 ^ (p * q * r) + (p : R) * u 1 ^ (q * r) + (q : R) * u 2 ^ (p * r) +
        (r : R) * u 3 ^ (p * q) + (p : R) * (q : R) * u 4 ^ r +
        (p : R) * (r : R) * u 5 ^ q + (q : R) * (r : R) * u 6 ^ p +
        (p : R) * (q : R) * (r : R) * u 7) ^ s +
      (s : R) *
        (v 0 ^ (p * q * r) + (p : R) * v 1 ^ (q * r) + (q : R) * v 2 ^ (p * r) +
          (r : R) * v 3 ^ (p * q) + (p : R) * (q : R) * v 4 ^ r +
          (p : R) * (r : R) * v 5 ^ q + (q : R) * (r : R) * v 6 ^ p +
          (p : R) * (q : R) * (r : R) * v 7) =
      u 0 ^ (p * q * r * s) +
        (p : R) * u 1 ^ (q * r * s) + (q : R) * u 2 ^ (p * r * s) +
        (r : R) * u 3 ^ (p * q * s) + (s : R) * v 0 ^ (p * q * r) +
        (p : R) * (q : R) * u 4 ^ (r * s) + (p : R) * (r : R) * u 5 ^ (q * s) +
        (p : R) * (s : R) * (v 1 + ShtarkiBiPrimeBigWitt.shift p s (u 0) (u 1)) ^ (q * r) +
        (q : R) * (r : R) * u 6 ^ (p * s) +
        (q : R) * (s : R) * (v 2 + ShtarkiBiPrimeBigWitt.shift q s (u 0) (u 2)) ^ (p * r) +
        (r : R) * (s : R) * (v 3 + ShtarkiBiPrimeBigWitt.shift r s (u 0) (u 3)) ^ (p * q) +
        (p : R) * (q : R) * (r : R) * u 7 ^ s +
        (p : R) * (q : R) * (s : R) *
          (v 4 + topCubeShift p q s hpq hps hqs (vec7 (u 0) (u 1) (u 2) (u 4) (v 0) (v 1) (v 2))) ^ r +
        (p : R) * (r : R) * (s : R) *
          (v 5 + topCubeShift p r s hpr hps hrs (vec7 (u 0) (u 1) (u 3) (u 5) (v 0) (v 1) (v 3))) ^ q +
        (q : R) * (r : R) * (s : R) *
          (v 6 + topCubeShift q r s hqr hqs hrs (vec7 (u 0) (u 2) (u 3) (u 6) (v 0) (v 2) (v 3))) ^ p +
        (p : R) * (q : R) * (r : R) * (s : R) *
          (v 7 + topHypercubeShift p q r s hpq hpr hqr hps hqs hrs
            (vec15 (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7)
              (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)))
    have h4 := topHypercubeShift_spec hpq hpr hqr hps hqs hrs
      (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7)
      (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
    linear_combination h4

/-- Boolean 4-tuple selector `(b_s, b_r, b_q, b_p) : Fin 4 → Bool` for each of the 16 divisor
    slots `{1, p, q, r, s, pq, pr, ps, qr, qs, rs, pqr, pqs, prs, qrs, pqrs}` of
    `MultiPrimeWitt [s, r, q, p] R`. -/
def fourSlotSel (i : Fin 16) : Fin 4 → Bool :=
  match i.val with
  | 0  => ![false, false, false, false]
  | 1  => ![false, false, false, true]
  | 2  => ![false, false, true,  false]
  | 3  => ![false, true,  false, false]
  | 4  => ![true,  false, false, false]
  | 5  => ![false, false, true,  true]
  | 6  => ![false, true,  false, true]
  | 7  => ![true,  false, false, true]
  | 8  => ![false, true,  true,  false]
  | 9  => ![true,  false, true,  false]
  | 10 => ![true,  true,  false, false]
  | 11 => ![false, true,  true,  true]
  | 12 => ![true,  false, true,  true]
  | 13 => ![true,  true,  false, true]
  | 14 => ![true,  true,  true,  false]
  | _  => ![true,  true,  true,  true]

private theorem multiGhost_three_eq_ghostCube {R : Type} [CommRing R] {p q r : ℕ}
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] (y : ThreePrimeWitt R p q r) :
    multiGhost [r, q, p] y ![false, false, false] = ghostCube p q r y 0 ∧
    multiGhost [r, q, p] y ![false, false, true]  = ghostCube p q r y 1 ∧
    multiGhost [r, q, p] y ![false, true,  false] = ghostCube p q r y 2 ∧
    multiGhost [r, q, p] y ![true,  false, false] = ghostCube p q r y 3 ∧
    multiGhost [r, q, p] y ![false, true,  true]  = ghostCube p q r y 4 ∧
    multiGhost [r, q, p] y ![true,  false, true]  = ghostCube p q r y 5 ∧
    multiGhost [r, q, p] y ![true,  true,  false] = ghostCube p q r y 6 ∧
    multiGhost [r, q, p] y ![true,  true,  true]  = ghostCube p q r y 7 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, ?_⟩
  · change Short.ghost (Fq p q y.a) = Short.ghost (Fp p q y.a)
    exact (ShtarkiBiPrimeBigWitt.commute y.a).symm
  · change Short.ghost (Fq p q (Fr_cube p q r y)) = Short.ghost (Fp p q (Fr_cube p q r y))
    exact (ShtarkiBiPrimeBigWitt.commute (Fr_cube p q r y)).symm

/-- Agreement between the recursive `multiGhost [s, r, q, p]` map and `ghostFourPrime p q r s`. -/
theorem multiGhost_eq_ghostFourPrime {R : Type} [CommRing R] {p q r s : ℕ}
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact s.Prime]
    (x : FourPrimeWitt R p q r s) (i : Fin 16) :
    multiGhost [s, r, q, p] x (fourSlotSel i) = ghostFourPrime p q r s x i := by
  have ha := multiGhost_three_eq_ghostCube (p := p) (q := q) (r := r) x.a
  have hb := multiGhost_three_eq_ghostCube (p := p) (q := q) (r := r) (Short.ghost x)
  have hcons_f (b1 b2 b3 : Bool) :
      multiGhost [s, r, q, p] x ![false, b1, b2, b3] =
        multiGhost [r, q, p] x.a ![b1, b2, b3] := by
    change multiGhost [r, q, p] x.a (fun j : Fin 3 => (![false, b1, b2, b3] : Fin 4 → Bool) j.succ) = _
    congr 1
  have hcons_t (b1 b2 b3 : Bool) :
      multiGhost [s, r, q, p] x ![true, b1, b2, b3] =
        multiGhost [r, q, p] (Short.ghost x) ![b1, b2, b3] := by
    change multiGhost [r, q, p] (Short.gh x)
      (fun j : Fin 3 => (![true, b1, b2, b3] : Fin 4 → Bool) j.succ) = _
    congr 1
  fin_cases i
  · exact (hcons_f false false false).trans ha.1
  · exact (hcons_f false false true).trans ha.2.1
  · exact (hcons_f false true false).trans ha.2.2.1
  · exact (hcons_f true false false).trans ha.2.2.2.1
  · exact (hcons_t false false false).trans hb.1
  · exact (hcons_f false true true).trans ha.2.2.2.2.1
  · exact (hcons_f true false true).trans ha.2.2.2.2.2.1
  · exact (hcons_t false false true).trans hb.2.1
  · exact (hcons_f true true false).trans ha.2.2.2.2.2.2.1
  · exact (hcons_t false true false).trans hb.2.2.1
  · exact (hcons_t true false false).trans hb.2.2.2.1
  · exact (hcons_f true true true).trans ha.2.2.2.2.2.2.2
  · exact (hcons_t false true true).trans hb.2.2.2.2.1
  · exact (hcons_t true false true).trans hb.2.2.2.2.2.1
  · exact (hcons_t true true false).trans hb.2.2.2.2.2.2.1
  · exact (hcons_t true true true).trans hb.2.2.2.2.2.2.2

/-- **16-Slot 4-Leg Hypercube Equivalence & Divisor Ghost Theorem
    (`fourLegHypercube_equiv_and_ghosts`):**
    Certifies `Fintype.card (Fin 4 → Bool) = 16`, coprimality equivalence
    `Nat.Coprime s (p * q * r)`, bijectivity of `fourPrimeCoordinates`, and agreement of both
    `ghostFourPrime` and `multiGhost [s, r, q, p]` with all 16 divisor ghost equations. -/
theorem fourLegHypercube_equiv_and_ghosts {R : Type} [CommRing R] {p q r s : ℕ}
    [Fact p.Prime] [Fact q.Prime] [Fact r.Prime] [Fact s.Prime]
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hcop : Nat.Coprime s (p * q * r)) :
    let hps := (coprime_s_pqr_iff_ne.mp hcop).1
    let hqs := (coprime_s_pqr_iff_ne.mp hcop).2.1
    let hrs := (coprime_s_pqr_iff_ne.mp hcop).2.2
    let coords := fourPrimeCoordinates p q r s hpq hpr hqr hps hqs hrs R
    Fintype.card (Fin 4 → Bool) = 16 ∧
    Function.Bijective coords ∧
    (∀ x : FourPrimeWitt R p q r s,
      ghostFourPrime p q r s x = standardFourPrimeGhosts p q r s (coords x)) ∧
    (∀ (x : FourPrimeWitt R p q r s) (i : Fin 16),
      multiGhost [s, r, q, p] x (fourSlotSel i) =
        standardFourPrimeGhosts p q r s (coords x) i) := by
  intro hps hqs hrs coords
  refine ⟨fourLeg_ghost_slots_card, coords.bijective,
    fun x => ghostFourPrime_spec hpq hpr hqr hps hqs hrs x,
    fun x i => (multiGhost_eq_ghostFourPrime x i).trans
      (congrFun (ghostFourPrime_spec hpq hpr hqr hps hqs hrs x) i)⟩

/-! ## Section 2: Galois-Twisted Multi-Leg Witt Monodromy on `5 → 13 → 41 → 17 → 5` -/

/-- Gaussian conjugation `z ↦ star z` (`a + bi ↦ a - bi`) on `G = ℤ[i]` as a ring endomorphism. -/
def galoisConjG : G →+* G := starRingEnd G

theorem galoisConjG_apply (z : G) : galoisConjG z = star z := rfl

theorem galoisConjG_comp_self : galoisConjG.comp galoisConjG = RingHom.id G :=
  RingHom.ext fun z => star_star z

/-- Lift of Gaussian Galois conjugation `galoisConjG` to `MultiPrimeWitt ps G`. -/
def wittGaloisConj (ps : List ℕ) [PrimeList ps] :
    MultiPrimeWitt ps G →+* MultiPrimeWitt ps G :=
  multiPrimeWittMap ps galoisConjG

theorem wittGaloisConj_involutive (ps : List ℕ) [PrimeList ps]
    (w : MultiPrimeWitt ps G) :
    wittGaloisConj ps (wittGaloisConj ps w) = w := by
  change ((wittGaloisConj ps).comp (wittGaloisConj ps)) w = w
  unfold wittGaloisConj
  rw [← multiPrimeWittMap_comp, galoisConjG_comp_self, multiPrimeWittMap_id]
  rfl

theorem resAfter_map :
    (pre : List ℕ) → (p : ℕ) → (rest : List ℕ) →
    [PrimeList pre] → [Fact p.Prime] → [PrimeList rest] →
    {R S : Type} → [CommRing R] → [CommRing S] → (φ : R →+* S) →
    (w : MultiPrimeWitt (pre ++ p :: rest) R) →
    resAfter pre p rest (multiPrimeWittMap (pre ++ p :: rest) φ w) =
      multiPrimeWittMap (pre ++ rest) φ (resAfter pre p rest w)
  | [], _, _, _, _, _, _, _, _, _, _, _ => rfl
  | q :: pre', p, rest, hpre, _, _, R, _, _, _, φ, w => by
    have : Fact q.Prime := hpre.headFact
    have : PrimeList pre' := hpre.tail
    let w' : Short q (MultiPrimeWitt (pre' ++ p :: rest) R) := w
    apply Short.ext
    · exact resAfter_map pre' p rest φ w'.a
    · exact resAfter_map pre' p rest φ w'.b

theorem frobAfter_map :
    (pre : List ℕ) → (p : ℕ) → (rest : List ℕ) →
    [PrimeList pre] → [Fact p.Prime] → [PrimeList rest] →
    {R S : Type} → [CommRing R] → [CommRing S] → (φ : R →+* S) →
    (w : MultiPrimeWitt (pre ++ p :: rest) R) →
    frobAfter pre p rest (multiPrimeWittMap (pre ++ p :: rest) φ w) =
      multiPrimeWittMap (pre ++ rest) φ (frobAfter pre p rest w)
  | [], _, rest, _, _, _, _, _, _, _, φ, w =>
    Short.natural (multiPrimeWittMap rest φ) w
  | q :: pre', p, rest, hpre, _, _, R, _, _, _, φ, w => by
    have : Fact q.Prime := hpre.headFact
    have : PrimeList pre' := hpre.tail
    let w' : Short q (MultiPrimeWitt (pre' ++ p :: rest) R) := w
    apply Short.ext
    · exact frobAfter_map pre' p rest φ w'.a
    · exact frobAfter_map pre' p rest φ w'.b

/-- **Strict Involutivity & Frobenius/Ghost Equivariance of `wittGaloisConj`
    (`wittGaloisConj_commutes_with_frobenius`):**
    `wittGaloisConj` is a strict ring involution that commutes identically with `resHead`,
    `frobHead`, `frobSecond`, arbitrary-leg `frobAfter`, and `star` on all $2^{|ps|}$ ghost maps. -/
theorem wittGaloisConj_commutes_with_frobenius :
    (∀ (ps : List ℕ) [PrimeList ps] (w : MultiPrimeWitt ps G),
      wittGaloisConj ps (wittGaloisConj ps w) = w) ∧
    (∀ (p : ℕ) (rest : List ℕ) [Fact p.Prime] [PrimeList rest]
        (w : MultiPrimeWitt (p :: rest) G),
      resHead p rest (wittGaloisConj (p :: rest) w) = wittGaloisConj rest (resHead p rest w) ∧
      frobHead p rest (wittGaloisConj (p :: rest) w) = wittGaloisConj rest (frobHead p rest w)) ∧
    (∀ (p q : ℕ) (rest : List ℕ) [Fact p.Prime] [Fact q.Prime] [PrimeList rest]
        (w : MultiPrimeWitt (p :: q :: rest) G),
      frobSecond p q rest (wittGaloisConj (p :: q :: rest) w) =
        wittGaloisConj (p :: rest) (frobSecond p q rest w)) ∧
    (∀ (pre : List ℕ) (p : ℕ) (rest : List ℕ) [PrimeList pre] [Fact p.Prime] [PrimeList rest]
        (w : MultiPrimeWitt (pre ++ p :: rest) G),
      frobAfter pre p rest (wittGaloisConj (pre ++ p :: rest) w) =
        wittGaloisConj (pre ++ rest) (frobAfter pre p rest w)) ∧
    (∀ (ps : List ℕ) [PrimeList ps] (w : MultiPrimeWitt ps G) (sel : Fin ps.length → Bool),
      multiGhost ps (wittGaloisConj ps w) sel = star (multiGhost ps w sel)) := by
  refine ⟨fun ps _ w => wittGaloisConj_involutive ps w,
    fun p rest _ _ w => ⟨rfl, Short.natural (wittGaloisConj rest) w⟩,
    fun p q rest _ _ _ w => frobAfter_map [p] q rest galoisConjG w,
    fun pre p rest _ _ _ w => frobAfter_map pre p rest galoisConjG w,
    fun ps _ w sel => multiGhost_map ps galoisConjG w sel⟩

/-- Sheet-conditional Galois twist ring homomorphism (`wittGaloisConj ps` on sheet flip, `id` otherwise). -/
def sheetTwistHom (ps : List ℕ) [PrimeList ps] (flip : Bool) :
    MultiPrimeWitt ps G →+* MultiPrimeWitt ps G :=
  if flip then wittGaloisConj ps else RingHom.id (MultiPrimeWitt ps G)

theorem sheetTwistHom_comp (ps : List ℕ) [PrimeList ps]
    (b₁ b₂ : Bool) (w : MultiPrimeWitt ps G) :
    sheetTwistHom ps b₂ (sheetTwistHom ps b₁ w) = sheetTwistHom ps (b₂ != b₁) w := by
  cases b₁ <;> cases b₂ <;> simp [sheetTwistHom, wittGaloisConj_involutive]

/-- **Path-Aware Galois-Twisted Multi-Leg Witt Transport (`twistedWittTransport`):**
    Updates the orientation sheet via `relayWalk m u₀ L sheet` and twists the Witt fiber by
    `wittGaloisConj ps` whenever the accumulated sheet flips (`relayWalk m u₀ L sheet != sheet`). -/
def twistedWittTransport (ps : List ℕ) [PrimeList ps] {V : Type*}
    (m : V → V → ℤ) (u₀ : V) (L : List V) (sheet : Bool)
    (w : MultiPrimeWitt ps G) : Bool × MultiPrimeWitt ps G :=
  let sheet' := relayWalk m u₀ L sheet
  (sheet', sheetTwistHom ps (sheet' != sheet) w)

/-- Fiber ring homomorphism underlying `twistedWittTransport`. -/
def twistedWittTransportHom (ps : List ℕ) [PrimeList ps] {V : Type*}
    (m : V → V → ℤ) (u₀ : V) (L : List V) (sheet : Bool) :
    MultiPrimeWitt ps G →+* MultiPrimeWitt ps G :=
  sheetTwistHom ps (relayWalk m u₀ L sheet != sheet)

/-- `twistedWittTransport` preserves Witt ring structure (`0, 1, +, *`), composes functorially
    along concatenated walks (`L₁ ++ L₂`), and commutes with every restriction and Frobenius leg
    operator at every hop and along every walk. -/
theorem twistedWittTransport_functorial_and_frob_equivariant {V : Type*} :
    (∀ (ps : List ℕ) [PrimeList ps] (m : V → V → ℤ)
        (u₀ : V) (L : List V) (sheet : Bool) (w₁ w₂ : MultiPrimeWitt ps G),
      (twistedWittTransport ps m u₀ L sheet (w₁ + w₂)).2 =
        (twistedWittTransport ps m u₀ L sheet w₁).2 +
          (twistedWittTransport ps m u₀ L sheet w₂).2 ∧
      (twistedWittTransport ps m u₀ L sheet (w₁ * w₂)).2 =
        (twistedWittTransport ps m u₀ L sheet w₁).2 *
          (twistedWittTransport ps m u₀ L sheet w₂).2 ∧
      (twistedWittTransport ps m u₀ L sheet 1).2 = 1 ∧
      (twistedWittTransport ps m u₀ L sheet 0).2 = 0) ∧
    (∀ (ps : List ℕ) [PrimeList ps] (m : V → V → ℤ)
        (u₀ : V) (L₁ L₂ : List V) (sheet : Bool) (w : MultiPrimeWitt ps G),
      let s1 := twistedWittTransport ps m u₀ L₁ sheet w
      twistedWittTransport ps m (L₁.getLastD u₀) L₂ s1.1 s1.2 =
        twistedWittTransport ps m u₀ (L₁ ++ L₂) sheet w) ∧
    (∀ (pre : List ℕ) (p : ℕ) (rest : List ℕ) [PrimeList pre] [Fact p.Prime] [PrimeList rest]
        (m : V → V → ℤ) (u₀ : V) (L : List V) (sheet : Bool)
        (w : MultiPrimeWitt (pre ++ p :: rest) G),
      twistedWittTransport (pre ++ rest) m u₀ L sheet (frobAfter pre p rest w) =
        ((twistedWittTransport (pre ++ p :: rest) m u₀ L sheet w).1,
          frobAfter pre p rest (twistedWittTransport (pre ++ p :: rest) m u₀ L sheet w).2)) := by
  refine ⟨fun ps _ m u₀ L sheet w₁ w₂ => ?_, fun ps _ m u₀ L₁ L₂ sheet w => ?_,
    fun pre p rest _ _ _ m u₀ L sheet w => ?_⟩
  · change twistedWittTransportHom ps m u₀ L sheet (w₁ + w₂) = _ ∧
      twistedWittTransportHom ps m u₀ L sheet (w₁ * w₂) = _ ∧
      twistedWittTransportHom ps m u₀ L sheet 1 = 1 ∧
      twistedWittTransportHom ps m u₀ L sheet 0 = 0
    exact ⟨map_add _ _ _, map_mul _ _ _, map_one _, map_zero _⟩
  · dsimp only [twistedWittTransport]
    rw [← relayWalk_append, sheetTwistHom_comp]
    have hbool (a b c : Bool) : ((c != b) != (b != a)) = (c != a) := by
      cases a <;> cases b <;> cases c <;> rfl
    rw [hbool]
  · dsimp only [twistedWittTransport]
    apply Prod.ext
    · rfl
    · cases (relayWalk m u₀ L sheet != sheet)
      · rfl
      · simp only [sheetTwistHom, ↓reduceIte]
        exact (frobAfter_map pre p rest galoisConjG w).symm

/-! ## Section 2B: Concrete Instantiation on CHARLIE's Chordless 4-Cycle `5 → 13 → 41 → 17 → 5` -/

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

/-- The 4 split primes `[5, 13, 41, 17]` of CHARLIE's chordless 4-cycle. -/
def prime4 (i : Fin 4) : ℕ :=
  match i.val with
  | 0 => 5 | 1 => 13 | 2 => 41 | _ => 17

/-- Primary Gaussian generators `[g5, g13, g41, g17]` for `[5, 13, 41, 17]`. -/
def gen4 (i : Fin 4) : G :=
  match i.val with
  | 0 => ShtarkiTwoLegExtensions.g5
  | 1 => ShtarkiTwoLegExtensions.g13
  | 2 => ShtarkiGaussianQuadraticReciprocity.g41
  | _ => ShtarkiTwoLegExtensions.g17

instance instFactPrime4 (i : Fin 4) : Fact (prime4 i).Prime := by
  fin_cases i <;> exact ⟨by decide⟩

/-- Induced nonsquare adjacency relation on `{5, 13, 41, 17}`. -/
def nonsquareEdge4 (i j : Fin 4) : Prop :=
  i ≠ j ∧ ((prime4 i : ZMod (prime4 j)) ^ ((prime4 j - 1) / 2) = -1)

instance instDecidableNonsquareEdge4 (i j : Fin 4) : Decidable (nonsquareEdge4 i j) := by
  unfold nonsquareEdge4
  infer_instance

/-- Arithmetic `±1` Gaussian quadratic place-matching sign on `{5, 13, 41, 17}`
    (agreeing with `unitSignZMod (value (gen4 i) (root (prime4 j) (gen4 j)))` for all `i ≠ j`). -/
def matching4 (i j : Fin 4) : ℤ :=
  if i = j then 1
  else unitSignZMod (value (gen4 i) (root (prime4 j) (gen4 j)))

/-- Closed 4-prime route `5 → 13 → 41 → 17 → 5` starting at vertex `0` (`p = 5`). -/
def loop4 : List (Fin 4) := [1, 2, 3, 0]

/-- Explicit 4-leg prime list `[17, 41, 13, 5]` (definitionally `FourPrimeWitt G 5 13 41 17`). -/
abbrev ps4 : List ℕ := [17, 41, 13, 5]

/-- Explicit 4-leg Frobenius operators `F_17, F_41, F_13, F_5` on `MultiPrimeWitt [17, 41, 13, 5] R`. -/
def F17_four {R : Type} [CommRing R] :
    MultiPrimeWitt [17, 41, 13, 5] R →+* MultiPrimeWitt [41, 13, 5] R :=
  frobAfter [] 17 [41, 13, 5]

def F41_four {R : Type} [CommRing R] :
    MultiPrimeWitt [17, 41, 13, 5] R →+* MultiPrimeWitt [17, 13, 5] R :=
  frobAfter [17] 41 [13, 5]

def F13_four {R : Type} [CommRing R] :
    MultiPrimeWitt [17, 41, 13, 5] R →+* MultiPrimeWitt [17, 41, 5] R :=
  frobAfter [17, 41] 13 [5]

def F5_four {R : Type} [CommRing R] :
    MultiPrimeWitt [17, 41, 13, 5] R →+* MultiPrimeWitt [17, 41, 13] R :=
  frobAfter [17, 41, 13] 5 []

/-- Explicit 16-slot Witt vector `w₀` on `[17, 41, 13, 5]` encoding `1 + i` (`⟨1, 1⟩ : G`) in the
    base slot `1` and `0` in all 15 higher divisor slots. -/
def w0_base_1_plus_i : MultiPrimeWitt [17, 41, 13, 5] G :=
  (fourPrimeCoordinates 5 13 41 17
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) G).symm
    (fun j => if j = 0 then (⟨1, 1⟩ : G) else 0)

/-- **Four-Leg `[0, 1]` Scalar Continuous Balance Independence
    (`four_leg_continuous_balance_independent_of_holonomy`):**
    Extending `three_leg_continuous_balance_independent_of_holonomy` to 4 legs `{p, q, r, s}`,
    `L = min_{ℓ ∈ {p,q,r,s}} log ℓ` yields weights `w_ℓ = L / log ℓ ∈ [0, 1]` satisfying
    `w_p * log p = w_q * log q = w_r * log r = w_s * log s = L` independently of discrete
    `ℤ/2ℤ` place-matching holonomy. -/
theorem four_leg_continuous_balance_independent_of_holonomy {p q r s : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) (hs : 2 ≤ s) :
    let L := min (Real.log p) (min (Real.log q) (min (Real.log r) (Real.log s)))
    let wp := L / Real.log p
    let wq := L / Real.log q
    let wr := L / Real.log r
    let ws := L / Real.log s
    0 ≤ wp ∧ wp ≤ 1 ∧ 0 ≤ wq ∧ wq ≤ 1 ∧ 0 ≤ wr ∧ wr ≤ 1 ∧ 0 ≤ ws ∧ ws ≤ 1 ∧
    wp * Real.log p = L ∧ wq * Real.log q = L ∧ wr * Real.log r = L ∧ ws * Real.log s = L := by
  have _h3 := three_leg_continuous_balance_independent_of_holonomy hq hr hs
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hlr : 0 < Real.log r := Real.log_pos (by exact_mod_cast (by omega : 1 < r))
  have hls : 0 < Real.log s := Real.log_pos (by exact_mod_cast (by omega : 1 < s))
  intro L wp wq wr ws
  have hL_pos : 0 ≤ L := le_min hlp.le (le_min hlq.le (le_min hlr.le hls.le))
  have hL_p : L ≤ Real.log p := min_le_left _ _
  have hL_q : L ≤ Real.log q := (min_le_right _ _).trans (min_le_left _ _)
  have hL_r : L ≤ Real.log r :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hL_s : L ≤ Real.log s :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨div_nonneg hL_pos hlp.le, (div_le_one hlp).mpr hL_p,
    div_nonneg hL_pos hlq.le, (div_le_one hlq).mpr hL_q,
    div_nonneg hL_pos hlr.le, (div_le_one hlr).mpr hL_r,
    div_nonneg hL_pos hls.le, (div_le_one hls).mpr hL_s,
    div_mul_cancel₀ L hlp.ne', div_mul_cancel₀ L hlq.ne',
    div_mul_cancel₀ L hlr.ne', div_mul_cancel₀ L hls.ne'⟩

private theorem roots_5_13_41_17 :
    root 5 ShtarkiTwoLegExtensions.g5 = (3 : ZMod 5) ∧
    root 13 ShtarkiTwoLegExtensions.g13 = (5 : ZMod 13) ∧
    root 41 ShtarkiGaussianQuadraticReciprocity.g41 = (9 : ZMod 41) ∧
    root 17 ShtarkiTwoLegExtensions.g17 = (4 : ZMod 17) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold MarkXI.Orientation.root
    rw [div_eq_iff (by decide : (ShtarkiTwoLegExtensions.g5.im : ZMod 5) ≠ 0)]
    decide
  · unfold MarkXI.Orientation.root
    rw [div_eq_iff (by decide : (ShtarkiTwoLegExtensions.g13.im : ZMod 13) ≠ 0)]
    decide
  · unfold MarkXI.Orientation.root
    rw [div_eq_iff (by decide : (ShtarkiGaussianQuadraticReciprocity.g41.im : ZMod 41) ≠ 0)]
    decide
  · unfold MarkXI.Orientation.root
    rw [div_eq_iff (by decide : (ShtarkiTwoLegExtensions.g17.im : ZMod 17) ≠ 0)]
    decide

/-- **`CHARLIE` Mark XIII Master Bridge — Chordless 4-Leg Hypercube Galois Monodromy,
    `[0, 1]` Continuous Balance, & Inert-Safe `{0, ±1}` `J`-Block Frobenius Descent
    (`chordless_four_leg_hypercube_monodromy_5_13_41_17`):**
    1. **Chordless Negative Holonomy (`5 → 13 → 41 → 17 → 5`):** `loop4` traverses nonsquare edges,
       has `walkSign matching4 0 loop4 = -1`, refutes any global single-sheet orientation section,
       and the induced nonsquare subgraph on `{5, 13, 41, 17}` has **zero triangles**;
    2. **Nontrivial 1-Loop Galois-Twisted Witt Monodromy (`true ↦ false`, `wittGaloisConj`):**
       One traversal around `5 → 13 → 41 → 17 → 5` maps `(true, w) ↦ (false, wittGaloisConj ps4 w)`,
       sends the base ghost of `w0_base_1_plus_i` from `1 + i` (`⟨1, 1⟩`) to `1 - i` (`⟨1, -1⟩ ≠ ⟨1, 1⟩`)
       (proving `wittGaloisConj ps4 w0_base_1_plus_i ≠ w0_base_1_plus_i`), and commutes with all four
       prime Frobenius operators `F5_four, F13_four, F41_four, F17_four`;
    3. **Exact 2-Loop Restoration:** Two traversals (`loop4 ++ loop4`) restore `(true, w)`
       identically for **every** `w : MultiPrimeWitt [17, 41, 13, 5] G`;
    4. **Continuous `[0, 1]` 4-Leg Scalar Balance & All-Prime `{0, ±1}` `J`-Block Descent Weld:**
       Simultaneously certifies 4-leg `[0, 1]` continuous balance on `{5, 13, 41, 17}` and
       all-prime `{0, ±1}` `opJ` Frobenius commutation + unique `orientedLinePos`/`orientedLineNeg`
       mirror-sheet recovery across odd primes (including inert primes `ℓ % 4 = 3`). -/
theorem chordless_four_leg_hypercube_monodromy_5_13_41_17 :
    let L4 := min (Real.log 5) (min (Real.log 13) (min (Real.log 41) (Real.log 17)))
    let w5  := L4 / Real.log 5
    let w13 := L4 / Real.log 13
    let w41 := L4 / Real.log 41
    let w17 := L4 / Real.log 17
    -- (1) Chordless 4-cycle negative holonomy & zero nonsquare triangles
    (walkInGraph nonsquareEdge4 0 loop4 ∧
      (∀ i j : Fin 4, i ≠ j →
        matching4 i j = unitSignZMod (value (gen4 i) (root (prime4 j) (gen4 j)))) ∧
      walkSign matching4 0 loop4 = -1 ∧
      (¬ ∃ i j k : Fin 4, nonsquareEdge4 i j ∧ nonsquareEdge4 j k ∧ nonsquareEdge4 k i) ∧
      (¬ ∃ σ : Fin 4 → Bool, ∀ a b : Fin 4, nonsquareEdge4 a b →
        matching4 a b = boolSign (σ a) * boolSign (σ b))) ∧
    -- (2) 1-loop sheet flip, wittGaloisConj action, explicit 1 + i ↦ 1 - i witness, & F_5..F_17 commutation
    ((∀ w : MultiPrimeWitt ps4 G,
        twistedWittTransport ps4 matching4 0 loop4 true w = (false, wittGaloisConj ps4 w)) ∧
      multiGhost ps4 w0_base_1_plus_i (fourSlotSel 0) = (⟨1, 1⟩ : G) ∧
      multiGhost ps4 (twistedWittTransport ps4 matching4 0 loop4 true w0_base_1_plus_i).2
        (fourSlotSel 0) = (⟨1, -1⟩ : G) ∧
      (⟨1, -1⟩ : G) ≠ ⟨1, 1⟩ ∧
      (twistedWittTransport ps4 matching4 0 loop4 true w0_base_1_plus_i).2 ≠ w0_base_1_plus_i ∧
      (∀ w : MultiPrimeWitt ps4 G,
        F5_four (twistedWittTransport ps4 matching4 0 loop4 true w).2 =
          (twistedWittTransport [17, 41, 13] matching4 0 loop4 true (F5_four w)).2 ∧
        F13_four (twistedWittTransport ps4 matching4 0 loop4 true w).2 =
          (twistedWittTransport [17, 41, 5] matching4 0 loop4 true (F13_four w)).2 ∧
        F41_four (twistedWittTransport ps4 matching4 0 loop4 true w).2 =
          (twistedWittTransport [17, 13, 5] matching4 0 loop4 true (F41_four w)).2 ∧
        F17_four (twistedWittTransport ps4 matching4 0 loop4 true w).2 =
          (twistedWittTransport [41, 13, 5] matching4 0 loop4 true (F17_four w)).2)) ∧
    -- (3) Exact 2-loop restoration for every 16-slot Witt vector
    (∀ w : MultiPrimeWitt ps4 G,
      twistedWittTransport ps4 matching4 0 (loop4 ++ loop4) true w = (true, w)) ∧
    -- (4) 4-leg [0, 1] scalar continuous balance + all-prime {0, ±1} opJ Frobenius descent & sheet recovery
    ((0 ≤ w5 ∧ w5 ≤ 1 ∧ 0 ≤ w13 ∧ w13 ≤ 1 ∧ 0 ≤ w41 ∧ w41 ≤ 1 ∧ 0 ≤ w17 ∧ w17 ≤ 1 ∧
        w5 * Real.log 5 = L4 ∧ w13 * Real.log 13 = L4 ∧
        w41 * Real.log 41 = L4 ∧ w17 * Real.log 17 = L4) ∧
      (∀ (ℓ : ℕ) [Fact ℓ.Prime],
        (∀ v : GaussianMod ℓ × GaussianMod ℓ,
          opJ (opJ v) = (-v.1, -v.2) ∧ frobVec2 ℓ (opJ v) = opJ (frobVec2 ℓ v)) ∧
        (ℓ ≠ 2 →
          ∀ v : GaussianMod ℓ × GaussianMod ℓ,
            ∃ vp vn : GaussianMod ℓ × GaussianMod ℓ,
              vp ∈ orientedLinePos ℓ ∧ vn ∈ orientedLineNeg ℓ ∧
              (vp.1 + vn.1, vp.2 + vn.2) = v))) := by
  intro L4 w5 w13 w41 w17
  have hhol := chordless_four_cycle_5_13_41_17_holonomy
  obtain ⟨hr0, hr1, hr2, hr3⟩ := roots_5_13_41_17
  have hwalk : walkInGraph nonsquareEdge4 0 loop4 := by
    refine ⟨⟨by decide, hhol.1.1⟩, ⟨by decide, hhol.1.2.1⟩,
      ⟨by decide, hhol.1.2.2.1⟩, ⟨by decide, hhol.1.2.2.2⟩, trivial⟩
  have hmatch_ne : ∀ i j : Fin 4, i ≠ j →
      matching4 i j = unitSignZMod (value (gen4 i) (root (prime4 j) (gen4 j))) := by
    intro i j hij
    simp [matching4, hij]
  have hpm : ∀ a b : Fin 4, matching4 a b = 1 ∨ matching4 a b = -1 := by
    intro a b
    by_cases hab : a = b
    · left; simp [matching4, hab]
    · rw [hmatch_ne a b hab]
      apply unitSignZMod_pm_one
      fin_cases a <;> fin_cases b
      all_goals (try exact (hab rfl).elim)
      · change value ShtarkiTwoLegExtensions.g5 (root 13 ShtarkiTwoLegExtensions.g13) ≠ 0; rw [hr1]; decide
      · change value ShtarkiTwoLegExtensions.g5 (root 41 ShtarkiGaussianQuadraticReciprocity.g41) ≠ 0; rw [hr2]; decide
      · change value ShtarkiTwoLegExtensions.g5 (root 17 ShtarkiTwoLegExtensions.g17) ≠ 0; rw [hr3]; decide
      · change value ShtarkiTwoLegExtensions.g13 (root 5 ShtarkiTwoLegExtensions.g5) ≠ 0; rw [hr0]; decide
      · change value ShtarkiTwoLegExtensions.g13 (root 41 ShtarkiGaussianQuadraticReciprocity.g41) ≠ 0; rw [hr2]; decide
      · change value ShtarkiTwoLegExtensions.g13 (root 17 ShtarkiTwoLegExtensions.g17) ≠ 0; rw [hr3]; decide
      · change value ShtarkiGaussianQuadraticReciprocity.g41 (root 5 ShtarkiTwoLegExtensions.g5) ≠ 0; rw [hr0]; decide
      · change value ShtarkiGaussianQuadraticReciprocity.g41 (root 13 ShtarkiTwoLegExtensions.g13) ≠ 0; rw [hr1]; decide
      · change value ShtarkiGaussianQuadraticReciprocity.g41 (root 17 ShtarkiTwoLegExtensions.g17) ≠ 0; rw [hr3]; decide
      · change value ShtarkiTwoLegExtensions.g17 (root 5 ShtarkiTwoLegExtensions.g5) ≠ 0; rw [hr0]; decide
      · change value ShtarkiTwoLegExtensions.g17 (root 13 ShtarkiTwoLegExtensions.g13) ≠ 0; rw [hr1]; decide
      · change value ShtarkiTwoLegExtensions.g17 (root 41 ShtarkiGaussianQuadraticReciprocity.g41) ≠ 0; rw [hr2]; decide
  have hm01 : matching4 0 1 = 1 := by
    change unitSignZMod (value ShtarkiTwoLegExtensions.g5 (root 13 ShtarkiTwoLegExtensions.g13)) = 1
    rw [hr1]; exact hhol.2.2.2.1
  have hm12 : matching4 1 2 = 1 := by
    change unitSignZMod (value ShtarkiTwoLegExtensions.g13 (root 41 ShtarkiGaussianQuadraticReciprocity.g41)) = 1
    rw [hr2]; exact hhol.2.2.2.2.1
  have hm23 : matching4 2 3 = 1 := by
    change unitSignZMod (value ShtarkiGaussianQuadraticReciprocity.g41 (root 17 ShtarkiTwoLegExtensions.g17)) = 1
    rw [hr3]; exact hhol.2.2.2.2.2.1
  have hm30 : matching4 3 0 = -1 := by
    change unitSignZMod (value ShtarkiTwoLegExtensions.g17 (root 5 ShtarkiTwoLegExtensions.g5)) = -1
    rw [hr0]; exact hhol.2.2.2.2.2.2
  have hws : walkSign matching4 0 loop4 = -1 := by
    change matching4 0 1 * (matching4 1 2 * (matching4 2 3 * (matching4 3 0 * 1))) = -1
    rw [hm01, hm12, hm23, hm30]
    norm_num
  have hnotri : ¬ ∃ i j k : Fin 4,
      nonsquareEdge4 i j ∧ nonsquareEdge4 j k ∧ nonsquareEdge4 k i := by
    rintro ⟨i, j, k, hij, hjk, hki⟩
    revert hij hjk hki
    fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
  have hclosed : loop4.getLastD 0 = 0 := rfl
  have hnosec := closed_walk_neg_holonomy_refutes_global_section
    nonsquareEdge4 matching4 0 loop4 hwalk hclosed hws
  have hrelay := two_sheeted_relay_loop_flip_and_double_restore
    matching4 hpm 0 loop4 hclosed true
  have hrelay1 : relayWalk matching4 0 loop4 true = false := hrelay.1 hws
  have hrelay2 : relayWalk matching4 0 (loop4 ++ loop4) true = true := hrelay.2
  have h1loop : ∀ w : MultiPrimeWitt ps4 G,
      twistedWittTransport ps4 matching4 0 loop4 true w = (false, wittGaloisConj ps4 w) := by
    intro w
    dsimp [twistedWittTransport]
    rw [hrelay1]
    rfl
  have hw0_ghost : multiGhost ps4 w0_base_1_plus_i (fourSlotSel 0) = (⟨1, 1⟩ : G) := by
    have h1 := multiGhost_eq_ghostFourPrime (R := G) (p := 5) (q := 13) (r := 41) (s := 17)
      w0_base_1_plus_i 0
    have h2 := congrFun (ghostFourPrime_spec (R := G) (p := 5) (q := 13) (r := 41) (s := 17)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      w0_base_1_plus_i) 0
    refine h1.trans (h2.trans ?_)
    dsimp only [w0_base_1_plus_i]
    rw [Equiv.apply_symm_apply]
    rfl
  have hw0_trans_ghost :
      multiGhost ps4 (twistedWittTransport ps4 matching4 0 loop4 true w0_base_1_plus_i).2
        (fourSlotSel 0) = (⟨1, -1⟩ : G) := by
    rw [h1loop]
    dsimp only
    unfold wittGaloisConj
    rw [multiGhost_map ps4 galoisConjG, hw0_ghost]
    rfl
  have hconj_ne : (⟨1, -1⟩ : G) ≠ ⟨1, 1⟩ := by decide
  have hw0_ne :
      (twistedWittTransport ps4 matching4 0 loop4 true w0_base_1_plus_i).2 ≠
        w0_base_1_plus_i := by
    intro heq
    have hg := congrArg (fun u => multiGhost ps4 u (fourSlotSel 0)) heq
    rw [hw0_trans_ghost, hw0_ghost] at hg
    exact hconj_ne hg
  have hfrob_comm : ∀ w : MultiPrimeWitt ps4 G,
      F5_four (twistedWittTransport ps4 matching4 0 loop4 true w).2 =
        (twistedWittTransport [17, 41, 13] matching4 0 loop4 true (F5_four w)).2 ∧
      F13_four (twistedWittTransport ps4 matching4 0 loop4 true w).2 =
        (twistedWittTransport [17, 41, 5] matching4 0 loop4 true (F13_four w)).2 ∧
      F41_four (twistedWittTransport ps4 matching4 0 loop4 true w).2 =
        (twistedWittTransport [17, 13, 5] matching4 0 loop4 true (F41_four w)).2 ∧
      F17_four (twistedWittTransport ps4 matching4 0 loop4 true w).2 =
        (twistedWittTransport [41, 13, 5] matching4 0 loop4 true (F17_four w)).2 := by
    intro w
    have hcomm := (twistedWittTransport_functorial_and_frob_equivariant (V := Fin 4)).2.2
    exact ⟨(congrArg Prod.snd (hcomm [17, 41, 13] 5 [] matching4 0 loop4 true w)).symm,
      (congrArg Prod.snd (hcomm [17, 41] 13 [5] matching4 0 loop4 true w)).symm,
      (congrArg Prod.snd (hcomm [17] 41 [13, 5] matching4 0 loop4 true w)).symm,
      (congrArg Prod.snd (hcomm [] 17 [41, 13, 5] matching4 0 loop4 true w)).symm⟩
  have h2loop : ∀ w : MultiPrimeWitt ps4 G,
      twistedWittTransport ps4 matching4 0 (loop4 ++ loop4) true w = (true, w) := by
    intro w
    dsimp [twistedWittTransport]
    rw [hrelay2]
    rfl
  have hbal := four_leg_continuous_balance_independent_of_holonomy
    (p := 5) (q := 13) (r := 41) (s := 17) (by decide) (by decide) (by decide) (by decide)
  have hJ : ∀ (ℓ : ℕ) [Fact ℓ.Prime],
      (∀ v : GaussianMod ℓ × GaussianMod ℓ,
        opJ (opJ v) = (-v.1, -v.2) ∧ frobVec2 ℓ (opJ v) = opJ (frobVec2 ℓ v)) ∧
      (ℓ ≠ 2 →
        ∀ v : GaussianMod ℓ × GaussianMod ℓ,
          ∃ vp vn : GaussianMod ℓ × GaussianMod ℓ,
            vp ∈ orientedLinePos ℓ ∧ vn ∈ orientedLineNeg ℓ ∧
            (vp.1 + vn.1, vp.2 + vn.2) = v) := by
    intro ℓ _
    have hd := integral_J_block_frob_descent_and_sheet_recovery (p := ℓ)
    exact ⟨fun v => ⟨hd.1 v, (hd.2.2.1 v).1⟩, fun hℓ2 => (hd.2.2.2 hℓ2).2.2⟩
  exact ⟨⟨hwalk, hmatch_ne, hws, hnotri, hnosec⟩,
    ⟨h1loop, hw0_ghost, hw0_trans_ghost, hconj_ne, hw0_ne, hfrob_comm⟩,
    h2loop,
    ⟨hbal, hJ⟩⟩

/-! ## Section 3: Möbius Galois Descent ($W_S(\mathbb{Z}[i])^{\text{mon}} = W_S(\mathbb{Z})$) & Multi-Leg Non-Flattening Boundary -/

/-- Canonical ring inclusion `ℤ →+* ℤ[i]` (`n ↦ ⟨n, 0⟩`). -/
def intToG : ℤ →+* G := Int.castRingHom G

/-- Canonical functorial inclusion `MultiPrimeWitt ps ℤ →+* MultiPrimeWitt ps ℤ[i]` of the
    rational multi-prime big-Witt ring into the Gaussian multi-prime big-Witt ring. -/
def intToMultiPrimeWitt (ps : List ℕ) [PrimeList ps] :
    MultiPrimeWitt ps ℤ →+* MultiPrimeWitt ps G :=
  multiPrimeWittMap ps intToG

private theorem mul_nat_prime_injective_G {p : ℕ} (hp : p.Prime) :
    Function.Injective (fun z : G => (p : G) * z) := by
  intro z₁ z₂ heq
  have hpz : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hre : (p : ℤ) * z₁.re = (p : ℤ) * z₂.re := by
    have h := congrArg Zsqrtd.re heq
    simpa [intToG] using h
  have him : (p : ℤ) * z₁.im = (p : ℤ) * z₂.im := by
    have h := congrArg Zsqrtd.im heq
    simpa [intToG] using h
  ext
  · exact mul_left_cancel₀ hpz hre
  · exact mul_left_cancel₀ hpz him

/-- **Torsion-Free Ghost Injectivity on `MultiPrimeWitt ps ℤ[i]` (`multiGhost_injective_gaussian`):**
    Because `ℤ[i]` is `p`-torsion-free for every prime `p`, the $2^{|ps|}$-component ghost map
    `multiGhost ps : MultiPrimeWitt ps ℤ[i] → ((Fin ps.length → Bool) → ℤ[i])` is strictly
    injective for **every** finite prime list `ps`. -/
theorem multiGhost_injective_gaussian :
    (ps : List ℕ) → [PrimeList ps] →
      Function.Injective (multiGhost ps (R := G))
  | [], _, x, y, h => congrFun h Fin.elim0
  | p :: rest, hpl, x, y, h => by
    have hpFact : Fact p.Prime := hpl.headFact
    have hrest : PrimeList rest := hpl.tail
    let x' : Short p (MultiPrimeWitt rest G) := x
    let y' : Short p (MultiPrimeWitt rest G) := y
    have ha_ghost : multiGhost rest x'.a = multiGhost rest y'.a := by
      funext sel
      have h0 := congrFun h (Fin.cons false sel)
      simpa [multiGhost] using h0
    have ha : x'.a = y'.a := multiGhost_injective_gaussian rest ha_ghost
    have hgh_ghost : multiGhost rest (Short.gh x') = multiGhost rest (Short.gh y') := by
      funext sel
      have h1 := congrFun h (Fin.cons true sel)
      simpa [multiGhost] using h1
    have hb_ghost : multiGhost rest x'.b = multiGhost rest y'.b := by
      funext sel
      have h1 := congrFun hgh_ghost sel
      change multiGhostHom rest (x'.a ^ p + (p : MultiPrimeWitt rest G) * x'.b) sel =
        multiGhostHom rest (y'.a ^ p + (p : MultiPrimeWitt rest G) * y'.b) sel at h1
      rw [ha, map_add, map_add, map_pow, map_mul, map_mul, map_natCast] at h1
      dsimp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply] at h1
      have hmul : (p : G) * multiGhost rest x'.b sel = (p : G) * multiGhost rest y'.b sel := by
        have hnat : ((p : (Fin rest.length → Bool) → G) sel) = (p : G) := rfl
        rw [hnat] at h1
        exact add_left_cancel h1
      exact mul_nat_prime_injective_G hpFact.out hmul
    have hb : x'.b = y'.b := multiGhost_injective_gaussian rest hb_ghost
    exact Short.ext ha hb

/-- **Strict Injectivity of Rational Multi-Prime Witt Inclusion (`intToMultiPrimeWitt_injective`):**
    `intToMultiPrimeWitt ps : MultiPrimeWitt ps ℤ →+* MultiPrimeWitt ps ℤ[i]` is injective for
    every finite prime list `ps`. -/
theorem intToMultiPrimeWitt_injective :
    (ps : List ℕ) → [PrimeList ps] →
      Function.Injective (intToMultiPrimeWitt ps)
  | [], _, a, b, h => congrArg Zsqrtd.re (h : (⟨a, 0⟩ : G) = ⟨b, 0⟩)
  | p :: rest, hpl, x, y, h => by
    have : Fact p.Prime := hpl.headFact
    have : PrimeList rest := hpl.tail
    let x' : Short p (MultiPrimeWitt rest ℤ) := x
    let y' : Short p (MultiPrimeWitt rest ℤ) := y
    have ha : x'.a = y'.a :=
      intToMultiPrimeWitt_injective rest (congrArg Short.a h)
    have hb : x'.b = y'.b :=
      intToMultiPrimeWitt_injective rest (congrArg Short.b h)
    exact Short.ext ha hb

private theorem galoisConjG_eq_self_iff (z : G) :
    galoisConjG z = z ↔ ∃ n : ℤ, intToG n = z := by
  constructor
  · intro h
    have him : -z.im = z.im := congrArg Zsqrtd.im h
    have him0 : z.im = 0 := by omega
    refine ⟨z.re, ?_⟩
    ext
    · rfl
    · exact him0.symm
  · rintro ⟨n, rfl⟩
    ext <;> simp [galoisConjG, intToG]

private theorem wittGaloisConj_eq_self_iff_mem_int :
    (ps : List ℕ) → [PrimeList ps] → (w : MultiPrimeWitt ps G) →
      (wittGaloisConj ps w = w ↔ ∃ wℤ : MultiPrimeWitt ps ℤ, intToMultiPrimeWitt ps wℤ = w)
  | [], _, z => galoisConjG_eq_self_iff z
  | p :: rest, hpl, w => by
    have : Fact p.Prime := hpl.headFact
    have : PrimeList rest := hpl.tail
    let w' : Short p (MultiPrimeWitt rest G) := w
    constructor
    · intro hw
      have ha : wittGaloisConj rest w'.a = w'.a := congrArg Short.a hw
      have hb : wittGaloisConj rest w'.b = w'.b := congrArg Short.b hw
      obtain ⟨aℤ, haℤ⟩ := (wittGaloisConj_eq_self_iff_mem_int rest w'.a).mp ha
      obtain ⟨bℤ, hbℤ⟩ := (wittGaloisConj_eq_self_iff_mem_int rest w'.b).mp hb
      refine ⟨(⟨aℤ, bℤ⟩ : Short p (MultiPrimeWitt rest ℤ)), ?_⟩
      exact Short.ext haℤ hbℤ
    · rintro ⟨wℤ, rfl⟩
      let wℤ' : Short p (MultiPrimeWitt rest ℤ) := wℤ
      have ha := (wittGaloisConj_eq_self_iff_mem_int rest (intToMultiPrimeWitt rest wℤ'.a)).mpr
        ⟨wℤ'.a, rfl⟩
      have hb := (wittGaloisConj_eq_self_iff_mem_int rest (intToMultiPrimeWitt rest wℤ'.b)).mpr
        ⟨wℤ'.b, rfl⟩
      exact Short.ext ha hb

/-- **Möbius Galois Descent Theorem on `MultiPrimeWitt ps ℤ[i]`
    (`moebius_galois_descent_multiPrimeWitt`):**
    Separates flat (`+1`) vs. negative-holonomy (`-1`) walks on any $2^{|ps|}$-slot multi-prime
    big-Witt hypercube:
    1. **Total-Space Möbius No-Fixed-Point on Negative Walks (`relayWalk m u₀ L sheet = !sheet`):**
       No pair `(sheet, w) ∈ Bool × MultiPrimeWitt ps ℤ[i]` returns to the same total state after
       one traversal;
    2. **4-Way Exact Fiber Monodromy Galois Descent (`↔`):** On any negative-holonomy walk, the
       following four conditions on `w : MultiPrimeWitt ps ℤ[i]` are **equivalent**:
       - `(a)` 1-loop fiber monodromy invariance `(twistedWittTransport ps m u₀ L sheet w).2 = w`;
       - `(b)` Galois involution invariance `wittGaloisConj ps w = w`;
       - `(c)` unique descent `∃! wℤ : MultiPrimeWitt ps ℤ, intToMultiPrimeWitt ps wℤ = w` to the
         rational big-Witt subring $W_{ps}(\mathbb{Z})$;
       - `(d)` purely rational ghost readings `(multiGhost ps w sel).im = 0` across all $2^{|ps|}$
         divisor slots;
    3. **Positive-Holonomy Contrast (`relayWalk m u₀ Lpos sheet = sheet`):**
       On any flat (`+1`) walk, `twistedWittTransport ps m u₀ Lpos sheet w = (sheet, w)` fixes
       the **entire** Gaussian Witt ring `MultiPrimeWitt ps ℤ[i]`. -/
theorem moebius_galois_descent_multiPrimeWitt (ps : List ℕ) [PrimeList ps] {V : Type*}
    (m : V → V → ℤ) (u₀ : V) :
    (∀ (L : List V) (sheet : Bool),
      relayWalk m u₀ L sheet = !sheet →
      ∀ w : MultiPrimeWitt ps G,
        twistedWittTransport ps m u₀ L sheet w ≠ (sheet, w) ∧
        (((twistedWittTransport ps m u₀ L sheet w).2 = w ↔ wittGaloisConj ps w = w) ∧
          (wittGaloisConj ps w = w ↔
            ∃! wℤ : MultiPrimeWitt ps ℤ, intToMultiPrimeWitt ps wℤ = w) ∧
          (wittGaloisConj ps w = w ↔
            ∀ sel : Fin ps.length → Bool, (multiGhost ps w sel).im = 0))) ∧
    (∀ (Lpos : List V) (sheet : Bool),
      relayWalk m u₀ Lpos sheet = sheet →
      ∀ w : MultiPrimeWitt ps G,
        twistedWittTransport ps m u₀ Lpos sheet w = (sheet, w)) := by
  have hflip_ne (sheet : Bool) : (!sheet) ≠ sheet := by cases sheet <;> decide
  have hflip_bne (sheet : Bool) : ((!sheet) != sheet) = true := by cases sheet <;> rfl
  have hsame_bne (sheet : Bool) : (sheet != sheet) = false := by cases sheet <;> rfl
  refine ⟨fun L sheet hneg w => ?_, fun Lpos sheet hpos w => ?_⟩
  · have htrans : (twistedWittTransport ps m u₀ L sheet w).2 = wittGaloisConj ps w := by
      dsimp [twistedWittTransport]
      rw [hneg, hflip_bne]
      rfl
    have hneq : twistedWittTransport ps m u₀ L sheet w ≠ (sheet, w) := by
      intro heq
      have h1 := congrArg Prod.fst heq
      dsimp [twistedWittTransport] at h1
      rw [hneg] at h1
      exact hflip_ne sheet h1
    refine ⟨hneq, ⟨by rw [htrans], ?_, ?_⟩⟩
    · constructor
      · intro hfix
        obtain ⟨wℤ, hwℤ⟩ := (wittGaloisConj_eq_self_iff_mem_int ps w).mp hfix
        exact ⟨wℤ, hwℤ, fun y hy => intToMultiPrimeWitt_injective ps (hy.trans hwℤ.symm)⟩
      · rintro ⟨wℤ, hwℤ, _⟩
        exact (wittGaloisConj_eq_self_iff_mem_int ps w).mpr ⟨wℤ, hwℤ⟩
    · constructor
      · intro hfix sel
        have hg := congrArg (fun u => multiGhost ps u sel) hfix
        unfold wittGaloisConj at hg
        rw [multiGhost_map ps galoisConjG] at hg
        have him : -(multiGhost ps w sel).im = (multiGhost ps w sel).im :=
          congrArg Zsqrtd.im hg
        omega
      · intro him0
        apply multiGhost_injective_gaussian ps
        funext sel
        unfold wittGaloisConj
        rw [multiGhost_map ps galoisConjG]
        ext
        · rfl
        · change -(multiGhost ps w sel).im = (multiGhost ps w sel).im
          rw [him0 sel]; rfl
  · dsimp [twistedWittTransport]
    rw [hpos, hsame_bne]
    rfl

private theorem fourSlotSel_surjective (sel : Fin 4 → Bool) :
    ∃ i : Fin 16, fourSlotSel i = sel := by
  cases h0 : sel 0 <;> cases h1 : sel 1 <;> cases h2 : sel 2 <;> cases h3 : sel 3
  · refine ⟨0, ?_⟩;  funext j; fin_cases j <;> simp [fourSlotSel, h0, h1, h2, h3]
  · refine ⟨1, ?_⟩;  funext j; fin_cases j <;> simp [fourSlotSel, h0, h1, h2, h3]
  · refine ⟨2, ?_⟩;  funext j; fin_cases j <;> simp [fourSlotSel, h0, h1, h2, h3]
  · refine ⟨5, ?_⟩;  funext j; fin_cases j <;> simp [fourSlotSel, h0, h1, h2, h3]
  · refine ⟨3, ?_⟩;  funext j; fin_cases j <;> simp [fourSlotSel, h0, h1, h2, h3]
  · refine ⟨6, ?_⟩;  funext j; fin_cases j <;> simp [fourSlotSel, h0, h1, h2, h3]
  · refine ⟨8, ?_⟩;  funext j; fin_cases j <;> simp [fourSlotSel, h0, h1, h2, h3]
  · refine ⟨11, ?_⟩; funext j; fin_cases j <;> simp [fourSlotSel, h0, h1, h2, h3]
  · refine ⟨4, ?_⟩;  funext j; fin_cases j <;> simp [fourSlotSel, h0, h1, h2, h3]
  · refine ⟨7, ?_⟩;  funext j; fin_cases j <;> simp [fourSlotSel, h0, h1, h2, h3]
  · refine ⟨9, ?_⟩;  funext j; fin_cases j <;> simp [fourSlotSel, h0, h1, h2, h3]
  · refine ⟨12, ?_⟩; funext j; fin_cases j <;> simp [fourSlotSel, h0, h1, h2, h3]
  · refine ⟨10, ?_⟩; funext j; fin_cases j <;> simp [fourSlotSel, h0, h1, h2, h3]
  · refine ⟨13, ?_⟩; funext j; fin_cases j <;> simp [fourSlotSel, h0, h1, h2, h3]
  · refine ⟨14, ?_⟩; funext j; fin_cases j <;> simp [fourSlotSel, h0, h1, h2, h3]
  · refine ⟨15, ?_⟩; funext j; fin_cases j <;> simp [fourSlotSel, h0, h1, h2, h3]

private theorem map_standardFourPrimeGhosts {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (φ : R₁ →+* R₂) (p q r s : ℕ) (c : Fin 16 → R₁) (j : Fin 16) :
    φ (standardFourPrimeGhosts p q r s c j) =
      standardFourPrimeGhosts p q r s (fun k => φ (c k)) j := by
  fin_cases j <;>
    simp [standardFourPrimeGhosts, vec16_0, vec16_1, vec16_2, vec16_3, vec16_4, vec16_5,
      vec16_6, vec16_7, vec16_8, vec16_9, vec16_10, vec16_11, vec16_12, vec16_13, vec16_14,
      vec16_15]

/-- **16-Coordinate Möbius Galois Descent & Multi-Leg Non-Flattening Theorem on `5 → 13 → 41 → 17 → 5`
    (`fourLeg_moebius_descent_and_non_flattening_5_13_41_17`):**
    1. **Exact 16-Coordinate & 16-Ghost Rational Descent (`↔`):** On `ps4 = [17, 41, 13, 5]`, a
       16-slot Witt vector `w : MultiPrimeWitt ps4 ℤ[i]` has 1-loop invariant fiber around the
       chordless 4-cycle `5 → 13 → 41 → 17 → 5` **if and only if** `w` descends uniquely to
       `MultiPrimeWitt ps4 ℤ`, **if and only if** all 16 division-free Witt coordinates have
       `.im = 0`, **if and only if** all 16 divisor ghosts `{1, 5, ..., 5·13·41·17}` have `.im = 0`;
    2. **Non-Rational Annihilation vs. Galois-Trace Descent Witness:** `w0_base_1_plus_i` has no
       preimage in `MultiPrimeWitt ps4 ℤ`, whereas its Galois trace
       `w0_base_1_plus_i + wittGaloisConj ps4 w0_base_1_plus_i` is 1-loop monodromy-invariant and
       descends uniquely to `MultiPrimeWitt ps4 ℤ`;
    3. **Multi-Leg Vertex-Coboundary Non-Flattening Boundary:** For **any** prime list `ps`, any
       4-step closed vertex coboundary `(Φ 0)⁻¹ ∘ (Φ 3) ∘ (Φ 3)⁻¹ ∘ (Φ 2) ∘ (Φ 2)⁻¹ ∘ (Φ 1) ∘ (Φ 1)⁻¹ ∘ (Φ 0)`
       telescopes to the identity on `MultiPrimeWitt ps ℤ[i]`, so adding Witt carry slots alone
       can **never** realize or flatten the nontrivial 1-loop monodromy of `5 → 13 → 41 → 17 → 5`. -/
theorem fourLeg_moebius_descent_and_non_flattening_5_13_41_17 :
    let coordsG := fourPrimeCoordinates 5 13 41 17
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) G
    (∀ w : MultiPrimeWitt ps4 G,
      ((twistedWittTransport ps4 matching4 0 loop4 true w).2 = w ↔
        ∃! wℤ : MultiPrimeWitt ps4 ℤ, intToMultiPrimeWitt ps4 wℤ = w) ∧
      ((∃! wℤ : MultiPrimeWitt ps4 ℤ, intToMultiPrimeWitt ps4 wℤ = w) ↔
        ∀ j : Fin 16, (coordsG w j).im = 0) ∧
      ((∀ j : Fin 16, (coordsG w j).im = 0) ↔
        ∀ j : Fin 16, (ghostFourPrime 5 13 41 17 w j).im = 0)) ∧
    ((¬ ∃ wℤ : MultiPrimeWitt ps4 ℤ, intToMultiPrimeWitt ps4 wℤ = w0_base_1_plus_i) ∧
      (let wTrace := w0_base_1_plus_i + wittGaloisConj ps4 w0_base_1_plus_i;
        (twistedWittTransport ps4 matching4 0 loop4 true wTrace).2 = wTrace ∧
        ∃! wℤ : MultiPrimeWitt ps4 ℤ, intToMultiPrimeWitt ps4 wℤ = wTrace)) ∧
    (∀ (ps : List ℕ) [PrimeList ps]
        (Φ : Fin 4 → (MultiPrimeWitt ps G ≃+* MultiPrimeWitt ps G))
        (w : MultiPrimeWitt ps G),
      (Φ 0).symm ((Φ 3) ((Φ 3).symm ((Φ 2) ((Φ 2).symm ((Φ 1) ((Φ 1).symm ((Φ 0) w))))))) = w) ∧
    (¬ ∃ Φ : Fin 4 → (MultiPrimeWitt ps4 G ≃+* MultiPrimeWitt ps4 G),
      ∀ w : MultiPrimeWitt ps4 G,
        (Φ 0).symm ((Φ 3) ((Φ 3).symm ((Φ 2) ((Φ 2).symm ((Φ 1) ((Φ 1).symm ((Φ 0) w))))))) =
          (twistedWittTransport ps4 matching4 0 loop4 true w).2) := by
  intro coordsG
  let coordsZ := fourPrimeCoordinates 5 13 41 17
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ℤ
  have hmaster := chordless_four_leg_hypercube_monodromy_5_13_41_17
  have hrelay1 : relayWalk matching4 0 loop4 true = false := by
    have h1 := hmaster.2.1.1 (0 : MultiPrimeWitt ps4 G)
    exact congrArg Prod.fst h1
  have hmoeb := (moebius_galois_descent_multiPrimeWitt ps4 matching4 0).1 loop4 true hrelay1
  have hmgeqG (u : MultiPrimeWitt ps4 G) (j : Fin 16) :
      multiGhost ps4 u (fourSlotSel j) = ghostFourPrime 5 13 41 17 u j :=
    multiGhost_eq_ghostFourPrime (R := G) (p := 5) (q := 13) (r := 41) (s := 17) u j
  have hmgeqZ (u : MultiPrimeWitt ps4 ℤ) (j : Fin 16) :
      multiGhost ps4 u (fourSlotSel j) = ghostFourPrime 5 13 41 17 u j :=
    multiGhost_eq_ghostFourPrime (R := ℤ) (p := 5) (q := 13) (r := 41) (s := 17) u j
  have hghost4_inj : ∀ x y : MultiPrimeWitt ps4 G,
      ghostFourPrime 5 13 41 17 x = ghostFourPrime 5 13 41 17 y → x = y := by
    intro x y hgh
    apply multiGhost_injective_gaussian ps4
    funext sel
    obtain ⟨j, rfl⟩ := fourSlotSel_surjective sel
    rw [hmgeqG x j, hmgeqG y j, hgh]
  have hstd_inj : ∀ c₁ c₂ : Fin 16 → G,
      standardFourPrimeGhosts 5 13 41 17 c₁ = standardFourPrimeGhosts 5 13 41 17 c₂ → c₁ = c₂ := by
    intro c₁ c₂ hstd
    have hx := ghostFourPrime_spec (R := G) (p := 5) (q := 13) (r := 41) (s := 17)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (coordsG.symm c₁)
    have hy := ghostFourPrime_spec (R := G) (p := 5) (q := 13) (r := 41) (s := 17)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (coordsG.symm c₂)
    rw [Equiv.apply_symm_apply] at hx hy
    have heq := hghost4_inj (coordsG.symm c₁) (coordsG.symm c₂) (hx.trans (hstd.trans hy.symm))
    have hc := congrArg coordsG heq
    simpa using hc
  have hcoords_int (wℤ : MultiPrimeWitt ps4 ℤ) :
      coordsG (intToMultiPrimeWitt ps4 wℤ) = fun j => intToG (coordsZ wℤ j) := by
    apply hstd_inj
    funext j
    have hspG := congrFun (ghostFourPrime_spec (R := G) (p := 5) (q := 13) (r := 41) (s := 17)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (intToMultiPrimeWitt ps4 wℤ)) j
    have hspZ := congrFun (ghostFourPrime_spec (R := ℤ) (p := 5) (q := 13) (r := 41) (s := 17)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) wℤ) j
    have h1 : standardFourPrimeGhosts 5 13 41 17 (coordsG (intToMultiPrimeWitt ps4 wℤ)) j =
        multiGhost ps4 (intToMultiPrimeWitt ps4 wℤ) (fourSlotSel j) :=
      hspG.symm.trans (hmgeqG (intToMultiPrimeWitt ps4 wℤ) j).symm
    have h2 : multiGhost ps4 (intToMultiPrimeWitt ps4 wℤ) (fourSlotSel j) =
        intToG (multiGhost ps4 wℤ (fourSlotSel j)) :=
      multiGhost_map ps4 intToG wℤ (fourSlotSel j)
    have h3 : intToG (multiGhost ps4 wℤ (fourSlotSel j)) =
        standardFourPrimeGhosts 5 13 41 17 (fun k => intToG (coordsZ wℤ k)) j :=
      (congrArg intToG ((hmgeqZ wℤ j).trans hspZ)).trans
        (map_standardFourPrimeGhosts intToG 5 13 41 17 (coordsZ wℤ) j)
    exact h1.trans (h2.trans h3)
  have hmain : ∀ w : MultiPrimeWitt ps4 G,
      ((twistedWittTransport ps4 matching4 0 loop4 true w).2 = w ↔
        ∃! wℤ : MultiPrimeWitt ps4 ℤ, intToMultiPrimeWitt ps4 wℤ = w) ∧
      ((∃! wℤ : MultiPrimeWitt ps4 ℤ, intToMultiPrimeWitt ps4 wℤ = w) ↔
        ∀ j : Fin 16, (coordsG w j).im = 0) ∧
      ((∀ j : Fin 16, (coordsG w j).im = 0) ↔
        ∀ j : Fin 16, (ghostFourPrime 5 13 41 17 w j).im = 0) := by
    intro w
    have hm := hmoeb w
    have h12 : (twistedWittTransport ps4 matching4 0 loop4 true w).2 = w ↔
        ∃! wℤ : MultiPrimeWitt ps4 ℤ, intToMultiPrimeWitt ps4 wℤ = w :=
      hm.2.1.trans hm.2.2.1
    have h14 : (twistedWittTransport ps4 matching4 0 loop4 true w).2 = w ↔
        ∀ j : Fin 16, (ghostFourPrime 5 13 41 17 w j).im = 0 := by
      refine (hm.2.1.trans hm.2.2.2).trans ⟨fun hsel j => ?_, fun hj sel => ?_⟩
      · rw [← hmgeqG w j]; exact hsel (fourSlotSel j)
      · obtain ⟨j, rfl⟩ := fourSlotSel_surjective sel
        rw [hmgeqG w j]; exact hj j
    have h23 : (∃! wℤ : MultiPrimeWitt ps4 ℤ, intToMultiPrimeWitt ps4 wℤ = w) ↔
        ∀ j : Fin 16, (coordsG w j).im = 0 := by
      constructor
      · rintro ⟨wℤ, rfl, _⟩ j
        rw [hcoords_int wℤ]
        rfl
      · intro hcim
        let cℤ : Fin 16 → ℤ := fun j => (coordsG w j).re
        let wℤ : MultiPrimeWitt ps4 ℤ := coordsZ.symm cℤ
        have hw_eq : intToMultiPrimeWitt ps4 wℤ = w := by
          apply coordsG.injective
          rw [hcoords_int wℤ]
          funext j
          dsimp [wℤ]
          rw [Equiv.apply_symm_apply]
          ext
          · rfl
          · exact (hcim j).symm
        exact ⟨wℤ, hw_eq, fun y hy => intToMultiPrimeWitt_injective ps4 (hy.trans hw_eq.symm)⟩
    exact ⟨h12, h23, h23.symm.trans (h12.symm.trans h14)⟩
  have hw0_not_int : ¬ ∃ wℤ : MultiPrimeWitt ps4 ℤ,
      intToMultiPrimeWitt ps4 wℤ = w0_base_1_plus_i := by
    rintro ⟨wℤ, hwℤ⟩
    have huniq : ∃! y : MultiPrimeWitt ps4 ℤ, intToMultiPrimeWitt ps4 y = w0_base_1_plus_i :=
      ⟨wℤ, hwℤ, fun y hy => intToMultiPrimeWitt_injective ps4 (hy.trans hwℤ.symm)⟩
    have hfix := (hmain w0_base_1_plus_i).1.mpr huniq
    exact hmaster.2.1.2.2.2.2.1 hfix
  have htrace :
      let wTrace := w0_base_1_plus_i + wittGaloisConj ps4 w0_base_1_plus_i
      (twistedWittTransport ps4 matching4 0 loop4 true wTrace).2 = wTrace ∧
      ∃! wℤ : MultiPrimeWitt ps4 ℤ, intToMultiPrimeWitt ps4 wℤ = wTrace := by
    dsimp only
    let wTrace := w0_base_1_plus_i + wittGaloisConj ps4 w0_base_1_plus_i
    have hconj_fix : wittGaloisConj ps4 wTrace = wTrace := by
      dsimp [wTrace]
      rw [map_add, wittGaloisConj_involutive, add_comm]
    have htrans_fix : (twistedWittTransport ps4 matching4 0 loop4 true wTrace).2 = wTrace :=
      ((hmoeb wTrace).2.1).mpr hconj_fix
    exact ⟨htrans_fix, ((hmain wTrace).1).mp htrans_fix⟩
  have hcobound : ∀ (ps : List ℕ) [PrimeList ps]
      (Φ : Fin 4 → (MultiPrimeWitt ps G ≃+* MultiPrimeWitt ps G))
      (w : MultiPrimeWitt ps G),
      (Φ 0).symm ((Φ 3) ((Φ 3).symm ((Φ 2) ((Φ 2).symm ((Φ 1) ((Φ 1).symm ((Φ 0) w))))))) = w := by
    intro ps _ Φ w
    simp
  have hno_cobound : ¬ ∃ Φ : Fin 4 → (MultiPrimeWitt ps4 G ≃+* MultiPrimeWitt ps4 G),
      ∀ w : MultiPrimeWitt ps4 G,
        (Φ 0).symm ((Φ 3) ((Φ 3).symm ((Φ 2) ((Φ 2).symm ((Φ 1) ((Φ 1).symm ((Φ 0) w))))))) =
          (twistedWittTransport ps4 matching4 0 loop4 true w).2 := by
    rintro ⟨Φ, hΦ⟩
    have h0 := hΦ w0_base_1_plus_i
    rw [hcobound ps4 Φ w0_base_1_plus_i] at h0
    exact hmaster.2.1.2.2.2.2.1 h0.symm
  exact ⟨hmain, ⟨hw0_not_int, htrace⟩, hcobound, hno_cobound⟩

end ShtarkiMultiLegLambdaAndMonodromy
end
