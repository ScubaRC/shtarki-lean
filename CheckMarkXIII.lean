import ShtarkiGaussianQuadraticReciprocity
import ShtarkiWittDepthAndSelection
import ShtarkiThreePrimeBigWittCube
import ShtarkiQuarticTriangleHolonomy
import ShtarkiCarrierAndLocalPrimeAlgebra
import ShtarkiFrobeniusDescent
import ShtarkiEisensteinCubicHolonomy
import ShtarkiMultiLegLambdaAndMonodromy
import BridgeClient
import TwoLegAudit

/-!
Check the 47 Mark XIII endpoints and their owning modules. CI compares the signatures
against the reviewed snapshot. The full 19-module sweep includes private declarations
and proof bodies (RC3 baseline 1,994 roots and 30,425 reachable declarations).
-/

open Lean Elab Command

/-- Begin at the proof value, then follow all referenced kernel declarations.
    Keep these checks separate from the all-roots audit. -/
private def checkPath (root : Name) (required : List Name) : CommandElabM Unit := do
  let ker := (← getEnv).checked.get
  let some (.thmInfo info) := ker.find? root | throwError "Missing proof {root}"
  let mut pending := info.value.getUsedConstants.toList
  let mut visited : NameSet := {}
  while let n :: rest := pending do
    pending := rest
    if visited.contains n then continue
    visited := visited.insert n
    let some c := ker.find? n | throwError "Missing kernel declaration {n}"
    for child in c.getUsedConstantsAsSet do
      unless visited.contains child do pending := child :: pending
  for n in required do
    unless visited.contains n do throwError "Proof of {root} no longer reaches {n}"
  logInfo m!"WIRING PASS {root} reaches {required}"

set_option maxHeartbeats 0 in
run_cmd do
  let reqFrob : Array Name := #[
    `ShtarkiFrobeniusDescent.frob_matrix_image_equiv_of_invariant,
    `ShtarkiFrobeniusDescent.two_dim_line_frob_twist_iff_invariant,
    `ShtarkiFrobeniusDescent.inert_mod4_eq_3_single_line_breaks_frobenius_twist,
    `ShtarkiFrobeniusDescent.inert_p7_single_line_breaks_frobenius_twist,
    `ShtarkiFrobeniusDescent.split_mod4_eq_1_oriented_lines_frob_invariant,
    `ShtarkiFrobeniusDescent.integral_J_block_frob_descent_and_sheet_recovery
  ]
  let reqEisen : Array Name := #[
    `ShtarkiEisensteinCubicHolonomy.abstract_signed_cycle_regroup,
    `ShtarkiEisensteinCubicHolonomy.gaussian_universal_pair_chi4_eq,
    `ShtarkiEisensteinCubicHolonomy.gaussian_all_cycle_score_product,
    `ShtarkiEisensteinCubicHolonomy.gaussian_score_conj_laws,
    `ShtarkiEisensteinCubicHolonomy.repeated_walk_5_13_5_41_5_invariant,
    `ShtarkiEisensteinCubicHolonomy.omegaE_sq_add_omegaE_add_one,
    `ShtarkiEisensteinCubicHolonomy.omegaE_cube,
    `ShtarkiEisensteinCubicHolonomy.normE_mul,
    `ShtarkiEisensteinCubicHolonomy.isPrimaryE_conjE_iff,
    `ShtarkiEisensteinCubicHolonomy.wRoot_spec,
    `ShtarkiEisensteinCubicHolonomy.evalE_chi3E,
    `ShtarkiEisensteinCubicHolonomy.chi3E_mul,
    `ShtarkiEisensteinCubicHolonomy.jacobi3E_eq_gen,
    `ShtarkiEisensteinCubicHolonomy.eisenstein_universal_cubic_pair_law,
    `ShtarkiEisensteinCubicHolonomy.eisenstein_cubic_reciprocity,
    `ShtarkiEisensteinCubicHolonomy.eisenstein_mutual_cubic_nonresidue_iff_reversible_match,
    `ShtarkiEisensteinCubicHolonomy.eisenstein_pair_sign_factorization,
    `ShtarkiEisensteinCubicHolonomy.eisenstein_arbitrary_cycle_rational_cubic_holonomy,
    `ShtarkiEisensteinCubicHolonomy.eisenstein_triangle_rational_cubic_holonomy,
    `ShtarkiEisensteinCubicHolonomy.eisenstein_minimal_witnesses_13_19_43_and_7_37_13_61
  ]
  let reqMark13 : Array Name := #[
    `ShtarkiMultiLegLambdaAndMonodromy.multiPrimeWittMap_id,
    `ShtarkiMultiLegLambdaAndMonodromy.multiPrimeWittMap_comp,
    `ShtarkiMultiLegLambdaAndMonodromy.multiPrimeWitt_map,
    `ShtarkiMultiLegLambdaAndMonodromy.multiGhost_map,
    `ShtarkiMultiLegLambdaAndMonodromy.multiPrimeWitt_ghostTuple,
    `ShtarkiMultiLegLambdaAndMonodromy.multi_leg_frobenius_commute,
    `ShtarkiMultiLegLambdaAndMonodromy.fourLeg_ghost_slots_card,
    `ShtarkiMultiLegLambdaAndMonodromy.coprime_s_pqr_iff_ne,
    `ShtarkiMultiLegLambdaAndMonodromy.topHypercubeShift_spec,
    `ShtarkiMultiLegLambdaAndMonodromy.ghostFourPrime_spec,
    `ShtarkiMultiLegLambdaAndMonodromy.multiGhost_eq_ghostFourPrime,
    `ShtarkiMultiLegLambdaAndMonodromy.fourLegHypercube_equiv_and_ghosts,
    `ShtarkiMultiLegLambdaAndMonodromy.wittGaloisConj_involutive,
    `ShtarkiMultiLegLambdaAndMonodromy.wittGaloisConj_commutes_with_frobenius,
    `ShtarkiMultiLegLambdaAndMonodromy.twistedWittTransport_functorial_and_frob_equivariant,
    `ShtarkiMultiLegLambdaAndMonodromy.four_leg_continuous_balance_independent_of_holonomy,
    `ShtarkiMultiLegLambdaAndMonodromy.chordless_four_leg_hypercube_monodromy_5_13_41_17,
    `ShtarkiMultiLegLambdaAndMonodromy.multiGhost_injective_gaussian,
    `ShtarkiMultiLegLambdaAndMonodromy.intToMultiPrimeWitt_injective,
    `ShtarkiMultiLegLambdaAndMonodromy.moebius_galois_descent_multiPrimeWitt,
    `ShtarkiMultiLegLambdaAndMonodromy.fourLeg_moebius_descent_and_non_flattening_5_13_41_17
  ]
  let env ← getEnv
  let ker := env.checked.get
  let mut seen : NameSet := {}
  logInfo "BEGIN MARK XIII SIGNATURES"
  for (owner, count, names) in #[
      (`ShtarkiFrobeniusDescent, 6, reqFrob),
      (`ShtarkiEisensteinCubicHolonomy, 20, reqEisen),
      (`ShtarkiMultiLegLambdaAndMonodromy, 21, reqMark13)] do
    unless names.size == count do throwError "Expected {count} endpoints in {owner}"
    for n in names do
      if seen.contains n then throwError "Duplicate Mark XIII theorem {n}"
      seen := seen.insert n
      let some (.thmInfo info) := ker.find? n | throwError "Missing Mark XIII theorem {n}"
      let some idx := env.getModuleIdxFor? n | throwError "No owning module for {n}"
      let actual := env.header.moduleNames[idx.toNat]!
      unless actual == owner do throwError "Expected {n} in {owner}, found it in {actual}"
      logInfo m!"{n} : {info.type}"
  logInfo "END MARK XIII SIGNATURES"
  logInfo "PASS 47 distinct Mark XIII theorems in their expected modules (6 + 20 + 21)"
  checkPath `ShtarkiEisensteinCubicHolonomy.gaussian_all_cycle_score_product
    [`ShtarkiEisensteinCubicHolonomy.gaussian_universal_pair_chi4_eq]
  checkPath `ShtarkiEisensteinCubicHolonomy.eisenstein_arbitrary_cycle_rational_cubic_holonomy
    [`ShtarkiEisensteinCubicHolonomy.abstract_signed_cycle_regroup,
     `ShtarkiEisensteinCubicHolonomy.eisenstein_pair_sign_factorization,
     `ShtarkiEisensteinCubicHolonomy.eisenstein_cubic_reciprocity,
     `ShtarkiEisensteinCubicHolonomy.jacobi3E_eq_gen]
  checkPath `ShtarkiMultiLegLambdaAndMonodromy.fourLeg_moebius_descent_and_non_flattening_5_13_41_17
    [`ShtarkiMultiLegLambdaAndMonodromy.moebius_galois_descent_multiPrimeWitt,
     `ShtarkiMultiLegLambdaAndMonodromy.multiGhost_injective_gaussian,
     `ShtarkiMultiLegLambdaAndMonodromy.intToMultiPrimeWitt_injective,
     `ShtarkiMultiLegLambdaAndMonodromy.chordless_four_leg_hypercube_monodromy_5_13_41_17,
     `ShtarkiMultiLegLambdaAndMonodromy.ghostFourPrime_spec]
  let mark11 :=
    ((TwoLegAudit.expected ++ TwoLegAudit.bridges).push `BridgeClient).push
      `ShtarkiTwoLegExtensions
  let mark12_13 := #[
    `ShtarkiGaussianQuadraticReciprocity,
    `ShtarkiWittDepthAndSelection,
    `ShtarkiThreePrimeBigWittCube,
    `ShtarkiQuarticTriangleHolonomy,
    `ShtarkiCarrierAndLocalPrimeAlgebra,
    `ShtarkiFrobeniusDescent,
    `ShtarkiEisensteinCubicHolonomy,
    `ShtarkiMultiLegLambdaAndMonodromy
  ]
  TwoLegAudit.check (mark11 ++ mark12_13)

-- The two Euler inequalities alone admit repeated adjacent primes. At 7, alternating
-- conjugates give two positive directed signs and the zero extension of rho gives 0.
open ShtarkiEisensteinCubicHolonomy
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

example :
    (7 : ZMod 7) ^ 2 ≠ 1 ∧
    normE πE7 = 7 ∧ IsPrimaryE πE7 ∧
    normE (conjE πE7) = 7 ∧ IsPrimaryE (conjE πE7) ∧
    m3 7 πE7 (conjE πE7) = 1 ∧ m3 7 (conjE πE7) πE7 = 1 ∧ rho3Rat (7 * 7) 7 = 0 := by
  have h : wRoot 7 πE7 = 4 := by
    rw [wRoot, div_eq_iff (by decide : (πE7.b : ZMod 7) ≠ 0)]
    decide
  have hc : wRoot 7 (conjE πE7) = 2 := by
    rw [wRoot, div_eq_iff (by decide : ((conjE πE7).b : ZMod 7) ≠ 0)]
    decide
  unfold m3
  rw [h, hc]
  decide
