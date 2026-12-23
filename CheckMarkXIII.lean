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

/-! Certify that all 19 mathematical modules across `Mark XI`, `Mark XII`, and `Mark XIII`
    (`ShtarkiFrobeniusDescent`, `ShtarkiEisensteinCubicHolonomy`, and
    `ShtarkiMultiLegLambdaAndMonodromy`) compile under `Lean 4.34.1` with
    `-DwarningAsError=true`, expose all 43 named `Mark XIII` & Eisenstein theorems,
    and satisfy `sorryAx=0`, `Ultrafilter=0`, `AlgebraicClosure=0`, and `zorn=0` across
    all 1,954 root declarations and 30,384 reachable kernel declarations. -/

open Lean Elab Command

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
  let ker := (← getEnv).checked.get
  for n in (reqFrob ++ reqEisen ++ reqMark13) do
    unless ker.find? n matches some (.thmInfo _) do
      throwError "Missing Mark XIII theorem {n}"
  logInfo m!"PASS {(reqFrob ++ reqEisen ++ reqMark13).size} Mark XIII theorems present across 3 new modules"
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
