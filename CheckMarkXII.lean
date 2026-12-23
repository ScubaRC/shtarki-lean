import ShtarkiGaussianQuadraticReciprocity
import ShtarkiWittDepthAndSelection
import ShtarkiThreePrimeBigWittCube
import ShtarkiQuarticTriangleHolonomy
import ShtarkiCarrierAndLocalPrimeAlgebra
import BridgeClient
import TwoLegAudit

/-! Certify that all 5 Mark XII modules (`ShtarkiGaussianQuadraticReciprocity`,
    `ShtarkiWittDepthAndSelection`, `ShtarkiThreePrimeBigWittCube`,
    `ShtarkiQuarticTriangleHolonomy`, `ShtarkiCarrierAndLocalPrimeAlgebra`) and the
    entire 16-module Mark XI + Mark XII closure have zero `sorryAx`, zero
    `Ultrafilter`, zero `AlgebraicClosure`, and zero `zorn` constants across all
    reachable kernel declarations, and that all 42 named Mark XII theorems are
    present as kernel `thmInfo` declarations. -/

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let mark12Theorems : Array Name := #[
    -- Module 25: 0-zorn Jacobi symbol & Gaussian quadratic reciprocity
    `ShtarkiGaussianQuadraticReciprocity.jacobiOdd_mul_right,
    `ShtarkiGaussianQuadraticReciprocity.jacobiOdd_mul_left,
    `ShtarkiGaussianQuadraticReciprocity.jacobiOdd_prime_swap_mod4,
    `ShtarkiGaussianQuadraticReciprocity.even_im_gaussian_quadratic_reciprocity,
    `ShtarkiGaussianQuadraticReciprocity.primary_gaussian_quadratic_reciprocity_all_pairs,
    `ShtarkiGaussianQuadraticReciprocity.nonsquare_symmetric_reversible_matching,
    `ShtarkiGaussianQuadraticReciprocity.quadratic_ties_negative_controls_5_29_and_5_41,
    -- Module 26: Arbitrary-depth constant-ghost Witt separation vs. selection
    `ShtarkiWittDepthAndSelection.exists_unique_constant_ghost_witt_tower,
    `ShtarkiWittDepthAndSelection.witt_tower_valuation_separation,
    `ShtarkiWittDepthAndSelection.admissible_reading_unique_root,
    `ShtarkiWittDepthAndSelection.carry_power_bridge,
    `ShtarkiWittDepthAndSelection.carry_power_101_5_wired,
    `ShtarkiWittDepthAndSelection.depth2_blind_2549_5,
    `ShtarkiWittDepthAndSelection.depth3_2549_5_resolved,
    `ShtarkiWittDepthAndSelection.separation_not_synchronization_5_13_17,
    -- Module 27: Unconditional quartic pair law, arbitrary-cycle holonomy, double cover & frustration
    `ShtarkiQuarticTriangleHolonomy.charlie_quartic_reciprocity_cancellation,
    `ShtarkiQuarticTriangleHolonomy.jacobi4G_sq_eq_gen_sq,
    `ShtarkiQuarticTriangleHolonomy.universal_quartic_pair_law,
    `ShtarkiQuarticTriangleHolonomy.nonsquare_burde_pair_law,
    `ShtarkiQuarticTriangleHolonomy.burde_rational_quartic_reciprocity_square_edge,
    `ShtarkiQuarticTriangleHolonomy.arbitrary_cycle_rational_quartic_holonomy,
    `ShtarkiQuarticTriangleHolonomy.triangle_rational_quartic_holonomy,
    `ShtarkiQuarticTriangleHolonomy.triangle_witnesses_37_73_97_and_mod8_independence,
    `ShtarkiQuarticTriangleHolonomy.chordless_four_cycle_5_13_41_17_holonomy,
    `ShtarkiQuarticTriangleHolonomy.closed_walk_neg_holonomy_refutes_global_section,
    `ShtarkiQuarticTriangleHolonomy.global_orientation_unique_up_to_conjugation,
    `ShtarkiQuarticTriangleHolonomy.anchor_coboundary_alters_matching_5_13_37,
    `ShtarkiQuarticTriangleHolonomy.two_sheeted_relay_loop_flip_and_double_restore,
    `ShtarkiQuarticTriangleHolonomy.witt_cube_commuting_frobenius_relay_incompatibility,
    `ShtarkiQuarticTriangleHolonomy.three_leg_continuous_balance_independent_of_holonomy,
    `ShtarkiQuarticTriangleHolonomy.imaginary_quadratic_fourth_root_dichotomy,
    `ShtarkiQuarticTriangleHolonomy.frustration_relabeling_invariance_and_disjoint_cycle_lower_bound,
    `ShtarkiQuarticTriangleHolonomy.eleven_prime_nonsquare_frustration_exact_seven,
    -- Module 28: 8-slot 3-prime truncated big-Witt cube
    `ShtarkiThreePrimeBigWittCube.cube_frobenius_commute,
    `ShtarkiThreePrimeBigWittCube.ghostCube_spec,
    `ShtarkiThreePrimeBigWittCube.threePrimeWitt_int_idempotent_trivial,
    `ShtarkiThreePrimeBigWittCube.cube_2_3_5_top_carry_directional_obstruction,
    -- Module 29: Bounded global-carrier height-CRT prediction & all-prime local trichotomy
    `ShtarkiCarrierAndLocalPrimeAlgebra.bounded_carrier_height_uniqueness,
    `ShtarkiCarrierAndLocalPrimeAlgebra.carrier_12_31i_heldout_17_resolved,
    `ShtarkiCarrierAndLocalPrimeAlgebra.split_frobenius_fixes_both_places,
    `ShtarkiCarrierAndLocalPrimeAlgebra.inert_regime_mod4_eq_3,
    `ShtarkiCarrierAndLocalPrimeAlgebra.ramified_regime_at_two
  ]
  let ker := (← getEnv).checked.get
  for n in mark12Theorems do
    unless ker.find? n matches some (.thmInfo _) do
      throwError "Missing Mark XII theorem {n}"
  logInfo m!"PASS {mark12Theorems.size} Mark XII theorems present"
  let mark11 :=
    ((TwoLegAudit.expected ++ TwoLegAudit.bridges).push `BridgeClient).push
      `ShtarkiTwoLegExtensions
  let mark12 := #[
    `ShtarkiGaussianQuadraticReciprocity,
    `ShtarkiWittDepthAndSelection,
    `ShtarkiThreePrimeBigWittCube,
    `ShtarkiQuarticTriangleHolonomy,
    `ShtarkiCarrierAndLocalPrimeAlgebra
  ]
  TwoLegAudit.check (mark11 ++ mark12)
