import ShtarkiTwoLegExtensions
import BridgeClient
import TwoLegAudit

/-! Certify that ShtarkiTwoLegExtensions (and the entire 11-module Mark XI +
    BridgeClient + Extensions closure) has zero sorryAx, zero Ultrafilter,
    zero AlgebraicClosure, and zero zorn constants across all reachable
    kernel declarations, and that all named referee extension theorems exist. -/

open Lean Elab Command

set_option maxHeartbeats 0 in
run_cmd do
  let extTheorems : Array Name := #[
    `ShtarkiTwoLegExtensions.biPrimeWitt_splitEquiv_of_isUnit_p_apply,
    `ShtarkiTwoLegExtensions.biPrimeWitt_splitEquiv_of_isUnit_q_apply,
    `ShtarkiTwoLegExtensions.exists_nontrivial_idempotent_of_isUnit_p,
    `ShtarkiTwoLegExtensions.exists_nontrivial_idempotent_of_isUnit_q,
    `ShtarkiTwoLegExtensions.biPrimeWitt_int_idempotent_trivial,
    `ShtarkiTwoLegExtensions.single_leg_straightening_vs_no_common_top_translation,
    `ShtarkiTwoLegExtensions.wieferich_base3_consistency_and_2_11_reversal,
    `ShtarkiTwoLegExtensions.canonical_ghost_differentials_unique,
    `ShtarkiTwoLegExtensions.jacobian_minor_unit_iff_prime_unit,
    `ShtarkiTwoLegExtensions.wall16_quantitative_effective_lower_bound,
    `ShtarkiTwoLegExtensions.wall15_b16_gl3_f2_simultaneous_biprime_unimodular,
    `ShtarkiTwoLegExtensions.split_prime_quadratic_reciprocity_symmetry,
    `ShtarkiTwoLegExtensions.unit_sensitivity_mod8_dichotomy,
    `ShtarkiTwoLegExtensions.primary_unit_twist_breaks_symmetry_5_17,
    `ShtarkiTwoLegExtensions.triangle_5_13_37_holonomy_and_non_coboundary,
    `ShtarkiTwoLegExtensions.boundary_witnesses_61_101_53_2549,
    `ShtarkiTwoLegExtensions.power_tied_carry_bridge,
    `ShtarkiTwoLegExtensions.carry_53_13_wired
  ]
  let ker := (← getEnv).checked.get
  for n in extTheorems do
    unless ker.find? n matches some (.thmInfo _) do
      throwError "Missing extension theorem {n}"
  logInfo m!"PASS {extTheorems.size} referee extension theorems present"
  TwoLegAudit.check
    (((TwoLegAudit.expected ++ TwoLegAudit.bridges).push `BridgeClient).push
      `ShtarkiTwoLegExtensions)
