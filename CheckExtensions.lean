import ShtarkiTwoLegExtensions
import BridgeClient
import TwoLegAudit

/-! Audit the 11 mathematical modules, including BridgeClient and the extensions.
    CheckCoverage traces the dependencies of the concrete proof below. -/

section
open ShtarkiTwoLegExtensions ShtarkiTwoLegMaster.Bridge

local instance : Fact (Nat.Prime 53) := ⟨by decide⟩
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

-- Pin the whole conclusion, including the score, the destination and the CRT lift.
example :
    let P := integral 53 13 g53 d53_13
    (g53.im : ZMod 13) ≠ 0 ∧
    (∀ t u : ZMod 13, t ^ 2 = -1 → u ^ 2 = -1 →
      powerScore 53 3 P t = powerScore 53 3 P u) ∧
    Wired 53 13 g53 d53_13 g13 gRep53_13 (-189) P (carryScore P) :=
  carry_53_13_wired

end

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
  let env ← getEnv
  let ker := env.checked.get
  -- Inventory the metaprogram separately from the mathematical roots.
  let some idx := env.header.moduleNames.findIdx? (· == `TwoLegAudit) |
    throwError "Missing TwoLegAudit"
  let helpers := env.header.moduleData[idx]!.constants
  let theorems := helpers.foldl
    (fun n c => if c matches .thmInfo _ then n + 1 else n) (0 : Nat)
  unless helpers.size == 22 && theorems == 0 do
    throwError "Unexpected TwoLegAudit inventory: {helpers.size} constants, {theorems} theorems"
  logInfo m!"TwoLegAudit inventory: {helpers.size} constants, {theorems} theorems"
  for n in extTheorems do
    unless ker.find? n matches some (.thmInfo _) do
      throwError "Missing extension theorem {n}"
  logInfo m!"PASS {extTheorems.size} referee extension theorems present"
  TwoLegAudit.check
    (((TwoLegAudit.expected ++ TwoLegAudit.bridges).push `BridgeClient).push
      `ShtarkiTwoLegExtensions)
