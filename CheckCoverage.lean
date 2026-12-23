import BridgeClient
import ShtarkiTwoLegExtensions
import TwoLegAudit

/-! Keep the client audit rooted in the original 688 declarations. Trace all four
    proof bodies separately. CheckExtensions audits the full extension closure. -/
open Lean Elab Command
namespace MarkXI.Regression

def results : Array Name := #[
  `ShtarkiBiPrimeBigWitt.commute,
  `ShtarkiBiPrimeBigWitt.fp_formula,
  `ShtarkiBiPrimeBigWitt.fq_formula,
  `ShtarkiBiPrimeBigWitt.ghost_spec,
  `ShtarkiBiPrimeBigWitt.bridge,
  `ShtarkiBiPrimeBigWitt.tensor_zero,
  `ShtarkiBiPrimeBigWitt.orthogonal,
  `ShtarkiBiPrimeBigWitt.jacobian,
  `ShtarkiBiPrimeBigWitt.jacobian_fibers,
  `ShtarkiBiPrimeBigWitt.wieferich_1093,
  `ShtarkiCrossLegWittWronskian.ghosts,
  `ShtarkiCrossLegWittWronskian.D_invariant,
  `ShtarkiCrossLegWittWronskian.D_power,
  `ShtarkiCrossLegWittWronskian.D_power_other,
  `ShtarkiCrossLegWittWronskian.blind_D,
  `ShtarkiCrossLegWittWronskian.blind_E,
  `ShtarkiCrossLegWittWronskian.blind_other,
  `ShtarkiCrossLegWittWronskian.cross_power,
  `ShtarkiCrossLegWittWronskian.cross_other,
  `ShtarkiCrossLegWittWronskian.lift_certificate,
  `ShtarkiTwoLegContinuousBundle.product_bound,
  `ShtarkiTwoLegContinuousBundle.half_drop_wall,
  `ShtarkiTwoLegContinuousBundle.slope_basis,
  `ShtarkiTwoLegContinuousBundle.slope_wall,
  `ShtarkiTwoLegContinuousBundle.integer_wall,
  `ShtarkiTwoLegContinuousBundle.irrational_ratio,
  `ShtarkiTwoLegContinuousBundle.cocycle,
  `ShtarkiTwoLegContinuousBundle.normalized,
  `ShtarkiTwoLegContinuousBundle.unique_normalized,
  `ShtarkiTwoLegContinuousBundle.descending_ranks,
  `ShtarkiTwoLegContinuousBundle.dyadic,
  `ShtarkiArtinReciprocityOrientation.primary_associate,
  `ShtarkiArtinReciprocityOrientation.primary_star,
  `ShtarkiArtinReciprocityOrientation.split_maps,
  `ShtarkiArtinReciprocityOrientation.wall14,
  `ShtarkiArtinReciprocityOrientation.norm_blind,
  `ShtarkiArtinReciprocityOrientation.frobenius_on_sqrt,
  `ShtarkiArtinReciprocityOrientation.mirror_swap,
  `ShtarkiArtinReciprocityOrientation.strict_swap,
  `ShtarkiArtinReciprocityOrientation.quadratic,
  `ShtarkiArtinReciprocityOrientation.consistent,
  `ShtarkiArtinReciprocityOrientation.unique_depth,
  `ShtarkiArtinReciprocityOrientation.depth_5_29,
  `ShtarkiArtinReciprocityOrientation.depth_return,
  `ShtarkiArtinReciprocityOrientation.success_formula,
  `ShtarkiArtinReciprocityOrientation.depth_model,
  `ShtarkiTwoLegMaster.Frame.exact_mirror_gap,
  `ShtarkiTwoLegMaster.Bridge.ring_realization,
  `ShtarkiTwoLegMaster.Bridge.source_actual,
  `ShtarkiTwoLegMaster.Bridge.build_readout,
  `ShtarkiTwoLegMaster.Bridge.measure,
  `ShtarkiTwoLegMaster.Bridge.power_bridge,
  `ShtarkiTwoLegMaster.Bridge.depth_bridge,
  `ShtarkiTwoLegMaster.Bridge.carry_bridge,
  `ShtarkiTwoLegMaster.Bridge.quadratic_bridge,
  `ShtarkiTwoLegMaster.Bridge.CarryExample.split,
  `ShtarkiTwoLegMaster.Bridge.CarryExample.wired,
  `ShtarkiTwoLegMaster.Bridge.CarryExample.measured_gap,
  `ShtarkiTwoLegMaster.Bridge.QuadraticExample.wired,
  `ShtarkiTwoLegMaster.Bridge.DepthExample.tied,
  `ShtarkiTwoLegMaster.Bridge.DepthExample.wired,
  `ShtarkiTwoLegMaster.Bridge.use_supplied_data]

def common : Array Name := #[
  `ShtarkiBiPrimeBigWitt.bridge,
  `ShtarkiCrossLegWittWronskian.lift_certificate,
  `ShtarkiCrossLegWittWronskian.D_power,
  `ShtarkiCrossLegWittWronskian.cross_power,
  `ShtarkiTwoLegContinuousBundle.normalized,
  `ShtarkiArtinReciprocityOrientation.split_maps,
  `ShtarkiTwoLegMaster.Bridge.ring_realization,
  `ShtarkiTwoLegMaster.Bridge.source_actual,
  `ShtarkiTwoLegMaster.Bridge.measure,
  `ShtarkiTwoLegMaster.Frame.exact_mirror_gap]

def traceProof (root : Name) (required : Array Name) : CommandElabM Unit := do
  let ker := (← getEnv).checked.get
  let some (.thmInfo info) := ker.find? root | throwError "No theorem {root}"
  let mut stack := info.value.getUsedConstants.toList
  let mut seen : NameSet := {}
  while let n :: rest := stack do
    stack := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some c := ker.find? n | throwError "Missing constant {n}"
    for child in c.getUsedConstantsAsSet do
      unless seen.contains child do stack := child :: stack
  for n in required do
    unless ker.find? n matches some (.thmInfo _) do throwError "Expected theorem {n}"
    unless seen.contains n do throwError "{root} does not reach {n}"
  logInfo m!"PASS {root} reaches all {required.size} named results"

set_option maxHeartbeats 0 in
run_cmd do
  let ker := (← getEnv).checked.get
  for n in results do
    unless ker.find? n matches some (.thmInfo _) do throwError "Missing result {n}"
  logInfo m!"PASS {results.size} public theorems present"
  TwoLegAudit.check ((TwoLegAudit.expected ++ TwoLegAudit.bridges).push `BridgeClient)
  traceProof `ShtarkiTwoLegMaster.Bridge.CarryExample.wired
    (common.push `ShtarkiTwoLegMaster.Bridge.carry_bridge)
  traceProof `ShtarkiTwoLegMaster.Bridge.QuadraticExample.wired
    (common ++ #[`ShtarkiTwoLegMaster.Bridge.quadratic_bridge, `ShtarkiArtinReciprocityOrientation.quadratic])
  traceProof `ShtarkiTwoLegMaster.Bridge.DepthExample.wired
    (common ++ #[`ShtarkiTwoLegMaster.Bridge.depth_bridge, `ShtarkiArtinReciprocityOrientation.depth_5_29])
  traceProof `ShtarkiTwoLegExtensions.carry_53_13_wired
    (common ++ #[`ShtarkiTwoLegExtensions.power_tied_carry_bridge,
      `ShtarkiTwoLegMaster.Bridge.build_readout, `ShtarkiTwoLegMaster.Bridge.carry_separates,
      `ShtarkiTwoLegMaster.Bridge.assemble, `ShtarkiTwoLegMaster.Bridge.identify,
      `ShtarkiTwoLegMaster.Frame.profile])

end MarkXI.Regression
