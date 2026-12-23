import Lean

/-! Read the compiled modules from a separate, ordinary (non-module) Lean importer.
The checks cover all declarations by module of origin, including private and
compiler-generated constants. No namespace is filtered out of the closure. -/

open Lean Elab Command

namespace TwoLegAudit

def expected : Array Name :=
  #[`ShtarkiBiPrimeBigWitt, `ShtarkiCrossLegWittWronskian,
    `ShtarkiTwoLegContinuousBundle, `ShtarkiArtinReciprocityOrientation,
    `ShtarkiTwoLegMaster]

def bridges : Array Name :=
  #[`ShtarkiBiPrimeBigWittBridge, `ShtarkiCrossLegWittWronskianBridge,
    `ShtarkiTwoLegContinuousBundleBridge, `ShtarkiArtinReciprocityOrientationBridge]

def draft : Array Name := bridges.push `ShtarkiTwoLegMaster

def endpoints : Array Name :=
  #[`ShtarkiTwoLegMaster.Bridge.CarryExample.wired,
    `ShtarkiTwoLegMaster.Bridge.QuadraticExample.wired]

def bridgeTheorems : Array Name :=
  #[`MarkXI.Witt.ghost_frobenius, `MarkXI.Witt.constant_exists, `MarkXI.Witt.product_witness,
    `MarkXI.Witt.component, `MarkXI.Cross.transport, `MarkXI.Cross.coefficient_change,
    `MarkXI.Cross.restricted, `MarkXI.Cross.of_derivation, `MarkXI.Bundle.Pair.left_degree,
    `MarkXI.Bundle.left_of_descending, `MarkXI.Bundle.left_of_ascending,
    `MarkXI.Orientation.primary_iff, `MarkXI.Orientation.root_spec, `MarkXI.Orientation.split_fermat,
    `MarkXI.Orientation.sign_separation,
    `ShtarkiTwoLegMaster.Bridge.frobenius_component, `ShtarkiTwoLegMaster.Bridge.specialize,
    `ShtarkiTwoLegMaster.Bridge.build_readout, `ShtarkiTwoLegMaster.Bridge.from_product,
    `ShtarkiTwoLegMaster.Bridge.from_derivation, `ShtarkiTwoLegMaster.Bridge.measure,
    `ShtarkiTwoLegMaster.Bridge.carry_bridge, `ShtarkiTwoLegMaster.Bridge.quadratic_bridge,
    `ShtarkiTwoLegMaster.Bridge.CarryExample.split, `ShtarkiTwoLegMaster.Bridge.CarryExample.measured_gap]

def required : Array Name :=
  #[`ShtarkiTwoLegMaster.completed_axes, `ShtarkiTwoLegMaster.Frame.profile,
    `ShtarkiTwoLegMaster.Frame.lift_invariance, `ShtarkiTwoLegMaster.Frame.exact_mirror_gap,
    `ShtarkiTwoLegMaster.twoLegMaster, `ShtarkiTwoLegMaster.unlabeled_master,
    `ShtarkiTwoLegMaster.quadratic_master, `ShtarkiTwoLegMaster.Quadratic5.quadratic_selection,
    `ShtarkiTwoLegMaster.carry_master, `ShtarkiTwoLegMaster.Frame.unique_balance,
    `ShtarkiTwoLegMaster.chosen_mirror, `ShtarkiTwoLegMaster.Carry269.first_blind,
    `ShtarkiTwoLegMaster.Carry269.matrices,
    `ShtarkiTwoLegMaster.Carry269.carry_refinement,
    `ShtarkiTwoLegMaster.Carry269.exact_mirror_gap]

private def allowed (n : Name) : Bool :=
  #[`propext, `Classical.choice, `Quot.sound].contains n

private def forbidden (n : Name) : Bool :=
  let key := n.toString.toLower
  #["sorryax", "ultrafilter", "algebraicclosure", "zorn"].any (key.contains ·)

/-- Run from a separate importer to include the last declaration in every module.
    The full check requires all five modules to be present and nonempty. -/
def check (modules : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let ker := env.checked.get
  let mut roots : Array Name := #[]
  for m in modules do
    let some idx := env.header.moduleNames.findIdx? (· == m) |
      throwError "Missing required module {m}. No release audit has passed."
    let data := env.header.moduleData[idx]!
    let nr := data.constants.size
    let nt := data.constants.foldl
      (fun acc c => if c matches .thmInfo _ then acc + 1 else acc) (0 : Nat)
    if nr == 0 || nt == 0 then throwError "Empty audit scope {m}"
    roots := roots ++ data.constNames
    logInfo m!"{m}: {nr} declarations, {nt} theorems"
  for n in required ++ bridgeTheorems ++ endpoints do
    unless roots.contains n do throwError "Missing theorem {n}"
    unless ker.find? n matches some (.thmInfo _) do throwError "Expected theorem {n}"
  -- Lean's axiom collection uses the imported module summaries. The second
  -- traversal also visits proof bodies, which can use non-axiom theorems.
  let mut parent : NameMap Name := {}
  for n in roots do
    parent := parent.insert n .anonymous
    for ax in ← collectAxioms n do
      unless allowed ax do throwError "Unapproved axiom {ax} from {n}"
  let mut queue := roots.toList
  let mut i := 0
  let mut axioms : NameSet := {}
  while let n :: rest := queue do
    queue := rest
    i := i + 1
    let some c := ker.find? n | throwError "Missing kernel declaration {n}"
    if forbidden n then
      let mut path := [n]
      let mut current := n
      while let some m := parent.find? current do
        if m.isAnonymous then break
        path := m :: path
        current := m
      throwError m!"Forbidden transitive use of {n} via {path}"
    if c matches .axiomInfo _ then
      unless allowed n do throwError "Unapproved reachable axiom {n}"
      axioms := axioms.insert n
    -- ConstantInfo visits types, values (including opaque proofs), constructors
    -- and recursion groups. Expr.foldConsts includes projections.
    for child in c.getUsedConstantsAsSet do
      unless parent.contains child do
        parent := parent.insert child n
        queue := child :: queue
  logInfo m!"PASS: {roots.size} roots, {i} reachable declarations; axioms {axioms.toList}"
  logInfo "sorryAx=0  Ultrafilter=0  AlgebraicClosure=0  zorn=0"

/-- Verify each endpoint independently. Traversal starts with the proof term
    and follows the kernel graph, including values, after elaboration. -/
def checkWiring (modules : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let ker := env.checked.get
  for root in endpoints do
    let some (.thmInfo info) := ker.find? root | throwError "Missing bridge endpoint {root}"
    let mut stack := info.value.getUsedConstants.toList
    let mut visited : NameSet := {}
    let mut found : NameSet := {}
    while let n :: rest := stack do
      stack := rest
      if visited.contains n then continue
      visited := visited.insert n
      let some c := ker.find? n | throwError "No kernel declaration for {n}"
      if let some idx := env.getModuleIdxFor? n then
        let m := env.header.moduleNames[idx.toNat]!
        if modules.contains m && (c matches .thmInfo _) then found := found.insert m
      for child in c.getUsedConstantsAsSet do
        unless visited.contains child do stack := child :: stack
    for m in modules do
      unless found.contains m do
        throwError "No theorem from {m} reached by proof of {root}"
    logInfo m!"WIRING PASS {root} reaches theorems from {found.toList}"

end TwoLegAudit
