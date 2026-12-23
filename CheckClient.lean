import BridgeClient
import TwoLegAudit

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let some (.thmInfo _) := (← getEnv).checked.get.find?
      `ShtarkiTwoLegMaster.Bridge.use_supplied_data |
    throwError "Missing upstream client theorem"
  TwoLegAudit.check (TwoLegAudit.draft.push `BridgeClient)
