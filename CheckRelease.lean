import ShtarkiTwoLegMaster
import TwoLegAudit

set_option maxHeartbeats 0 in
run_cmd do
  TwoLegAudit.check (TwoLegAudit.expected ++ TwoLegAudit.bridges)
  TwoLegAudit.checkWiring (TwoLegAudit.expected.pop ++ TwoLegAudit.bridges)
