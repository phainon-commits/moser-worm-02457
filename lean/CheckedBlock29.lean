import DetailedLeaf
open WormInterface.Frozen CheckedWorm.Leaves
namespace ClosedNumerics.CheckedBlock29
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def cases : Array Packet := decode (include_str "payload/part029.json")
theorem accepted : cases.size = 246 ∧ batch 22272 cases = true := by native_decide
#print axioms accepted
end ClosedNumerics.CheckedBlock29
