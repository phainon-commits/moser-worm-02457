import DetailedLeaf
open WormInterface.Frozen CheckedWorm.Leaves
namespace ClosedNumerics.CheckedBlock02
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def cases : Array Packet := decode (include_str "payload/part002.json")
theorem accepted : cases.size = 768 ∧ batch 1536 cases = true := by native_decide
#print axioms accepted
end ClosedNumerics.CheckedBlock02
