import DetailedLeaf
open WormInterface.Frozen CheckedWorm.Leaves
namespace ClosedNumerics.CheckedBlock26
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def cases : Array Packet := decode (include_str "payload/part026.json")
theorem accepted : cases.size = 768 ∧ batch 19968 cases = true := by native_decide
#print axioms accepted
end ClosedNumerics.CheckedBlock26
