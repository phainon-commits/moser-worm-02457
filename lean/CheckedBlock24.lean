import DetailedLeaf
open WormInterface.Frozen CheckedWorm.Leaves
namespace ClosedNumerics.CheckedBlock24
set_option maxRecDepth 150000
set_option maxHeartbeats 0
def cases : Array Packet := decode (include_str "payload/part024.json")
theorem accepted : cases.size = 768 ∧ batch 18432 cases = true := by native_decide
#print axioms accepted
end ClosedNumerics.CheckedBlock24
