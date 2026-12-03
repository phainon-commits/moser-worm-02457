import RecipeRoutingJoin
import CandidateGlobalNormalsFast

namespace WormRecipes
open MoserWorm.UpperBound MoserWorm.UpperBound.Certificate
open WormInterface.Frozen
set_option maxHeartbeats 0

def sameGlobalLabels : Bool :=
  globalLabels.kR == CandidateContact.globalNormals.kR &&
  globalLabels.kL == CandidateContact.globalNormals.kL &&
  globalLabels.right == CandidateContact.globalNormals.right &&
  globalLabels.left == CandidateContact.globalNormals.left

theorem globalLabelsCertified : sameGlobalLabels = true := by native_decide

theorem frozenGlobalNormal (i : Nat) :
    globalLabels.normalOf i = CandidateContact.globalNormals.normalOf i := by
  have h := globalLabelsCertified
  simp only [sameGlobalLabels, Bool.and_eq_true] at h
  have hrank := eq_of_beq h.1.1.1
  have hr := eq_of_beq h.1.2
  have hl := eq_of_beq h.2
  unfold LabelTables.normalOf
  rw [hrank,hr,hl]

theorem frozenNormal {g i : Nat} (hg : g < 506) (hi : i < (normals g).size) :
    RefinedUpper.Terminal.tableNormal (normals g) i =
      CandidateContact.globalNormals.normalOf (config.label (byGeometry g).rt i) :=
  (frozenLocalNormal hg hi).trans (frozenGlobalNormal _)

#print axioms globalLabelsCertified
#print axioms frozenGlobalNormal
#print axioms frozenNormal
end WormRecipes
