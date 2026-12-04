import SealNodeCorner
import SealPoseData

namespace UpperSeal
open MoserWorm MoserWorm.UpperBound MoserWorm.UpperBound.Certificate UpperSealData UpperSealRoute.Data
noncomputable section

private theorem allMatrices : matrices.all isOrtho = true := by native_decide
private theorem allPointers : nodePose.all (· < matrices.size) = true := by native_decide
private theorem arraySizes : nodePolicy.size = nodePose.size := by native_decide

attribute [local irreducible] matrices nodePose nodePolicy

theorem lookupPose_ortho (i : Nat) (hi : i < nodePolicy.size) : isOrtho (lookupPose i) = true := by
  have hpos : i < nodePose.size := arraySizes ▸ hi
  have hidx : nodePose[i]! < matrices.size := by
    rw [getElem!_pos nodePose i hpos]
    exact of_decide_eq_true (Array.all_eq_true.mp allPointers i hpos)
  change isOrtho (matrices[nodePose[i]!]!) = true
  rw [getElem!_pos matrices _ hidx]
  exact Array.all_eq_true.mp allMatrices _ hidx

def nodeCorner (i : Nat) (hi : i < nodePolicy.size) : Corner P4 :=
  mkCornerAt i hi (matrixIsometry (lookupPose i) (lookupPose_ortho i hi))

#print axioms nodeCorner
end
end UpperSeal
