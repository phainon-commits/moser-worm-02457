import SealRoutedCorner
import SealPrimitiveSemantics
import SealCombineAlgebra

open Set MoserWorm MoserWorm.UpperBound
open MoserWorm.UpperBound.Certificate UpperSealRoute.Data UpperSealData
namespace UpperSeal
noncomputable section

private theorem zero_node : 0 < nodePolicy.size := by native_decide

/-- All observed occurrence indices have their precommitted corner. The total
map uses the checked sentinel at 0 for out-of-range requests. -/
def routedCorner (i : Nat) : Corner P4 :=
  if hi : i < nodePolicy.size then nodeCorner i hi else nodeCorner 0 zero_node

def recipeMatrix (r : RayRecipe) : QMat :=
  ((r.colX.1,r.colY.1),(r.colX.2,r.colY.2))

theorem moveNormal_eq_mApply (r : RayRecipe) (q : UpperSealData.Point) :
    moveNormal r q = mApply (recipeMatrix r) q := by
  apply Prod.ext <;> simp [moveNormal, mApply, recipeMatrix, UpperSealData.add, UpperSealData.smul]
  <;> ring

theorem routedCorner_primitive_escape {C : Set Plane} {i : ℕ} (hi : i < nodePolicy.size)
    (r : RayRecipe) (hpose : lookupPose i = recipeMatrix r)
    (h : (routedCorner i).offset r.side < (routedCorner i).value C r.side) :
    (selectedOffset i r.side : ℝ) <
      ((rayMultiplier r.side).1 : ℝ) * support C (planeQ (moveNormal r normals[0]!)) +
      ((rayMultiplier r.side).2 : ℝ) * support C (planeQ (moveNormal r normals[1]!)) +
      support C (planeQ (moveNormal r normals[if r.side then 3 else 2]!)) := by
  have mov (q : Q2) :
      (routedCorner i).pose (planeQ q) = planeQ (moveNormal r q) := by
    simp only [routedCorner, dif_pos hi, nodeCorner, mkCornerAt]
    change matrixIsometry (lookupPose i) (lookupPose_ortho i hi) (qPlane q) =
      qPlane (moveNormal r q)
    rw [matrixIsometry_qPlane, hpose, moveNormal_eq_mApply]
  have h₀ : cornerNormal 0 = planeQ normals[0]! := rfl
  have h₁ : cornerNormal 1 = planeQ normals[1]! := rfl
  have h₂ : cornerNormal 2 = planeQ normals[2]! := rfl
  have h₃ : cornerNormal 3 = planeQ normals[3]! := rfl
  cases hs : r.side
  · have h' : (nodeOffsets i).1 <
        ((rayMultiplier false).1 : ℝ) * support C ((routedCorner i).pose (cornerNormal 0)) +
        ((rayMultiplier false).2 : ℝ) * support C ((routedCorner i).pose (cornerNormal 1)) +
        support C ((routedCorner i).pose (cornerNormal 2)) := by
      simpa only [hs, Corner.offset, Corner.value, routedCorner, dif_pos hi, nodeCorner, mkCornerAt,
        Bool.false_eq_true, if_false] using h
    simpa only [selectedOffset, hs, Bool.false_eq_true, if_false, h₀, h₁, h₂, mov] using h'
  · have h' : (nodeOffsets i).2 <
        ((rayMultiplier true).1 : ℝ) * support C ((routedCorner i).pose (cornerNormal 0)) +
        ((rayMultiplier true).2 : ℝ) * support C ((routedCorner i).pose (cornerNormal 1)) +
        support C ((routedCorner i).pose (cornerNormal 3)) := by
      simpa only [hs, Corner.offset, Corner.value, routedCorner, dif_pos hi, nodeCorner, mkCornerAt,
        if_true] using h
    simpa only [selectedOffset, hs, if_true, h₀, h₁, h₃, mov] using h'

#print axioms routedCorner_primitive_escape
end
end UpperSeal
