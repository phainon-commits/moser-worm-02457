import SealQuadTemplates
import SealCorner
import SealPrimitiveChecks

namespace UpperSeal
open MoserWorm MoserWorm.UpperBound Set UpperSealData
noncomputable section

private theorem ray_props (s : Bool) : 0 < (rayMultiplier s).1 ∧ 0 < (rayMultiplier s).2 ∧
    add (add (smul (rayMultiplier s).1 normals[0]!) (smul (rayMultiplier s).2 normals[1]!))
      normals[if s then 3 else 2]! = (0,0) := by
  apply of_decide_eq_true
  cases s
  · exact ray_guards_checked.1
  · exact ray_guards_checked.2

private theorem balance_r (s : Bool) :
    ((rayMultiplier s).1:ℝ) • cornerNormal 0 + ((rayMultiplier s).2:ℝ) • cornerNormal 1 +
       cornerNormal (if s then 3 else 2) = 0 := by
  let lift (p : Point) : Plane := ⟨p.1,p.2⟩
  have plus (a b : Point) : lift (add a b) = lift a + lift b := by
    apply Complex.ext <;> simp [lift,add]
  have scale (a : ℚ) (v : Point) : lift (smul a v) = (a:ℝ) • lift v := by
    apply Complex.ext <;> simp [lift,smul,Complex.smul_re,Complex.smul_im]
  have h := congrArg lift (ray_props s).2.2
  rw [plus,plus,scale,scale] at h
  have hz : lift (0,0) = 0 := by apply Complex.ext <;> simp [lift]
  rw [hz] at h
  cases s <;> exact h

def mkCornerAt (i : Nat) (hi : i < nodePolicy.size) (pose : Plane ≃ₗᵢ[ℝ] Plane) : Corner P4 where
  n := cornerNormal
  a₀ := (rayMultiplier false).1
  a₁ := (rayMultiplier false).2
  b₀ := (rayMultiplier true).1
  b₁ := (rayMultiplier true).2
  ha₀ := by exact_mod_cast (ray_props false).1
  ha₁ := by exact_mod_cast (ray_props false).2.1
  hb₀ := by exact_mod_cast (ray_props true).1
  hb₁ := by exact_mod_cast (ray_props true).2.1
  det_ne := by
    change ((innerQ 0).1:ℝ)*((innerQ 1).2:ℝ)-((innerQ 0).2:ℝ)*((innerQ 1).1:ℝ) ≠ 0
    have h : (innerQ 0).1*(innerQ 1).2-(innerQ 0).2*(innerQ 1).1 ≠ 0 := by native_decide
    exact_mod_cast h
  balanceA := balance_r false
  balanceB := balance_r true
  offsetA := (nodeOffsets i).1
  offsetB := (nodeOffsets i).2
  contained := node_template_contained i hi
  pose := pose

#print axioms mkCornerAt
end
end UpperSeal
