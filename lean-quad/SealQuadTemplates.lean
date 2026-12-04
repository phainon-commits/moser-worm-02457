import UpperSealShape

namespace UpperSeal
open MoserWorm MoserWorm.UpperBound Set UpperSealData
noncomputable section

def innerQ (i : Fin 4) : Point := p4NormalQ i
def cornerNormal (i : Fin 4) : Plane := p4Normal i

/-- Every queried occurrence uses the same certified four-wall body. -/
theorem node_template_contained (i : Nat) (_hi : i < nodePolicy.size) :
    fourWalls (cornerNormal 0) (cornerNormal 1) (cornerNormal 2) (cornerNormal 3)
      ((nodeOffsets i).1:ℝ) ((nodeOffsets i).2:ℝ) ⊆ P4 := by
  rw [p4_eq_fourWalls]
  exact Subset.rfl

#print axioms node_template_contained
end
end UpperSeal
