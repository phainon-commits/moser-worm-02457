import SealReplayCompact

namespace UpperSealData

def primitives : Array Primitive := Compact.primitives

/-- The routed physical table is compared with this decoded table by layouts_match. -/
abbrev layoutNormals := Compact.layoutNormals

theorem primitives_checked :
    primitives.all (fun p => exactRowCheck (layoutNormals p.table) p) = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have h : Compact.primitiveValid primitives[i] = true :=
    (Array.all_eq_true.mp Compact.primitives_verified) i hi
  exact (Bool.and_eq_true_iff.mp h).2

#print axioms primitives_checked
end UpperSealData
