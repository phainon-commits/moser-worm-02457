import SealReplayCompact
import SealLayoutNormals
namespace UpperSealData

def primitives : Array Primitive := Compact.primitives

theorem compactLayouts_checked :
    (List.range Compact.layouts.size).all
      (fun i => decide (layoutNormals i = Compact.layoutNormals i)) = true := by
  native_decide

theorem compactLayouts_match (i : Nat) (hi : i < Compact.layouts.size) :
    layoutNormals i = Compact.layoutNormals i :=
  of_decide_eq_true ((List.all_eq_true.mp compactLayouts_checked) i (List.mem_range.mpr hi))

theorem primitives_checked :
    primitives.all (fun p => exactRowCheck (layoutNormals p.table) p) = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have ok : Compact.primitiveValid primitives[i] = true :=
    (Array.all_eq_true.mp Compact.primitives_verified) i hi
  unfold Compact.primitiveValid at ok
  obtain ⟨hb, hc⟩ := Bool.and_eq_true_iff.mp ok
  rw [compactLayouts_match _ (of_decide_eq_true hb)]
  exact hc

#print axioms compactLayouts_checked
#print axioms primitives_checked
end UpperSealData
