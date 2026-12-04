import SealPrimitives
namespace UpperSealData

def packedRows : Array (LeafRecipe × Leaf) := Compact.rows

def packedLeaves : Array Leaf :=
  packedRows.map (fun (r,l) => packedLeaf primitives r l)

theorem packedRows_checked :
    packedRows.all (fun (r,l) => leafRecipeCheck primitives r l) = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  exact Compact.packedRow_checked i hi

theorem packedRow_checked (i : Nat) (hi : i < packedRows.size) :
    leafRecipeCheck primitives packedRows[i].1 packedRows[i].2 = true :=
  (Array.all_eq_true.mp packedRows_checked) i hi

theorem packedTerminal_checked (i : Nat) (hi : i < packedRows.size) :
    RefinedUpper.check (terminal (packedLeaf primitives packedRows[i].1 packedRows[i].2)) = true :=
  (checkedLeafRecipe (packedRow_checked i hi)).2.2

#print axioms packedRows_checked
#print axioms packedTerminal_checked
end UpperSealData
