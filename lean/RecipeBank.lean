import RecipeDataChecked
import Recipe

namespace WormRecipes
open MoserWorm.UpperBound.Certificate
open RefinedUpper RefinedUpper.Terminal
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def physicalPose (id : Nat) : Pose :=
  ⟨(matrixAt id).1,(matrixAt id).2⟩

theorem physicalPose_direction (id : Nat) (v : Q2) :
    (physicalPose id).direction v = mApply (matrixAt id) v := rfl

def dense (n : Nat) (es : Array (List (Nat × Ratio))) : Array (Array ℚ) :=
  es.map (fun xs => ((List.range n).map (coeff xs)).toArray)

def recipeOf (a : BankRow) (k : RecipeKey) : RowRecipe :=
  if k.tag == 0 then .support k.i k.j
  else if k.tag == 1 then .anchor
  else .escape (physicalPose k.pid) (k.j == 1) (dense (normals a.g).size k.es)

def recipeAt (i : Nat) : Option RowRecipe := do
  let a ← bank[i]?
  let k ← keys[i]?
  return recipeOf a k

def rawLeaf (a : BankRow) : Leaf :=
  let n := (normals a.g).size
  let r := (byGeometry a.g).r
  ⟨0,0,0,0,(0,0),(0,0),(0,0),List.replicate r (0,0),
   List.replicate (n-3-r) (0,0),[],1,a.d,RefinedUpper.Terminal.offsetDenom⟩

def rawRow (a : BankRow) (rec : RowRecipe) : SparseProjectionRow :=
  ⟨1,recipeEscape rec,a.ts⟩

def bankCase (i : Nat) : Option (Leaf × Array Q2 × SparseProjectionRow × RowRecipe) := do
  let a ← bank[i]?
  let rec ← recipeAt i
  return (rawLeaf a,normals a.g,rawRow a rec,rec)

def recipeCheckAt (i : Nat) : Bool :=
  match bankCase i with
  | none => false
  | some (l,ns,row,rec) => checkRecipe l ns row rec

def matchWallAndRay : Bool :=
  (List.finRange 4).all (fun a => wallQ a.val == nLit a) &&
  (List.finRange 2).all (fun r =>
    (List.finRange 4).all (fun a => rayQ (r.val == 1) a.val == ray r a))

theorem wallAndRayCertified : matchWallAndRay = true := by decide +kernel
theorem recipeBankCertified : (List.range 8715).all recipeCheckAt = true := by native_decide

theorem recipeAtChecked {i : Nat} (hi : i < 8715) :
    recipeCheckAt i = true :=
  List.all_eq_true.mp recipeBankCertified i (List.mem_range.mpr hi)

theorem recipeAtSound {i : Nat} (hi : i < 8715) :
    ∃ l ns row rec, bankCase i = some (l,ns,row,rec) ∧ checkRecipe l ns row rec = true := by
  have h := recipeAtChecked hi
  unfold recipeCheckAt at h
  split at h
  · contradiction
  · rename_i l ns row rec hcase
    exact ⟨l,ns,row,rec,hcase,h⟩

#print axioms physicalPose_direction
#print axioms wallAndRayCertified
#print axioms recipeBankCertified
#print axioms recipeAtSound

end WormRecipes
