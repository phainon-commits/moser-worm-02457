import RecipeBank

namespace WormRecipes
open RefinedUpper RefinedUpper.Terminal

theorem recipeFromBank {i : Nat} {a : BankRow} {k : RecipeKey}
    (hi : i < 8715) (ha : bank[i]? = some a) (hk : keys[i]? = some k) :
    checkRecipe (rawLeaf a) (normals a.g) (rawRow a (recipeOf a k)) (recipeOf a k) = true := by
  simpa [recipeCheckAt,bankCase,recipeAt,ha,hk] using recipeAtChecked hi

@[simp] theorem rawFactor (a : BankRow) :
    (rawLeaf a).forceFactor = (a.d : Int) := rfl

@[simp] theorem rawOffset (a : BankRow) :
    (rawLeaf a).offsetDen = offsetDenom := rfl

theorem rawLabels {a : BankRow}
    (h : 3+(byGeometry a.g).r ≤ (normals a.g).size) :
    (forceList (rawLeaf a)).length = (normals a.g).size := by
  simp [forceList,rawLeaf]
  omega

def hasRecipeKey (i : Nat) : Bool :=
  match bank[i]?,keys[i]? with
  | some _,some b => b.tag == 0 || b.tag == 1 || b.tag == 2
  | _,_ => false

theorem allRecipeKeysPresent : (List.range 8715).all hasRecipeKey = true := by native_decide

theorem recipeKeyExists {i : Nat} (hi : i < 8715) :
    ∃ a b, bank[i]? = some a ∧ keys[i]? = some b ∧ (b.tag = 0 ∨ b.tag = 1 ∨ b.tag = 2) := by
  have h := List.all_eq_true.mp allRecipeKeysPresent i (List.mem_range.mpr hi)
  cases ha : bank[i]? with
  | none => simp [hasRecipeKey, ha] at h
  | some a =>
    cases hb : keys[i]? with
    | none => simp [hasRecipeKey, ha, hb] at h
    | some b =>
      refine ⟨a,b,rfl,rfl,?_⟩
      simpa [hasRecipeKey, ha, hb, Bool.or_eq_true, or_assoc] using h

#print axioms allRecipeKeysPresent
#print axioms recipeKeyExists
#print axioms recipeFromBank
#print axioms rawLabels

end WormRecipes

