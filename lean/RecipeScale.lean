import Recipe

namespace RefinedUpper.Terminal

def intScale (c : Int) (v : Vec) : Vec := (c*v.1,c*v.2)

def rescaleRow (raw : SparseProjectionRow) (c : Int) (w : Nat) : SparseProjectionRow :=
  ⟨w, raw.escape, raw.terms.map (fun (k,v) => (k,intScale c v))⟩

private theorem scales_fold (terms : List (Nat × Vec)) (c : Int) (k : Nat) (a : Vec) :
    (terms.map (fun (i,v) => (i,intScale c v))).foldl
      (fun acc (i,v) => if i == k then add acc v else acc) (intScale c a) =
    intScale c (terms.foldl (fun acc (i,v) => if i == k then add acc v else acc) a) := by
  induction terms generalizing a with
  | nil => rfl
  | cons term terms ih =>
    rcases term with ⟨i,v⟩
    rw [List.map_cons, List.foldl_cons, List.foldl_cons]
    by_cases h : (i == k) = true
    · simp only [h, if_true]
      rw [show add (intScale c a) (intScale c v) = intScale c (add a v) by
        simp [intScale,add,Int.mul_add]]
      exact ih _
    · have hn : (i == k) = false := Bool.eq_false_iff.mpr h
      simp only [hn, Bool.false_eq_true, if_false]
      exact ih _

theorem sparseEntry_rescale (raw : SparseProjectionRow) (c : Int) (w k : Nat) :
    sparseEntry (rescaleRow raw c w) k = intScale c (sparseEntry raw k) := by
  simpa [sparseEntry, rescaleRow, intScale] using scales_fold raw.terms c k (0,0)

/-- A row can be checked once at its own denominator. The result applies to
every terminal using the same table and rescaling the row to a common denominator. -/
theorem checkRecipe_rescale (rawLeaf leaf : Leaf) (ns : Array QVec) (raw : SparseProjectionRow)
    (recipe : RowRecipe) (c : Int) (w : Nat)
    (hl : (forceList leaf).length = (forceList rawLeaf).length)
    (hd : leaf.offsetDen = rawLeaf.offsetDen)
    (hc : leaf.forceFactor = c * rawLeaf.forceFactor)
    (old : checkRecipe rawLeaf ns raw recipe = true) :
    checkRecipe leaf ns (rescaleRow raw c w) recipe = true := by
  simp only [checkRecipe, Bool.and_eq_true] at *
  refine ⟨⟨⟨by rw [hd]; exact old.1.1.1, old.1.1.2⟩, ?_⟩, ?_⟩
  · have he : validRecipe leaf ns recipe = validRecipe rawLeaf ns recipe := by
      cases recipe <;> simp [validRecipe, hl, expansionQ]
    rw [he]; exact old.1.2
  · apply List.all_eq_true.mpr
    intro k hk
    rw [hl] at hk
    have h := eq_of_beq (List.all_eq_true.mp old.2 _ hk)
    have hk1 : qint (intScale c (sparseEntry raw k)) = qscale c (qint (sparseEntry raw k)) := by
      simp [intScale, qint, qscale]
    have hk2 : recipeTerms leaf ns recipe k = qscale c (recipeTerms rawLeaf ns recipe k) := by
      simp [recipeTerms, qscale, hc, mul_assoc]
    simp only [sparseEntry_rescale, hk1, hk2, h, beq_self_eq_true]

#print axioms checkRecipe_rescale

end RefinedUpper.Terminal


