import Recipe
import TerminalLabels
import MoserWorm.UpperBound.Escape
import MoserWorm.UpperBound.Shape
import MoserWorm.UpperBound.Certificate.Spec

namespace RefinedUpper.Terminal

open MoserWorm MoserWorm.UpperBound MoserWorm.UpperBound.Certificate
open Finset

noncomputable section

attribute [local simp] Matrix.cons_val_zero Matrix.cons_val_one Matrix.cons_val_two
  Matrix.cons_val_three Matrix.head_cons Matrix.tail_cons

def Pose.ofMatrix (M : QMat) : Pose := ⟨M.1, M.2⟩

def selectedRay (b : Bool) : Fin 2 := if b then 1 else 0

theorem wallQ_matches (a : Fin 4) : wallQ a.val = nLit a := by
  fin_cases a <;> norm_num [wallQ, nLit, tLit, unitFromHalftan]

theorem rayQ_matches (b : Bool) (a : Fin 4) : rayQ b a.val = ray (selectedRay b) a := by
  cases b <;> fin_cases a <;> norm_num [rayQ, selectedRay, ray, rayA, rayB]

theorem direction_matches (M : QMat) (a : Fin 4) :
    qplane ((Pose.ofMatrix M).direction (wallQ a.val)) = qPlane (mApply M (nLit a)) := by
  rw [wallQ_matches]
  rfl

/-- The actual real support sum for the selected matrix and escape ray. -/
def matrixRaySupport (C : Set ℂ) (M : QMat) (b : Bool) : ℝ :=
  ∑ a : Fin 4, (ray (selectedRay b) a : ℝ) * support C (qPlane (mApply M (nLit a)))

/-- A selected strict support ray can be evaluated at one actual point of the
same compact set for each direction. This is the geometric row's witness. -/
theorem escapeFor_of_strict_support {C : Set ℂ} (hC : IsCompact C) (hne : C.Nonempty)
    (M : QMat) (b : Bool) (strict : poseOffset b < matrixRaySupport C M b) :
    EscapeFor (Pose.ofMatrix M) b C := by
  have hh (a : Fin 4) : ∃ point ∈ C,
      inner ℝ (qPlane (mApply M (nLit a))) point =
        support C (qPlane (mApply M (nLit a))) :=
    support_attained hC hne _
  choose point pmem peq using hh
  refine ⟨point,pmem,strict.trans_eq ?_⟩
  unfold matrixRaySupport
  apply sum_congr rfl
  intro a _
  rw [rayQ_matches, direction_matches, peq a]

/-- Final contradiction at the real path interface, without assuming any
external equality for prefix forces, objective, or the numeric radius. -/
theorem contradiction_of_checked_terminal {l : Leaf} {n : Nat}
    (accepted : check l = true) (rows : RowProjection l n)
    (rank : Label l → Nat) (v : Nat → ℂ) (m : Nat)
    (rank_le : ∀ k, rank k ≤ m) (shape : ClassifiedBySets l rank m)
    (length_le : (∑ j ∈ range m, dist (v j) (v (j+1))) ≤ 1)
    (rowsHold : RowsHold rows (fun i => v (rank i))) : False :=
  accepted_contradiction accepted rows rank v m rank_le
    (classified_of_sets accepted shape) length_le rowsHold

theorem contradiction_of_recipe_terminal {l : Leaf}
    (accepted : check l = true)
    (rows : List SparseProjectionRow) (projection : checkSparseProjection l rows = true)
    (ns : Array QVec) (recipes : Fin rows.length → RowRecipe)
    (checks : ∀ r, checkRecipe l ns rows[r.val] (recipes r) = true)
    (rank : Label l → Nat) (v : Nat → ℂ) (m : Nat)
    (rank_le : ∀ k, rank k ≤ m) (shape : ClassifiedBySets l rank m)
    (length_le : (∑ j ∈ range m, dist (v j) (v (j+1))) ≤ 1)
    (C : Set ℂ) (contacts : IsContact (geoNormal l ns) (fun k => v (rank k)) C)
    (contact_mem : ∀ k, v (rank k) ∈ C)
    (floor : (v (rank (floor0 l))).re ≤ (v (rank (floor1 l))).re)
    (escapes : ∀ r, RecipeEscapes (recipes r) C) : False :=
  contradiction_of_checked_terminal accepted (projectSparse l rows projection) rank v m
    rank_le shape length_le
    (checked_recipes_hold accepted rows projection ns recipes checks _ C contacts contact_mem floor escapes)

#print axioms escapeFor_of_strict_support
#print axioms contradiction_of_checked_terminal
#print axioms contradiction_of_recipe_terminal

end
end RefinedUpper.Terminal

