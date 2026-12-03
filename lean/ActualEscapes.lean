import DetailedLeaf
import WitnessRoute
import RecipeFrozenJoin
import RecipeBankAccess
import ActualSelected

namespace CheckedWorm

open MoserWorm MoserWorm.UpperBound MoserWorm.UpperBound.Certificate
open MoserWorm.UpperBound.CandidateContact
open WormInterface WormInterface.Frozen WormRecipes
open RefinedUpper RefinedUpper.Terminal

noncomputable section

/-- Every escape recipe in the actual selected terminal is justified by that
terminal's actual ray guard on the actual normalized contact hull. -/
theorem actualEscapes (W : Actual) (m : Meta) (sel : Selected W m) (p : Leaves.Packet)
    (valid : Leaves.Valid (encounter W).terminal p m)
    (rt : (byGeometry m.geometry).rt = (encounter W).table) :
    ∀ j : Fin (Leaves.rows p).length,
      RecipeEscapes (Leaves.recAt (Leaves.useAt p j).1) (convexHull ℝ W.witness.vertices) := by
  intro j
  let u := Leaves.useAt p j
  have compat := valid.ids u (Leaves.mem_use p j)
  simp only [Leaves.compatible, Bool.and_eq_true] at compat
  have hi : u.1 < 8715 := of_decide_eq_true compat.1.1.1
  obtain ⟨a, b, ha, hb, tags⟩ := recipeKeyExists hi
  have haAt : Leaves.aAt u.1 = a := by simp [Leaves.aAt, ha]
  have hkAt : Leaves.kAt u.1 = b := by simp [Leaves.kAt, hb]
  have hg : a.g = m.geometry := by
    simpa only [haAt] using (eq_of_beq compat.1.1.2 : (Leaves.aAt u.1).g = m.geometry)
  change RecipeEscapes (Leaves.recAt u.1) _
  unfold Leaves.recAt
  rw [haAt, hkAt]
  rcases tags with htag | htag | htag
  · simp [recipeOf, htag, RecipeEscapes]
  · simp [recipeOf, htag, RecipeEscapes]
  · have hm : (b.i, Leaves.rayId b) ∈ m.rays := by
      simpa [hkAt, Leaves.used, htag] using compat.2
    obtain ⟨hid, hpose⟩ := frozenEscapePose hi ha hb htag
    have hselectedPose : config.pose (encounter W).table b.i = b.pid := by
      simpa only [hg, rt] using hpose
    have strict := sel.rays b.i (Leaves.rayId b) hm
    change (candidateOffset (selectedRay (Leaves.rayId b)) : ℝ) <
      candidateRayValue (convexHull ℝ W.witness.vertices)
        (PhysicalPoses.matrix (config.pose (encounter W).table b.i))
        (selectedRay (Leaves.rayId b)) at strict
    rw [hselectedPose] at strict
    have actual := escapeFor_of_normalized_witness W.witness
      (PhysicalPoses.matrix b.pid) (Leaves.rayId b) strict
    simpa [recipeOf, htag, RecipeEscapes, physicalPose, Pose.ofMatrix, Leaves.rayId,
      frozenMatrix hid] using actual

#print axioms actualEscapes

end
end CheckedWorm

