import ActualRay
import CandidateShape

namespace RefinedUpper.Terminal

open MoserWorm MoserWorm.UpperBound MoserWorm.UpperBound.Certificate
open MoserWorm.UpperBound.CandidateContact

noncomputable section

theorem poseOffset_matches (b : Bool) :
    poseOffset b = (candidateOffset (selectedRay b) : ℝ) := by
  cases b <;> norm_num [poseOffset, selectedRay, candidateOffset, exitNum, offsetDenom,
    MoserWorm.UpperBound.CandidateContact.offsetA, MoserWorm.UpperBound.CandidateContact.offsetB]

/-- The exact strict ray value from the geometric routing guard provides an
escape witness at actual hull points. -/
theorem escapeFor_of_candidateRayValue {C : Set ℂ} (hC : IsCompact C) (hne : C.Nonempty)
    (M : QMat) (b : Bool)
    (strict : (candidateOffset (selectedRay b) : ℝ) < candidateRayValue C M (selectedRay b)) :
    EscapeFor (Pose.ofMatrix M) b C := by
  apply escapeFor_of_strict_support hC hne M b
  rw [poseOffset_matches]
  exact strict

#print axioms escapeFor_of_candidateRayValue


/-- A normalized selected witness supplies compactness and nonemptiness of its
actual hull from the existing geometric data. -/
theorem escapeFor_of_normalized_witness (W : NormalizedWitness candidate)
    (M : QMat) (b : Bool)
    (strict : (candidateOffset (selectedRay b) : ℝ) <
      candidateRayValue (convexHull ℝ W.vertices) M (selectedRay b)) :
    EscapeFor (Pose.ofMatrix M) b (convexHull ℝ W.vertices) := by
  have hne : (convexHull ℝ W.vertices).Nonempty :=
    ⟨W.path.vertex 0, subset_convexHull ℝ _ (W.path.range_eq.subset (Set.mem_range_self 0))⟩
  exact escapeFor_of_candidateRayValue (W.finite.isCompact_convexHull ℝ) hne M b strict

#print axioms escapeFor_of_normalized_witness

end
end RefinedUpper.Terminal

