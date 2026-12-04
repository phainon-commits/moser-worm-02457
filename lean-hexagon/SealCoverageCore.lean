import SealP6Long
import SealCorner

namespace UpperSeal
open Set MoserWorm
open MoserWorm.UpperBound.Certificate MoserWorm.UpperBound.CandidateContact

theorem p6_covers_variation_of_short (T : LabelTables) (hT : labelsOK T = true)
    (noShortWitness : ∀ W : GeometricWorld P6 T, False)
    {γ : ℝ → Plane} (hlen : eVariationOn γ I01 ≤ 1) : Covers P6 γ := by
  by_cases hchord : 499/500 ≤ dist (γ 0) (γ 1)
  · exact p6_covers_long_chord γ hlen hchord
  · by_contra hmiss
    obtain ⟨W⟩ := short_world p6_compact p6_convex p6_contains_unit_segment T hT hlen hmiss
    exact noShortWitness W

#print axioms p6_covers_variation_of_short
end UpperSeal
