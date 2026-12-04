import SealQuadLong
import SealCorner

namespace UpperSeal
open Set MoserWorm
open MoserWorm.UpperBound.Certificate MoserWorm.UpperBound.CandidateContact

theorem p4_covers_variation_of_short (T : LabelTables) (hT : labelsOK T = true)
    (noShortWitness : ∀ _W : GeometricWorld P4 T, False)
    {γ : ℝ → Plane} (hlen : eVariationOn γ I01 ≤ 1) : Covers P4 γ := by
  by_cases hchord : 499/500 ≤ dist (γ 0) (γ 1)
  · exact p4_covers_long_chord γ hlen hchord
  · by_contra hmiss
    obtain ⟨W⟩ := short_world p4_compact p4_convex p4_contains_unit_segment T hT hlen hmiss
    exact noShortWitness W

#print axioms p4_covers_variation_of_short
end UpperSeal
