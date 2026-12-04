import SealSelectedClose
import SealCoverageCore

open Set MoserWorm
open UpperSealRoute.Data

namespace UpperSeal

/-- Every continuous rectifiable unit worm satisfies the variation hypothesis;
the formal statement also covers paths with bounded variation. -/
theorem p6_covers_variation {γ : ℝ → Plane} (hlen : eVariationOn γ I01 ≤ 1) :
    Covers P6 γ :=
  p6_covers_variation_of_short globalLabels global_labels_checked selected_world_impossible hlen

#print axioms p6_covers_variation
end UpperSeal

