import RecipeData
import MoserWorm.UpperBound.Certificate.Spec

namespace MoserWorm.UpperBound.CandidateContact
open Certificate

/-- Shared exact global table, independently exported from the accepted routes. -/
abbrev globalNormals : LabelTables := WormRecipes.globalLabels

theorem globalNormalsFastChecked : labelsOK globalNormals = true := by native_decide

#print axioms globalNormalsFastChecked
end MoserWorm.UpperBound.CandidateContact
