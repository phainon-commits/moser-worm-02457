
import CandidateLocalWorld
import CandidateTerminalClassification

noncomputable section

namespace MoserWorm.UpperBound.CandidateContact

open Certificate RefinedUpper RefinedUpper.Terminal

/-- Selected local box and true visited order are enough for the terminal
checker on the real witness already constructed by the contact geometry. -/
theorem classified_world (l : Leaf) (T : LabelTables) (L : GeometricWorld candidate T)
    (hkr : T.kR = l.right.length) (hkl : T.kL = l.left.length)
    (hpLo : l.pLo ≤ L.model.p) (hpHi : L.model.p ≤ l.pHi)
    (hqLo : l.qLo ≤ L.model.q) (hqHi : L.model.q ≤ l.qHi)
    (horders : ∀ ab ∈ l.orders,
      ab.1 < T.nLab ∧ ab.2 < T.nLab ∧ L.model.rank ab.1 ≤ L.model.rank ab.2) :
    ClassifiedBySets l (fun k => L.model.rank k.val) L.witness.path.edges :=
  classifiedBySets_of_contactPrefixes l T L.model.p L.model.q L.model.rank
    L.witness.path.edges hkr hkl L.model.p_le L.model.q_le hpLo hpHi hqLo hqHi
    L.anchor_order L.right_split_nat L.left_split_nat horders L.model.prefixes

#print axioms classified_world
end MoserWorm.UpperBound.CandidateContact

