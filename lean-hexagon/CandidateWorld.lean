
import CandidateShape
import MoserWorm.UpperBound.ContactOrder

noncomputable section
open Set

namespace MoserWorm.UpperBound.CandidateContact
open Certificate

/-- The split, orders and support contacts all refer to the same path. -/
structure GeometricWorld (K : Set Plane) (T : LabelTables) where
  witness : NormalizedWitness K
  model : ContactModel T (convexHull ℝ witness.vertices)
    (natExt witness.path.vertex) witness.path.edges
  rank_eq : model.rank = witness.contactRankNat T
  rightSplit : ∀ i : Fin T.kR, i.val < model.p ↔
    witness.boundaryRank T (floorPlus T.kR T.kL) ≤
      witness.boundaryRank T (rightIndex T.kL i)
  leftSplit : ∀ j : Fin T.kL, j.val < model.q ↔
    witness.boundaryRank T (floorMinus T.kR T.kL) <
      witness.boundaryRank T (leftIndex T.kR j)

theorem geometric_world_same_witness {K : Set Plane} (W : NormalizedWitness K)
    (T : LabelTables) (hT : labelsOK T = true) : ∃ G : GeometricWorld K T, G.witness = W := by
  obtain ⟨p, q, hp, hq, hR, hL, hc⟩ := W.certificate_contacts T hT
  have hprefix : ContactPrefixes T p q (W.contactRankNat T) W.path.edges :=
    LabelTables.CompletionProperty.contactPrefixes hp (W.contactRankNat_coe T)
      (hc p p q q le_rfl le_rfl hp le_rfl le_rfl) W.path.edges
  refine ⟨{
    witness := W
    model := {
      rank := W.contactRankNat T
      p := p
      q := q
      rank_le := W.contactRankNat_le T
      contacts := W.certificate_contactData T
      floor_order := ?_
      p_le := hp
      q_le := hq
      prefixes := hprefix
    }
    rank_eq := rfl
    rightSplit := hR
    leftSplit := hL
  }, rfl⟩
  have h0 : 0 < T.nLab := by unfold LabelTables.nLab; omega
  have h1 : 1 < T.nLab := by unfold LabelTables.nLab; omega
  rw [W.contact_natExt T ⟨0, h0⟩, W.contact_natExt T ⟨1, h1⟩]
  change (W.polygon.vertex (W.contactVertex T ⟨0, h0⟩)).re ≤
    (W.polygon.vertex (W.contactVertex T ⟨1, h1⟩)).re
  rw [W.contactVertex_minus, W.contactVertex_plus, W.polygon.base_zero]
  exact W.polygon.tip_re.le

theorem geometric_world_of_witness {K : Set Plane} (W : NormalizedWitness K)
    (T : LabelTables) (hT : labelsOK T = true) : Nonempty (GeometricWorld K T) := by
  obtain ⟨G, _⟩ := geometric_world_same_witness W T hT
  exact ⟨G⟩

#print axioms geometric_world_of_witness

end MoserWorm.UpperBound.CandidateContact
