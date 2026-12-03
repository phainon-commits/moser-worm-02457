
import CandidateWorld

noncomputable section
open Set

namespace MoserWorm.UpperBound.CandidateContact
open Certificate

/-- An anchor keeps its identity; two other labels share their contact
whenever their real normal directions agree. -/
theorem contactRankNat_congr {K : Set Plane} (W : NormalizedWitness K)
    (S T : LabelTables) (i j : ℕ) (hi : i < S.nLab) (hj : j < T.nLab)
    (h : (i = j ∧ i < 3) ∨
      (3 ≤ i ∧ 3 ≤ j ∧ qPlane (S.normalOf i) = qPlane (T.normalOf j))) :
    W.contactRankNat S i = W.contactRankNat T j := by
  unfold NormalizedWitness.contactRankNat
  rw [dif_pos hi, dif_pos hj]
  unfold NormalizedWitness.contactRank NormalizedWitness.contactVertex FloorPolygon.certificateContact
  rcases h with ⟨rfl, hsmall⟩ | ⟨hil, hjl, hn⟩
  · have hs : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hs with rfl | rfl | rfl <;> simp
  · simp only [show i ≠ 0 by omega, show i ≠ 1 by omega,
      show i ≠ 2 by omega, show j ≠ 0 by omega, show j ≠ 1 by omega,
      show j ≠ 2 by omega, if_false]
    exact congrArg (fun u : Plane => (Classical.choose (W.polygon.exists_support u)).val) hn

/-- A local table embeds its right and left directions in the merged table.
The validated local table itself supplies the intrinsic sorted order. -/
structure DirectionSubsequence (S T : LabelTables) where
  right : Fin S.kR → Fin T.kR
  left : Fin S.kL → Fin T.kL
  right_normal : ∀ i, S.rightNormal i = T.rightNormal (right i)
  left_normal : ∀ i, S.leftNormal i = T.leftNormal (left i)

theorem right_rank_of_subsequence {K : Set Plane} (W : NormalizedWitness K)
    {S T : LabelTables} (e : DirectionSubsequence S T) (i : Fin S.kR) :
    W.contactRankNat S (3 + i.val) = W.contactRankNat T (3 + (e.right i).val) := by
  have hs := i.isLt
  have ht := (e.right i).isLt
  apply contactRankNat_congr W _ _ _ _
  · unfold LabelTables.nLab
    omega
  · unfold LabelTables.nLab
    omega
  · exact Or.inr ⟨by omega, by omega, by simpa using e.right_normal i⟩

theorem left_rank_of_subsequence {K : Set Plane} (W : NormalizedWitness K)
    {S T : LabelTables} (e : DirectionSubsequence S T) (i : Fin S.kL) :
    W.contactRankNat S (3 + S.kR + i.val) =
      W.contactRankNat T (3 + T.kR + (e.left i).val) := by
  have hs := i.isLt
  have ht := (e.left i).isLt
  apply contactRankNat_congr W _ _ _ _
  · unfold LabelTables.nLab
    omega
  · unfold LabelTables.nLab
    omega
  · exact Or.inr ⟨by omega, by omega, by simpa using e.left_normal i⟩

theorem anchor_rank_of_tables {K : Set Plane} (W : NormalizedWitness K)
    (S T : LabelTables) (i : ℕ) (hi : i < 3) :
    W.contactRankNat S i = W.contactRankNat T i := by
  apply contactRankNat_congr W _ _ _ _
  · unfold LabelTables.nLab
    omega
  · unfold LabelTables.nLab
    omega
  · exact Or.inl ⟨rfl, hi⟩

private theorem boundary_anchor_minus {K : Set Plane} (W : NormalizedWitness K)
    (T : LabelTables) :
    W.boundaryRank T (floorMinus T.kR T.kL) = W.contactRankNat T 0 := by
  simp [NormalizedWitness.boundaryRank, ← NormalizedWitness.contactRankNat_coe]

private theorem boundary_anchor_plus {K : Set Plane} (W : NormalizedWitness K)
    (T : LabelTables) :
    W.boundaryRank T (floorPlus T.kR T.kL) = W.contactRankNat T 1 := by
  simp [NormalizedWitness.boundaryRank, ← NormalizedWitness.contactRankNat_coe]

private theorem boundary_right {K : Set Plane} (W : NormalizedWitness K)
    (T : LabelTables) (i : Fin T.kR) :
    W.boundaryRank T (rightIndex T.kL i) = W.contactRankNat T (3 + i.val) := by
  simp [NormalizedWitness.boundaryRank, ← NormalizedWitness.contactRankNat_coe]

private theorem boundary_left {K : Set Plane} (W : NormalizedWitness K)
    (T : LabelTables) (i : Fin T.kL) :
    W.boundaryRank T (leftIndex T.kR i) = W.contactRankNat T (3 + T.kR + i.val) := by
  simp [NormalizedWitness.boundaryRank, ← NormalizedWitness.contactRankNat_coe]

theorem GeometricWorld.anchor_order {K : Set Plane} {T : LabelTables}
    (G : GeometricWorld K T) : G.model.rank 0 ≤ G.model.rank 1 := by
  have h := (G.witness.boundaryRank_minus_lt_top T).trans
    (G.witness.boundaryRank_top_lt_plus T)
  rw [boundary_anchor_minus, boundary_anchor_plus] at h
  simpa only [G.rank_eq] using h.le

theorem GeometricWorld.right_split_nat {K : Set Plane} {T : LabelTables}
    (G : GeometricWorld K T) (i : ℕ) (hi : i < T.kR) :
    i < G.model.p ↔ G.model.rank 1 ≤ G.model.rank (3 + i) := by
  have h := G.rightSplit ⟨i, hi⟩
  rw [boundary_anchor_plus, boundary_right] at h
  simpa only [G.rank_eq] using h

theorem GeometricWorld.left_split_nat {K : Set Plane} {T : LabelTables}
    (G : GeometricWorld K T) (i : ℕ) (hi : i < T.kL) :
    i < G.model.q ↔ G.model.rank 0 < G.model.rank (3 + T.kR + i) := by
  have h := G.leftSplit ⟨i, hi⟩
  rw [boundary_anchor_minus, boundary_left] at h
  simpa only [G.rank_eq] using h

private theorem fin_lt_filter_card {n p : ℕ} (hp : p ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter (fun i => i.val < p)).card = p := by
  have hset : (Finset.univ : Finset (Fin n)).filter (fun i => i.val < p) =
      (Finset.univ : Finset (Fin p)).map (Fin.castLEEmb hp) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hi
      exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, rfl⟩
      exact j.isLt
  rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Count the local indices that occur strictly before the global split.
With one-based external labels this is exactly the number of labels ≤ p. -/
def projectedSplit {l g : ℕ} (embed : Fin l → Fin g) (p : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin l)).filter (fun i => (embed i).val < p)).card

private theorem projectedSplit_eq {l g p q : ℕ} (embed : Fin l → Fin g)
    (hq : q ≤ l) (h : ∀ i : Fin l, i.val < q ↔ (embed i).val < p) :
    projectedSplit embed p = q := by
  unfold projectedSplit
  have hset : (Finset.univ : Finset (Fin l)).filter (fun i => (embed i).val < p) =
      (Finset.univ : Finset (Fin l)).filter (fun i => i.val < q) := by
    ext i
    simp [← h i]
  rw [hset, fin_lt_filter_card hq]

/-- The same actual geometry induces both local split counts and genuine local
prefix classification, with all local labels tied to their global visits. -/
theorem local_world_with_projected_splits {K : Set Plane} {T S : LabelTables}
    (G : GeometricWorld K T) (e : DirectionSubsequence S T)
    (hS : labelsOK S = true) :
    ∃ L : GeometricWorld K S, L.witness = G.witness ∧
      L.model.p = projectedSplit e.right G.model.p ∧
      L.model.q = projectedSplit e.left G.model.q ∧
      (∀ i < 3, L.model.rank i = G.model.rank i) ∧
      (∀ i : Fin S.kR, L.model.rank (3 + i.val) = G.model.rank (3 + (e.right i).val)) ∧
      (∀ j : Fin S.kL, L.model.rank (3 + S.kR + j.val) =
        G.model.rank (3 + T.kR + (e.left j).val)) := by
  have existsSame : ∃ L : GeometricWorld K S, L.witness = G.witness := by
    exact geometric_world_same_witness G.witness S hS
  obtain ⟨L, hW⟩ := existsSame
  have ha (i : ℕ) (hi : i < 3) : L.model.rank i = G.model.rank i := by
    rw [L.rank_eq, G.rank_eq, hW]
    exact anchor_rank_of_tables _ _ _ _ hi
  have hr (i : Fin S.kR) :
      L.model.rank (3 + i.val) = G.model.rank (3 + (e.right i).val) := by
    rw [L.rank_eq, G.rank_eq, hW]
    exact right_rank_of_subsequence _ e i
  have hl (j : Fin S.kL) : L.model.rank (3 + S.kR + j.val) =
      G.model.rank (3 + T.kR + (e.left j).val) := by
    rw [L.rank_eq, G.rank_eq, hW]
    exact left_rank_of_subsequence _ e j
  refine ⟨L, hW, ?_, ?_, ha, hr, hl⟩
  · symm
    apply projectedSplit_eq e.right L.model.p_le
    intro i
    rw [L.rightSplit i, G.rightSplit (e.right i)]
    rw [boundary_anchor_plus, boundary_anchor_plus, boundary_right, boundary_right]
    rw [← L.rank_eq, ← G.rank_eq, ha 1 (by decide), hr i]
  · symm
    apply projectedSplit_eq e.left L.model.q_le
    intro j
    rw [L.leftSplit j, G.leftSplit (e.left j)]
    rw [boundary_anchor_minus, boundary_anchor_minus, boundary_left, boundary_left]
    rw [← L.rank_eq, ← G.rank_eq, ha 0 (by decide), hl j]

#print axioms contactRankNat_congr
#print axioms local_world_with_projected_splits

end MoserWorm.UpperBound.CandidateContact




