import CandidateWorld
import CandidateArc

open Set MoserWorm MoserWorm.UpperBound
open MoserWorm.UpperBound.Certificate MoserWorm.UpperBound.CandidateContact

namespace UpperSeal

noncomputable section

/-- The two offsets are attached to the placement occurrence before choosing its branch. -/
structure Corner (K : Set Plane) where
  n : Fin 4 → Plane
  a₀ : ℝ
  a₁ : ℝ
  b₀ : ℝ
  b₁ : ℝ
  ha₀ : 0 < a₀
  ha₁ : 0 < a₁
  hb₀ : 0 < b₀
  hb₁ : 0 < b₁
  det_ne : (n 0).re * (n 1).im - (n 0).im * (n 1).re ≠ 0
  balanceA : a₀ • n 0 + a₁ • n 1 + n 2 = 0
  balanceB : b₀ • n 0 + b₁ • n 1 + n 3 = 0
  offsetA : ℝ
  offsetB : ℝ
  contained : fourWalls (n 0) (n 1) (n 2) (n 3) offsetA offsetB ⊆ K
  pose : Plane ≃ₗᵢ[ℝ] Plane

def Corner.offset {K : Set Plane} (node : Corner K) (b : Bool) : ℝ :=
  if b then node.offsetB else node.offsetA

def Corner.value {K : Set Plane} (node : Corner K) (C : Set Plane) (b : Bool) : ℝ :=
  if b then node.b₀ * support C (node.pose (node.n 0)) +
      node.b₁ * support C (node.pose (node.n 1)) + support C (node.pose (node.n 3))
  else node.a₀ * support C (node.pose (node.n 0)) +
      node.a₁ * support C (node.pose (node.n 1)) + support C (node.pose (node.n 2))

def Corner.branch {K : Set Plane} (node : Corner K) (C : Set Plane) : Bool :=
  if node.offset false < node.value C false then false else true

theorem Corner.branch_sound {C K : Set Plane} (node : Corner K)
    (hC : IsCompact C) (hne : C.Nonempty) (hmiss : ¬ CoversSet K C) :
    node.offset (node.branch C) < node.value C (node.branch C) := by
  obtain ha | hb := escape_of_uncovered hC hne (node.n 0) (node.n 1) (node.n 2) (node.n 3)
    node.a₀ node.a₁ node.b₀ node.b₁ node.offsetA node.offsetB node.ha₀ node.ha₁
    node.hb₀ node.hb₁ node.det_ne node.balanceA node.balanceB
    (by rintro ⟨g, hg⟩; exact hmiss ⟨g, hg.trans node.contained⟩) node.pose
  · have hc : node.offset false < node.value C false := by simpa [Corner.offset, Corner.value] using ha
    simpa [Corner.branch, hc] using hc
  · by_cases ha : node.offset false < node.value C false
    · simpa [Corner.branch, ha] using ha
    · have hc : node.offset true < node.value C true := by simpa [Corner.offset, Corner.value] using hb
      simpa only [Corner.branch, if_neg ha] using hc

/-- Every counterexample has a normalized finite polygonal witness with the same contact classification. -/
theorem short_world {K : Set Plane} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hsegment : ContainsUnitSegment K) (T : LabelTables) (hT : labelsOK T = true)
    {γ : ℝ → Plane} (hlen : eVariationOn γ I01 ≤ 1) (hmiss : ¬ Covers K γ) :
    Nonempty (GeometricWorld K T) := by
  obtain ⟨v, n, hlenV, hmissV⟩ := exists_uncovered_path_of_variation hK hlen hmiss
  obtain ⟨W⟩ := normalized_witness_of_uncovered_path hconv hsegment v n hlenV hmissV
  exact geometric_world_of_witness W T hT

theorem geometric_branch_sound {K : Set Plane} {T : LabelTables} (W : GeometricWorld K T)
    (node : Corner K) :
    let C := convexHull ℝ W.witness.vertices
    node.offset (node.branch C) < node.value C (node.branch C) := by
  apply node.branch_sound (W.witness.finite.isCompact_convexHull ℝ) _ W.witness.uncovered
  exact ⟨W.witness.path.vertex 0,
    subset_convexHull ℝ _ (W.witness.path.range_eq.subset (mem_range_self 0))⟩

#print axioms Corner.branch_sound
#print axioms short_world
#print axioms geometric_branch_sound

end
end UpperSeal
