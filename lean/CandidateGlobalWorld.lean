import CandidateWorld
import CandidateGlobalNormalsFast
import CandidateArc

noncomputable section
open Set
namespace MoserWorm.UpperBound.CandidateContact
open Certificate

theorem candidate_global_world_of_path (w : ℕ → Plane) (n : ℕ) (hlen : pathLen w n ≤ 1)
    (hmiss : ¬ CoversSet candidate (pathPoints w n : Set Plane)) :
    Nonempty (GeometricWorld candidate globalNormals) := by
  obtain ⟨W⟩ := candidate_normalized_path w n hlen hmiss
  exact geometric_world_of_witness W globalNormals globalNormalsFastChecked

theorem candidate_global_world_of_arc {γ : ℝ → Plane} (hγ : IsUnitArc γ)
    (hmiss : ¬ Covers candidate γ) : Nonempty (GeometricWorld candidate globalNormals) := by
  obtain ⟨W⟩ := candidate_normalized_witness hγ hmiss
  exact geometric_world_of_witness W globalNormals globalNormalsFastChecked

/-- Actual guard value for every physical orientation in the routing table. -/
def GeometricWorld.rayGuard (W : GeometricWorld candidate globalNormals) (M : QMat) : Bool :=
  candidateRayGuard (convexHull ℝ W.witness.vertices) M

theorem GeometricWorld.rayGuard_sound (W : GeometricWorld candidate globalNormals)
    (M : QMat) (hM : isOrtho M = true) :
    let C := convexHull ℝ W.witness.vertices
    let r : Fin 2 := if W.rayGuard M then 1 else 0
    (candidateOffset r : ℝ) < candidateRayValue C M r := by
  let V := W.witness
  have hC : IsCompact (convexHull ℝ V.vertices) := V.finite.isCompact_convexHull ℝ
  have hne : (convexHull ℝ V.vertices).Nonempty :=
    ⟨V.path.vertex 0, subset_convexHull ℝ _ (V.path.range_eq.subset (mem_range_self 0))⟩
  exact candidate_ray_guard_sound hC hne V.uncovered M hM

theorem candidate_global_world_of_variation {γ : ℝ → Plane}
    (hlen : eVariationOn γ (Icc (0 : ℝ) 1) ≤ 1)
    (hmiss : ¬ Covers candidate γ) : Nonempty (GeometricWorld candidate globalNormals) := by
  obtain ⟨w, n, hw, huncovered⟩ := exists_uncovered_path_of_variation candidate_compact hlen hmiss
  exact candidate_global_world_of_path w n hw huncovered

#print axioms candidate_global_world_of_path
#print axioms candidate_global_world_of_arc
#print axioms candidate_global_world_of_variation
#print axioms GeometricWorld.rayGuard_sound

end MoserWorm.UpperBound.CandidateContact

