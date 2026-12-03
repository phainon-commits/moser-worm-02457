import CandidateArc
import RouteClosed
import PhysicalPoses
import CandidateGlobalWorld
open MoserWorm MoserWorm.UpperBound MoserWorm.UpperBound.Certificate
open MoserWorm.UpperBound.CandidateContact
open WormRouting WormRouting.Data WormInterface WormInterface.Frozen
noncomputable section
namespace CheckedWorm

abbrev Actual := GeometricWorld candidate globalNormals

def observe (W : Actual) : Observation :=
  ⟨W.model.p,W.model.q,fun k => W.rayGuard (PhysicalPoses.matrix k),W.model.rank⟩

def encounter (W : Actual) : Encounter := whole.run ((observe W).world config)

/-- Actual geometry, the actual selected terminal and the meanings of all its recorded guards. -/
structure Selected (W : Actual) (m : Meta) : Prop where
  attached : records[(encounter W).terminal]? = some m
  geometry : (config.table (encounter W).table).geometry = m.geometry
  pLo : m.local.p0 ≤ slot (config.table (encounter W).table).r W.model.p
  pHi : slot (config.table (encounter W).table).r W.model.p ≤ m.local.p1
  qLo : m.local.q0 ≤ slot (config.table (encounter W).table).l W.model.q
  qHi : slot (config.table (encounter W).table).l W.model.q ≤ m.local.q1
  rays : ∀ i b, (i,b) ∈ m.rays →
    let P := PhysicalPoses.matrix (config.pose (encounter W).table i)
    let r : Fin 2 := if b then 1 else 0
    (candidateOffset r : ℝ) < candidateRayValue (convexHull ℝ W.witness.vertices) P r
  orders : ∀ i j, (i,j) ∈ m.orders →
    W.model.rank (config.label (encounter W).table i) ≤
    W.model.rank (config.label (encounter W).table j)

theorem world_selects (W : Actual) : ∃ m, Selected W m := by
  have h := localAdmissible (observe W) W.model.p_le W.model.q_le
  obtain ⟨m,hm,hg,hp0,hp1,hq0,hq1,hr,ho⟩ := h
  refine ⟨m,⟨hm,hg,hp0,hp1,hq0,hq1,?_,ho⟩⟩
  intro i b hb
  have he : W.rayGuard (PhysicalPoses.matrix (config.pose (encounter W).table i)) = b := hr i b hb
  have good := W.rayGuard_sound (PhysicalPoses.matrix (config.pose (encounter W).table i))
    (PhysicalPoses.ortho _)
  simpa only [he] using good

/-- Repeated vertices and crossing edges are allowed in the input path. -/
theorem path_to_certificate (v : ℕ → Plane) (n : ℕ) (h : pathLen v n ≤ 1)
    (miss : ¬ CoversSet candidate (pathPoints v n : Set Plane)) :
    ∃ (W : Actual) (m : Meta), Selected W m := by
  obtain ⟨W⟩ := candidate_global_world_of_path v n h miss
  exact ⟨W,world_selects W⟩

theorem unit_arc_to_certificate {γ : ℝ → Plane} (h : IsUnitArc γ)
    (miss : ¬ Covers candidate γ) : ∃ (W : Actual) (m : Meta), Selected W m := by
  obtain ⟨W⟩ := candidate_global_world_of_arc h miss
  exact ⟨W,world_selects W⟩

theorem variation_to_certificate {γ : ℝ → Plane} (h : eVariationOn γ (Set.Icc (0 : ℝ) 1) ≤ 1)
    (miss : ¬ Covers candidate γ) : ∃ (W : Actual) (m : Meta), Selected W m := by
  obtain ⟨v,n,hv,hm⟩ := exists_uncovered_path_of_variation candidate_compact h miss
  exact path_to_certificate v n hv hm

#print axioms variation_to_certificate
#print axioms world_selects
#print axioms path_to_certificate
#print axioms unit_arc_to_certificate
end CheckedWorm
