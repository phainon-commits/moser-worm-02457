import SealLocalTable
import SealAllTree
import SealAllRecords
import SealCorner

open Set MoserWorm MoserWorm.UpperBound
open MoserWorm.UpperBound.Certificate MoserWorm.UpperBound.CandidateContact
open WormRouting UpperSealRoute UpperSealRoute.Data

namespace UpperSeal
noncomputable section

set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem global_labels_checked : labelsOK globalLabels = true := by native_decide

theorem route_checked : audit config records whole [] = true := by native_decide

/-- The selected terminal carries projected splits, orders, and true occurrence-specific rays. -/
theorem selected_leaf {K : Set Plane} (W : GeometricWorld K globalLabels)
    (node : ℕ → Corner K) :
    let C := convexHull ℝ W.witness.vertices
    let obs : Observation := ⟨W.model.p, W.model.q, fun i => (node i).branch C, W.model.rank⟩
    let e := whole.run (obs.world config)
    ∃ m, records[e.terminal]? = some m ∧ e.table < config.tables.size ∧
      (config.table e.table).geometry = m.geometry ∧
      m.local.p0 ≤ slot (config.table e.table).r W.model.p ∧
      slot (config.table e.table).r W.model.p ≤ m.local.p1 ∧
      m.local.q0 ≤ slot (config.table e.table).l W.model.q ∧
      slot (config.table e.table).l W.model.q ≤ m.local.q1 ∧
      (∀ i side, (i,side) ∈ m.rays → (node i).offset side < (node i).value C side) ∧
      (∀ i j, (i,j) ∈ m.orders → W.model.rank (config.label e.table i) ≤
        W.model.rank (config.label e.table j)) := by
  let C := convexHull ℝ W.witness.vertices
  let obs : Observation := ⟨W.model.p, W.model.q, fun i => (node i).branch C, W.model.rank⟩
  have hrect : rootBox.Has obs.p obs.q := by
    exact ⟨Nat.zero_le _, W.model.p_le, Nat.zero_le _, W.model.q_le⟩
  have hh := audit_sound whole obs [] route_checked (by simp) hrect
  obtain ⟨m, hm, ht, hg, hpLo, hpHi, hqLo, hqHi, hr, ho⟩ := hh
  refine ⟨m, hm, ht, hg, hpLo, hpHi, hqLo, hqHi, ?_, ho⟩
  intro i side hside
  have he : (node i).branch C = side := hr i side hside
  change (node i).branch (convexHull ℝ W.witness.vertices) = side at he
  simpa only [he] using geometric_branch_sound W (node i)

#print axioms global_labels_checked
#print axioms selected_leaf
end
end UpperSeal

