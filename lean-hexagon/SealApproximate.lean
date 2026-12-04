import SealCorner
import Mathlib.Analysis.Normed.Module.Convex

open Set Finset MoserWorm MoserWorm.UpperBound
open MoserWorm.UpperBound.CandidateContact

namespace UpperSeal
noncomputable section

/-- Affine mixing of the finite witness cannot raise its diameter. -/
theorem witness_diameter {K : Set Plane} (W : NormalizedWitness K) :
    ∀ x ∈ convexHull ℝ W.vertices, ∀ y ∈ convexHull ℝ W.vertices, dist x y ≤ 1 := by
  have hv (a : Plane) (ha : a ∈ W.vertices) (b : Plane) (hb : b ∈ W.vertices) :
      dist a b ≤ 1 := by
    rw [← W.path.range_eq] at ha hb
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    apply pathPoints_dist_le_one (natExt W.path.vertex) W.path.edges W.length_le
    · exact Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr i.isLt, by rw [natExt]; congr 1; exact Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ i.isLt))⟩
    · exact Finset.mem_image.mpr ⟨j.val, Finset.mem_range.mpr j.isLt, by rw [natExt]; congr 1; exact Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ j.isLt))⟩
  intro x hx y hy
  have hball (a : Plane) (ha : a ∈ W.vertices) :
      convexHull ℝ W.vertices ⊆ Metric.closedBall a 1 :=
    convexHull_min (fun b hb => Metric.mem_closedBall.mpr (by rw [dist_comm]; exact hv a ha b hb))
      (convex_closedBall a 1)
  have hball' : convexHull ℝ W.vertices ⊆ Metric.closedBall y 1 :=
    convexHull_min (fun a ha => Metric.mem_closedBall.mpr (dist_comm y a ▸ hball a ha hy))
      (convex_closedBall y 1)
  exact hball' hx

/-- Add the full perturbation to one chosen coefficient. Its signed contribution costs at
most its norm times the diameter, because it is evaluated at two points of the same hull. -/
theorem approximate_expansion {ι : Type*} [Fintype ι] {C : Set Plane}
    (hC : IsCompact C) (hne : C.Nonempty)
    (hdia : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ 1)
    (n z : ι → Plane) (δ : Plane) (j : ι) (ν : ι → ℝ)
    (hz : ∀ i, z i ∈ C)
    (hs : ∀ i, support C (n i) = inner ℝ (n i) (z i))
    (hν : ∀ i, 0 ≤ ν i) :
    support C ((∑ i, ν i • n i) + δ) ≤
      (∑ i, ν i * inner ℝ (n i) (z i)) + inner ℝ δ (z j) + ‖δ‖ := by
  obtain ⟨x, hx, he⟩ := support_attained hC hne ((∑ i, ν i • n i) + δ)
  rw [← he, inner_add_left, sum_inner]
  have hbase : (∑ i, inner ℝ (ν i • n i) x) ≤ ∑ i, ν i * inner ℝ (n i) (z i) := by
    apply Finset.sum_le_sum
    intro i _
    rw [real_inner_smul_left, ← hs]
    exact mul_le_mul_of_nonneg_left (le_support hC hx _) (hν i)
  have herror : inner ℝ δ x - inner ℝ δ (z j) ≤ ‖δ‖ := by
    rw [← inner_sub_right]
    calc
      _ ≤ ‖δ‖ * ‖x - z j‖ := real_inner_le_norm _ _
      _ ≤ ‖δ‖ := by
        have hd : ‖x - z j‖ ≤ 1 := by rw [← dist_eq_norm]; exact hdia x hx (z j) (hz j)
        exact (mul_le_mul_of_nonneg_left hd (norm_nonneg δ)).trans_eq (mul_one _)
  linarith

#print axioms witness_diameter
#print axioms approximate_expansion

end
end UpperSeal
