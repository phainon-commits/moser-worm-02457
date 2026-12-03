import GeometricConclusion
import CompleteNumerics
open MoserWorm MoserWorm.UpperBound MoserWorm.UpperBound.CandidateContact
namespace CheckedWorm

/-- A single compact convex quadrilateral covers every real planar curve of variation at most one. -/
theorem candidate_covers {γ : ℝ → Plane} (h : eVariationOn γ (Set.Icc (0 : ℝ) 1) ≤ 1) :
    Covers candidate γ :=
  covers_variation_of_cases Leaves.all_cases h

theorem finite_path_covers (v : ℕ → Plane) (n : ℕ) (h : pathLen v n ≤ 1) :
    CoversSet candidate (pathPoints v n : Set Plane) := by
  by_contra miss
  obtain ⟨W,m,sel⟩ := path_to_certificate v n h miss
  obtain ⟨p,m2,good⟩ := Leaves.all_cases _ (WormRouting.Data.inCheckedRange
    ((observe W).world WormInterface.Frozen.config))
  have hm : m2 = m := Option.some.inj (good.meta_at.symm.trans sel.attached)
  subst m2
  exact selected_impossible W sel good

theorem worm_upper_bound : IsCompact candidate ∧ Convex ℝ candidate ∧
    MeasureTheory.volume candidate = ENNReal.ofReal (WormArea.areaK : ℝ) ∧
    ∀ (γ : ℝ → Plane), eVariationOn γ (Set.Icc (0 : ℝ) 1) ≤ 1 → Covers candidate γ :=
  ⟨candidate_compact,candidate_convex,WormArea.measured_candidate,fun _ h => candidate_covers h⟩

theorem candidate_is_convex_universal : IsConvexUniversalCover candidate :=
  ⟨candidate_convex,fun _ h => candidate_covers h.2.le⟩

theorem moser_optimalArea_le : optimalArea ≤ ENNReal.ofReal (WormArea.areaK : ℝ) := by
  rw [← WormArea.measured_candidate]
  exact optimalArea_le candidate_is_convex_universal

theorem moser_optimalArea_lt : optimalArea < ENNReal.ofReal (245699974078018 / 10^15 : ℝ) := by
  apply lt_of_le_of_lt moser_optimalArea_le
  apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2
  norm_num [WormArea.areaK]

#print axioms moser_optimalArea_lt
#print axioms candidate_covers
#print axioms worm_upper_bound
end CheckedWorm
