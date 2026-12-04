import SealCoverage

namespace UpperSeal
open MoserWorm MeasureTheory

theorem worm_upper_bound :
    IsCompact P4 ∧ Convex ℝ P4 ∧ volume P4 = ENNReal.ofReal p4ExactArea ∧
    ∀ (γ : ℝ → Plane), eVariationOn γ (Set.Icc (0 : ℝ) 1) ≤ 1 → Covers P4 γ :=
  ⟨p4_compact, p4_convex, p4_volume, fun _ h => p4_covers_variation h⟩

theorem convex_universal : IsConvexUniversalCover P4 :=
  ⟨p4_convex, fun _ h => p4_covers_variation h.2.le⟩

theorem moser_optimalArea_lt :
    optimalArea < ENNReal.ofReal (2455 / 10^4 : ℝ) := by
  apply lt_of_le_of_lt (optimalArea_le convex_universal)
  rw [p4_volume]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 p4_area_lt

theorem moser_optimalArea_lt_tight :
    optimalArea < ENNReal.ofReal (245499999797797 / 10^15 : ℝ) := by
  apply lt_of_le_of_lt (optimalArea_le convex_universal)
  rw [p4_volume]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 p4_area_lt_tight

end UpperSeal
