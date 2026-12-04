import SealCoverage

namespace UpperSeal
open MoserWorm MeasureTheory

theorem worm_upper_bound :
    IsCompact P6 ∧ Convex ℝ P6 ∧ volume P6 = ENNReal.ofReal p6ExactArea ∧
    ∀ (γ : ℝ → Plane), eVariationOn γ (Set.Icc (0 : ℝ) 1) ≤ 1 → Covers P6 γ :=
  ⟨p6_compact, p6_convex, p6_volume, fun _ h => p6_covers_variation h⟩

theorem convex_universal : IsConvexUniversalCover P6 :=
  ⟨p6_convex, fun _ h => p6_covers_variation h.2.le⟩

theorem moser_optimalArea_lt :
    optimalArea < ENNReal.ofReal (245697246103941 / 10^15 : ℝ) := by
  apply lt_of_le_of_lt (optimalArea_le convex_universal)
  rw [p6_volume]
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 p6_area_lt

end UpperSeal
