import SealLongChord
import UpperSealShape

namespace UpperSeal
open Set MoserWorm MoserWorm.UpperBound WormReflection
open UpperSealData

noncomputable section

private def qdot (a b : UpperSealData.Point) : ℚ := a.1 * b.1 + a.2 * b.2
private def cn (i : Fin 6) : UpperSealData.Point := polygonNormals[i.val]!
private def ch (i : Fin 6) : ℚ := polygonOffsets[i.val]!
private def cp (p : UpperSealData.Point) : ℂ := ⟨p.1, p.2⟩
private def center6 : ℂ := cp ellipseCenter
private def axis6 : ℂ := cp ellipseAxis
private def cut : ℚ := 499 / 500

private theorem dot_cast (a b : UpperSealData.Point) : dotR (cp a) (cp b) = (qdot a b : ℝ) := by
  simp [dotR, cp, qdot]

private theorem axis6_unit : dotR axis6 axis6 = 1 := by
  have h : qdot ellipseAxis ellipseAxis = 1 := by native_decide
  simpa [axis6, dot_cast, h]

private theorem normal6_nonzero (i : Fin 6) : 0 < dotR (p6Normal i) (p6Normal i) := by
  change 0 < dotR (cp (cn i)) (cp (cn i))
  rw [dot_cast]
  have h : ∀ i : Fin 6, 0 < qdot (cn i) (cn i) := by native_decide
  exact_mod_cast h i

private def clearance (i : Fin 6) : ℝ := p6Offset i - dotR (p6Normal i) center6
private def projection (i : Fin 6) : ℝ := dotR (p6Normal i) axis6
private def transverse (i : Fin 6) : ℝ := dotR (p6Normal i) (p6Normal i) - projection i ^ 2

private theorem checks (i : Fin 6) :
    ((499/500 : ℝ) / 2) * projection i < clearance i ∧
    ((1 : ℝ) / 2) * projection i < clearance i ∧
    0 ≤ transverse i ∧
    dotR (p6Normal i) (p6Normal i) ≤ 4 * clearance i ^ 2 + (499/500 : ℝ)^2 * transverse i := by
  have h : ∀ i : Fin 6,
      let u := qdot (cn i) ellipseAxis
      let b := ch i - qdot (cn i) ellipseCenter
      let w := qdot (cn i) (cn i)
      let k := w - u ^ 2
      cut / 2 * u < b ∧ 1 / 2 * u < b ∧ 0 ≤ k ∧ w ≤ 4 * b^2 + cut^2 * k := by
    native_decide
  have hc := h i
  dsimp only [cut] at hc
  change ((499/500 : ℝ) / 2) * dotR (cp (cn i)) (cp ellipseAxis) <
      (ch i : ℝ) - dotR (cp (cn i)) (cp ellipseCenter) ∧
    ((1 : ℝ) / 2) * dotR (cp (cn i)) (cp ellipseAxis) <
      (ch i : ℝ) - dotR (cp (cn i)) (cp ellipseCenter) ∧
    0 ≤ dotR (cp (cn i)) (cp (cn i)) - dotR (cp (cn i)) (cp ellipseAxis)^2 ∧
    dotR (cp (cn i)) (cp (cn i)) ≤
      4 * ((ch i : ℝ) - dotR (cp (cn i)) (cp ellipseCenter)) ^ 2 +
      (499/500 : ℝ)^2 * (dotR (cp (cn i)) (cp (cn i)) - dotR (cp (cn i)) (cp ellipseAxis)^2)
  simp only [dot_cast]
  have ltLift {a b : ℚ} (hw : a < b) : (a : ℝ) < (b : ℝ) := by exact_mod_cast hw
  have leLift {a b : ℚ} (hw : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hw
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hc
  have A := ltLift h₁
  have B := ltLift h₂
  have C := leLift h₃
  have D := leLift h₄
  push_cast at A B C D
  exact ⟨A,B,C,D⟩

private theorem last_inside (i : Fin 6) (d : ℝ) (lo : 499/500 ≤ d) (hi : d ≤ 1) :
    d/2 * projection i < clearance i := by
  rcases le_total 0 (projection i) with h | h
  · exact (mul_le_mul_of_nonneg_right (by linarith) h).trans_lt (checks i).2.1
  · exact (mul_le_mul_of_nonpos_right (by linarith) h).trans_lt (checks i).1

private theorem barrier (i : Fin 6) (d : ℝ) (lo : 499/500 ≤ d) :
    dotR (p6Normal i) (p6Normal i) ≤ 4 * clearance i^2 + d^2 * transverse i := by
  have hlo : (499/500 : ℝ)^2 ≤ d^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ d + 499/500 by linarith)]
  exact (checks i).2.2.2.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hlo (checks i).2.2.1))

theorem p6_covers_long_chord (γ : ℝ → Plane) (hγ : eVariationOn γ I01 ≤ 1)
    (hlo : 499/500 ≤ dist (γ 0) (γ 1)) : Covers P6 γ :=
  covers_long_chord p6Normal p6Offset center6 axis6 axis6_unit normal6_nonzero
    last_inside (fun i d lo _ => barrier i d lo) γ hγ hlo

theorem p6_contains_unit_segment : ContainsUnitSegment P6 := by
  have hd : dist (0 : ℂ) 1 = 1 := by simp [dist_eq_norm]
  obtain ⟨g, hg⟩ := covers_ellipse p6Normal p6Offset center6 axis6 0 1 axis6_unit normal6_nonzero
    (fun i => by rw [hd]; exact last_inside i 1 (by norm_num) le_rfl)
    (fun i => by rw [hd]; exact barrier i 1 (by norm_num))
  apply containsUnitSegment_of_dist_ge_one p6_convex (hg 0 (by simp [hd])) (hg 1 (by simp [hd]))
  rw [g.dist_eq, hd]

#print axioms p6_covers_long_chord
#print axioms p6_contains_unit_segment

end
end UpperSeal
