import SealLongChord
import UpperSealShape

namespace UpperSeal
open Set MoserWorm MoserWorm.UpperBound WormReflection
open UpperSealData

noncomputable section

private def qdot (a b : UpperSealData.Point) : ℚ := a.1 * b.1 + a.2 * b.2
private def cn (i : Fin 4) : UpperSealData.Point := p4NormalQ i
private def ch (i : Fin 4) : ℚ := p4OffsetQ i
private def cp (p : UpperSealData.Point) : ℂ := ⟨p.1, p.2⟩
private def center4 : ℂ := cp p4EllipseCenterQ
private def axis4 : ℂ := cp p4EllipseAxisQ
private def cut : ℚ := 499 / 500

private theorem dot_cast (a b : UpperSealData.Point) : dotR (cp a) (cp b) = (qdot a b : ℝ) := by
  simp [dotR, cp, qdot]

private theorem axis4_unit : dotR axis4 axis4 = 1 := by
  have h : qdot p4EllipseAxisQ p4EllipseAxisQ = 1 := by native_decide
  simpa [axis4, dot_cast, h]

private theorem normal4_nonzero (i : Fin 4) : 0 < dotR (p4Normal i) (p4Normal i) := by
  change 0 < dotR (cp (cn i)) (cp (cn i))
  rw [dot_cast]
  have h : ∀ i : Fin 4, 0 < qdot (cn i) (cn i) := by native_decide
  exact_mod_cast h i

private def clearance (i : Fin 4) : ℝ := p4Offset i - dotR (p4Normal i) center4
private def projection (i : Fin 4) : ℝ := dotR (p4Normal i) axis4
private def transverse (i : Fin 4) : ℝ := dotR (p4Normal i) (p4Normal i) - projection i ^ 2

private theorem checks (i : Fin 4) :
    ((499/500 : ℝ) / 2) * projection i < clearance i ∧
    ((1 : ℝ) / 2) * projection i < clearance i ∧
    0 ≤ transverse i ∧
    dotR (p4Normal i) (p4Normal i) ≤ 4 * clearance i ^ 2 + (499/500 : ℝ)^2 * transverse i := by
  have h : ∀ i : Fin 4,
      let u := qdot (cn i) p4EllipseAxisQ
      let b := ch i - qdot (cn i) p4EllipseCenterQ
      let w := qdot (cn i) (cn i)
      let k := w - u ^ 2
      cut / 2 * u < b ∧ 1 / 2 * u < b ∧ 0 ≤ k ∧ w ≤ 4 * b^2 + cut^2 * k := by
    native_decide
  have hc := h i
  dsimp only [cut] at hc
  change ((499/500 : ℝ) / 2) * dotR (cp (cn i)) (cp p4EllipseAxisQ) <
      (ch i : ℝ) - dotR (cp (cn i)) (cp p4EllipseCenterQ) ∧
    ((1 : ℝ) / 2) * dotR (cp (cn i)) (cp p4EllipseAxisQ) <
      (ch i : ℝ) - dotR (cp (cn i)) (cp p4EllipseCenterQ) ∧
    0 ≤ dotR (cp (cn i)) (cp (cn i)) - dotR (cp (cn i)) (cp p4EllipseAxisQ)^2 ∧
    dotR (cp (cn i)) (cp (cn i)) ≤
      4 * ((ch i : ℝ) - dotR (cp (cn i)) (cp p4EllipseCenterQ)) ^ 2 +
      (499/500 : ℝ)^2 * (dotR (cp (cn i)) (cp (cn i)) - dotR (cp (cn i)) (cp p4EllipseAxisQ)^2)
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

private theorem last_inside (i : Fin 4) (d : ℝ) (lo : 499/500 ≤ d) (hi : d ≤ 1) :
    d/2 * projection i < clearance i := by
  rcases le_total 0 (projection i) with h | h
  · exact (mul_le_mul_of_nonneg_right (by linarith) h).trans_lt (checks i).2.1
  · exact (mul_le_mul_of_nonpos_right (by linarith) h).trans_lt (checks i).1

private theorem barrier (i : Fin 4) (d : ℝ) (lo : 499/500 ≤ d) :
    dotR (p4Normal i) (p4Normal i) ≤ 4 * clearance i^2 + d^2 * transverse i := by
  have hlo : (499/500 : ℝ)^2 ≤ d^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) (show 0 ≤ d + 499/500 by linarith)]
  exact (checks i).2.2.2.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hlo (checks i).2.2.1))

theorem p4_covers_long_chord (γ : ℝ → Plane) (hγ : eVariationOn γ I01 ≤ 1)
    (hlo : 499/500 ≤ dist (γ 0) (γ 1)) : Covers P4 γ :=
  covers_long_chord p4Normal p4Offset center4 axis4 axis4_unit normal4_nonzero
    last_inside (fun i d lo _ => barrier i d lo) γ hγ hlo

theorem p4_contains_unit_segment : ContainsUnitSegment P4 := by
  have hd : dist (0 : ℂ) 1 = 1 := by simp [dist_eq_norm]
  obtain ⟨g, hg⟩ := covers_ellipse p4Normal p4Offset center4 axis4 0 1 axis4_unit normal4_nonzero
    (fun i => by rw [hd]; exact last_inside i 1 (by norm_num) le_rfl)
    (fun i => by rw [hd]; exact barrier i 1 (by norm_num))
  apply containsUnitSegment_of_dist_ge_one p4_convex (hg 0 (by simp [hd])) (hg 1 (by simp [hd]))
  rw [g.dist_eq, hd]

#print axioms p4_covers_long_chord
#print axioms p4_contains_unit_segment

end
end UpperSeal
