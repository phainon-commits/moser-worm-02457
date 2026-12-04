import CandidateArc
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace WormReflection
open Complex
noncomputable section

def dotR (n p : ℂ) : ℝ := n.re * p.re + n.im * p.im
def mirror (n : ℂ) (h : ℝ) (b : ℂ) : ℂ := b + (2 * (h - dotR n b)) • n
def first (c u : ℂ) (d : ℝ) : ℂ := c - (d/2) • u
def lastPt (c u : ℂ) (d : ℝ) : ℂ := c + (d/2) • u

theorem distance_squared (a b : ℂ) :
    dist a b ^ 2 = (a.re-b.re)^2 + (a.im-b.im)^2 := by
  rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, pow_two]

/-- Mirroring the endpoint strictly shortens the last leg from every exterior point. -/
theorem reflection_difference (n : ℂ) (h : ℝ) (b p : ℂ) (hn : dotR n n = 1) :
    dist p b ^ 2 - dist p (mirror n h b) ^ 2 =
      4 * (dotR n p - h) * (h - dotR n b) := by
  simp only [distance_squared, mirror, Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul, dotR] at hn ⊢
  linear_combination -4 * (h - (n.re*b.re + n.im*b.im))^2 * hn

theorem wall_bound (n : ℂ) (h : ℝ) (a b p : ℂ) (hn : dotR n n = 1)
    (hb : dotR n b < h) (hbarrier : 1 ≤ dist a (mirror n h b)^2)
    (hlen : dist a p + dist p b ≤ 1) : dotR n p ≤ h := by
  by_contra! hp
  have hg := reflection_difference n h b p hn
  have hpos : 0 < 4 * (dotR n p - h) * (h - dotR n b) := mul_pos (mul_pos (by norm_num) (sub_pos.mpr hp)) (sub_pos.mpr hb)
  have hsq : dist p (mirror n h b)^2 < dist p b^2 := by linarith only [hg,hpos]
  have hlt : dist p (mirror n h b) < dist p b := by
    by_contra! he
    have hs := mul_self_le_mul_self (show 0 ≤ dist p b from dist_nonneg) he
    nlinarith only [hs,hsq]
  have ht : dist a (mirror n h b) < 1 := by
    linarith only [dist_triangle a p (mirror n h b), hlt, hlen]
  have hz := mul_self_lt_mul_self (show 0 ≤ dist a (mirror n h b) from dist_nonneg) ht
  nlinarith only [hz, hbarrier]

theorem dot_last (n c u : ℂ) (d : ℝ) :
    dotR n (lastPt c u d) = dotR n c + (d/2) * dotR n u := by
  simp only [dotR, lastPt, Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul]
  ring

/-- Squared least reflected distance for endpoints centered at c with separation d. -/
theorem mirror_separation (n c u : ℂ) (h d : ℝ)
    (hn : dotR n n = 1) (hu : dotR u u = 1) :
    dist (first c u d) (mirror n h (lastPt c u d)) ^ 2 =
      4*(h-dotR n c)^2 + d^2*(1-(dotR n u)^2) := by
  rw [distance_squared]
  simp only [mirror, first, lastPt, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul, dotR] at hn hu ⊢
  linear_combination (2*(h-(n.re*c.re+n.im*c.im)) - d*(n.re*u.re+n.im*u.im))^2 * hn + d^2 * hu

theorem target_distance (c u : ℂ) (d : ℝ) (hd : 0 ≤ d) (hu : dotR u u = 1) :
    dist (first c u d) (lastPt c u d) = d := by
  have hs : dist (first c u d) (lastPt c u d)^2 = d^2 := by
    rw [distance_squared]
    simp only [first, lastPt, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul, dotR] at hu ⊢
    linear_combination d^2 * hu
  nlinarith only [hs, hd, (show 0 ≤ dist (first c u d) (lastPt c u d) from dist_nonneg)]

-- The pair-mapping calculation is adapted from Keller's FiniteWitness.lean.
theorem exists_isometry_map_pair {a b A B : ℂ} (hd : dist a b = dist A B) :
    ∃ g : ℂ ≃ᵢ ℂ, g a = A ∧ g b = B := by
  by_cases hab : a = b
  · subst b
    have hAB : A = B := dist_eq_zero.mp (by simpa using hd.symm)
    subst B
    refine ⟨IsometryEquiv.addRight (A - a), ?_, ?_⟩ <;>
      change a + (A - a) = A <;> abel
  · have hz : b - a ≠ 0 := sub_ne_zero.mpr (fun h => hab h.symm)
    have hn : ‖(B - A) / (b - a)‖ = 1 := by
      rw [norm_div]
      have he : ‖B - A‖ = ‖b - a‖ := by
        simpa only [dist_eq_norm, norm_sub_rev] using hd.symm
      rw [he, div_self (norm_ne_zero_iff.mpr hz)]
    let u : Circle := ⟨(B - A) / (b - a), by
      simpa [Submonoid.unitSphere, Metric.mem_sphere, dist_zero_right] using hn⟩
    let g := ((IsometryEquiv.addRight (-a)).trans (rotation u).toIsometryEquiv).trans
      (IsometryEquiv.addRight A)
    refine ⟨g, ?_, ?_⟩
    · change ((B - A) / (b - a)) * (a + -a) + A = A
      simp
    · change ((B - A) / (b - a)) * (b + -a) + A = B
      rw [← sub_eq_add_neg, div_mul_cancel₀ _ hz]
      ring


#print axioms wall_bound
#print axioms mirror_separation
#print axioms exists_isometry_map_pair
end
end WormReflection
