import SealReflection
import SealVariation

open Set MoserWorm
open WormReflection WormAdversarial.RealCoverage

namespace UpperSeal

noncomputable section

def walls {ι : Type*} (n : ι → ℂ) (h : ι → ℝ) : Set ℂ :=
  {p | ∀ i, dotR (n i) p ≤ h i}

/-- The squared reflected distance test for a wall with arbitrary positive normal length. -/
theorem wall_of_rational_test {n c u p : ℂ} {h d : ℝ}
    (hn : 0 < dotR n n) (hu : dotR u u = 1)
    (hB : d / 2 * dotR n u < h - dotR n c)
    (hm : dotR n n ≤ 4 * (h - dotR n c)^2 + d^2 * (dotR n n - dotR n u^2))
    (hp : dist (first c u d) p + dist p (lastPt c u d) ≤ 1) : dotR n p ≤ h := by
  let s := Real.sqrt (dotR n n)
  have hs : 0 < s := Real.sqrt_pos.2 hn
  have hs2 : s ^ 2 = dotR n n := Real.sq_sqrt hn.le
  let v := (1 / s) • n
  have hdot (q : ℂ) : dotR v q = dotR n q / s := by
    simp only [v, dotR, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have hv : dotR v v = 1 := by
    rw [hdot]
    have hz : dotR n v = dotR v n := by unfold dotR; ring
    rw [hz, hdot, ← hs2]
    field_simp
  have hscaled : d / 2 * dotR v u < h / s - dotR v c := by
    rw [hdot, hdot, ← sub_div, ← mul_div_assoc]
    exact div_lt_div_of_pos_right hB hs
  have hdist : 1 ≤ dist (first c u d) (mirror v (h / s) (lastPt c u d)) ^ 2 := by
    rw [mirror_separation _ _ _ _ _ hv hu, hdot, hdot, ← sub_div]
    have hs2pos : 0 < s ^ 2 := by positivity
    calc
      1 ≤ (4 * (h - dotR n c)^2 + d^2 * (dotR n n - dotR n u^2)) / s^2 :=
        (le_div_iff₀ hs2pos).2 (by simpa [hs2] using hm)
      _ = 4 * ((h - dotR n c) / s) ^ 2 + d ^ 2 * (1 - (dotR n u / s) ^ 2) := by
        rw [← hs2]
        field_simp
        <;> ring
  have hbound := wall_bound v (h / s) _ _ p hv
    (by rw [dot_last]; linarith only [hscaled]) hdist hp
  rw [hdot] at hbound
  exact (div_le_div_iff_of_pos_right hs).mp hbound

/-- A single rigid placement covers every point in the length-one ellipse. -/
theorem covers_ellipse {ι : Type*} (n : ι → ℂ) (h : ι → ℝ) (c u a b : ℂ)
    (hu : dotR u u = 1) (hn : ∀ i, 0 < dotR (n i) (n i))
    (hB : ∀ i, dist a b / 2 * dotR (n i) u < h i - dotR (n i) c)
    (hm : ∀ i, dotR (n i) (n i) ≤ 4 * (h i - dotR (n i) c)^2 +
      dist a b ^ 2 * (dotR (n i) (n i) - dotR (n i) u^2)) :
    ∃ g : ℂ ≃ᵢ ℂ, ∀ p, dist a p + dist p b ≤ 1 → g p ∈ walls n h := by
  let d := dist a b
  let A := first c u d
  let B := lastPt c u d
  have heq : dist a b = dist A B := (target_distance c u d dist_nonneg hu).symm
  obtain ⟨g, hgA, hgB⟩ := exists_isometry_map_pair heq
  refine ⟨g, fun p hp i => wall_of_rational_test (hn i) hu (hB i) (hm i) ?_⟩
  change dist A (g p) + dist (g p) B ≤ 1
  rw [← hgA, ← hgB, g.dist_eq, g.dist_eq]
  exact hp

/-- Variation bounds the two legs through each sampled point. -/
theorem broken_chord_le_one {γ : ℝ → ℂ} (hγ : UnitChordBound γ)
    {t : ℝ} (ht : t ∈ I01) : dist (γ 0) (γ t) + dist (γ t) (γ 1) ≤ 1 := by
  let τ : ℕ → ℝ
    | 0 => 0
    | 1 => t
    | _ + 2 => 1
  have hm : Monotone τ := by
    apply monotone_nat_of_le_succ
    intro k
    rcases k with _ | (_ | k)
    · exact ht.1
    · exact ht.2
    · exact le_rfl
  have hI : ∀ i, τ i ∈ I01 := by
    intro i
    rcases i with _ | (_ | i)
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ht
    · exact ⟨zero_le_one, le_rfl⟩
  have h := hγ τ hm hI 2
  simpa [sampleLength, Finset.sum_range_succ, τ] using h

theorem covers_long_chord {ι : Type*} (n : ι → ℂ) (h : ι → ℝ) (c u : ℂ)
    (hu : dotR u u = 1) (hn : ∀ i, 0 < dotR (n i) (n i))
    (hB : ∀ i (d : ℝ), 499/500 ≤ d → d ≤ 1 →
      d / 2 * dotR (n i) u < h i - dotR (n i) c)
    (hm : ∀ i (d : ℝ), 499/500 ≤ d → d ≤ 1 →
      dotR (n i) (n i) ≤ 4 * (h i - dotR (n i) c)^2 +
        d^2 * (dotR (n i) (n i) - dotR (n i) u^2))
    (γ : ℝ → ℂ) (hγ : eVariationOn γ I01 ≤ 1)
    (hlo : 499/500 ≤ dist (γ 0) (γ 1)) : Covers (walls n h) γ := by
  have hchord := unitChordBoundOfVariation γ hγ
  have hhi : dist (γ 0) (γ 1) ≤ 1 := by
    simpa using broken_chord_le_one hchord (t := 0) ⟨le_rfl,zero_le_one⟩
  obtain ⟨g, hg⟩ := covers_ellipse n h c u (γ 0) (γ 1) hu hn
    (fun i => hB i _ hlo hhi) (fun i => hm i _ hlo hhi)
  refine ⟨g, ?_⟩
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  exact hg _ (broken_chord_le_one hchord ht)

#print axioms covers_long_chord

end
end UpperSeal
