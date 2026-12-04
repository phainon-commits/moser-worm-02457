
import SealChordSampling

set_option warningAsError true

namespace WormAdversarial.RealCoverage

open Set

/-- Twice any chord, less the unit length bound, is at most the endpoint distance. -/
theorem twoChordMinusOneLeEndpointDistance (γ : ℝ → ℂ) (hγ : UnitChordBound γ)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    2 * dist (γ s) (γ t) - 1 ≤ dist (γ 0) (γ 1) := by
  have ordered (u v : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
      (huv : u ≤ v) : 2 * dist (γ u) (γ v) - 1 ≤ dist (γ 0) (γ 1) := by
    let τ : ℕ → ℝ
      | 0 => 0
      | 1 => u
      | 2 => v
      | _ + 3 => 1
    have hm : Monotone τ := by
      apply monotone_nat_of_le_succ
      intro i
      rcases i with _ | (_ | (_ | i))
      · exact hu.1
      · exact huv
      · exact hv.2
      · simp [τ]
    have hi (i : ℕ) : τ i ∈ Icc (0 : ℝ) 1 := by
      rcases i with _ | (_ | (_ | i))
      · simp [τ]
      · exact hu
      · exact hv
      · simp [τ]
    have hlen := hγ τ hm hi 3
    norm_num [sampleLength, Finset.sum_range_succ, τ, Function.comp_apply] at hlen
    have htr0 := dist_triangle (γ u) (γ 0) (γ v)
    have htr1 := dist_triangle (γ 0) (γ 1) (γ v)
    rw [dist_comm (γ u) (γ 0)] at htr0
    rw [dist_comm (γ 1) (γ v)] at htr1
    linarith only [hlen, htr0, htr1]
  rcases le_total s t with h | h
  · exact ordered s t hs ht h
  · rw [dist_comm (γ s) (γ t)]
    exact ordered t s ht hs h

theorem twoChordMinusOneLeEndpointDistanceOfVariation (γ : ℝ → ℂ)
    (hγ : eVariationOn γ (Icc (0 : ℝ) 1) ≤ 1)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    2 * dist (γ s) (γ t) - 1 ≤ dist (γ 0) (γ 1) :=
  twoChordMinusOneLeEndpointDistance γ (unitChordBoundOfVariation γ hγ) hs ht

#print axioms twoChordMinusOneLeEndpointDistance
#print axioms twoChordMinusOneLeEndpointDistanceOfVariation

end WormAdversarial.RealCoverage

