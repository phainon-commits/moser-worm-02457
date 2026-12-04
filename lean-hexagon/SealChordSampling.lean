
import CandidateArc
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.MetricSpace.Lipschitz

set_option warningAsError true

namespace WormAdversarial.RealCoverage

open Set
open scoped BigOperators
open MoserWorm.UpperBound

/-- The ordered chords of the first n+1 samples, including repeated vertices. -/
noncomputable def sampleLength (w : ℕ → ℂ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, dist (w i) (w (i+1))

/-- The unit chord criterion for an arbitrary real parameterization. -/
def UnitChordBound (γ : ℝ → ℂ) : Prop :=
  ∀ (τ : ℕ → ℝ), Monotone τ → (∀ i, τ i ∈ Icc (0 : ℝ) 1) →
    ∀ n, sampleLength (γ ∘ τ) n ≤ 1

/-- The standard extended metric variation of a curve bounds all finite chord sums. -/
theorem unitChordBoundOfVariation (γ : ℝ → ℂ)
    (hlen : eVariationOn γ (Icc (0 : ℝ) 1) ≤ 1) :
    UnitChordBound γ := by
  intro τ hmono ht n
  have hsum := eVariationOn.sum_le (f := γ) (n := n) hmono ht
  have hedist : ∑ i ∈ Finset.range n, edist (γ (τ (i + 1))) (γ (τ i)) =
      ENNReal.ofReal (sampleLength (γ ∘ τ) n) := by
    unfold sampleLength
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
    exact Finset.sum_congr rfl (fun _ _ => by rw [edist_comm, edist_dist]; rfl)
  rw [hedist] at hsum
  exact ENNReal.ofReal_le_one.mp (hsum.trans hlen)


end WormAdversarial.RealCoverage
