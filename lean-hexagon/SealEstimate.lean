import SealApproximate
import TerminalSound
import SealLeafChecks
import CandidateTerminalClassification
import CandidateLocalWorld

open Set Finset MoserWorm MoserWorm.UpperBound
open MoserWorm.UpperBound.Certificate MoserWorm.UpperBound.CandidateContact
open RefinedUpper.Terminal

namespace UpperSeal
noncomputable section

theorem terminal_radius (l : UpperSealData.Leaf) :
    radius (UpperSealData.terminal l) =
      (UpperSealData.residual l : ℝ) * (l.denominator : ℝ) := by
  let r : ℚ := UpperSealData.residual l * (l.denominator : ℚ)
  change ((r.num * 1 : ℤ) : ℝ) / (r.den : ℝ) = _
  rw [mul_one, ← Rat.cast_def r]
  push_cast [r]
  rfl

theorem classify_local {K : Set Plane} (l : RefinedUpper.Leaf) (T : LabelTables)
    (L : GeometricWorld K T) (hkr : T.kR = l.right.length) (hkl : T.kL = l.left.length)
    (hpLo : l.pLo ≤ L.model.p) (hpHi : L.model.p ≤ l.pHi)
    (hqLo : l.qLo ≤ L.model.q) (hqHi : L.model.q ≤ l.qHi)
    (horders : ∀ ab ∈ l.orders, ab.1 < T.nLab ∧ ab.2 < T.nLab ∧
      L.model.rank ab.1 ≤ L.model.rank ab.2) :
    ClassifiedBySets l (fun k => L.model.rank k.val) L.witness.path.edges :=
  classifiedBySets_of_contactPrefixes l T L.model.p L.model.q L.model.rank
    L.witness.path.edges hkr hkl L.model.p_le L.model.q_le hpLo hpHi hqLo hqHi
    L.anchor_order L.right_split_nat L.left_split_nat horders L.model.prefixes

/-- A geometric recipe's component force and the lower bound it contributes. -/
structure Estimate (ι : Type*) [Fintype ι] (z : ι → Plane) where
  force : ι → Plane
  bound : ℝ
  escapes : Bool
  lower : bound ≤ ∑ i, inner ℝ (force i) (z i)
  strict : escapes = true → bound < ∑ i, inner ℝ (force i) (z i)

theorem weighted_estimate {ι κ : Type*} [Fintype ι] [Fintype κ] {z : ι → Plane}
    (rows : κ → Estimate ι z) (w : κ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hstrict : ∃ j, (rows j).escapes = true ∧ 0 < w j) :
    (∑ j, w j * (rows j).bound) <
      ∑ i, inner ℝ (∑ j, w j • (rows j).force i) (z i) := by
  obtain ⟨j, hj, hwj⟩ := hstrict
  rw [show (∑ i, inner ℝ (∑ j, w j • (rows j).force i) (z i)) =
      ∑ j, w j * (∑ i, inner ℝ ((rows j).force i) (z i)) by
    simp only [sum_inner, real_inner_smul_left, Finset.mul_sum]
    rw [Finset.sum_comm]]
  exact Finset.sum_lt_sum
    (fun k _ => mul_le_mul_of_nonneg_left (rows k).lower (hw k))
    ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left ((rows j).strict hj) hwj⟩

#print axioms terminal_radius
#print axioms classify_local
#print axioms weighted_estimate

end
end UpperSeal
