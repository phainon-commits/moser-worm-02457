import SealEstimate
import TerminalLabels

open Set Finset MoserWorm MoserWorm.UpperBound
open MoserWorm.UpperBound.Certificate MoserWorm.UpperBound.CandidateContact
open RefinedUpper.Terminal

namespace UpperSeal
noncomputable section

/-- Strict weighted row bounds contradict the checked completed-prefix estimate. -/
theorem impossible_terminal {K : Set Plane} {T : LabelTables}
    (L : GeometricWorld K T) (l : UpperSealData.Leaf) (ok : UpperSealData.leafCheck l = true)
    (hkr : T.kR = (UpperSealData.terminal l).right.length)
    (hkl : T.kL = (UpperSealData.terminal l).left.length)
    (hpLo : l.rect.rightLo ≤ L.model.p) (hpHi : L.model.p ≤ l.rect.rightHi)
    (hqLo : l.rect.leftLo ≤ L.model.q) (hqHi : L.model.q ≤ l.rect.leftHi)
    (horders : ∀ ab ∈ l.orders, ab.1 < T.nLab ∧ ab.2 < T.nLab ∧
      L.model.rank ab.1 ≤ L.model.rank ab.2)
    {κ : Type*} [Fintype κ]
    (rows : κ → Estimate (Label (UpperSealData.terminal l))
      (fun i => natExt L.witness.path.vertex (L.model.rank i.val)))
    (w : κ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hstrict : ∃ j, (rows j).escapes = true ∧ 0 < w j)
    (hweight : ∑ j, w j * (rows j).bound =
        (UpperSealData.residual l : ℝ) * l.denominator)
    (hforce : ∀ i, ∑ j, w j • (rows j).force i = force (UpperSealData.terminal l) i) : False := by
  let t := UpperSealData.terminal l
  have accepted : RefinedUpper.check t = true := UpperSealData.terminal_checked ok
  have cls := classify_local t T L hkr hkl hpLo hpHi hqLo hqHi horders
  have hn : (forceList t).length = T.nLab := by
    simp [t, LabelTables.nLab, forceList, hkr, hkl] <;> omega
  have hr (k : Label t) : L.model.rank k.val ≤ L.witness.path.edges :=
    L.model.rank_le _ (hn ▸ k.isLt)
  have hupper := objective_le_radius accepted (fun k => L.model.rank k.val)
    (natExt L.witness.path.vertex) L.witness.path.edges hr
    (classified_of_sets accepted cls) L.witness.length_le
  have hlower := weighted_estimate rows w hw hstrict
  simp only [hweight, hforce] at hlower
  rw [terminal_radius, objective] at hupper
  exact (not_lt_of_ge hupper) hlower

#print axioms impossible_terminal
end
end UpperSeal
