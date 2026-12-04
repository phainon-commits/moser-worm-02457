import SealCombineAlgebra
import SealImpossible

open Set Finset MoserWorm MoserWorm.UpperBound
open MoserWorm.UpperBound.Certificate MoserWorm.UpperBound.CandidateContact
open RefinedUpper.Terminal

namespace UpperSeal
open UpperSealData
noncomputable section

/-- A checked packed row must contain an escape: the checked radius is positive,
while support and diameter primitives make zero contributions to its bound. -/
theorem checked_combination_has_escape
    {ps : Array Primitive} {c : LeafRecipe} {l : UpperSealData.Leaf}
    (accepted : leafRecipeCheck ps c l = true) :
    ∃ (j : Fin c.terms.length) (r : RayRecipe),
      ps[(c.terms.get j).id]!.kind = .escape r := by
  by_contra! hNo
  have hZ : (∑ j : Fin c.terms.length, combinationWeight l (c.terms.get j) *
      (termBound ps[(c.terms.get j).id]! (c.terms.get j).occurrence : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    cases hk : ps[(c.terms.get j).id]!.kind with
    | support a b => simp [termBound,correctionError,show ps[c.terms[j.val].id]!.kind = _ from hk]
    | diameter => simp [termBound,correctionError,show ps[c.terms[j.val].id]!.kind = _ from hk]
    | escape r => exact (hNo j r hk).elim
  have hPos := radius_pos (terminal_checked (packed_leaf_checked accepted))
  rw [terminal_radius] at hPos
  change 0 < (UpperSealData.residual l : ℝ) * l.denominator at hPos
  exact hPos.ne' ((checked_bound_real accepted).symm.trans hZ)

/-- Combine all anchored primitive estimate rows using the exact positive rational
weights in a checked packet, then apply the completed-prefix objective upper bound. -/
theorem checked_combination
    {ps : Array Primitive} {c : LeafRecipe} {l : UpperSealData.Leaf}
    {K : Set Plane} {T : LabelTables} (L : GeometricWorld K T)
    (accepted : leafRecipeCheck ps c l = true)
    (hkr : T.kR = (terminal (packedLeaf ps c l)).right.length)
    (hkl : T.kL = (terminal (packedLeaf ps c l)).left.length)
    (hpLo : l.rect.rightLo ≤ L.model.p) (hpHi : L.model.p ≤ l.rect.rightHi)
    (hqLo : l.rect.leftLo ≤ L.model.q) (hqHi : L.model.q ≤ l.rect.leftHi)
    (horders : ∀ ab ∈ l.orders, ab.1 < T.nLab ∧ ab.2 < T.nLab ∧
      L.model.rank ab.1 ≤ L.model.rank ab.2)
    (rows : Fin c.terms.length → Estimate (Label (terminal (packedLeaf ps c l)))
      (fun i => natExt L.witness.path.vertex (L.model.rank i.val)))
    (hrowforce : ∀ j i, (rows j).force i = primitiveForce ps[(c.terms.get j).id]! i.val)
    (hrowbound : ∀ j, (rows j).bound =
      (termBound ps[(c.terms.get j).id]! (c.terms.get j).occurrence : ℝ))
    (hrowescape : ∀ j r, ps[(c.terms.get j).id]!.kind = .escape r →
      (rows j).escapes = true) : False := by
  let w (j : Fin c.terms.length) := combinationWeight l (c.terms.get j)
  have hp (j : Fin c.terms.length) : 0 < w j :=
    combinationWeight_pos accepted (List.get_mem c.terms j)
  have hs : ∃ j, (rows j).escapes = true ∧ 0 < w j := by
    obtain ⟨j,r,hr⟩ := checked_combination_has_escape accepted
    exact ⟨j,hrowescape j r hr,hp j⟩
  have hb : (∑ j, w j * (rows j).bound) =
      (UpperSealData.residual (packedLeaf ps c l) : ℝ) * (packedLeaf ps c l).denominator := by
    simp only [hrowbound]
    exact checked_bound_real accepted
  have hf (i : Label (terminal (packedLeaf ps c l))) :
      (∑ j, w j • (rows j).force i) = force (terminal (packedLeaf ps c l)) i := by
    simp only [hrowforce]
    exact checked_force_real accepted i
  exact impossible_terminal L (packedLeaf ps c l) (packed_leaf_checked accepted) hkr hkl
    hpLo hpHi hqLo hqHi horders rows w (fun j => (hp j).le) hs hb hf

#print axioms checked_combination
end
end UpperSeal


