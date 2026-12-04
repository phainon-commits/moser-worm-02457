import SealActualPrimitive
import SealCombineSound

open Set MoserWorm MoserWorm.UpperBound
open MoserWorm.UpperBound.Certificate MoserWorm.UpperBound.CandidateContact
open RefinedUpper.Terminal UpperSealData

namespace UpperSeal
noncomputable section

/-- Convert verified primitive rows into the finite contact estimate required by the
weighted terminal, using the duplicate floor labels in the actual local world. -/
theorem terminal_from_primitives {ps : Array Primitive} {c : LeafRecipe}
    {l : UpperSealData.Leaf} {K : Set Plane} {T : LabelTables} (L : GeometricWorld K T)
    (accepted : leafRecipeCheck ps c l = true)
    (hkr : T.kR = (terminal (packedLeaf ps c l)).right.length)
    (hkl : T.kL = (terminal (packedLeaf ps c l)).left.length)
    (hpLo : l.rect.rightLo ≤ L.model.p) (hpHi : L.model.p ≤ l.rect.rightHi)
    (hqLo : l.rect.leftLo ≤ L.model.q) (hqHi : L.model.q ≤ l.rect.leftHi)
    (horders : ∀ ab ∈ l.orders, ab.1 < T.nLab ∧ ab.2 < T.nLab ∧
      L.model.rank ab.1 ≤ L.model.rank ab.2)
    (ns : Array UpperSealData.Point) (hn : ns.size = T.nLab)
    (hnorm : ∀ i < T.nLab, ns[i]! = T.normalOf i)
    (hrows : ∀ t ∈ c.terms, exactRowCheck ns ps[t.id]! = true)
    (hrays : ∀ t ∈ c.terms, ∀ r, ps[t.id]!.kind = .escape r →
      let C := convexHull ℝ L.witness.vertices
      (selectedOffset t.occurrence r.side : ℝ) <
        ((rayMultiplier r.side).1 : ℝ) * support C (planeQ (moveNormal r normals[0]!)) +
        ((rayMultiplier r.side).2 : ℝ) * support C (planeQ (moveNormal r normals[1]!)) +
        support C (planeQ (moveNormal r normals[if r.side then 3 else 2]!))) : False := by
  let C := convexHull ℝ L.witness.vertices
  let z (i : ℕ) := natExt L.witness.path.vertex (L.model.rank i)
  let t := terminal (packedLeaf ps c l)
  have hsize : ns.size = (forceList t).length := by
    rw [hn]
    simp [LabelTables.nLab, forceList, hkr, hkl, t] <;> omega
  have hC : IsCompact C := L.witness.finite.isCompact_convexHull ℝ
  have hne : C.Nonempty := ⟨L.witness.path.vertex 0,
    subset_convexHull ℝ _ (L.witness.path.range_eq.subset (mem_range_self 0))⟩
  have hcontact (i : ℕ) (hi : i < ns.size) : support C (planeQ ns[i]!) =
      inner ℝ (planeQ ns[i]!) (z i) := by
    rw [hn] at hi
    rw [hnorm i hi]
    exact (L.model.contacts.supp i hi).symm
  have hmem (i : ℕ) (hi : i < ns.size) : z i ∈ C := by
    exact L.model.contacts.mem i (hn ▸ hi)
  have hfloor : (z 0).re ≤ (z 1).re := L.model.floor_order
  have hpos : 0 < ns.size := by rw [hn]; simp [LabelTables.nLab]
  let e : Fin ns.size ≃ Label t := finCongr hsize
  have es (j : Fin c.terms.length) : ∃ row : Estimate (Label t) (fun k => z k.val),
      (∀ i, row.force i = primitiveForce ps[(c.terms.get j).id]! i.val) ∧
      row.bound = (termBound ps[(c.terms.get j).id]! (c.terms.get j).occurrence : ℝ) ∧
      row.escapes = isEscape ps[(c.terms.get j).id]! := by
    let w := c.terms.get j
    obtain ⟨row,hf,hb,he⟩ := primitive_estimate hC hne (witness_diameter L.witness)
      ns z hcontact hmem hfloor hpos ps[w.id]! (hrows w (List.get_mem _ _))
      w.occurrence (hrays w (List.get_mem _ _))
    let force' (i : Label t) := row.force (e.symm i)
    have sum_eq : (∑ i, inner ℝ (row.force i) (z i.val)) =
        ∑ i, inner ℝ (force' i) (z i.val) := by
      apply Fintype.sum_equiv e
      intro i
      simp only [force',Equiv.symm_apply_apply] <;> rfl
    refine ⟨⟨force', row.bound, row.escapes, sum_eq ▸ row.lower,
      fun h => sum_eq ▸ row.strict h⟩, ?_, hb, he⟩
    intro i
    change row.force (e.symm i) = primitiveForce ps[w.id]! i.val
    rw [hf] <;> rfl
  choose rows hforce hbound hescape using es
  apply checked_combination L accepted hkr hkl hpLo hpHi hqLo hqHi horders rows hforce hbound
  intro j r hr
  rw [hescape]
  unfold isEscape
  rw [hr]

#print axioms terminal_from_primitives
end
end UpperSeal


