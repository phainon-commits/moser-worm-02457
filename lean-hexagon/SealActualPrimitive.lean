import SealEscapeRows
import SealCombineAlgebra

open Set Finset MoserWorm MoserWorm.UpperBound
open UpperSealData
namespace UpperSeal
noncomputable section

theorem primitive_projection (ns : Array UpperSealData.Point) (p : Primitive)
    (checked : exactRowCheck ns p = true) (i : Fin ns.size) :
    planeQ ((UpperSealData.accumulate (0,0) UpperSealData.add ns.size (primitiveCoefficients ns p.kind))[i.val]!) =
      primitiveForce p i.val := by
  have hcoord := List.all_eq_true.mp ((Bool.and_eq_true_iff.mp checked).2) i.val
    (List.mem_range.mpr i.isLt)
  rw [of_decide_eq_true hcoord]
  rw [accumulate_eval (0,0) UpperSealData.add planeQ planeQ_zero planeQ_add ns.size _ i.isLt]
  rw [primitiveForce, sparseForce, List.smul_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨j,x,y⟩ _
  by_cases h : j = i.val
  · simp only [Function.comp_apply, if_pos h]
    apply Complex.ext
    · simp only [Complex.smul_re, smul_eq_mul, planeQ, RefinedUpper.Terminal.plane]
      push_cast
      rw [div_eq_mul_inv, mul_comm]
    · simp only [Complex.smul_im, smul_eq_mul, planeQ, RefinedUpper.Terminal.plane]
      push_cast
      rw [div_eq_mul_inv, mul_comm]
  · simp [Function.comp_apply,h]

private theorem scaledParts_indices {ns : Array UpperSealData.Point} {l : List DirectedPart}
    (h : partIndices ns l = true) (a : ℚ)
    {i : ℕ} {q : UpperSealData.Point} (hq : (i,q) ∈ scaledParts ns l a) :
    i < ns.size := by
  obtain ⟨⟨j,w⟩,hm,he⟩ := List.mem_map.mp hq
  have hj := (of_decide_eq_true (List.all_eq_true.mp h (j,w) hm)).1
  have hi : i = j := (congrArg Prod.fst he).symm
  simpa only [hi] using hj

theorem primitive_indices (ns : Array UpperSealData.Point) (p : Primitive)
    (checked : exactRowCheck ns p = true) :
    ∀ i q, (i,q) ∈ primitiveCoefficients ns p.kind → i < ns.size := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
  intro j q hm
  cases ht : p.kind with
  | support i k =>
    simp only [ht] at h hm
    obtain ⟨hi,hk,_⟩ := of_decide_eq_true h
    simp only [primitiveCoefficients,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with h | h
    · have hji : j = i := congrArg Prod.fst h
      exact hji.symm ▸ hi
    · have hjk : j = k := congrArg Prod.fst h
      exact hjk.symm ▸ hk
  | diameter =>
    simp only [ht] at h hm
    have he : 3 ≤ ns.size := of_decide_eq_true h
    simp only [primitiveCoefficients,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with h | h
    · have hj : j = 1 := congrArg Prod.fst h
      omega
    · have hj : j = 0 := congrArg Prod.fst h
      omega
  | escape r =>
    simp only [ht,rayRecipeCheck,Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨_,h₀⟩,h₁⟩,h₂⟩,_⟩,hLast⟩ := h
    let mu := rayMultiplier r.side
    rw [ht] at hm
    change (j,q) ∈ scaledParts ns r.first mu.1 ++ scaledParts ns r.second mu.2 ++
      scaledParts ns r.last 1 ++ r.correction.toList.map (fun c => (c.label,c.delta)) at hm
    simp only [List.mem_append] at hm
    rcases hm with ((ha|hb)|hc)|hd
    · exact scaledParts_indices h₀ _ ha
    · exact scaledParts_indices h₁ _ hb
    · exact scaledParts_indices h₂ _ hc
    · cases hfix : r.correction with
      | none => simp [hfix] at hd
      | some c =>
        simp [hfix] at hd
        obtain ⟨hj,_⟩ := hd
        rw [hj]
        rw [hfix] at hLast
        have hh := (Bool.and_eq_true_iff.mp hLast).1
        obtain ⟨t,ht,he⟩ := List.any_eq_true.mp hh
        have hl := (of_decide_eq_true he).1
        rw [← hl]
        exact (of_decide_eq_true (List.all_eq_true.mp h₂ t ht)).1

def isEscape (p : Primitive) : Bool := match p.kind with | .escape _ => true | _ => false

theorem primitive_estimate {C : Set Plane} (hC : IsCompact C) (hne : C.Nonempty)
    (hdia : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ 1)
    (ns : Array UpperSealData.Point) (z : ℕ → Plane)
    (contact : ∀ i < ns.size, support C (planeQ ns[i]!) = inner ℝ (planeQ ns[i]!) (z i))
    (hmem : ∀ i < ns.size, z i ∈ C) (hfloor : (z 0).re ≤ (z 1).re)
    (hsize : 0 < ns.size) (p : Primitive) (checked : exactRowCheck ns p = true) (node : ℕ)
    (hEscape : ∀ r, p.kind = .escape r → (selectedOffset node r.side : ℝ) <
      ((rayMultiplier r.side).1 : ℝ) * support C (planeQ (moveNormal r normals[0]!)) +
      ((rayMultiplier r.side).2 : ℝ) * support C (planeQ (moveNormal r normals[1]!)) +
      support C (planeQ (moveNormal r normals[if r.side then 3 else 2]!))) :
    ∃ row : Estimate (Fin ns.size) (fun i => z i.val),
      row.force = (fun i => primitiveForce p i.val) ∧
      row.bound = (termBound p node : ℝ) ∧ row.escapes = isEscape p := by
  have hobj := sparseObjective_eq_sum (ns := ns) z _ (primitive_indices ns p checked)
  simp_rw [primitive_projection ns p checked] at hobj
  have hp := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).2
  have hcommon : (termBound p node : ℝ) ≤ sparseObjective z (primitiveCoefficients ns p.kind) ∧
      (isEscape p = true → (termBound p node : ℝ) <
        sparseObjective z (primitiveCoefficients ns p.kind)) := by
    cases he : p.kind with
    | support i j =>
      simp only [he] at hp
      obtain ⟨hi,hj,_⟩ := of_decide_eq_true hp
      have hl := le_support hC (hmem j hj) (planeQ ns[i]!)
      rw [contact i hi] at hl
      have hform : sparseObjective z (primitiveCoefficients ns (.support i j)) =
          inner ℝ (planeQ ns[i]!) (z i) - inner ℝ (planeQ ns[i]!) (z j) := by
        simp [primitiveCoefficients,sparseObjective,sub_eq_add_neg] <;> ring
      rw [hform]
      exact ⟨by simpa [termBound,correctionError,he] using sub_nonneg.mpr hl,
        by simp [isEscape,he]⟩
    | diameter =>
      have hform : sparseObjective z (primitiveCoefficients ns .diameter) =
          (z 1).re - (z 0).re := by
        simp [primitiveCoefficients,sparseObjective,planeQ,sub_eq_add_neg]
      rw [hform]
      exact ⟨by simpa [termBound,correctionError,he] using sub_nonneg.mpr hfloor,
        by simp [isEscape,he]⟩
    | escape r =>
      simp only [he] at hp
      have h := escaped_recipe_lower hC hne hdia ns z contact hmem hsize r hp _
        (hEscape r he)
      have h' : (termBound p node : ℝ) < sparseObjective z (primitiveCoefficients ns (.escape r)) := by
        simpa [he, termBound, correctionError] using h
      exact ⟨h'.le,fun _ => h'⟩
  rw [hobj] at hcommon
  exact ⟨⟨_,_,_,hcommon.1,hcommon.2⟩,rfl,rfl,rfl⟩

#print axioms primitive_estimate
end
end UpperSeal
