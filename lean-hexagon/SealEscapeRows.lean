import SealSparseObjective

open Set MoserWorm MoserWorm.UpperBound
open UpperSealData
namespace UpperSeal
noncomputable section

/-- A primitive ray's certificate claims a lower bound in one actual rigid placement. -/
theorem escaped_recipe_lower {C : Set Plane} (hC : IsCompact C) (hne : C.Nonempty)
    (hdia : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ 1)
    (ns : Array UpperSealData.Point) (z : ℕ → Plane)
    (contact : ∀ i < ns.size, support C (planeQ ns[i]!) = inner ℝ (planeQ ns[i]!) (z i))
    (hmem : ∀ i < ns.size, z i ∈ C)
    (hsize : 0 < ns.size) (r : RayRecipe) (hr : rayRecipeCheck ns r = true)
    (offset : ℝ)
    (hEscape : offset <
      ((rayMultiplier r.side).1 : ℝ) * support C (planeQ (moveNormal r normals[0]!)) +
      ((rayMultiplier r.side).2 : ℝ) * support C (planeQ (moveNormal r normals[1]!)) +
      support C (planeQ (moveNormal r normals[if r.side then 3 else 2]!))) :
    offset - ((r.correction.map Correction.epsilon).getD 0 : ℝ) <
      sparseObjective z (primitiveCoefficients ns (.escape r)) := by
  let mu := rayMultiplier r.side
  have hm : rayGuards r.side = true := by
    cases h : r.side
    · exact ray_guards_checked.1
    · exact ray_guards_checked.2
  obtain ⟨hμ₀,hμ₁,_⟩ := of_decide_eq_true hm
  have ha : 0 ≤ (mu.1 : ℝ) := by exact_mod_cast hμ₀.le
  have hb : 0 ≤ (mu.2 : ℝ) := by exact_mod_cast hμ₁.le
  simp only [rayRecipeCheck, Bool.and_eq_true] at hr
  obtain ⟨⟨⟨⟨⟨_,h₀⟩,h₁⟩,h₂⟩,hEq⟩,hLast⟩ := hr
  obtain ⟨he0,he1⟩ := of_decide_eq_true hEq
  have h0 := sparse_part_support hC hne hdia ns z contact hmem r.first h₀ 0 hsize 0 0 (by simp)
  have h1 := sparse_part_support hC hne hdia ns z contact hmem r.second h₁ 0 hsize 0 0 (by simp)
  simp only [he0,he1,add_zero,inner_zero_left] at h0 h1
  have h0' := mul_le_mul_of_nonneg_left h0 ha
  have h1' := mul_le_mul_of_nonneg_left h1 hb
  change offset - ((r.correction.map Correction.epsilon).getD 0 : ℝ) <
    sparseObjective z (scaledParts ns r.first mu.1 ++ scaledParts ns r.second mu.2 ++
      scaledParts ns r.last 1 ++ r.correction.toList.map (fun c => (c.label,c.delta)))
  simp only [sparseObjective_append]
  rw [sparseObjective_scaledParts ns r.first mu.1, sparseObjective_scaledParts ns r.second mu.2]
  cases hfix : r.correction with
  | none =>
    rw [hfix] at hLast
    have he2 := of_decide_eq_true hLast
    have h2 := sparse_part_support hC hne hdia ns z contact hmem r.last h₂ 0 hsize 0 0 (by simp)
    simp only [he2,add_zero,inner_zero_left] at h2
    have hz : sparseObjective z [] = 0 := rfl
    simp only [hfix, Option.map_none, Option.getD_none, Rat.cast_zero, sub_zero,
      Option.toList_none, List.map_nil, hz, add_zero]
    linarith only [hEscape,h0',h1',h2]
  | some c =>
    rw [hfix] at hLast
    obtain ⟨hanchor,hproof⟩ := Bool.and_eq_true_iff.mp hLast
    obtain ⟨p,hp,hw⟩ := List.any_eq_true.mp hanchor
    obtain ⟨hp_c,_⟩ := of_decide_eq_true hw
    have hc := (of_decide_eq_true (List.all_eq_true.mp h₂ p hp)).1
    rw [hp_c] at hc
    obtain ⟨hε,hδ,he2⟩ := of_decide_eq_true hproof
    have h2 := sparse_part_support hC hne hdia ns z contact hmem r.last h₂
      c.label hc (planeQ c.delta) (c.epsilon : ℝ) (correction_norm c.delta c.epsilon hε hδ)
    rw [← planeQ_add,he2] at h2
    have hz : sparseObjective z [(c.label,c.delta)] = inner ℝ (planeQ c.delta) (z c.label) := by
      simp [sparseObjective]
    simp only [hfix, Option.map_some, Option.getD_some, Option.toList_some,
      List.map_cons, List.map_nil, hz]
    linarith only [hEscape,h0',h1',h2]

#print axioms escaped_recipe_lower
end
end UpperSeal
