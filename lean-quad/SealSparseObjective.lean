import SealPrimitiveSemantics

open Set Finset MoserWorm MoserWorm.UpperBound
open UpperSealData
namespace UpperSeal
noncomputable section

/-- A sparse linear form, evaluated on the named support contacts. -/
def sparseObjective (z : ℕ → Plane) (terms : List (ℕ × UpperSealData.Point)) : ℝ :=
  (terms.map fun (i,p) => inner ℝ (planeQ p) (z i)).sum

@[simp] theorem sparseObjective_append (z : ℕ → Plane)
    (xs ys : List (ℕ × UpperSealData.Point)) :
    sparseObjective z (xs ++ ys) = sparseObjective z xs + sparseObjective z ys := by
  simp [sparseObjective]

theorem sparseObjective_eq_sum {ns : Array UpperSealData.Point} (z : ℕ → Plane)
    (xs : List (ℕ × UpperSealData.Point)) (hx : ∀ i p, (i,p) ∈ xs → i < ns.size) :
    sparseObjective z xs =
      ∑ i : Fin ns.size, inner ℝ (planeQ ((UpperSealData.accumulate (0,0) UpperSealData.add ns.size xs)[i.val]!)) (z i.val) := by
  simp_rw [accumulate_eval (0,0) UpperSealData.add planeQ planeQ_zero planeQ_add ns.size xs
    (Fin.isLt _)]
  induction xs with
  | nil => simp [sparseObjective]
  | cons entry xs ih =>
    rcases entry with ⟨j,p⟩
    have hj := hx j p (List.mem_cons_self ..)
    have hsub : ∀ i q, (i,q) ∈ xs → i < ns.size := fun i q h => hx i q (List.mem_cons_of_mem _ h)
    rw [show sparseObjective z ((j,p) :: xs) =
      inner ℝ (planeQ p) (z j) + sparseObjective z xs by rfl]
    simp only [List.map_cons, List.sum_cons, inner_add_left, Finset.sum_add_distrib]
    rw [ih hsub]
    congr 1
    let j' : Fin ns.size := ⟨j,hj⟩
    rw [Finset.sum_eq_single j']
    · simp [j']
    · intro b _ hb
      have hne : j ≠ b.val := fun h => hb (Fin.ext h.symm)
      simp [hne]
    · simp

def scaledParts (ns : Array UpperSealData.Point) (ps : List DirectedPart) (a : ℚ) :
    List (ℕ × UpperSealData.Point) :=
  ps.map (fun (i,w) => (i, UpperSealData.smul (a*w) ns[i]!))

theorem sparseObjective_scaledParts (ns : Array UpperSealData.Point) (ps : List DirectedPart)
    (a : ℚ) (z : ℕ → Plane) :
    sparseObjective z (scaledParts ns ps a) =
      (a : ℝ) * sparseObjective z (scaledParts ns ps 1) := by
  induction ps with
  | nil => simp [scaledParts, sparseObjective]
  | cons entry xs ih =>
    rcases entry with ⟨j,w⟩
    simp only [scaledParts, List.map_cons, sparseObjective, List.sum_cons, planeQ_smul,
      real_inner_smul_left, Rat.cast_mul, Rat.cast_one, one_mul] at ih ⊢
    rw [ih]
    ring

/-- Support bound from the positive part plus a single possible diameter correction. -/
theorem sparse_part_support {C : Set Plane} (hC : IsCompact C) (hne : C.Nonempty)
    (hdia : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ 1)
    (ns : Array UpperSealData.Point) (z : ℕ → Plane)
    (contact : ∀ i < ns.size, support C (planeQ ns[i]!) = inner ℝ (planeQ ns[i]!) (z i))
    (hmem : ∀ i < ns.size, z i ∈ C)
    (ps : List DirectedPart) (positive : partIndices ns ps = true)
    (j : ℕ) (hj : j < ns.size) (δ : Plane) (e : ℝ) (he : ‖δ‖ ≤ e) :
    support C (planeQ (partSum ns ps) + δ) ≤
      sparseObjective z (scaledParts ns ps 1) + inner ℝ δ (z j) + e := by
  have hpart (x : Plane) (hx : x ∈ C) : inner ℝ (planeQ (partSum ns ps)) x ≤
      sparseObjective z (scaledParts ns ps 1) := by
    rw [partSum_plane]
    induction ps with
    | nil => simp [scaledParts, sparseObjective]
    | cons entry xs ih =>
      rcases entry with ⟨i,w⟩
      simp only [partIndices, List.all_cons, Bool.and_eq_true] at positive
      obtain ⟨hi, hw⟩ := of_decide_eq_true positive.1
      have hW : 0 ≤ (w : ℝ) := by exact_mod_cast hw
      have hb := le_support hC hx (planeQ ns[i]!)
      rw [contact i hi] at hb
      have hwe := mul_le_mul_of_nonneg_left hb hW
      have ht := ih positive.2
      simp only [scaledParts, List.map_cons, List.sum_cons, inner_add_left,
        real_inner_smul_left, sparseObjective, one_mul, planeQ_smul] at ht ⊢
      exact add_le_add hwe ht
  obtain ⟨x, hx, hex⟩ := support_attained hC hne (planeQ (partSum ns ps) + δ)
  have hshift : inner ℝ δ x - inner ℝ δ (z j) ≤ e := by
    rw [← inner_sub_right]
    have hd : ‖x-z j‖ ≤ 1 := by rw [← dist_eq_norm]; exact hdia x hx _ (hmem j hj)
    exact (real_inner_le_norm δ (x-z j)).trans
      ((mul_le_mul_of_nonneg_left hd (norm_nonneg δ)).trans (by simpa using he))
  rw [← hex, inner_add_left]
  linarith only [hpart x hx,hshift]

#print axioms sparseObjective_eq_sum
#print axioms sparse_part_support
end
end UpperSeal
