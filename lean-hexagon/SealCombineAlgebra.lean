import SealPrimitiveChecks
import TerminalSound
import Mathlib.Data.List.OfFn

open Set Finset
open RefinedUpper.Terminal

namespace UpperSeal

open UpperSealData
noncomputable section

def sparseForce (xs : List (ℕ × Force)) (i : ℕ) : ℂ :=
  (xs.map fun (j,v) => if j = i then plane v else 0).sum

def primitiveForce (p : Primitive) (i : ℕ) : ℂ :=
  ((p.denominator : ℝ)⁻¹) • sparseForce p.forces i

def correctionError (p : Primitive) : ℚ :=
  match p.kind with
  | .escape r => (r.correction.map Correction.epsilon).getD 0
  | _ => 0

def selectedOffset (occurrence : ℕ) (side : Bool) : ℚ :=
  if side then (nodeOffsets occurrence).2 else (nodeOffsets occurrence).1

def termBound (p : Primitive) (occurrence : ℕ) : ℚ :=
  (match p.kind with
   | .escape r => selectedOffset occurrence r.side
   | _ => 0) - correctionError p

def combinationWeight (l : UpperSealData.Leaf) (t : WeightedPrimitive) : ℝ :=
  (t.weight : ℝ) * (l.denominator : ℝ) / (l.offsetDenominator : ℝ)

theorem recipe_term_accepted {ps : Array Primitive} {c : LeafRecipe} {l : UpperSealData.Leaf}
    (accepted : leafRecipeCheck ps c l = true) {t : WeightedPrimitive} (ht : t ∈ c.terms) :
    t.id < ps.size ∧ 0 < t.weight ∧ ps[t.id]!.table = c.table ∧
      l.denominator % (l.offsetDenominator * ps[t.id]!.denominator) = 0 := by
  have hc := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp accepted).1).1
  exact of_decide_eq_true ((List.all_eq_true.mp hc) t ht)

theorem packed_leaf_checked {ps : Array Primitive} {c : LeafRecipe} {l : UpperSealData.Leaf}
    (accepted : leafRecipeCheck ps c l = true) :
    leafCheck (packedLeaf ps c l) = true :=
  (Bool.and_eq_true_iff.mp accepted).2

theorem recipe_den_pos {ps : Array Primitive} {c : LeafRecipe} {l : UpperSealData.Leaf}
    (accepted : leafRecipeCheck ps c l = true) : 0 < l.denominator ∧ 0 < l.offsetDenominator := by
  have h := packed_leaf_checked accepted
  have hh := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1
  have hhh := of_decide_eq_true hh
  exact ⟨hhh.1,hhh.2.1⟩

theorem combinationWeight_pos {ps : Array Primitive} {c : LeafRecipe} {l : UpperSealData.Leaf}
    (accepted : leafRecipeCheck ps c l = true) {t : WeightedPrimitive} (ht : t ∈ c.terms) :
    0 < combinationWeight l t := by
  obtain ⟨hden,hoff⟩ := recipe_den_pos accepted
  have hw := (recipe_term_accepted accepted ht).2.1
  unfold combinationWeight
  positivity

private theorem foldl_sum {α β : Type*} [AddMonoid β]
    (xs : List α) (f : α → β) (a : β) :
    xs.foldl (fun b x => b+f x) a = a+(xs.map f).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons, ih, add_assoc]

private theorem offset_sum_expand (ps : Array Primitive) (ts : List WeightedPrimitive) :
    ((weightedOffsets ps ⟨0,ts⟩).map
        (fun (i,s,w) => (w : ℚ) * selectedOffset i s)).sum =
      (ts.map fun t => (t.weight : ℚ) *
        match ps[t.id]!.kind with
        | .escape r => selectedOffset t.occurrence r.side
        | _ => 0).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases hk : ps[t.id]!.kind with
    | support i j => simpa [weightedOffsets,hk] using ih
    | diameter => simpa [weightedOffsets,hk] using ih
    | escape r =>
      cases hs : r.side <;>
        simp [weightedOffsets,hk,hs,List.sum_append] at ih ⊢ <;>
        linear_combination ih

private theorem error_sum_expand (ps : Array Primitive) (ts : List WeightedPrimitive) :
    weightedError ps ⟨0,ts⟩ =
      (ts.map fun t => (t.weight : ℚ) * correctionError ps[t.id]!).sum := by
  unfold weightedError
  trans (ts.foldl (fun (a : ℚ) (t : WeightedPrimitive) => a +
    (t.weight : ℚ) * correctionError ps[t.id]!) 0)
  · congr 1
    funext a t
    cases hk : ps[t.id]!.kind <;> simp [correctionError,hk]
  · rw [foldl_sum,zero_add]

private theorem bound_sum_sub (ps : Array Primitive) (ts : List WeightedPrimitive) :
    (ts.map fun t => (t.weight : ℚ) * termBound ps[t.id]! t.occurrence).sum =
      ((weightedOffsets ps ⟨0,ts⟩).map
        (fun (i,s,w) => (w : ℚ) * selectedOffset i s)).sum -
      weightedError ps ⟨0,ts⟩ := by
  rw [offset_sum_expand,error_sum_expand]
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons,termBound,mul_sub] at *
    rw [ih]
    ring

theorem bound_sum_residual {ps : Array Primitive} {c : LeafRecipe} {l : UpperSealData.Leaf}
    (accepted : leafRecipeCheck ps c l = true) :
    (c.terms.map fun t => (t.weight : ℚ) * termBound ps[t.id]! t.occurrence).sum =
       UpperSealData.residual l * (l.offsetDenominator : ℚ) := by
  have hoffNat := (recipe_den_pos accepted).2
  have hoff : (l.offsetDenominator : ℚ) ≠ 0 := by positivity
  obtain ⟨ho,he,-⟩ := checkedLeafRecipe accepted
  rcases c with ⟨table,ts⟩
  simp only at ho he ⊢
  rw [bound_sum_sub]
  change weightedOffsets ps ⟨0,ts⟩ = l.offsetTerms at ho
  change weightedError ps ⟨0,ts⟩ = l.error * (l.offsetDenominator : ℚ) at he
  rw [ho, he]
  unfold UpperSealData.residual
  simp only [selectedOffset, foldl_sum,zero_add]
  field_simp

private theorem sum_ofFn_map {α β : Type*} [AddCommMonoid β] (f : α → β) (xs : List α) :
    (∑ j : Fin xs.length, f (xs.get j)) = (xs.map f).sum := by
  rw [← List.sum_ofFn]
  change (List.ofFn fun j : Fin xs.length => f xs[j.val]).sum = _
  rw [List.ofFn_getElem_eq_map]

theorem checked_bound_real {ps : Array Primitive} {c : LeafRecipe} {l : UpperSealData.Leaf}
    (accepted : leafRecipeCheck ps c l = true) :
    (∑ j : Fin c.terms.length, combinationWeight l (c.terms.get j) *
      (termBound ps[(c.terms.get j).id]! (c.terms.get j).occurrence : ℝ)) =
      (UpperSealData.residual l : ℝ) * l.denominator := by
  have hoffNat := (recipe_den_pos accepted).2
  have hoff : (l.offsetDenominator : ℝ) ≠ 0 := by positivity
  have hRat := bound_sum_residual accepted
  have hc : (∑ j : Fin c.terms.length, ((c.terms.get j).weight : ℝ) *
      (termBound ps[(c.terms.get j).id]! (c.terms.get j).occurrence : ℝ)) =
      (UpperSealData.residual l : ℝ) * l.offsetDenominator := by
    have he := congrArg (fun x : ℚ => (x : ℝ)) hRat
    rw [← sum_ofFn_map] at he
    push_cast at he
    exact he
  calc
    _ = (∑ j : Fin c.terms.length, ((c.terms.get j).weight : ℝ) *
      (termBound ps[(c.terms.get j).id]! (c.terms.get j).occurrence : ℝ)) *
      ((l.denominator : ℝ) / (l.offsetDenominator : ℝ)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      unfold combinationWeight
      ring
    _ = _ := by rw [hc]; field_simp


private theorem plane_force_add (x y : Force) : plane (fAdd x y) = plane x + plane y := by
  apply Complex.ext <;> simp [plane,fAdd]

private theorem plane_force_scale (a : ℕ) (x : Force) :
    plane (((a : ℤ)*x.1,(a : ℤ)*x.2)) = (a : ℝ) • plane x := by
  apply Complex.ext <;> simp [plane]

private theorem sparse_force_scale (a : ℕ) (xs : List (ℕ × Force)) (i : ℕ) :
    sparseForce (xs.map (fun (j,x) => (j,((a : ℤ)*x.1,(a : ℤ)*x.2)))) i =
      (a : ℝ) • sparseForce xs i := by
  induction xs with
  | nil => simp [sparseForce]
  | cons x xs ih =>
    rcases x with ⟨j,x⟩
    change (if j = i then plane (((a : ℤ)*x.1,(a : ℤ)*x.2)) else 0) +
      sparseForce (xs.map (fun (j,x) => (j,((a : ℤ)*x.1,(a : ℤ)*x.2)))) i =
      (a : ℝ) • ((if j = i then plane x else 0) + sparseForce xs i)
    rw [ih,smul_add]
    by_cases h : j = i <;> simp [h,plane_force_scale]

private theorem sparse_force_append (xs ys : List (ℕ × Force)) (i : ℕ) :
    sparseForce (xs++ys) i = sparseForce xs i + sparseForce ys i := by
  simp [sparseForce,List.sum_append]

theorem recipe_primitive_den_pos
    {ps : Array Primitive} {c : LeafRecipe} {l : UpperSealData.Leaf}
    (accepted : leafRecipeCheck ps c l = true) {t : WeightedPrimitive} (ht : t ∈ c.terms) :
    0 < ps[t.id]!.denominator := by
  have hd := (recipe_term_accepted accepted ht).2.2.2
  have hl := (recipe_den_pos accepted).1
  by_contra h
  have hzero : ps[t.id]!.denominator = 0 := Nat.eq_zero_of_not_pos h
  simp [hzero] at hd
  omega

private theorem checked_factor_real
    {ps : Array Primitive} {c : LeafRecipe} {l : UpperSealData.Leaf}
    (accepted : leafRecipeCheck ps c l = true) {t : WeightedPrimitive} (ht : t ∈ c.terms) :
    ((l.denominator / (l.offsetDenominator * ps[t.id]!.denominator) * t.weight : ℕ) : ℝ) =
      combinationWeight l t * (ps[t.id]!.denominator : ℝ)⁻¹ := by
  have hoffNat := (recipe_den_pos accepted).2
  have hoff : (l.offsetDenominator : ℝ) ≠ 0 := by positivity
  have hpNat := recipe_primitive_den_pos accepted ht
  have hp : (ps[t.id]!.denominator : ℝ) ≠ 0 := by positivity
  have hd := (recipe_term_accepted accepted ht).2.2.2
  have he := congrArg (fun n : ℕ => (n : ℝ)) (normalizedFactor (w := t.weight) hd)
  push_cast at he
  unfold combinationWeight
  field_simp
  push_cast
  nlinarith only [he]

theorem checked_sparse_combination
    {ps : Array Primitive} {c : LeafRecipe} {l : UpperSealData.Leaf}
    (accepted : leafRecipeCheck ps c l = true) (i : ℕ) :
    sparseForce (packedLeaf ps c l).forces i =
      ∑ j : Fin c.terms.length, combinationWeight l (c.terms.get j) •
        primitiveForce ps[(c.terms.get j).id]! i := by
  rw [sum_ofFn_map (fun t : WeightedPrimitive => combinationWeight l t • primitiveForce ps[t.id]! i) c.terms]
  have step (ts : List WeightedPrimitive) (h : ∀ t ∈ ts, t ∈ c.terms) :
      sparseForce (combinedForces ps ⟨c.table,ts⟩ l.denominator l.offsetDenominator) i =
        (ts.map fun t => combinationWeight l t • primitiveForce ps[t.id]! i).sum := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      have atTerm := h t (by simp)
      simp only [combinedForces,List.flatMap_cons,List.map_cons,List.sum_cons]
      rw [sparse_force_append, sparse_force_scale, checked_factor_real accepted atTerm,
        mul_smul, ← ih (fun t ht => h t (by simp [ht]))]
      rfl
  exact step c.terms (fun _ h => h)

private theorem fold_modify_size (xs : List (ℕ × Force)) (a : Array Force) :
    (xs.foldl (fun a (i,p) => a.modify i (fAdd p)) a).size = a.size := by
  induction xs generalizing a with
  | nil => rfl
  | cons b rest ih => rcases b with ⟨j,p⟩; simp [List.foldl_cons,ih]

theorem force_array_sparse (l : UpperSealData.Leaf) {i : ℕ} (hi : i < labels l) :
    plane (forceArray l)[i]! = sparseForce l.forces i := by
  have step (xs : List (ℕ × Force)) (a : Array Force) (ha : i < a.size) :
      plane ((xs.foldl (fun a (j,p) => a.modify j (fAdd p)) a)[i]!) =
        plane a[i]! + sparseForce xs i := by
    induction xs generalizing a with
    | nil => simp [sparseForce]
    | cons b xs ih =>
      rcases b with ⟨j,p⟩
      rw [List.foldl_cons,ih _ (by simp; omega)]
      have hm : i < (a.modify j (fAdd p)).size := by simpa using ha
      rw [getElem!_pos (a.modify j (fAdd p)) i hm,getElem!_pos a i ha,Array.getElem_modify]
      by_cases hji : j = i
      · subst j
        simp [sparseForce,plane_force_add,add_assoc,add_left_comm]
      · simp [sparseForce,hji]
  have hz : plane (0,0) = 0 := by apply Complex.ext <;> simp [plane]
  simpa [forceArray,getElem!_pos,hi,hz] using
    step l.forces (Array.replicate (labels l) (0,0)) (by simpa using hi)

theorem terminal_label_count (l : UpperSealData.Leaf) :
    (forceList (terminal l)).length = labels l := by
  simp [terminal,forceList,labels]; omega

theorem terminal_force_array (l : UpperSealData.Leaf) (i : Label (terminal l)) :
    force (terminal l) i = plane (forceArray l)[i.val]! := by
  have hi : i.val < labels l := (terminal_label_count l) ▸ i.isLt
  unfold force
  simp only [forceList,terminal]
  by_cases ha : i.val < 3 + l.rightCount
  · rw [List.getElem_append_left (by simp; omega)]
    by_cases hb : i.val < 3
    · rw [List.getElem_append_left (by simpa using hb)]
      have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases h with h|h|h <;> simp [h]
    · rw [List.getElem_append_right (by simpa using hb)]
      simp only [List.length_cons,List.length_nil,List.getElem_map,List.getElem_range]
      congr 2
      omega
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_append,List.length_cons,List.length_nil,List.length_map,List.length_range,
      List.getElem_map,List.getElem_range]
    congr 2
    omega

theorem checked_force_real
    {ps : Array Primitive} {c : LeafRecipe} {l : UpperSealData.Leaf}
    (accepted : leafRecipeCheck ps c l = true) (i : Label (terminal (packedLeaf ps c l))) :
    (∑ j : Fin c.terms.length, combinationWeight l (c.terms.get j) •
        primitiveForce ps[(c.terms.get j).id]! i.val) =
      force (terminal (packedLeaf ps c l)) i := by
  rw [terminal_force_array,force_array_sparse,checked_sparse_combination accepted]
  exact (terminal_label_count (packedLeaf ps c l)) ▸ i.isLt

end
end UpperSeal

