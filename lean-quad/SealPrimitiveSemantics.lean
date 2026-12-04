import SealPrimitiveChecks
import SealEstimate

open Set Finset MoserWorm MoserWorm.UpperBound

namespace UpperSeal

open UpperSealData
noncomputable section

def planeQ (q : UpperSealData.Point) : Plane := ⟨q.1,q.2⟩

@[simp] theorem planeQ_zero : planeQ (0,0) = 0 := by apply Complex.ext <;> simp [planeQ]

@[simp] theorem planeQ_add (a b : UpperSealData.Point) :
    planeQ (UpperSealData.add a b) = planeQ a + planeQ b := by
  apply Complex.ext <;> simp [planeQ, UpperSealData.add]

@[simp] theorem planeQ_smul (w : ℚ) (n : UpperSealData.Point) :
    planeQ (UpperSealData.smul w n) = (w : ℝ) • planeQ n := by
  apply Complex.ext <;> simp [planeQ, UpperSealData.smul]

private theorem accumulate_size {α : Type*} [Inhabited α] (plus : α → α → α)
    (xs : List (ℕ × α)) (a : Array α) :
    (xs.foldl (fun a (i,p) => a.modify i (plus p)) a).size = a.size := by
  induction xs generalizing a with
  | nil => rfl
  | cons b rest ih =>
    rcases b with ⟨j,p⟩
    simp [List.foldl_cons, ih]

/-- One coordinate of a sparse array sum. The proof also covers duplicate entries. -/
theorem accumulate_eval {α β : Type*} [Inhabited α] [AddCommMonoid β]
    (zero : α) (plus : α → α → α) (eval : α → β)
    (hz : eval zero = 0) (hp : ∀ x y, eval (plus x y) = eval x + eval y)
    (n : ℕ) (xs : List (ℕ × α)) {i : ℕ} (hi : i < n) :
    eval ((accumulate zero plus n xs)[i]!) =
      (xs.map fun (j,p) => if j = i then eval p else 0).sum := by
  have fold (ys : List (ℕ × α)) (a : Array α) (ha : i < a.size) :
      eval ((ys.foldl (fun a (j,p) => a.modify j (plus p)) a)[i]!) =
        eval (a[i]!) + (ys.map fun (j,p) => if j = i then eval p else 0).sum := by
    induction ys generalizing a with
    | nil => simp
    | cons b ys ih =>
      rcases b with ⟨j,p⟩
      rw [List.foldl_cons, ih _ (by simpa using ha)]
      have he : eval ((a.modify j (plus p))[i]!) =
          eval (a[i]!) + (if j = i then eval p else 0) := by
        have hm : i < (a.modify j (plus p)).size := by simpa using ha
        rw [getElem!_pos (a.modify j (plus p)) i hm, getElem!_pos a i ha, Array.getElem_modify]
        by_cases hji : j = i
        · subst j
          simp [hp, add_comm]
        · simp [hji, Ne.symm hji]
      rw [he]
      simp [add_assoc]
  have hf := fold xs (Array.replicate n zero) (by simpa using hi)
  simpa [UpperSealData.accumulate, getElem!_pos, hi, hz] using hf

theorem partSum_plane (ns : Array UpperSealData.Point) (xs : List DirectedPart) :
    planeQ (partSum ns xs) =
      (xs.map fun (i,w) => (w : ℝ) • planeQ ns[i]!).sum := by
  have step (ys : List DirectedPart) (a : UpperSealData.Point) :
      planeQ (ys.foldl (fun acc (i,w) => UpperSealData.add acc (UpperSealData.smul w ns[i]!)) a) =
        planeQ a + (ys.map fun (i,w) => (w : ℝ) • planeQ ns[i]!).sum := by
    induction ys generalizing a with
    | nil => simp
    | cons p ys ih =>
      rcases p with ⟨i,w⟩
      simp [List.foldl_cons, ih, add_assoc]
  simpa [partSum] using step xs (0,0)

theorem dotQ_norm (q : UpperSealData.Point) : ‖planeQ q‖ ^ 2 = (UpperSealData.dot q q : ℝ) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [planeQ, UpperSealData.dot]

theorem correction_norm (q : UpperSealData.Point) (e : ℚ) (he : 0 ≤ e)
    (h : UpperSealData.dot q q ≤ e * e) : ‖planeQ q‖ ≤ (e : ℝ) := by
  have hsq : ‖planeQ q‖ ^ 2 ≤ (e : ℝ) ^ 2 := by
    rw [dotQ_norm, pow_two]
    exact_mod_cast h
  exact le_of_pow_le_pow_left₀ two_ne_zero (by exact_mod_cast he) hsq

#print axioms accumulate_eval
#print axioms partSum_plane
#print axioms correction_norm
end
end UpperSeal
