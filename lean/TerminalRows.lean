import TerminalSound
import Mathlib.Data.Complex.BigOperators

namespace RefinedUpper.Terminal

open Finset
open scoped BigOperators

noncomputable section

/-- The integer projection of the sparse row system, in Checker label order.
The entries already include each row's integral common-denominator factor. -/
structure RowProjection (l : Leaf) (n : Nat) where
  weights : Fin n → Nat
  entries : Fin n → Label l → Vec
  escapes : Fin n → Nat
  aggregate : ∀ k : Label l, (forceList l)[k.val] =
    (∑ r, (weights r : Int) * (entries r k).1,
     ∑ r, (weights r : Int) * (entries r k).2)
  escapes_sum : l.boundNum = ((∑ r, weights r * escapes r : Nat) : Int)

def rowObjective {l : Leaf} {n : Nat} (p : RowProjection l n) (r : Fin n)
    (z : Label l → ℂ) : ℝ := ∑ k, inner ℝ (plane (p.entries r k)) (z k)

def rowThreshold {l : Leaf} {n : Nat} (p : RowProjection l n) (r : Fin n) : ℝ :=
  (p.escapes r : ℝ) * ((l.forceFactor : ℝ) / l.offsetDen)

theorem force_eq_weighted_rows {l : Leaf} {n : Nat} (p : RowProjection l n)
    (k : Label l) : force l k =
      ∑ r, (p.weights r : ℝ) • plane (p.entries r k) := by
  unfold force
  rw [p.aggregate]
  apply Complex.ext
  · simp [plane, Complex.re_sum]
  · simp [plane, Complex.im_sum]

theorem objective_eq_weighted_rows {l : Leaf} {n : Nat} (p : RowProjection l n)
    (rank : Label l → Nat) (v : Nat → ℂ) :
    objective l rank v = ∑ r, (p.weights r : ℝ) * rowObjective p r (fun k => v (rank k)) := by
  simp only [objective, force_eq_weighted_rows p, sum_inner, real_inner_smul_left]
  rw [sum_comm]
  simp only [rowObjective, mul_sum]

theorem radius_eq_weighted_thresholds {l : Leaf} {n : Nat} (p : RowProjection l n) :
    radius l = ∑ r, (p.weights r : ℝ) * rowThreshold p r := by
  unfold radius rowThreshold
  rw [p.escapes_sum]
  push_cast
  rw [mul_div_assoc, Finset.sum_mul]
  apply sum_congr rfl
  intro r _
  ring

theorem positive_escape {l : Leaf} {n : Nat} (accepted : check l = true)
    (p : RowProjection l n) : ∃ r, 0 < p.weights r ∧ 0 < p.escapes r := by
  by_contra h
  have hz : (∑ r, p.weights r * p.escapes r) = 0 := by
    apply sum_eq_zero
    intro r _
    by_cases hw : 0 < p.weights r
    · have he : ¬ 0 < p.escapes r := fun he => h ⟨r,hw,he⟩
      simp [Nat.eq_zero_of_not_pos he]
    · simp [Nat.eq_zero_of_not_pos hw]
  have hn := (check_data accepted).2.1
  rw [p.escapes_sum, hz] at hn
  exact (Int.lt_irrefl 0) hn

/-- A row holds at the actual contacts, strictly for escape rows. -/
def RowsHold {l : Leaf} {n : Nat} (p : RowProjection l n) (z : Label l → ℂ) : Prop :=
  ∀ r, rowThreshold p r ≤ rowObjective p r z ∧
    (0 < p.escapes r → rowThreshold p r < rowObjective p r z)

theorem radius_lt_objective {l : Leaf} {n : Nat} (accepted : check l = true)
    (rows : RowProjection l n) (rank : Label l → Nat) (v : Nat → ℂ)
    (holds : RowsHold rows (fun k => v (rank k))) :
    radius l < objective l rank v := by
  rw [objective_eq_weighted_rows rows, radius_eq_weighted_thresholds rows]
  apply sum_lt_sum
  · intro r _
    exact mul_le_mul_of_nonneg_left (holds r).1 (by positivity)
  · obtain ⟨r,hw,he⟩ := positive_escape accepted rows
    exact ⟨r, mem_univ _, mul_lt_mul_of_pos_left ((holds r).2 he) (by exact_mod_cast hw)⟩

/-- No accepted terminal can realize a unit-length contact path for which its
guarded contact classification and its geometric row inequalities hold. -/
theorem accepted_contradiction {l : Leaf} {n : Nat} (accepted : check l = true)
    (rows : RowProjection l n) (rank : Label l → Nat) (v : Nat → ℂ) (m : Nat)
    (rank_le : ∀ k, rank k ≤ m) (classified : Classified l rank m)
    (length_le : (∑ j ∈ range m, dist (v j) (v (j + 1))) ≤ 1)
    (holds : RowsHold rows (fun k => v (rank k))) : False :=
  (not_lt_of_ge (objective_le_radius accepted rank v m rank_le classified length_le))
    (radius_lt_objective accepted rows rank v holds)

#print axioms objective_eq_weighted_rows
#print axioms radius_eq_weighted_thresholds
#print axioms accepted_contradiction

end
end RefinedUpper.Terminal


