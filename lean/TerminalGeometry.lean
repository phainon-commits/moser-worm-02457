import TerminalRows

namespace RefinedUpper.Terminal

open Finset


noncomputable section

/-- A geometric support direction at a contact dominates any point of the path. -/
def IsContact {l : Leaf} (normal : Label l → ℂ) (z : Label l → ℂ)
    (C : Set ℂ) : Prop :=
  ∀ i, ∀ x ∈ C, inner ℝ (normal i) x ≤ inner ℝ (normal i) (z i)

/-- An explicit nonnegative expansion of a virtual direction in the contact table. -/
structure Expansion {l : Leaf} (normal : Label l → ℂ) (direction : ℂ) where
  weight : Label l → ℝ
  nonneg : ∀ k, 0 ≤ weight k
  equation : ∑ k, weight k • normal k = direction

theorem expansion_support {l : Leaf} {normal : Label l → ℂ} {direction : ℂ}
    (e : Expansion normal direction) {z : Label l → ℂ} {C : Set ℂ}
    (contacts : IsContact normal z C) {x : ℂ} (hx : x ∈ C) :
    inner ℝ direction x ≤ ∑ k, e.weight k * inner ℝ (normal k) (z k) := by
  calc
    _ = inner ℝ (∑ k, e.weight k • normal k) x :=
      congrArg (fun d => inner ℝ d x) e.equation.symm
    _ = ∑ k, e.weight k * inner ℝ (normal k) x := by
      rw [sum_inner]; simp only [real_inner_smul_left]
    _ ≤ _ := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (contacts k x hx) (e.nonneg k)

/-- A support or anchor row consists of a single direction with opposite signs
at its two designated contacts. -/
def differenceRow {l : Leaf} (direction : ℂ) (i j : Label l) (k : Label l) : ℂ :=
  (if k = i then direction else 0) - (if k = j then direction else 0)

theorem difference_row_holds {l : Leaf} {n : Nat} (p : RowProjection l n) (r : Fin n)
    (z : Label l → ℂ) (direction : ℂ) (i j : Label l) (scale : ℝ)
    (scale_nonneg : 0 ≤ scale) (no_escape : p.escapes r = 0)
    (coeff : ∀ k, plane (p.entries r k) = scale • differenceRow direction i j k)
    (support : inner ℝ direction (z j) ≤ inner ℝ direction (z i)) :
    rowThreshold p r ≤ rowObjective p r z ∧
      (0 < p.escapes r → rowThreshold p r < rowObjective p r z) := by
  have value : rowObjective p r z =
      scale * (inner ℝ direction (z i) - inner ℝ direction (z j)) := by
    have hsingle (c : Label l) :
        (∑ k, inner ℝ (if k = c then direction else 0) (z k)) = inner ℝ direction (z c) := by
      calc
        _ = ∑ k, if k = c then inner ℝ direction (z k) else 0 := by
          apply sum_congr rfl
          intro k _
          split_ifs <;> simp only [inner_zero_left]
        _ = _ := by simp
    unfold rowObjective differenceRow at *
    simp only [coeff, real_inner_smul_left, ← mul_sum, inner_sub_left, sum_sub_distrib,
      hsingle]
  rw [rowThreshold, no_escape, value]
  simp only [Nat.cast_zero, zero_mul, Nat.lt_irrefl, false_implies, and_true]
  exact mul_nonneg scale_nonneg (sub_nonneg.mpr support)

/-- Expansion and positivity convert strict escape at a placement into the
certificate row inequality at the labelled support contacts. -/
theorem escape_row_holds {l : Leaf} {n : Nat} (p : RowProjection l n) (r : Fin n)
    (z : Label l → ℂ) (normal : Label l → ℂ) (C : Set ℂ)
    (contacts : IsContact normal z C) {α : Type*} [Fintype α]
    (direction : α → ℂ) (point : α → ℂ) (ray : α → ℝ)
    (expansion : ∀ a, Expansion normal (direction a))
    (scale : ℝ) (scale_pos : 0 < scale) (ray_nonneg : ∀ a, 0 ≤ ray a)
    (point_mem : ∀ a, point a ∈ C)
    (coeff : ∀ k, plane (p.entries r k) =
      (scale * ∑ a, ray a * (expansion a).weight k) • normal k)
    (escape : rowThreshold p r / scale < ∑ a, ray a * inner ℝ (direction a) (point a)) :
    rowThreshold p r ≤ rowObjective p r z ∧
      (0 < p.escapes r → rowThreshold p r < rowObjective p r z) := by
  have hdom : (∑ a, ray a * inner ℝ (direction a) (point a)) ≤
      ∑ a, ray a * ∑ k, (expansion a).weight k * inner ℝ (normal k) (z k) := by
    exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (expansion_support (expansion a) contacts (point_mem a)) (ray_nonneg a)
  have hactual : rowObjective p r z =
      scale * ∑ a, ray a * ∑ k, (expansion a).weight k * inner ℝ (normal k) (z k) := by
    unfold rowObjective
    simp only [coeff, real_inner_smul_left, mul_assoc, ← mul_sum]
    congr 1
    simp only [Finset.sum_mul]
    rw [sum_comm]
    simp only [mul_sum, mul_assoc]
  have hstrict : rowThreshold p r < rowObjective p r z := by
    rw [hactual]
    simpa only [mul_comm scale] using
      (div_lt_iff₀ scale_pos).mp (escape.trans_le hdom)
  exact ⟨hstrict.le, fun _ => hstrict⟩


end
end RefinedUpper.Terminal
