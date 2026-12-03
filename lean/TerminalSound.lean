import PrefixSound
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Data.List.OfFn
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Intervals

namespace RefinedUpper.Terminal

open scoped BigOperators
open Finset

noncomputable section

def plane (v : Vec) : ℂ := ⟨v.1, v.2⟩
def radius (l : Leaf) : ℝ := ((l.boundNum * l.forceFactor : Int) : ℝ) / l.offsetDen

@[simp] theorem plane_zero : plane (0,0) = 0 := by apply Complex.ext <;> simp [plane]
@[simp] theorem plane_add (u v : Vec) : plane (add u v) = plane u + plane v := by
  apply Complex.ext <;> simp [plane, add]
@[simp] theorem plane_sub (u v : Vec) : plane (sub u v) = plane u - plane v := by
  apply Complex.ext <;> simp [plane, sub]

theorem check_data {l : Leaf} (h : check l = true) :
    add (add (add l.bottomLeft l.bottomRight) l.top)
      (add ((prefixSums l.right).getLastD (0,0)) ((prefixSums l.left).getLastD (0,0))) = (0,0) ∧
    0 < l.boundNum ∧ 0 < l.forceFactor ∧ 0 < l.offsetDen := by
  simp only [check, Bool.and_eq_true] at h
  have h0 := h.1.1.1.1.1.1.1.1
  have h1 := h.1.1.1.1.1.1.1.2
  have h2 := h.1.1.1.1.1.1.2
  have h3 := h.1.1.1.1.1.2
  exact ⟨eq_of_beq h0.2, of_decide_eq_true h1, of_decide_eq_true h2, of_decide_eq_true h3⟩

theorem radius_pos {l : Leaf} (accepted : check l = true) : 0 < radius l := by
  obtain ⟨_, hb, hf, hd⟩ := check_data accepted
  unfold radius
  exact div_pos (by exact_mod_cast mul_pos hb hf) (by exact_mod_cast hd)

theorem real_prefix_bound {l : Leaf} {v : Vec} (accepted : check l = true)
    (h : PrefixBound l v) : ‖plane v‖ ≤ radius l := by
  obtain ⟨_, hNum, hForce, hd⟩ := check_data accepted
  have hd' : (0 : ℝ) < (l.offsetDen : ℝ) := by exact_mod_cast hd
  have hLimit : (0 : ℝ) ≤ ((l.boundNum * l.forceFactor : Int) : ℝ) := by
    exact_mod_cast (mul_pos hNum hForce).le
  have hv : (norm2 v : ℝ) * ((l.offsetDen : ℝ) * l.offsetDen) ≤
      ((l.boundNum * l.forceFactor : Int) : ℝ) *
        ((l.boundNum * l.forceFactor : Int) : ℝ) := by exact_mod_cast h
  have hn : ‖plane v‖ ^ 2 = (norm2 v : ℝ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    push_cast [plane, norm2]
    rfl
  have hs : (‖plane v‖ * (l.offsetDen : ℝ)) ^ 2 ≤
      (((l.boundNum * l.forceFactor : Int) : ℝ)) ^ 2 := by
    rw [mul_pow, hn, pow_two (l.offsetDen : ℝ), pow_two]
    exact hv
  exact (le_div_iff₀ hd').mpr (le_of_pow_le_pow_left₀ two_ne_zero hLimit hs)

/-- The four signed force expressions associated with the four contact shapes. -/
inductive FamilyValue (l : Leaf) : Vec → Prop where
  | leftStrip {i j a b} (hStart : l.qLo ≤ i) (hNext : i < j)
      (ha : (prefixSums l.left)[i]? = some a) (hb : (prefixSums l.left)[j]? = some b)
      (guard : (ordered l.orders fun k => 3+l.right.length+i ≤ k &&
        k < 3+l.right.length+j) = true) : FamilyValue l (sub b a)
  | leftSuffix {j a} (hStop : j ≤ l.qHi) (ha : (prefixSums l.left)[j]? = some a)
      (guard : (ordered l.orders fun k => k == 0 || 3+l.right.length+j ≤ k) = true) :
      FamilyValue l (add (sub ((prefixSums l.left).getLastD (0,0)) a) l.bottomLeft)
  | rightPrefix {j a} (hStart : l.pLo ≤ j) (ha : (prefixSums l.right)[j]? = some a)
      (guard : (ordered l.orders fun k => !(k == 1 || (3 ≤ k && k < 3+j))) = true) :
      FamilyValue l (add a l.bottomRight)
  | rightStrip {i j a b} (hNext : i < j) (hStop : j ≤ l.pHi)
      (ha : (prefixSums l.right)[i]? = some a) (hb : (prefixSums l.right)[j]? = some b)
      (guard : (ordered l.orders fun k => !(3+i ≤ k && k < 3+j)) = true) :
      FamilyValue l (sub b a)

theorem family_norm {l : Leaf} (accepted : check l = true) {v : Vec}
    (h : FamilyValue l v) : ‖plane v‖ ≤ radius l := by
  apply real_prefix_bound accepted
  cases h with
  | leftStrip hStart hNext ha hb guard =>
      exact leftStrip_bound accepted hStart hNext ha hb guard
  | leftSuffix hStop ha guard => exact leftSuffix_bound accepted hStop ha guard
  | rightPrefix hStart ha guard => exact rightPrefix_bound accepted hStart ha guard
  | rightStrip hNext hStop ha hb guard =>
      exact rightStrip_bound accepted hNext hStop ha hb guard

def forceList (l : Leaf) : List Vec :=
  [l.bottomLeft,l.bottomRight,l.top] ++ l.right ++ l.left

abbrev Label (l : Leaf) := Fin (forceList l).length

def force (l : Leaf) (k : Label l) : ℂ := plane ((forceList l)[k.val])

private theorem scan_head (xs acc : List Vec) :
    plane ((xs.foldl (fun acc x => add (acc.headD (0,0)) x :: acc) acc).headD (0,0)) =
    plane (acc.headD (0,0)) + (xs.map plane).sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih]; simp [add_assoc]

theorem prefix_last (xs : List Vec) :
    plane ((prefixSums xs).getLastD (0,0)) = (xs.map plane).sum := by
  unfold prefixSums
  rw [List.getLastD_eq_getLast?, List.getLast?_reverse,
    ← List.headD_eq_head?_getD, scan_head]
  simp

theorem force_balanced {l : Leaf} (accepted : check l = true) :
    ∑ i, force l i = 0 := by
  have hh := congrArg plane (check_data accepted).1
  simp only [plane_add, plane_zero, prefix_last] at hh
  have he : (∑ i, force l i) = ((forceList l).map plane).sum := by
    rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]
    rfl
  rw [he]
  simpa [forceList, add_assoc] using hh

/-- Actual completed-prefix force of the contact ranks. -/
def completed (l : Leaf) (rank : Label l → ℕ) (j : ℕ) : ℂ :=
  ∑ i with rank i ≤ j, force l i

/-- Contact classification is the remaining geometric input. A completed force,
or its negative when the complement is used, has one of the guarded shapes. -/
def Classified (l : Leaf) (rank : Label l → ℕ) (m : ℕ) : Prop :=
  ∀ j < m, completed l rank j = 0 ∨ ∃ v, FamilyValue l v ∧
    (completed l rank j = plane v ∨ completed l rank j = -plane v)

theorem completed_norm {l : Leaf} (accepted : check l = true)
    {rank : Label l → ℕ} {m : ℕ} (h : Classified l rank m) (j : ℕ) (hj : j < m) :
    ‖completed l rank j‖ ≤ radius l := by
  rcases h j hj with hzero | ⟨v,hv,he | he⟩
  · rw [hzero, norm_zero]; exact (radius_pos accepted).le
  · rw [he]; exact family_norm accepted hv
  · rw [he, norm_neg]; exact family_norm accepted hv

/- Adapted from Keller, MoserWorm/UpperBound/Length.lean. -/
private theorem tail_telescope (v : ℕ → ℂ) {r m : ℕ} (h : r ≤ m) :
    (∑ j ∈ range m, if r ≤ j then v (j + 1) - v j else 0) = v m - v r := by
  rw [← sum_filter]
  have he : (range m).filter (fun j => r ≤ j) = Ico r m := by
    ext j
    simp [and_comm]
  rw [he]
  exact sum_Ico_sub v h

/-- Discrete integration by parts for finitely many labelled contacts.
Unlabelled vertices and coincident labels are allowed. -/
theorem completed_prefix_telescope {ι : Type*} [Fintype ι]
    (f : ι → ℂ) (rank : ι → ℕ) (v : ℕ → ℂ) (m : ℕ)
    (hrank : ∀ l, rank l ≤ m) (hbalance : ∑ l, f l = 0) :
    (∑ l, inner ℝ (f l) (v (rank l))) =
      ∑ j ∈ range m, inner ℝ (-(∑ l with rank l ≤ j, f l)) (v (j + 1) - v j) := by
  classical
  have hswap :
      (∑ j ∈ range m, inner ℝ ((∑ l with rank l ≤ j, f l)) (v (j + 1) - v j)) =
        ∑ l, inner ℝ (f l) (v m - v (rank l)) := by
    simp only [sum_inner, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro l _
    calc
      (∑ j ∈ range m, inner ℝ (if rank l ≤ j then f l else 0)
          (v (j + 1) - v j)) =
          inner ℝ (f l) (∑ j ∈ range m,
            if rank l ≤ j then v (j + 1) - v j else 0) := by
        rw [inner_sum]
        apply sum_congr rfl
        intro j _
        split_ifs <;> simp
      _ = inner ℝ (f l) (v m - v (rank l)) := by rw [tail_telescope v (hrank l)]
  calc
    (∑ l, inner ℝ (f l) (v (rank l))) =
        -(∑ l, inner ℝ (f l) (v m - v (rank l))) := by
      simp only [inner_sub_right, sum_sub_distrib, ← sum_inner, hbalance,
        inner_zero_left, zero_sub, neg_neg]
    _ = ∑ j ∈ range m,
        inner ℝ (-(∑ l with rank l ≤ j, f l)) (v (j + 1) - v j) := by
      rw [← hswap, ← sum_neg_distrib]
      simp only [inner_neg_left]


/-- The actual linear contact objective, constructed directly from the integer leaf. -/
def objective (l : Leaf) (rank : Label l → ℕ) (v : ℕ → ℂ) : ℝ :=
  ∑ i, inner ℝ (force l i) (v (rank i))

theorem objective_le_radius {l : Leaf} (accepted : check l = true)
    (rank : Label l → ℕ) (v : ℕ → ℂ) (m : ℕ)
    (rank_le : ∀ i, rank i ≤ m) (classified : Classified l rank m)
    (length_le : (∑ j ∈ range m, dist (v j) (v (j+1))) ≤ 1) :
    objective l rank v ≤ radius l := by
  rw [objective, completed_prefix_telescope (force l) rank v m rank_le (force_balanced accepted)]
  calc
    _ ≤ ∑ j ∈ range m, radius l * dist (v j) (v (j+1)) := by
      apply sum_le_sum
      intro j hj
      have hprefix := completed_norm accepted classified j (mem_range.mp hj)
      change inner ℝ (-completed l rank j) (v (j+1) - v j) ≤ _
      calc
        _ ≤ ‖-completed l rank j‖ * ‖v (j+1) - v j‖ := real_inner_le_norm _ _
        _ ≤ radius l * ‖v (j+1) - v j‖ := by
          rw [norm_neg]
          exact mul_le_mul_of_nonneg_right hprefix (norm_nonneg _)
        _ = _ := by rw [dist_eq_norm, norm_sub_rev]
    _ ≤ radius l := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left length_le (radius_pos accepted).le).trans_eq (mul_one _)

#print axioms RefinedUpper.Terminal.objective_le_radius


end
end RefinedUpper.Terminal


