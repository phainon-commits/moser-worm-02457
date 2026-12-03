import TerminalSound

namespace RefinedUpper.Terminal

open Finset

noncomputable section

private def scanStep (acc : List Vec) (x : Vec) : List Vec :=
  add (acc.headD (0,0)) x :: acc

private theorem scan_length (xs acc : List Vec) :
    (xs.foldl scanStep acc).length = xs.length + acc.length := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp only [scanStep, List.length_cons]
    omega

private theorem scan_extends (xs acc : List Vec) :
    ∃ more, xs.foldl scanStep acc = more ++ acc := by
  induction xs generalizing acc with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨more,hm⟩ := ih (scanStep acc x)
    refine ⟨more ++ [add (acc.headD (0,0)) x], ?_⟩
    rw [List.foldl_cons, hm]
    simp [scanStep]

theorem prefix_length (xs : List Vec) : (prefixSums xs).length = xs.length + 1 := by
  change (xs.foldl scanStep [(0,0)]).reverse.length = _
  rw [List.length_reverse, scan_length]
  rfl

theorem prefix_value_eq_sum {xs : List Vec} {i : Nat} {a : Vec}
    (ha : (prefixSums xs)[i]? = some a) :
    plane a = ((xs.take i).map plane).sum := by
  have hi := (List.getElem?_eq_some_iff.mp ha).choose
  rw [prefix_length] at hi
  have hib : i ≤ xs.length := Nat.le_of_lt_succ hi
  have hTake : (prefixSums (xs.take i)).length = i+1 := by
    rw [prefix_length, List.length_take, Nat.min_eq_left hib]
  let acc := (xs.take i).foldl scanStep [(0,0)]
  obtain ⟨more,hm⟩ := scan_extends (xs.drop i) acc
  have hp : prefixSums xs = prefixSums (xs.take i) ++ more.reverse := by
    change (xs.foldl scanStep [(0,0)]).reverse = acc.reverse ++ more.reverse
    rw [← List.reverse_append, ← hm]
    change (xs.foldl scanStep [(0,0)]).reverse =
      ((xs.drop i).foldl scanStep ((xs.take i).foldl scanStep [(0,0)])).reverse
    rw [← List.foldl_append, List.take_append_drop]
  rw [hp, List.getElem?_append_left (by omega)] at ha
  rw [← prefix_last, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hTake]
  simp [ha]

private def termAt (xs : List Vec) (i : Nat) : ℂ := plane (xs[i]?.getD (0,0))

private theorem take_sum_eq_interval (xs : List Vec) (i : Nat) (hi : i ≤ xs.length) :
    ((xs.take i).map plane).sum = ∑ k ∈ range i, termAt xs k := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hp := Nat.lt_of_succ_le hi
    rw [List.take_succ_eq_append_getElem hp, List.map_append, List.sum_append,
      sum_range_succ, ih (Nat.le_of_lt hp)]
    simp [termAt, List.getElem?_eq_getElem hp]

theorem prefix_eq_range {xs : List Vec} {i : Nat} {a : Vec}
    (ha : (prefixSums xs)[i]? = some a) :
    plane a = ∑ k ∈ range i, termAt xs k := by
  have hi := (List.getElem?_eq_some_iff.mp ha).choose
  rw [prefix_length] at hi
  exact (prefix_value_eq_sum ha).trans (take_sum_eq_interval xs i (Nat.le_of_lt_succ hi))

/-- The labels whose local indices lie in a half-open block. -/
def block (l : Leaf) (o a b : Nat) : Finset (Label l) :=
  univ.filter (fun k => o+a ≤ k.val ∧ k.val < o+b)

private theorem sum_block_offset (l : Leaf) (xs : List Vec) (o a b : Nat)
    (hend : o+b ≤ (forceList l).length)
    (slice : ∀ j < b, (forceList l)[o+j]? = xs[j]?) :
    (∑ k ∈ block l o a b, force l k) = ∑ k ∈ Ico a b, termAt xs k := by
  symm
  refine sum_bij (fun k hk => (⟨o+k, by have := (mem_Ico.mp hk).2; omega⟩ : Label l)) ?_ ?_ ?_ ?_
  · intro k hk
    rcases mem_Ico.mp hk with ⟨h1,h2⟩
    simp [block, h1, h2]
  · intro i _ j _ h
    have he := congrArg Fin.val h
    exact Nat.add_left_cancel he
  · intro k hk
    have hh := (mem_filter.mp hk).2
    refine ⟨k.val-o, mem_Ico.mpr ⟨by omega,by omega⟩, ?_⟩
    apply Fin.ext
    exact Nat.add_sub_of_le (by omega)
  · intro k hk
    have h := (mem_Ico.mp hk).2
    have hl : o+k < (forceList l).length := by omega
    unfold termAt force
    rw [← slice k h, List.getElem?_eq_getElem hl]
    rfl


private theorem right_lookup (l : Leaf) {i : Nat} (hi : i < l.right.length) :
    (forceList l)[3+i]? = l.right[i]? := by
  unfold forceList
  rw [List.append_assoc]
  rw [List.getElem?_append_right (by simp <;> omega)]
  simpa only [List.length_cons, List.length_nil, show 3 + i - (0+1+1+1) = i by omega]
    using (List.getElem?_append_left (l₂ := l.left) hi)

private theorem left_lookup (l : Leaf) (i : Nat) :
    (forceList l)[3+l.right.length+i]? = l.left[i]? := by
  unfold forceList
  rw [List.append_assoc]
  rw [List.getElem?_append_right (by simp <;> omega)]
  simp only [List.length_cons, List.length_nil]
  rw [show 3+l.right.length+i-(0+1+1+1) = l.right.length+i by omega,
    List.getElem?_append_right (by omega)]
  congr 1
  omega

private theorem right_block (l : Leaf) {a b : Nat} (hab : a ≤ b) (hb : b ≤ l.right.length) :
    (∑ k ∈ block l 3 a b, force l k) =
      (∑ k ∈ range b, termAt l.right k) - ∑ k ∈ range a, termAt l.right k := by
  rw [sum_block_offset l l.right 3 a b (by simp [forceList]; omega)
    (fun j hj => right_lookup l (hj.trans_le hb)),
    sum_Ico_eq_sub _ hab]

private theorem left_block (l : Leaf) {a b : Nat} (hab : a ≤ b) (hb : b ≤ l.left.length) :
    (∑ k ∈ block l (3+l.right.length) a b, force l k) =
      (∑ k ∈ range b, termAt l.left k) - ∑ k ∈ range a, termAt l.left k := by
  rw [sum_block_offset l l.left (3+l.right.length) a b (by simp [forceList]; omega)
    (fun j _ => left_lookup l j),
    sum_Ico_eq_sub _ hab]

def anchor0 (l : Leaf) : Label l := ⟨0, by simp [forceList]⟩
def anchor1 (l : Leaf) : Label l := ⟨1, by simp [forceList]⟩

@[simp] theorem force_anchor0 (l : Leaf) : force l (anchor0 l) = plane l.bottomLeft := rfl
@[simp] theorem force_anchor1 (l : Leaf) : force l (anchor1 l) = plane l.bottomRight := rfl

private theorem available (xs : List Vec) {i : Nat} (hi : i ≤ xs.length) :
    ∃ a, (prefixSums xs)[i]? = some a := by
  have hlen : i < (prefixSums xs).length := by rw [prefix_length]; omega
  exact ⟨(prefixSums xs)[i], List.getElem?_eq_getElem hlen⟩

/-- Actual sets of completed labels, expressed solely in the contact order.
The final two alternatives use the order guard on the complementary set. -/
inductive FamilySet (l : Leaf) : Finset (Label l) → Prop where
  | leftStrip {i j : Nat} (hStart : l.qLo ≤ i) (hNext : i < j) (hEnd : j ≤ l.left.length)
      (guard : (ordered l.orders fun k => 3+l.right.length+i ≤ k &&
        k < 3+l.right.length+j) = true) :
      FamilySet l (block l (3+l.right.length) i j)
  | leftSuffix {j : Nat} (hStop : j ≤ l.qHi) (hEnd : j ≤ l.left.length)
      (guard : (ordered l.orders fun k => k == 0 || 3+l.right.length+j ≤ k) = true) :
      FamilySet l (insert (anchor0 l) (block l (3+l.right.length) j l.left.length))
  | rightPrefix {j : Nat} (hStart : l.pLo ≤ j) (hEnd : j ≤ l.right.length)
      (guard : (ordered l.orders fun k => !(k == 1 || (3 ≤ k && k < 3+j))) = true) :
      FamilySet l (insert (anchor1 l) (block l 3 0 j))
  | rightStrip {i j : Nat} (hNext : i < j) (hStop : j ≤ l.pHi) (hEnd : j ≤ l.right.length)
      (guard : (ordered l.orders fun k => !(3+i ≤ k && k < 3+j)) = true) :
      FamilySet l (block l 3 i j)

theorem family_set_force {l : Leaf} {S : Finset (Label l)} (h : FamilySet l S) :
    ∃ a, FamilyValue l a ∧ (∑ k ∈ S, force l k) = plane a := by
  cases h with
  | @leftStrip i j hStart hNext hEnd guard =>
    obtain ⟨a,ha⟩ := available l.left (hNext.le.trans hEnd)
    obtain ⟨b,hb⟩ := available l.left hEnd
    refine ⟨sub b a, .leftStrip hStart hNext ha hb guard, ?_⟩
    rw [left_block l hNext.le hEnd, plane_sub, prefix_eq_range ha, prefix_eq_range hb]
  | @leftSuffix j hStop hEnd guard =>
    obtain ⟨a,ha⟩ := available l.left hEnd
    refine ⟨add (sub ((prefixSums l.left).getLastD (0,0)) a) l.bottomLeft,
      .leftSuffix hStop ha guard, ?_⟩
    have h0 : anchor0 l ∉ block l (3+l.right.length) j l.left.length := by
      simp [block,anchor0]
    have hfull := take_sum_eq_interval l.left l.left.length (Nat.le_refl _)
    rw [List.take_length] at hfull
    rw [sum_insert h0, force_anchor0, left_block l hEnd (Nat.le_refl _), plane_add, plane_sub,
      prefix_last, hfull, prefix_eq_range ha, add_comm]
  | @rightPrefix j hStart hEnd guard =>
    obtain ⟨a,ha⟩ := available l.right hEnd
    refine ⟨add a l.bottomRight, .rightPrefix hStart ha guard, ?_⟩
    have h1 : anchor1 l ∉ block l 3 0 j := by
      simp only [block, mem_filter, mem_univ, true_and, anchor1]
      omega
    rw [sum_insert h1, force_anchor1, right_block l (Nat.zero_le j) hEnd,
      plane_add, prefix_eq_range ha]
    simp [add_comm]
  | @rightStrip i j hNext hStop hEnd guard =>
    obtain ⟨a,ha⟩ := available l.right (hNext.le.trans hEnd)
    obtain ⟨b,hb⟩ := available l.right hEnd
    refine ⟨sub b a, .rightStrip hNext hStop ha hb guard, ?_⟩
    rw [right_block l hNext.le hEnd, plane_sub, prefix_eq_range ha, prefix_eq_range hb]

def contactLabels (l : Leaf) (rank : Label l → Nat) (j : Nat) : Finset (Label l) :=
  univ.filter (fun k => rank k ≤ j)

/-- The geometric contact classification needed by the contradiction is
a statement about labels, with no force sums or norms in the premises. -/
def ClassifiedBySets (l : Leaf) (rank : Label l → Nat) (m : Nat) : Prop :=
  ∀ j < m, let S := contactLabels l rank j
    S = ∅ ∨ S = univ ∨ FamilySet l S ∨ FamilySet l (univ \ S)

theorem classified_of_sets {l : Leaf} (accepted : check l = true)
    {rank : Label l → Nat} {m : Nat} (h : ClassifiedBySets l rank m) :
    Classified l rank m := by
  intro j hj
  change (∑ k ∈ contactLabels l rank j, force l k) = 0 ∨ _
  rcases h j hj with he | he | hf | hf
  · left; rw [he, sum_empty]
  · left; rw [he, force_balanced accepted]
  · obtain ⟨a,ha,hs⟩ := family_set_force hf
    exact Or.inr ⟨a,ha,Or.inl hs⟩
  · obtain ⟨a,ha,hs⟩ := family_set_force hf
    have hcomp := sum_sdiff_eq_sub (f := force l)
      (subset_univ (contactLabels l rank j))
    rw [hcomp, force_balanced accepted, zero_sub] at hs
    exact Or.inr ⟨a,ha,Or.inr (neg_eq_iff_eq_neg.mp hs)⟩

#print axioms family_set_force
#print axioms classified_of_sets

end
end RefinedUpper.Terminal



