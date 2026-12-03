import Checker

namespace RefinedUpper

/-- The same integer inequality as in the executable prefix check. -/
abbrev PrefixBound (l : Leaf) (v : Vec) : Prop :=
  norm2 v * (l.offsetDen * l.offsetDen) ≤
    (l.boundNum * l.forceFactor) * (l.boundNum * l.forceFactor)

private theorem zipDrop_mem {xs : List α} {start i : Nat} {a : α}
    (hStart : start ≤ i) (ha : xs[i]? = some a) :
    (a,i) ∈ (xs.drop start).zipIdx start := by
  apply List.mk_mem_zipIdx_iff_le_and_getElem?_sub.mpr
  have hIndex := Nat.add_sub_of_le hStart
  exact ⟨hStart, by rwa [List.getElem?_drop, hIndex]⟩

private theorem zipTake_mem {xs : List α} {stop i : Nat} {a : α}
    (hStop : i < stop) (ha : xs[i]? = some a) :
    (a,i) ∈ (xs.take stop).zipIdx := by
  exact List.mk_mem_zipIdx_iff_getElem?.mpr (by rwa [List.getElem?_take_of_lt hStop])

private theorem strip_sound {xs : List Vec} {start : Nat}
    {allowed : Nat → Nat → Bool} {ok : Vec → Bool}
    (h : strip xs start allowed ok = true) {i j : Nat} {a b : Vec}
    (hStart : start ≤ i) (hNext : i < j)
    (ha : xs[i]? = some a) (hb : xs[j]? = some b) (guard : allowed i j = true) :
    ok (sub b a) = true := by
  unfold strip at h
  have outer := List.all_eq_true.mp h (a,i) (zipDrop_mem hStart ha)
  have inner := List.all_eq_true.mp outer (b,j) (zipDrop_mem hNext hb)
  simpa only [guard, Bool.not_true, Bool.false_or] using inner

/-- Left strip between prefixes i and j, starting at or after qLo. -/
theorem leftStrip_bound {l : Leaf} (h : check l = true) {i j : Nat} {a b : Vec}
    (hStart : l.qLo ≤ i) (hNext : i < j)
    (ha : (prefixSums l.left)[i]? = some a)
    (hb : (prefixSums l.left)[j]? = some b)
    (guard : (ordered l.orders fun k => 3+l.right.length+i ≤ k &&
      k < 3+l.right.length+j) = true) :
    PrefixBound l (sub b a) := by
  simp only [check, Bool.and_eq_true] at h
  exact of_decide_eq_true (strip_sound h.1.1.1.2 hStart hNext ha hb guard)

/-- Left suffix from j, together with the left bottom contribution. -/
theorem leftSuffix_bound {l : Leaf} (h : check l = true) {j : Nat} {a : Vec}
    (hStop : j ≤ l.qHi) (ha : (prefixSums l.left)[j]? = some a)
    (guard : (ordered l.orders fun k => k == 0 || 3+l.right.length+j ≤ k) = true) :
    PrefixBound l (add (sub ((prefixSums l.left).getLastD (0,0)) a) l.bottomLeft) := by
  simp only [check, Bool.and_eq_true] at h
  have hv := List.all_eq_true.mp h.1.1.2 (a,j) (zipTake_mem (Nat.lt_succ_of_le hStop) ha)
  apply of_decide_eq_true
  simpa only [guard, Bool.not_true, Bool.false_or] using hv

/-- Right prefix to j, together with the right bottom contribution.
The order guard uses the complement of the represented force terms. -/
theorem rightPrefix_bound {l : Leaf} (h : check l = true) {j : Nat} {a : Vec}
    (hStart : l.pLo ≤ j) (ha : (prefixSums l.right)[j]? = some a)
    (guard : (ordered l.orders fun k => !(k == 1 || (3 ≤ k && k < 3+j))) = true) :
    PrefixBound l (add a l.bottomRight) := by
  simp only [check, Bool.and_eq_true] at h
  have hv := List.all_eq_true.mp h.1.2 (a,j) (zipDrop_mem hStart ha)
  apply of_decide_eq_true
  simpa only [guard, Bool.not_true, Bool.false_or] using hv

/-- Right strip between i and j at or before pHi.
The order guard uses the complement of the represented force terms. -/
theorem rightStrip_bound {l : Leaf} (h : check l = true) {i j : Nat} {a b : Vec}
    (hNext : i < j) (hStop : j ≤ l.pHi)
    (ha : (prefixSums l.right)[i]? = some a)
    (hb : (prefixSums l.right)[j]? = some b)
    (guard : (ordered l.orders fun k => !(3+i ≤ k && k < 3+j)) = true) :
    PrefixBound l (sub b a) := by
  simp only [check, Bool.and_eq_true] at h
  have hi := List.getElem?_take_of_lt (l := prefixSums l.right) (h := Nat.lt_trans hNext (Nat.lt_succ_of_le hStop))
  have hj := List.getElem?_take_of_lt (l := prefixSums l.right) (Nat.lt_succ_of_le hStop)
  exact of_decide_eq_true (strip_sound h.2 (Nat.zero_le i) hNext
    (hi.trans ha) (hj.trans hb) guard)

#print axioms leftStrip_bound
#print axioms leftSuffix_bound
#print axioms rightPrefix_bound
#print axioms rightStrip_bound

end RefinedUpper


