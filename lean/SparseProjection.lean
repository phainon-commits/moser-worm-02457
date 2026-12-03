import TerminalRows

namespace RefinedUpper.Terminal

open Finset

/-- Sparse integer row after multiplying its entries by the common-denominator
quotient. Duplicate destinations are retained and summed. -/
structure SparseProjectionRow where
  weight : Nat
  escape : Nat
  terms : List (Nat × Vec)

def sparseEntry (row : SparseProjectionRow) (k : Nat) : Vec :=
  row.terms.foldl (fun total (dest,v) => if dest == k then add total v else total) (0,0)

def sparseTotal (rows : List SparseProjectionRow) (k : Nat) : Vec :=
  ((rows.map fun row => (row.weight : Int) * (sparseEntry row k).1).sum,
   (rows.map fun row => (row.weight : Int) * (sparseEntry row k).2).sum)

def checkSparseProjection (l : Leaf) (rows : List SparseProjectionRow) : Bool :=
  rows.all (fun row => row.terms.all (fun t => t.1 < (forceList l).length)) &&
  l.boundNum == ((rows.map fun row => row.weight * row.escape).sum : Nat) &&
  (forceList l).zipIdx.all (fun (v,k) => v == sparseTotal rows k)

private theorem list_sum_eq_index_sum {α β : Type*} [AddCommMonoid β]
    (xs : List α) (f : α → β) :
    (xs.map f).sum = ∑ i : Fin xs.length, f (xs[i.val]) := by
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn]

/-- A successful Boolean sparse-row check provides exactly the integer input
needed by the contact contradiction. -/
def projectSparse (l : Leaf) (rows : List SparseProjectionRow)
    (checked : checkSparseProjection l rows = true) : RowProjection l rows.length where
  weights := fun r => rows[r.val].weight
  entries := fun r k => sparseEntry rows[r.val] k.val
  escapes := fun r => rows[r.val].escape
  aggregate := by
    simp only [checkSparseProjection, Bool.and_eq_true] at checked
    intro k
    have hm : ((forceList l)[k.val],k.val) ∈ (forceList l).zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem k.isLt)
    have he := eq_of_beq (List.all_eq_true.mp checked.2 _ hm)
    simpa only [sparseTotal, list_sum_eq_index_sum] using he
  escapes_sum := by
    simp only [checkSparseProjection, Bool.and_eq_true] at checked
    have he := eq_of_beq checked.1.2
    simpa only [list_sum_eq_index_sum] using he

theorem checked_sparse_destinations {l : Leaf} {rows : List SparseProjectionRow}
    (checked : checkSparseProjection l rows = true)
    {row : SparseProjectionRow} (hr : row ∈ rows) {entry : Nat × Vec}
    (he : entry ∈ row.terms) : entry.1 < (forceList l).length := by
  simp only [checkSparseProjection, Bool.and_eq_true] at checked
  exact of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp checked.1.1 _ hr) _ he)

#print axioms projectSparse
#print axioms checked_sparse_destinations

end RefinedUpper.Terminal

