import RecipeBank
import RecipeScale
import RouteClosed
open WormInterface WormInterface.Frozen RefinedUpper RefinedUpper.Terminal
open WormRecipes Lean
namespace CheckedWorm.Leaves
structure Packet where
  t : Nat
  f : Int
  pairs : List (Nat × Nat)
  deriving FromJson, Inhabited

def aAt (i : Nat) := WormRecipes.bank[i]?.getD default
def kAt (i : Nat) := WormRecipes.keys[i]?.getD default
def recAt (i : Nat) := recipeOf (aAt i) (kAt i)
def rayId (k : RecipeKey) : Bool := k.j == 1
def used (k : RecipeKey) : Bool := !(k.tag == 0 || k.tag == 1)
def amount (k : RecipeKey) : Nat := if used k then exitNum (rayId k) else 0
theorem amount_eq (i : Nat) : amount (kAt i) = recipeEscape (recAt i) := by
  by_cases h0 : ((kAt i).tag == 0) = true
  · simp [amount,used,recAt,recipeOf,h0,recipeEscape]
  · by_cases h1 : ((kAt i).tag == 1) = true <;> simp [amount,used,rayId,recAt,recipeOf,h0,h1,recipeEscape]

def fastRow (f : Int) (u : Nat × Nat) : SparseProjectionRow :=
  rescaleRow ⟨1, amount (kAt u.1), (aAt u.1).ts⟩ (f / (aAt u.1).d) u.2
theorem fastRow_eq (f : Int) (u : Nat × Nat) :
    fastRow f u = rescaleRow (rawRow (aAt u.1) (recAt u.1)) (f / (aAt u.1).d) u.2 := by
  unfold fastRow rawRow
  rw [amount_eq]

def rows (p : Packet) := p.pairs.map (fastRow p.f)
def compatible (m : Meta) (p : Packet) (u : Nat × Nat) : Bool :=
  let a := aAt u.1
  let k := kAt u.1
  u.1 < 8715 && a.g == m.geometry && p.f == (p.f / (a.d : Int)) * (a.d : Int) &&
    (!used k || m.rays.contains (k.i,rayId k))

def makeLeaf (m : Meta) (p : Packet) : Leaf := Id.run do
  let tab := config.table p.t
  let n := 3+tab.r.length+tab.l.length
  let mut force : Array Vec := Array.replicate n (0,0)
  let mut bound := 0
  for row in rows p do
    for (k,v) in row.terms do
      force := force.modify k (fun s => add s (row.weight*v.1,row.weight*v.2))
    bound := bound + row.weight*row.escape
  return ⟨m.local.p0,m.local.p1,m.local.q0,m.local.q1,force[0]?.getD (0,0),
    force[1]?.getD (0,0),force[2]?.getD (0,0),(force.extract 3 (3+tab.r.length)).toList,
    (force.extract (3+tab.r.length) n).toList,m.orders,bound,p.f,offsetDenom⟩

def structureOK (m : Meta) (p : Packet) (l : Leaf) : Bool :=
  let t := config.table p.t
  decide (p.t < config.tables.size ∧ m.geometry < 506 ∧ t.geometry = m.geometry ∧
    (byGeometry m.geometry).rt = p.t ∧
    l.right.length = t.r.length ∧ l.left.length = t.l.length ∧
    l.pLo = m.local.p0 ∧ l.pHi = m.local.p1 ∧ l.qLo = m.local.q0 ∧ l.qHi = m.local.q1 ∧
    l.orders = m.orders ∧ l.forceFactor = p.f ∧ l.offsetDen = offsetDenom ∧
    (forceList l).length = 3 + (byGeometry m.geometry).r +
      ((normals m.geometry).size - 3 - (byGeometry m.geometry).r))

def test (i : Nat) (p : Packet) : Bool :=
  match records[i]? with
  | none => false
  | some m =>
    let l := makeLeaf m p
    structureOK m p l && p.pairs.all (compatible m p) && check l && checkSparseProjection l (rows p)

structure Valid (i : Nat) (p : Packet) (m : Meta) : Prop where
  meta_at : records[i]? = some m
  shape : structureOK m p (makeLeaf m p) = true
  ids : ∀ u ∈ p.pairs, compatible m p u = true
  accepted : check (makeLeaf m p) = true
  projection : checkSparseProjection (makeLeaf m p) (rows p) = true

theorem valid_of_test {i p} (ok : test i p = true) : ∃ m, Valid i p m := by
  unfold test at ok
  split at ok
  · contradiction
  · rename_i m hm
    simp only [Bool.and_eq_true] at ok
    exact ⟨m,hm,ok.1.1.1,List.all_eq_true.mp ok.1.1.2,ok.1.2,ok.2⟩

theorem raw_checked {i : Nat} (hi : i < 8715) :
    checkRecipe (rawLeaf (aAt i)) (normals (aAt i).g) (rawRow (aAt i) (recAt i)) (recAt i) = true := by
  have h := recipeAtChecked hi
  unfold recipeCheckAt bankCase recipeAt at h
  cases ha : WormRecipes.bank[i]? with
  | none => simp [ha] at h
  | some a =>
    cases hk : WormRecipes.keys[i]? with
    | none => simp [ha,hk] at h
    | some k => simpa [ha,hk,aAt,kAt,recAt] using h

def useAt (p : Packet) (j : Fin (rows p).length) : Nat × Nat :=
  p.pairs[j.val]'(by simpa [rows] using j.isLt)
theorem mem_use (p : Packet) (j : Fin (rows p).length) : useAt p j ∈ p.pairs :=
  List.getElem_mem _
theorem rowAt (p : Packet) (j : Fin (rows p).length) :
    (rows p)[j.val] = fastRow p.f (useAt p j) := List.getElem_map ..

theorem scaled_checked {i p m} (v : Valid i p m) (j : Fin (rows p).length) :
    checkRecipe (makeLeaf m p) (normals m.geometry) (rows p)[j.val] (recAt (useAt p j).1) = true := by
  let u := useAt p j
  have h := v.ids u (mem_use p j)
  simp only [compatible,Bool.and_eq_true] at h
  have hi : u.1 < 8715 := of_decide_eq_true h.1.1.1
  have hg : (aAt u.1).g = m.geometry := eq_of_beq h.1.1.2
  have hf := eq_of_beq h.1.2
  have st := of_decide_eq_true v.shape
  rcases st with ⟨_,_,_,_,_,_,_,_,_,_,_,hfactor,hden,hlen⟩
  rw [rowAt,fastRow_eq]
  change checkRecipe _ _ (rescaleRow (rawRow (aAt u.1) (recAt u.1)) _ _) (recAt u.1) = true
  apply checkRecipe_rescale (rawLeaf (aAt u.1))
  · simp only [forceList,rawLeaf,List.length_append,List.length_cons,List.length_nil,List.length_replicate,hg] at hlen ⊢ <;> omega
  · exact hden
  · exact hfactor.trans hf
  · simpa only [hg] using raw_checked hi

def batch (lo : Nat) (xs : Array Packet) : Bool :=
  xs.toList.zipIdx.all fun (p,j) => test (lo+j) p

theorem block_sound {lo n i : Nat} {xs : Array Packet}
    (ok : xs.size = n ∧ batch lo xs = true) (a : lo ≤ i) (b : i < lo+n) :
    ∃ p m, Valid i p m := by
  have h : i-lo < xs.size := by omega
  have hm : (xs[i-lo],i-lo) ∈ xs.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (by simp [h])
  have ht : test (lo+(i-lo)) xs[i-lo] = true := List.all_eq_true.mp ok.2 _ hm
  rw [show lo+(i-lo) = i by omega] at ht
  exact ⟨xs[i-lo],valid_of_test ht⟩

#print axioms scaled_checked
end CheckedWorm.Leaves
