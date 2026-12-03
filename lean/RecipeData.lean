import MoserWorm.UpperBound.Certificate.Spec
import Lean

namespace WormRecipes
open Lean MoserWorm.UpperBound.Certificate

abbrev Ratio := Int × Int
abbrev Pair := Ratio × Ratio

def q (x : Ratio) : ℚ := (x.1 : ℚ) / x.2
def vec (p : Pair) : Q2 := (q p.1,q p.2)

def read [FromJson α] [Inhabited α] (s : String) : α :=
  ((Json.parse s).bind fromJson?).toOption.getD default

structure RouteTable where
  r : List Nat
  l : List Nat
  tail : Array Nat
  geometry : Nat
  deriving FromJson, Inhabited

structure Routes where
  base : Array Nat
  tables : Array RouteTable
  deriving FromJson, Inhabited

structure Normals where
  right : Array Pair
  left : Array Pair
  deriving FromJson, Inhabited

structure Table where
  rt : Nat
  ns : Array Pair
  r : Nat
  deriving FromJson, Inhabited

structure PoseKey where
  s : Nat
  flip : Bool
  mir : Bool
  t : Ratio
  flush : Bool
  deriving FromJson, Inhabited

structure BankRow where
  g : Nat
  k : Nat
  d : Nat
  ts : List (Nat × (Int × Int))
  deriving FromJson, Inhabited

structure RecipeKey where
  tag : Nat
  i : Nat
  j : Nat
  pid : Nat
  es : Array (List (Nat × Ratio))
  deriving FromJson, Inhabited

def routes : Routes := read (include_str "routes.json")
def tables : Array Table := read (include_str "tables.json")
def globalInput : Normals := read (include_str "global.json")
def poses : Array PoseKey := read (include_str "poses.json")
def bank : Array BankRow := read (include_str "bank.json")
def keys : Array RecipeKey := read (include_str "recipes.json")
def byGeometry (g : Nat) : Table := tables[g]?.getD default
def normals (g : Nat) : Array Q2 := (byGeometry g).ns.map vec
def globalLabels : LabelTables :=
  ⟨1449,1447,globalInput.right.map vec,globalInput.left.map vec⟩

def routeIndices (t : RouteTable) : Array Nat :=
  #[0,1,2] ++ t.r.toArray.map (2+·) ++ t.l.toArray.map (1451+·)

def routeToPose (r k : Nat) : Option Nat := do
  let t ← routes.tables[r]?
  if k < routes.base.size then routes.base[k]? else t.tail[k-routes.base.size]?

def poseSpec (p : PoseKey) : PSpec :=
  if p.flush then .flush ⟨p.s % 4,Nat.mod_lt _ (by decide)⟩ p.flip p.mir
  else .rot (q p.t) p.mir

def specAt (k : Nat) : PSpec := poseSpec (poses[k]?.getD default)
def matrixAt (k : Nat) : QMat := specMap (specAt k)

def checkTable (g : Nat) (a : Table) : Bool :=
  match routes.tables[a.rt]? with
  | none => false
  | some t =>
    t.geometry == g && a.r == t.r.length &&
    t.r.all (fun i => decide (0 < i ∧ i ≤ 1449)) &&
    t.l.all (fun i => decide (0 < i ∧ i ≤ 1447)) &&
    a.ns.all (fun (x,y) => decide (0 < x.2 ∧ 0 < y.2)) &&
    a.ns.map vec == (routeIndices t).map globalLabels.normalOf

def allTables : Bool :=
  tables.size == 506 && routes.tables.size == 506 &&
  poses.size == 2172 && globalInput.right.size == 1449 &&
  globalInput.left.size == 1447 &&
  tables.toList.zipIdx.all (fun (t,i) => checkTable i t)

def termsForLabel (ts : List (Nat × (Int × Int))) (k : Nat) : Q2 :=
  ts.foldl (fun s (j,x,y) => if j == k then (s.1+x,s.2+y) else s) (0,0)

def coeff (xs : List (Nat × Ratio)) (l : Nat) : ℚ :=
  xs.foldl (fun s (x,v) => if x == l then s + q v else s) 0

def geomForce (ns : Array Q2) (xs : List (Nat × Ratio)) : Q2 :=
  xs.foldl (fun s (i,w) => qadd s (qsmul (q w) (ns[i]?.getD (0,0)))) (0,0)

def directionAt (pid : Nat) (a : Fin 4) : Q2 := mApply (matrixAt pid) (nLit a)

def checkRow (index : Nat) : Bool := Id.run do
  let some a := bank[index]? | return false
  let some b := keys[index]? | return false
  let some t := tables[a.g]? | return false
  let ns := normals a.g
  let n := ns.size
  if !(0 < a.d && a.ts.all (fun term => term.1 < n)) then return false
  if b.tag == 0 then
    if !(b.i < n && b.j < n && b.i != b.j && a.k == b.i*n+b.j) then return false
    let u := ns[b.i]?.getD (0,0)
    return (List.range n).all fun k =>
      termsForLabel a.ts k == qsmul a.d
        (qsub (if k == b.i then u else (0,0)) (if k == b.j then u else (0,0)))
  if b.tag == 1 then
    if a.k != n*n then return false
    return (List.range n).all fun k =>
      termsForLabel a.ts k == qsmul a.d
        (qsub (if k == 1 then (1,0) else (0,0)) (if k == 0 then (1,0) else (0,0)))
  if !(b.tag == 2 && b.j < 2 && a.k == n*n+1+2*b.i+b.j &&
      routeToPose t.rt b.i == some b.pid && b.es.size == 4) then return false
  let some phys := poses[b.pid]? | return false
  if !(isOrtho (specMap (poseSpec phys))) then return false
  let walls : List (Fin 4) := [0,1,2,3]
  if !(walls.all fun j =>
    let e := b.es[j.val]?.getD []
    e.all (fun (k,c) => decide (k < n ∧ 0 ≤ c.1 ∧ 0 < c.2)) &&
    geomForce ns e == directionAt b.pid j) then return false
  let rayId : Fin 2 := ⟨b.j % 2,Nat.mod_lt _ (by decide)⟩
  return (List.range n).all fun k =>
    let weight := (walls.map (fun j => ray rayId j * coeff (b.es[j.val]?.getD []) k)).sum
    termsForLabel a.ts k == qsmul (a.d * weight) (ns[k]?.getD (0,0))

def validRows : Bool :=
  bank.size == 8715 && keys.size == 8715 && (List.range 8715).all checkRow

def verify : IO Unit := do
  unless allTables do throw <| IO.userError "local/global normal table mismatch"
  let mut n := 0
  for k in [0:8715] do
    unless checkRow k do throw <| IO.userError s!"row {k} rejected"
    n := n+1
  IO.println s!"Verified {n} exact rows, {tables.size} local normal tables and the physical specMap"

end WormRecipes

def main := WormRecipes.verify

