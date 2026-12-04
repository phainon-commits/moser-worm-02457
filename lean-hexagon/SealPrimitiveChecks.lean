import SealLeafChecks
import SealTemplateChecks
namespace UpperSealData

abbrev DirectedPart := Nat × Rat

structure Correction where
  label : Nat
  delta : Point
  epsilon : Rat
  deriving Inhabited

structure RayRecipe where
  side : Bool
  pose : Nat
  colX : Point
  colY : Point
  first : List DirectedPart
  second : List DirectedPart
  last : List DirectedPart
  correction : Option Correction
  deriving Inhabited

inductive PrimitiveKind
  | support (side other : Nat)
  | diameter
  | escape (recipe : RayRecipe)
  deriving Inhabited

structure Primitive where
  table : Nat
  kind : PrimitiveKind
  denominator : Nat
  forces : List (Nat × Force)
  deriving Inhabited

structure WeightedPrimitive where
  id : Nat
  occurrence : Nat
  weight : Nat
  deriving Inhabited

structure LeafRecipe where
  table : Nat
  terms : List WeightedPrimitive
  deriving Inhabited

def moveNormal (r : RayRecipe) (p : Point) : Point :=
  add (smul p.1 r.colX) (smul p.2 r.colY)

def rayMultiplier (side : Bool) : Point :=
  let a := normals[0]!
  let b := normals[1]!
  let n := normals[if side then 3 else 2]!
  let det := cross a b
  (-cross n b / det, -cross a n / det)

def rayGuards (side : Bool) : Bool :=
  let mu := rayMultiplier side
  decide (0 < mu.1 ∧ 0 < mu.2 ∧
    add (add (smul mu.1 normals[0]!) (smul mu.2 normals[1]!))
      normals[if side then 3 else 2]! = (0,0))

theorem ray_guards_checked : rayGuards false = true ∧ rayGuards true = true := by native_decide

def partIndices (ns : Array Point) (ps : List DirectedPart) : Bool :=
  ps.all fun (i,w) => decide (i < ns.size ∧ 0 ≤ w)

def partSum (ns : Array Point) (ps : List DirectedPart) : Point :=
  ps.foldl (fun acc (i,w) => add acc (smul w ns[i]!)) (0,0)

def rayRecipeCheck (ns : Array Point) (r : RayRecipe) : Bool :=
  decide (dot r.colX r.colX = 1 ∧ dot r.colY r.colY = 1 ∧ dot r.colX r.colY = 0) &&
  partIndices ns r.first && partIndices ns r.second && partIndices ns r.last &&
  decide (partSum ns r.first = moveNormal r normals[0]! ∧
    partSum ns r.second = moveNormal r normals[1]!) &&
  let target := moveNormal r normals[if r.side then 3 else 2]!
  match r.correction with
  | none => decide (partSum ns r.last = target)
  | some fix =>
    r.last.any (fun (i,w) => decide (i = fix.label ∧ 0 < w)) &&
    decide (0 ≤ fix.epsilon ∧ dot fix.delta fix.delta ≤ fix.epsilon * fix.epsilon ∧
      add (partSum ns r.last) fix.delta = target)

def primitiveCoefficients (ns : Array Point) : PrimitiveKind → List (Nat × Point)
  | .support i j => [(i,ns[i]!),(j,smul (-1) ns[i]!)]
  | .diameter => [(1,(1,0)),(0,(-1,0))]
  | .escape r =>
    let mu := rayMultiplier r.side
    let mk (l : List DirectedPart) (factor : Rat) : List (Nat × Point) := l.map (fun (i,w) => (i,smul (factor*w) ns[i]!))
    mk r.first mu.1 ++ mk r.second mu.2 ++ mk r.last 1 ++
      (r.correction.toList.map (fun c => (c.label,c.delta)))

def accumulate {α} [Inhabited α] (zero : α) (plus : α → α → α)
    (n : Nat) (entries : List (Nat × α)) : Array α :=
  entries.foldl (fun a (i,p) => a.modify i (plus p)) (Array.replicate n zero)

def exactRowCheck (ns : Array Point) (p : Primitive) : Bool :=
  decide (0 < p.denominator) &&
  p.forces.all (fun (i,_) => i < ns.size) &&
  (match p.kind with
   | .support i j => decide (i < ns.size ∧ j < ns.size ∧ i ≠ j)
   | .diameter => decide (3 ≤ ns.size)
   | .escape r => rayRecipeCheck ns r) &&
  let expected := accumulate (0,0) add ns.size (primitiveCoefficients ns p.kind)
  let actual := accumulate (0,0) add ns.size (p.forces.map (fun (i,(x,y)) =>
    (i,((x : Rat)/(p.denominator : Rat),(y : Rat)/(p.denominator : Rat)))))
  (List.range ns.size).all (fun i => decide (expected[i]! = actual[i]!))

def weightedError (primitives : Array Primitive) (certificate : LeafRecipe) : Rat :=
  certificate.terms.foldl (fun acc t =>
    match primitives[t.id]!.kind with
    | .escape r => acc + (t.weight : Rat) * ((r.correction.map Correction.epsilon).getD 0)
    | _ => acc) 0

def weightedOffsets (primitives : Array Primitive) (certificate : LeafRecipe) :
    List (Nat × (Bool × Nat)) :=
  let getSide := fun side => certificate.terms.filterMap (fun t =>
    match primitives[t.id]!.kind with
    | .escape r => if r.side == side then some (t.occurrence, (side,t.weight)) else none
    | _ => none)
  getSide false ++ getSide true

def combinedForces (primitives : Array Primitive) (certificate : LeafRecipe)
    (denominator offsetDenominator : Nat) : List (Nat × Force) :=
  certificate.terms.flatMap fun t =>
    let p := primitives[t.id]!
    let fac := denominator / (offsetDenominator * p.denominator) * t.weight
    p.forces.map (fun (i,(x,y)) => (i,((fac : Int)*x,(fac : Int)*y)))

def packedLeaf (primitives : Array Primitive) (certificate : LeafRecipe) (l : Leaf) : Leaf :=
  { l with forces := combinedForces primitives certificate l.denominator l.offsetDenominator }

def leafRecipeCheck (primitives : Array Primitive) (certificate : LeafRecipe) (l : Leaf) : Bool :=
  certificate.terms.all (fun t =>
    let p := primitives[t.id]!
    decide (t.id < primitives.size ∧ 0 < t.weight ∧ p.table = certificate.table ∧
      l.denominator % (l.offsetDenominator*p.denominator) = 0)) &&
  decide (weightedOffsets primitives certificate = l.offsetTerms ∧
    weightedError primitives certificate = l.error * (l.offsetDenominator : Rat)) &&
  leafCheck (packedLeaf primitives certificate l)

theorem checkedLeafRecipe {ps : Array Primitive} {c : LeafRecipe} {l : Leaf}
    (accepted : leafRecipeCheck ps c l = true) :
    weightedOffsets ps c = l.offsetTerms ∧
    weightedError ps c = l.error * (l.offsetDenominator : Rat) ∧
    RefinedUpper.check (terminal (packedLeaf ps c l)) = true := by
  have outer := Bool.and_eq_true_iff.mp accepted
  have checks := Bool.and_eq_true_iff.mp outer.1
  have props := of_decide_eq_true checks.2
  exact ⟨props.1, props.2, terminal_checked outer.2⟩

theorem normalizedFactor {den multiplierDen d w : Nat}
    (exactDivision : den % (multiplierDen*d) = 0) :
    (den / (multiplierDen*d) * w) * (multiplierDen*d) = den*w := by
  have h := Nat.mod_add_div den (multiplierDen*d)
  rw [exactDivision, Nat.zero_add] at h
  calc
    (den / (multiplierDen*d) * w) * (multiplierDen*d) =
        ((multiplierDen*d) * (den / (multiplierDen*d))) * w := by ac_rfl
    _ = den*w := by rw [h]


#print axioms ray_guards_checked
end UpperSealData



