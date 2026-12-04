import SealRouteData

namespace UpperSealRoute.Data
open WormRouting

/-- The decoder constructs the box type of each child from its parent. A malformed
node or exhausted fuel produces a sentinel terminal that cannot pass the route audit. -/
private def decodeTree (a : Array (Array Nat)) :
    Nat → Nat → (t : Nat) → (b : Box) → Tree t b
  | 0, _, t, b => .leaf 23879 t b
  | fuel+1, i, t, b =>
    let x := a[i]?.getD #[]
    if x.size != 6 then .leaf 23879 t b else
    match x[0]! with
    | 0 => .leaf x[1]! t b
    | 1 => .choice (.ray x[1]! x[2]!)
        (decodeTree a fuel x[4]! t b) (decodeTree a fuel x[5]! t b)
    | 2 => .choice (.order x[1]! x[2]! x[3]!)
        (decodeTree a fuel x[4]! t b) (decodeTree a fuel x[5]! t b)
    | 3 => .x x[1]!
        (decodeTree a fuel x[4]! t {b with p1 := x[1]!})
        (decodeTree a fuel x[5]! t {b with p0 := x[1]!+1})
    | 4 => .y x[1]!
        (decodeTree a fuel x[4]! t {b with q1 := x[1]!})
        (decodeTree a fuel x[5]! t {b with q0 := x[1]!+1})
    | 5 => .dense x[1]! (decodeTree a fuel x[4]! x[1]! b)
    | _ => .leaf 23879 t b

def rootBox : Box := ⟨0,rightCount,0,leftCount⟩

def whole : Tree 0 rootBox :=
  let rows := ((Lean.Json.parse (include_str "route-payload/tree.json")).bind
    (Lean.fromJson? (α := Array (Array Nat)))).toOption.getD #[]
  decodeTree rows 33 48582 0 rootBox

end UpperSealRoute.Data
