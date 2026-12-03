import Std

namespace RefinedUpper

abbrev Vec := Int × Int
def add (u v : Vec) : Vec := (u.1 + v.1, u.2 + v.2)
def sub (u v : Vec) : Vec := (u.1 - v.1, u.2 - v.2)
def norm2 (u : Vec) : Int := u.1 * u.1 + u.2 * u.2

structure Leaf where
  pLo : Nat
  pHi : Nat
  qLo : Nat
  qHi : Nat
  bottomLeft : Vec
  bottomRight : Vec
  top : Vec
  right : List Vec
  left : List Vec
  orders : List (Nat × Nat)
  boundNum : Int
  forceFactor : Int
  offsetDen : Int
  deriving Repr

def prefixSums (xs : List Vec) : List Vec :=
  (xs.foldl (fun acc x => add (acc.headD (0,0)) x :: acc) [(0,0)]).reverse

def ordered (orders : List (Nat × Nat)) (contains : Nat → Bool) : Bool :=
  orders.all fun (earlier, later) => !contains later || contains earlier

def strip (xs : List Vec) (start : Nat) (allowed : Nat → Nat → Bool) (ok : Vec → Bool) : Bool :=
  (xs.drop start).zipIdx start |>.all fun (a, i) =>
    (xs.drop (i+1)).zipIdx (i+1) |>.all fun (b,j) => !allowed i j || ok (sub b a)

def check (l : Leaf) : Bool :=
  let r := prefixSums l.right
  let s := prefixSums l.left
  let rightEnd := 3 + l.right.length
  let last := s.getLastD (0,0)
  let proper := l.pLo ≤ l.pHi && l.pHi ≤ l.right.length &&
    l.qLo ≤ l.qHi && l.qHi ≤ l.left.length
  let balanced := add (add (add l.bottomLeft l.bottomRight) l.top)
    (add (r.getLastD (0,0)) last) == (0,0)
  let limit := l.boundNum * l.forceFactor
  let limitSq := limit * limit
  let scaleSq := l.offsetDen * l.offsetDen
  let ok := fun v => norm2 v * scaleSq ≤ limitSq
  proper && balanced && l.boundNum > 0 && l.forceFactor > 0 && l.offsetDen > 0 &&
    l.orders.all (fun (i,j) => i != j && i < rightEnd + l.left.length && j < rightEnd + l.left.length) &&
    strip s l.qLo (fun i j => ordered l.orders fun k => rightEnd+i ≤ k && k < rightEnd+j) ok &&
    ((s.take (l.qHi+1)).zipIdx).all (fun (a,j) =>
      !(ordered l.orders fun k => k == 0 || rightEnd+j ≤ k) || ok (add (sub last a) l.bottomLeft)) &&
    ((r.drop l.pLo).zipIdx l.pLo).all (fun (a,j) =>
      !(ordered l.orders fun k => !(k == 1 || (3 ≤ k && k < 3+j))) || ok (add a l.bottomRight)) &&
    strip (r.take (l.pHi+1)) 0 (fun i j => ordered l.orders fun k => !(3+i ≤ k && k < 3+j)) ok


def scalarCheck (d : Int × Int × Int × Int) : Bool :=
  let (maxSq, common, e2, e3) := d
  let off2 : Int := 1095994750215971671339439312153799407
  let off3 : Int := 933585730236838686919483286514725362
  let offDen : Int := 2096249761063000000000000000000000000
  let b := e2 * off2 + e3 * off3
  let c := common * b
  maxSq ≥ 0 && common > 0 && e2 ≥ 0 && e3 ≥ 0 && b > 0 &&
    maxSq * offDen * offDen ≤ c * c

end RefinedUpper



