import SealDataBase
import Checker

namespace UpperSealData

abbrev Force := Int × Int

structure ContactRect where
  rightLo : Nat
  rightHi : Nat
  leftLo : Nat
  leftHi : Nat
  deriving Inhabited

structure Leaf where
  rect : ContactRect
  orders : List (Nat × Nat)
  rightCount : Nat
  leftCount : Nat
  forces : List (Nat × Force)
  denominator : Nat
  offsetDenominator : Nat
  offsetTerms : List (Nat × (Bool × Nat))
  error : Rat
  boundSquared : Rat
  deriving Inhabited

def fAdd (a b : Force) : Force := (a.1+b.1,a.2+b.2)
def fSub (a b : Force) : Force := (a.1-b.1,a.2-b.2)
def normSquared (a : Force) : Int := a.1*a.1 + a.2*a.2

def labels (l : Leaf) : Nat := 3 + l.rightCount + l.leftCount

def forceArray (l : Leaf) : Array Force :=
  l.forces.foldl (fun a (i,p) => a.modify i (fAdd p)) (Array.replicate (labels l) (0,0))

def residual (l : Leaf) : Rat :=
  let offsets := l.offsetTerms.foldl (fun acc (i, side, w) =>
    let p := nodeOffsets i
    acc + (w : Rat) * (if side then p.2 else p.1)) 0
  offsets / (l.offsetDenominator : Rat) - l.error

/-- The exact terminal data passed to the pre-existing proved checker. -/
def terminal (l : Leaf) : RefinedUpper.Leaf :=
  let a := forceArray l
  let r := residual l * (l.denominator : Rat)
  ⟨l.rect.rightLo,l.rect.rightHi,l.rect.leftLo,l.rect.leftHi,
    a[0]!,a[1]!,a[2]!, (List.range l.rightCount).map (fun i => a[3+i]!),
    (List.range l.leftCount).map (fun i => a[3+l.rightCount+i]!),
    l.orders, r.num, 1, (r.den : Int)⟩

def leafCheck (l : Leaf) : Bool :=
  decide (0 < l.denominator ∧ 0 < l.offsetDenominator ∧ 0 ≤ l.error) &&
  l.offsetTerms.all (fun (i,_,w) => decide (0 < i ∧ i < nodePolicy.size ∧ 0 < w)) &&
  l.forces.all (fun (i,_) => decide (i < labels l)) &&
  RefinedUpper.check (terminal l)

theorem terminal_checked {l : Leaf} (ok : leafCheck l = true) :
    RefinedUpper.check (terminal l) = true :=
  (Bool.and_eq_true_iff.mp ok).2

end UpperSealData
