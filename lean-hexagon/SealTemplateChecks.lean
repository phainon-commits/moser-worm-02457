import SealDataBase

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace UpperSealData

def dot (p q : Point) : Rat := p.1*q.1 + p.2*q.2
def cross (p q : Point) : Rat := p.1*q.2 - p.2*q.1
def add (p q : Point) : Point := (p.1+q.1,p.2+q.2)
def smul (a : Rat) (p : Point) : Point := (a*p.1,a*p.2)

/-- Nonnegative dual coefficients certifying outer half-plane implications. -/
def dualCheck (outer : Point) (limit : Rat) (offsets : List Rat)
    (i j : Nat) : Bool :=
  let a := normals[i]!
  let b := normals[j]!
  let d := cross a b
  if d == 0 then false else
    let x := cross outer b / d
    let y := cross a outer / d
    decide (0 ≤ x ∧ 0 ≤ y ∧ x * offsets[i]! + y * offsets[j]! ≤ limit) &&
    decide (add (smul x a) (smul y b) = outer)

def outerWalls : List (Point × Rat) := polygonNormals.zip polygonOffsets

def templateCheck (t : Template) : Bool :=
  let offsets := [0, 0, t.offsets.1, t.offsets.2]
  t.vertices.length == 4 &&
  t.vertices.all (fun p => (normals.zip offsets).all (fun (n, h) => decide (dot n p ≤ h))) &&
  outerWalls.all (fun (n, h) =>
    (List.range 4).any (fun i => (List.range 4).any (dualCheck n h offsets i)))

theorem templates_checked : templates.all templateCheck = true := by
  native_decide

theorem node_policy_checked :
    nodePolicy.size = 20583 ∧ nodePolicy.all (· < templates.size) = true := by
  native_decide

#print axioms templates_checked
#print axioms node_policy_checked

end UpperSealData


