import MoserWorm.UpperBound.Certificate.Spec
import Lean.Data.Json

namespace UpperSealRoute.Data
open MoserWorm.UpperBound.Certificate

private def labelPoints (text : String) : Array Q2 :=
  let a := ((Lean.Json.parse text).bind (Lean.fromJson? (α := Array (Array Int)))).toOption.getD #[]
  a.map fun p => (((p[0]! : Int) : Rat)/((p[1]! : Int) : Rat), ((p[2]! : Int) : Rat)/((p[3]! : Int) : Rat))

def right : Array Q2 := labelPoints (include_str "route-payload/labels-right.json")
def left : Array Q2 := labelPoints (include_str "route-payload/labels-left.json")
def rightCount : Nat := 1449
def leftCount : Nat := 1447
def globalLabels : LabelTables := ⟨rightCount, leftCount, right, left⟩
end UpperSealRoute.Data

