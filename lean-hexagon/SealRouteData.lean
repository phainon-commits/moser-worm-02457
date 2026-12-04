import SealRoute
import SealPoseData
import SealLabelData

namespace UpperSealRoute.Data

private def decodeTables (text : String) : Array Table :=
  let a := ((Lean.Json.parse text).bind (Lean.fromJson? (α := Array (Array (Array Nat))))).toOption.getD #[]
  a.mapIdx fun i row => ⟨row[0]!.toList,row[1]!.toList,#[],i⟩

def config : Config := ⟨rightCount, decodeTables (include_str "route-payload/config.json")⟩
end UpperSealRoute.Data
