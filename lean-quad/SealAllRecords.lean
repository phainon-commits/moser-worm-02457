import SealRouteData

namespace UpperSealRoute.Data

private def rowMeta (a : Array Nat) : Meta :=
  let nr := a[5]!
  let no := a[6]!
  let rays := (List.range nr).map fun i => (a[7+2*i]!, a[8+2*i]! != 0)
  let orders := (List.range no).map fun i =>
    (a[7+2*nr+2*i]!,a[8+2*nr+2*i]!)
  ⟨a[0]!,⟨a[1]!,a[2]!,a[3]!,a[4]!⟩,rays,orders⟩

private def decodeRecords (text : String) : Array Meta :=
  let a := ((Lean.Json.parse text).bind (Lean.fromJson? (α := Array (Array Nat)))).toOption.getD #[]
  a.map rowMeta

def records : Array Meta := decodeRecords (include_str "route-payload/records.json")
end UpperSealRoute.Data
