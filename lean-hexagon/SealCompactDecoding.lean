import SealPrimitiveChecks
import Lean.Data.Json

namespace UpperSealData.Compact
open Lean

private def arr (j : Json) (n : Nat) : Except String (Array Json) := do
  let a ← j.getArr?
  if a.size = n then pure a else throw s!"Expected {n} fields"

private def listOf (f : Json → Except String α) (j : Json) : Except String (List α) := do
  let a ← j.getArr?
  a.toList.mapM f

private def vector (f : Json → Except String α) (j : Json) : Except String (α × α) := do
  let a ← arr j 2
  pure (← f a[0]!, ← f a[1]!)

private def rat (j : Json) : Except String Rat := do
  let a ← arr j 2
  let n ← a[0]!.getInt?
  let d ← a[1]!.getNat?
  if 0 < d then pure ((n : Rat) / (d : Rat)) else throw "Zero denominator"

private def point : Json → Except String Point := vector rat

private def part (j : Json) : Except String DirectedPart := do
  let a ← arr j 2
  pure (← a[0]!.getNat?, ← rat a[1]!)

private def correction (j : Json) : Except String (Option Correction) := do
  if j.isNull then pure none else
    let a ← arr j 3
    pure (some ⟨← a[0]!.getNat?, ← point a[1]!, ← rat a[2]!⟩)

private def primitiveKind (j : Json) : Except String PrimitiveKind := do
  let a ← j.getArr?
  match ← a[0]!.getNat? with
  | 0 =>
    let a ← arr j 3
    pure (.support (← a[1]!.getNat?) (← a[2]!.getNat?))
  | 1 =>
    let _ ← arr j 1
    pure .diameter
  | 2 =>
    let a ← arr j 9
    pure (.escape ⟨← a[1]!.getBool?, ← a[2]!.getNat?, ← point a[3]!,
      ← point a[4]!, ← listOf part a[5]!, ← listOf part a[6]!,
      ← listOf part a[7]!, ← correction a[8]!⟩)
  | _ => throw "Invalid primitive kind"

private def force (j : Json) : Except String (Nat × Force) := do
  let a ← arr j 3
  pure (← a[0]!.getNat?, (← a[1]!.getInt?, ← a[2]!.getInt?))

def primitive (j : Json) : Except String Primitive := do
  let a ← arr j 4
  pure ⟨← a[0]!.getNat?, ← primitiveKind a[1]!, ← a[2]!.getNat?, ← listOf force a[3]!⟩

private def weighted (j : Json) : Except String WeightedPrimitive := do
  let a ← arr j 3
  pure ⟨← a[0]!.getNat?, ← a[1]!.getNat?, ← a[2]!.getNat?⟩

private def rectangle (j : Json) : Except String ContactRect := do
  let a ← arr j 4
  pure ⟨← a[0]!.getNat?, ← a[1]!.getNat?, ← a[2]!.getNat?, ← a[3]!.getNat?⟩

private def offsetTerm (j : Json) : Except String (Nat × (Bool × Nat)) := do
  let a ← arr j 3
  pure (← a[0]!.getNat?, (← a[1]!.getBool?, ← a[2]!.getNat?))

def terminalPair (j : Json) : Except String (LeafRecipe × Leaf) := do
  let a ← arr j 10
  let r : LeafRecipe := ⟨← a[0]!.getNat?, ← listOf weighted a[1]!⟩
  let l : Leaf := ⟨← rectangle a[2]!, ← listOf (vector Json.getNat?) a[3]!,
    ← a[4]!.getNat?, ← a[5]!.getNat?, [], ← a[6]!.getNat?, ← a[7]!.getNat?,
    ← listOf offsetTerm a[8]!, ← rat a[9]!, 0⟩
  pure (r,l)

def arrayOf (f : Json → Except String α) (j : Json) : Except String (Array α) := do
  let a ← j.getArr?
  a.mapM f

def readMany (f : Json → Except String α) (blocks : List String) : Except String (Array α) :=
  blocks.foldlM (fun acc src => do
    let j ← Json.parse src
    pure (acc ++ (← arrayOf f j))) #[]

def layout : Json → Except String (Array Point) := arrayOf point

end UpperSealData.Compact

