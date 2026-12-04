import MoserWorm.UpperBound.Certificate.Spec
import Lean.Data.Json.FromToJson.Basic

namespace UpperSealRoute.Data
open Lean MoserWorm.UpperBound.Certificate

private def encoded : Array (Array Int) :=
  ((Json.parse (include_str "seal-poses.json") >>= fromJson?).toOption.getD #[])
private def coefficient (xs : Array Int) (i : Nat) : Rat :=
  (xs[i]! : Rat) / (xs[i+1]! : Rat)

def matrices : Array QMat := encoded.map fun r =>
  ((coefficient r 0,coefficient r 2),(coefficient r 4,coefficient r 6))

def nodePose : Array Nat :=
  ((Json.parse (include_str "seal-pointers.json") >>= fromJson?).toOption.getD #[])
def lookupPose (n : Nat) : QMat := matrices[nodePose[n]!]!

theorem pose_payload_checked : matrices.size = 606 ∧ nodePose.size = 20583 ∧
    encoded.all (fun row => decide (row.size = 8 ∧ 0 < row[1]! ∧ 0 < row[3]! ∧ 0 < row[5]! ∧ 0 < row[7]!)) = true := by native_decide
end UpperSealRoute.Data
