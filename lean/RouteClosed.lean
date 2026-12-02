import GeometricRoute
open Lean WormRouting WormRouting.Data
namespace WormInterface.Frozen
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def decode [FromJson α] [Inhabited α] (s : String) : α :=
  (Json.parse s >>= fromJson?).toOption.getD default

def config : Config := decode (include_str "routing-tables.json")
def records : Array Meta := decode (include_str "routing-metadata.json")

def checked : Bool := config.tables.size == 506 && records.size == 22518 &&
  audit config records whole []

theorem whole_valid : checked = true := by native_decide
theorem localAdmissible (o : Observation) (h0 : o.p ≤ 1449) (h1 : o.q ≤ 1447) :
    Admissible config o records (whole.run (o.world config)) := by
  have ha := (Bool.and_eq_true_iff.mp whole_valid).2
  exact audit_sound whole o [] ha (by simp) ⟨Nat.zero_le _, h0, Nat.zero_le _, h1⟩

def altered : Array Meta := records.modify 0 (fun m => {m with geometry := 505})
theorem rejects_wrong_table : audit config altered whole [] = false := by native_decide
def flipRay : Array Meta := records.modify 0 (fun m => {m with rays := m.rays.map fun (i,b) => (i,!b)})
theorem rejects_wrong_ray : audit config flipRay whole [] = false := by native_decide
#print axioms whole_valid
#print axioms localAdmissible
#print axioms rejects_wrong_table
#print axioms rejects_wrong_ray
end WormInterface.Frozen
