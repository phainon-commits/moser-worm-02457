import RecipeBank
import RouteClosed
import PhysicalPoses

namespace WormRecipes
open MoserWorm.UpperBound MoserWorm.UpperBound.Certificate
open WormInterface.Frozen
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def frozenRouteTest (r : Nat) : Bool :=
  let g := (config.table r).geometry
  g < 506 && (byGeometry g).rt == r

def frozenGeometryTest (g : Nat) : Bool :=
  let r := (byGeometry g).rt
  r < 506 && (config.table r).geometry == g

def frozenTableTest (g : Nat) : Bool :=
  let row := byGeometry g
  let t := config.table row.rt
  let ns := normals g
  frozenGeometryTest g && t.r.length == row.r &&
  ns.size == 3+t.r.length+t.l.length &&
  (List.range ns.size).all (fun i =>
    (ns[i]?.getD (0,0)) ==
    globalLabels.normalOf (config.label row.rt i))

def frozenPosesTest : Bool :=
  poses.size == 2172 && PhysicalPoses.all.size == 2172 &&
  (List.range 2172).all (fun i => matrixAt i == PhysicalPoses.matrix i)

def frozenPoseAt (i : Nat) : Bool :=
  match bank[i]?,keys[i]? with
  | some a,some b =>
    b.tag != 2 || (b.pid < 2172 && config.pose (byGeometry a.g).rt b.i == b.pid)
  | _,_ => false

theorem frozenTablesCertified : (List.range 506).all frozenTableTest = true := by native_decide
theorem frozenRoutesCertified : (List.range 506).all frozenRouteTest = true := by native_decide
theorem frozenPosesCertified : frozenPosesTest = true := by native_decide
theorem frozenPoseRowsCertified : (List.range 8715).all frozenPoseAt = true := by native_decide

theorem frozenTableAt {g : Nat} (hg : g < 506) : frozenTableTest g = true :=
  List.all_eq_true.mp frozenTablesCertified g (List.mem_range.mpr hg)
theorem frozenPoseRowAt {i : Nat} (hi : i < 8715) : frozenPoseAt i = true :=
  List.all_eq_true.mp frozenPoseRowsCertified i (List.mem_range.mpr hi)

theorem routeOfGeometry {g : Nat} (hg : g < 506) :
    (byGeometry g).rt < 506 ∧ (config.table (byGeometry g).rt).geometry = g := by
  have h := frozenTableAt hg
  simp only [frozenTableTest, frozenGeometryTest, Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1.1.1,eq_of_beq h.1.1.1.2⟩

theorem geometryOfRoute {r : Nat} (hr : r < 506) :
    (config.table r).geometry < 506 ∧ (byGeometry (config.table r).geometry).rt = r := by
  have h := List.all_eq_true.mp frozenRoutesCertified r (List.mem_range.mpr hr)
  simp only [frozenRouteTest, Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1,eq_of_beq h.2⟩

theorem frozenTableDimensions {g : Nat} (hg : g < 506) :
    let t := config.table (byGeometry g).rt
    t.r.length = (byGeometry g).r ∧ (normals g).size = 3+t.r.length+t.l.length := by
  have h := frozenTableAt hg
  simp only [frozenTableTest, Bool.and_eq_true] at h
  exact ⟨eq_of_beq h.1.1.2,eq_of_beq h.1.2⟩
theorem frozenLocalNormal {g i : Nat} (hg : g < 506) (hi : i < (normals g).size) :
    RefinedUpper.Terminal.tableNormal (normals g) i =
      globalLabels.normalOf (config.label (byGeometry g).rt i) := by
  have h := frozenTableAt hg
  simp only [frozenTableTest, Bool.and_eq_true] at h
  exact eq_of_beq (List.all_eq_true.mp h.2 i (List.mem_range.mpr hi))

theorem frozenMatrix {i : Nat} (hi : i < 2172) :
    matrixAt i = PhysicalPoses.matrix i := by
  have h := frozenPosesCertified
  simp only [frozenPosesTest, Bool.and_eq_true] at h
  exact eq_of_beq (List.all_eq_true.mp h.2 i (List.mem_range.mpr hi))

theorem frozenEscapePose {i : Nat} {a : BankRow} {b : RecipeKey}
    (hi : i < 8715) (ha : bank[i]? = some a) (hb : keys[i]? = some b) (hTag : b.tag = 2) :
    b.pid < 2172 ∧ config.pose (byGeometry a.g).rt b.i = b.pid := by
  have h := frozenPoseRowAt hi
  simp [frozenPoseAt,ha,hb,hTag,Bool.and_eq_true] at h
  exact h

#print axioms frozenTablesCertified
#print axioms frozenRoutesCertified
#print axioms frozenPosesCertified
#print axioms frozenPoseRowsCertified
#print axioms routeOfGeometry
#print axioms geometryOfRoute
#print axioms frozenLocalNormal
#print axioms frozenMatrix
#print axioms frozenEscapePose
end WormRecipes


