import LocalTableBridge
import DetailedLeaf
import WitnessRoute
open RefinedUpper RefinedUpper.Terminal WormInterface WormInterface.Frozen WormRouting WormRouting.Data
open MoserWorm MoserWorm.UpperBound MoserWorm.UpperBound.Certificate MoserWorm.UpperBound.CandidateContact
open WormRecipes
namespace CheckedWorm
noncomputable section
set_option maxRecDepth 150000
set_option maxHeartbeats 0

def tableRange (e : Encounter) := decide (e.table < 506)
theorem routeTableRange : whole.every tableRange = true := by native_decide
theorem selected_range (W : Actual) : (encounter W).table < 506 :=
  of_decide_eq_true (whole.selected tableRange routeTableRange ((observe W).world config))
theorem tableCount : config.tables.size = 506 := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp whole_valid).1).1
  exact eq_of_beq h

def joinNormals (t : Nat) :=
  let tab := config.table t
  let T := subTable tab
  let ns := normals tab.geometry
  ns.size == T.nLab && (List.range T.nLab).all (fun k => tableNormal ns k == T.normalOf k)
theorem goodNormals : (List.range 506).all joinNormals = true := by native_decide
theorem normalJoin {t k : Nat} (ht : t < 506) (hk : k < (subTable (config.table t)).nLab) :
    tableNormal (normals (config.table t).geometry) k = (subTable (config.table t)).normalOf k :=
  eq_of_beq (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp goodNormals t
    (List.mem_range.mpr ht))).2 k (List.mem_range.mpr hk))

theorem ranks_for_table (W : Actual) {t : Nat} (ht : t < 506) :
    let tab := config.table t
    ∃ L : GeometricWorld candidate (subTable tab), L.witness = W.witness ∧
      L.model.p = slot tab.r W.model.p ∧ L.model.q = slot tab.l W.model.q ∧
      ∀ k < (subTable tab).nLab, L.model.rank k = W.model.rank (config.label t k) := by
  let tab := config.table t
  have good := tableGood (t:=t) (tableCount ▸ ht)
  obtain ⟨L,hw,hp,hq,ha,hr,hl⟩ := selectedSubtable tab good W
  refine ⟨L,hw,hp,hq,?_⟩
  intro k hk
  change k < 3 + tab.r.length + tab.l.length at hk
  by_cases h3 : k < 3
  · simpa [Config.label,h3] using ha k h3
  by_cases hR : k-3 < tab.r.length
  · let i : Fin tab.r.length := ⟨k-3,hR⟩
    have e : 3+i.val = k := by dsimp [i]; omega
    have h := hr i
    rw [e] at h
    simpa [Config.label,h3,hR,tab,i,List.getElem?_eq_getElem] using h
  · let j : Fin tab.l.length := ⟨k-3-tab.r.length,by omega⟩
    have e : 3+tab.r.length+j.val = k := by dsimp [j]; omega
    have h := hl j
    rw [e] at h
    have hL : k - 3 - tab.r.length < tab.l.length := j.isLt
    simpa [Config.label,h3,hR,tab,j,List.getElem?_eq_getElem hL] using h

def orderBounds (m : Meta) : Bool :=
  let t := config.table (byGeometry m.geometry).rt
  m.orders.all (fun (a,b) => decide (a < 3+t.r.length+t.l.length ∧ b < 3+t.r.length+t.l.length))
theorem allOrderBounds : records.all orderBounds = true := by native_decide
theorem orderBoundsAt {m : Meta} {i : Nat} (hm : records[i]? = some m) : orderBounds m = true := by
  obtain ⟨hi,e⟩ := Array.getElem?_eq_some_iff.mp hm
  subst m
  exact Array.all_eq_true.mp allOrderBounds i hi

#print axioms selected_range
#print axioms tableCount
#print axioms normalJoin
#print axioms ranks_for_table
#print axioms orderBoundsAt

end
end CheckedWorm
