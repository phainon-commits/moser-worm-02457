import SealJoinSpec
import SealAllRecords
import SealPackedLeaves
import SealLocalTable

namespace UpperSeal
open MoserWorm.UpperBound.Certificate UpperSealRoute UpperSealRoute.Data UpperSealData

theorem joined_all : checkJoins lookupPose nodePolicy.size primitives config records packedRows = true := by
  native_decide

def layoutsMatch (cfg : Config) : Bool :=
  (List.range cfg.tables.size).all fun t =>
    let tab := cfg.table t
    let T := subTable tab
    let ns := layoutNormals t
    decide (tab.geometry = t ∧ ns.size = T.nLab) &&
    (List.range T.nLab).all (fun k => decide (ns[k]! = T.normalOf k))

theorem layouts_match : layoutsMatch config = true := by native_decide

theorem layout_match_at {cfg : Config} (h : layoutsMatch cfg = true) {t : Nat} (ht : t < cfg.tables.size) :
    (cfg.table t).geometry = t ∧ (layoutNormals t).size = (subTable (cfg.table t)).nLab ∧
    ∀ k < (subTable (cfg.table t)).nLab, (layoutNormals t)[k]! = (subTable (cfg.table t)).normalOf k := by
  have hh := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  have eqs := of_decide_eq_true (Bool.and_eq_true_iff.mp hh).1
  exact ⟨eqs.1, eqs.2, fun k hk => of_decide_eq_true
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hh).2 k (List.mem_range.mpr hk))⟩

#print axioms joined_all
#print axioms layouts_match
end UpperSeal
