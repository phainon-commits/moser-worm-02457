import CandidateLocalWorld
import SealRouteData
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.List.OfFn
open Lean MoserWorm MoserWorm.UpperBound MoserWorm.UpperBound.Certificate
open MoserWorm.UpperBound.CandidateContact UpperSealRoute UpperSealRoute.Data
namespace UpperSeal

def subTable (x : Table) : LabelTables :=
  ⟨x.r.length,x.l.length,
    Array.ofFn (fun i : Fin x.r.length => globalLabels.right.getD (x.r[i.val]-1) (0,0)),
    Array.ofFn (fun i : Fin x.l.length => globalLabels.left.getD (x.l[i.val]-1) (0,0))⟩

def okList (bound : Nat) (xs : List Nat) := xs.all (fun a => 1 ≤ a && a ≤ bound)
def okTable (x : Table) :=
  okList rightCount x.r && okList leftCount x.l && labelsOK (subTable x)
set_option maxRecDepth 150000
set_option maxHeartbeats 0
theorem actualTables : config.tables.all okTable = true := by native_decide

theorem tableGood {t : Nat} (ht : t < config.tables.size) : okTable (config.table t) = true := by
  simpa [Config.table,ht] using Array.all_eq_true.mp actualTables t ht

theorem boundLabel {xs : List Nat} {n : Nat} (hs : okList n xs = true) (i : Fin xs.length) :
    1 ≤ xs[i.val] ∧ xs[i.val] ≤ n := by
  have hh := List.all_eq_true.mp hs _ (List.getElem_mem i.isLt)
  simpa using hh

def embed (xs : List Nat) (n : Nat) (h : okList n xs = true) (i : Fin xs.length) : Fin n :=
  ⟨xs[i.val]-1, by have hb := boundLabel h i; omega⟩

def subsequence (x : Table) (ok : okTable x = true) : DirectionSubsequence (subTable x) globalLabels where
  right := embed x.r rightCount ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1)
  left := embed x.l leftCount ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2)
  right_normal := by intro i; have hi : i.val < x.r.length := i.isLt; simp [LabelTables.rightNormal,subTable,globalLabels,embed,Array.getD,hi]
  left_normal := by intro i; have hi : i.val < x.l.length := i.isLt; simp [LabelTables.leftNormal,subTable,globalLabels,embed,Array.getD,hi]

theorem slot_eq_sum (xs : List Nat) (p : Nat) :
    slot xs p = (xs.map (fun a => if a ≤ p then 1 else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a ≤ p <;> simp [slot,h,Nat.add_comm] at ih ⊢ <;> omega

theorem project_eq_slot {xs : List Nat} {n : Nat} (ok : okList n xs = true) (p : Nat) :
    projectedSplit (embed xs n ok) p = slot xs p := by
  rw [slot_eq_sum, ← List.ofFn_getElem_eq_map, List.sum_ofFn,projectedSplit,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  have hb := boundLabel ok i
  change (if xs[i.val]-1 < p then 1 else 0) = (if xs[i.val] ≤ p then 1 else 0)
  have hb0 : 1 ≤ xs[i.val] := hb.1
  by_cases h : xs[i.val] ≤ p
  · exact (if_pos (show xs[i.val]-1 < p by omega)).trans (if_pos h).symm
  · exact (if_neg (show ¬xs[i.val]-1 < p by omega)).trans (if_neg h).symm

theorem selectedSubtable (x : Table) (ok : okTable x = true)
    {K : Set Plane} (G : GeometricWorld K globalLabels) :
    ∃ L : GeometricWorld K (subTable x), L.witness = G.witness ∧
      L.model.p = slot x.r G.model.p ∧ L.model.q = slot x.l G.model.q ∧
      (∀ i < 3, L.model.rank i = G.model.rank i) ∧
      (∀ i : Fin x.r.length, L.model.rank (3+i.val) = G.model.rank (2+x.r[i.val])) ∧
      (∀ i : Fin x.l.length, L.model.rank (3+x.r.length+i.val) =
        G.model.rank (2+rightCount+x.l[i.val])) := by
  let e := subsequence x ok
  obtain ⟨L,hw,hp,hq,ha,hr,hl⟩ := local_world_with_projected_splits G e
    (Bool.and_eq_true_iff.mp ok).2
  have oks := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1
  refine ⟨L,hw,hp.trans (project_eq_slot oks.1 _),hq.trans (project_eq_slot oks.2 _),ha,?_,?_⟩
  · intro i
    have h := hr i
    change L.model.rank (3+i.val) = G.model.rank (3+(x.r[i.val]-1)) at h
    have hi := boundLabel oks.1 i
    rwa [show 3+(x.r[i.val]-1) = 2+x.r[i.val] by omega] at h
  · intro i
    have h := hl i
    change L.model.rank (3+x.r.length+i.val) = G.model.rank (3+rightCount+(x.l[i.val]-1)) at h
    have hi := boundLabel oks.2 i
    rwa [show 3+rightCount+(x.l[i.val]-1) = 2+rightCount+x.l[i.val] by omega] at h

#print axioms selectedSubtable
#print axioms actualTables
theorem ranks_for_table {K : Set Plane} (W : GeometricWorld K globalLabels) {t : Nat} (ht : t < config.tables.size) :
    let tab := config.table t
    ∃ L : GeometricWorld K (subTable tab), L.witness = W.witness ∧
      L.model.p = slot tab.r W.model.p ∧ L.model.q = slot tab.l W.model.q ∧
      ∀ k < (subTable tab).nLab, L.model.rank k = W.model.rank (config.label t k) := by
  let tab := config.table t
  have good := tableGood (t:=t) ht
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
    simpa [Config.label,h3,hR,tab,j,List.getElem?_eq_getElem hL,show config.rightCount = rightCount from rfl] using h

#print axioms ranks_for_table
end UpperSeal

