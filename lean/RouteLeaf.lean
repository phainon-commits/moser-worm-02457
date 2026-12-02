import Shard015

namespace WormRouting

def Tree.every (p : Encounter → Bool) : {t : Nat} → {b : Box} → Tree t b → Bool
  | _, _, .leaf i t b => p ⟨i,t,b⟩
  | _, _, .choice _ l r | _, _, .x _ l r | _, _, .y _ l r => l.every p && r.every p
  | _, _, .dense _ c => c.every p

theorem Tree.selected {t b} (tr : Tree t b) (p : Encounter → Bool)
    (h : tr.every p = true) (w : World) : p (tr.run w) = true := by
  induction tr with
  | leaf => exact h
  | choice _ l r hl hr =>
    have hh := Bool.and_eq_true_iff.mp h
    simp only [Tree.run]
    split
    · exact hr hh.2
    · exact hl hh.1
  | x _ l r hl hr =>
    have hh := Bool.and_eq_true_iff.mp h
    simp only [Tree.run]
    split
    · exact hl hh.1
    · exact hr hh.2
  | y _ l r hl hr =>
    have hh := Bool.and_eq_true_iff.mp h
    simp only [Tree.run]
    split
    · exact hl hh.1
    · exact hr hh.2
  | dense _ c hc => exact hc h

namespace Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def terminalInRange (e : Encounter) : Bool := decide (e.terminal < 22518)
theorem indexCoverage : whole.every terminalInRange = true := by decide
theorem inCheckedRange (w : World) : (whole.run w).terminal < 22518 :=
  of_decide_eq_true (whole.selected terminalInRange indexCoverage w)

#print axioms inCheckedRange
end Data
end WormRouting
