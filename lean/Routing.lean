import Lean

namespace WormRouting

structure Box where
  p0 : Nat
  p1 : Nat
  q0 : Nat
  q1 : Nat
  deriving Repr, DecidableEq

def Box.Has (b : Box) (p q : Nat) : Prop :=
  b.p0 ≤ p ∧ p ≤ b.p1 ∧ b.q0 ≤ q ∧ q ≤ b.q1

structure World where
  p : Nat
  q : Nat
  ray : Nat → Nat → Bool
  visit : Nat → Nat → Nat

inductive Guard where
  | ray (table index : Nat)
  | order (table a b : Nat)

def Guard.side (w : World) : Guard → Bool
  | .ray t i => w.ray t i
  | .order t a b => decide (w.visit t b < w.visit t a)

-- All boxes use the same two integer ranks in the union of contact directions.
-- A leaf records the source terminal number, its current table and its rectangle.
inductive Tree : Nat → Box → Type where
  | leaf (id : Nat) (t : Nat) (b : Box) : Tree t b
  | choice {t b} (g : Guard) (l r : Tree t b) : Tree t b
  | x {t} {b : Box} (k : Nat)
      (l : Tree t {b with p1 := k}) (r : Tree t {b with p0 := k+1}) : Tree t b
  | y {t} {b : Box} (k : Nat)
      (l : Tree t {b with q1 := k}) (r : Tree t {b with q0 := k+1}) : Tree t b
  | dense {t b} (next : Nat) (a : Tree next b) : Tree t b

structure Encounter where
  terminal : Nat
  table : Nat
  box : Box
  deriving Repr

def Tree.run (w : World) : {t : Nat} → {b : Box} → Tree t b → Encounter
  | _, _, .leaf id t b => ⟨id,t,b⟩
  | _, _, .choice g l r => if g.side w then r.run w else l.run w
  | _, _, .x k l r => if w.p ≤ k then l.run w else r.run w
  | _, _, .y k l r => if w.q ≤ k then l.run w else r.run w
  | _, _, .dense _ a => a.run w

theorem Tree.cover {t b} (tree : Tree t b) (w : World) (h : b.Has w.p w.q) :
    (tree.run w).box.Has w.p w.q := by
  induction tree with
  | leaf => exact h
  | choice g l r il ir =>
    simp only [Tree.run]
    split
    · exact ir h
    · exact il h
  | x k l r il ir =>
    rcases h with ⟨h1,h2,h3,h4⟩
    simp only [Tree.run]
    split
    · exact il ⟨h1,by assumption,h3,h4⟩
    · exact ir ⟨by dsimp; omega,h2,h3,h4⟩
  | y k l r il ir =>
    rcases h with ⟨h1,h2,h3,h4⟩
    simp only [Tree.run]
    split
    · exact il ⟨h1,h2,h3,by assumption⟩
    · exact ir ⟨h1,h2,by dsimp; omega,h4⟩
  | dense _ a ih => exact ih h

-- In a tie the chosen branch is first-before-second, hence both weak orders are covered.
theorem order_path (w : World) (t i j : Nat) :
    if (Guard.order t i j).side w then w.visit t j ≤ w.visit t i else w.visit t i ≤ w.visit t j := by
  by_cases h : w.visit t j < w.visit t i <;> simp [Guard.side,h] <;> omega

#print axioms Tree.cover
#print axioms order_path

end WormRouting
