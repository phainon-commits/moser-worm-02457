import RouteLeaf
import Lean
namespace WormInterface
open WormRouting
open Lean

structure Table where
  r : List Nat
  l : List Nat
  tail : Array Nat
  geometry : Nat
  deriving FromJson, Inhabited

structure Config where
  base : Array Nat
  tables : Array Table
  deriving FromJson, Inhabited

structure LocalBox where
  p0 : Nat
  p1 : Nat
  q0 : Nat
  q1 : Nat
  deriving FromJson, Inhabited

structure Meta where
  geometry : Nat
  «local» : LocalBox
  rays : List (Nat × Bool)
  orders : List (Nat × Nat)
  deriving FromJson, Inhabited

def Config.table (c : Config) (t : Nat) : Table := c.tables[t]?.getD default

def Config.pose (c : Config) (t k : Nat) : Nat :=
  if k < c.base.size then c.base[k]?.getD 0
  else (c.table t).tail[k-c.base.size]?.getD 0

/-- The two equal downward normals remain distinct labels 0 and 1. -/
def Config.label (c : Config) (t i : Nat) : Nat :=
  let T := c.table t
  if i < 3 then i else if i-3 < T.r.length then
    2 + T.r[i-3]?.getD 0
  else 2 + 1449 + T.l[i-3-T.r.length]?.getD 0

def slot (indices : List Nat) (g : Nat) := (indices.filter (· ≤ g)).length

theorem slot_mono (indices : List Nat) {p q : Nat} (h : p ≤ q) :
    slot indices p ≤ slot indices q := by
  induction indices with
  | nil => exact Nat.le_refl _
  | cons i t ih =>
    by_cases hp : i ≤ p
    · have hq := Nat.le_trans hp h
      simpa [slot, hp, hq] using ih
    · by_cases hq : i ≤ q
      · simp [slot,hp,hq] at ih ⊢
        omega
      · simpa [slot,hp,hq] using ih

inductive Atom where
  | ray (pose : Nat) (side : Bool)
  | order (before after : Nat)
  deriving DecidableEq, Repr

/-- The ray is indexed by physical orientation, the visit by the union's contact label. -/
structure Observation where
  p : Nat
  q : Nat
  ray : Nat → Bool
  rank : Nat → Nat

def Observation.world (o : Observation) (c : Config) : World :=
  ⟨o.p,o.q,fun t i => o.ray (c.pose t i),fun t i => o.rank (c.label t i)⟩

def Atom.TrueAt (o : Observation) : Atom → Prop
  | .ray p s => o.ray p = s
  | .order a b => o.rank a ≤ o.rank b

def branch (c : Config) (g : Guard) (b : Bool) : Atom :=
  match g with
  | .ray t i => .ray (c.pose t i) b
  | .order t a z => if b then .order (c.label t z) (c.label t a)
                    else .order (c.label t a) (c.label t z)

theorem branch_true (o : Observation) (c : Config) (g : Guard) :
    Atom.TrueAt o (branch c g (g.side (o.world c))) := by
  cases g with
  | ray => rfl
  | order t a b =>
    by_cases h : o.rank (c.label t b) < o.rank (c.label t a)
    · simpa [branch,Guard.side,Observation.world,h,Atom.TrueAt] using Nat.le_of_lt h
    · simpa [branch,Guard.side,Observation.world,h,Atom.TrueAt] using Nat.le_of_not_gt h

def metaAtoms (c : Config) (t : Nat) (m : Meta) : List Atom :=
  (m.rays.map fun (i,v) => .ray (c.pose t i) v) ++
  (m.orders.map fun (a,b) => .order (c.label t a) (c.label t b))

def structural (c : Config) (t : Nat) (b : Box) (m : Meta) : Prop :=
  t < c.tables.size ∧ (c.table t).geometry = m.geometry ∧
    m.local.p0 ≤ slot (c.table t).r b.p0 ∧ slot (c.table t).r b.p1 ≤ m.local.p1 ∧
    m.local.q0 ≤ slot (c.table t).l b.q0 ∧ slot (c.table t).l b.q1 ≤ m.local.q1

instance (c : Config) (t : Nat) (b : Box) (m : Meta) : Decidable (structural c t b m) := by
  unfold structural
  infer_instance

def Accept (c : Config) (data : Array Meta) (past : List Atom) (e : Encounter) : Bool :=
  match data[e.terminal]? with
  | none => false
  | some m => decide (structural c e.table e.box m) &&
      (metaAtoms c e.table m).all (fun a => past.contains a)

def audit (c : Config) (data : Array Meta) : {t : Nat} → {b : Box} → Tree t b → List Atom → Bool
  | _, _, .leaf i t b, past => Accept c data past ⟨i,t,b⟩
  | _, _, .choice g l r, past =>
      audit c data l (branch c g false :: past) && audit c data r (branch c g true :: past)
  | _, _, .x _ l r, past => audit c data l past && audit c data r past
  | _, _, .y _ l r, past => audit c data l past && audit c data r past
  | _, _, .dense _ tr, past => audit c data tr past

/-- These are the facts consumed by the local contact and weight checks. -/
def Admissible (c : Config) (o : Observation) (data : Array Meta) (e : Encounter) : Prop :=
  ∃ m, data[e.terminal]? = some m ∧ (c.table e.table).geometry = m.geometry ∧
    m.local.p0 ≤ slot (c.table e.table).r o.p ∧ slot (c.table e.table).r o.p ≤ m.local.p1 ∧
    m.local.q0 ≤ slot (c.table e.table).l o.q ∧ slot (c.table e.table).l o.q ≤ m.local.q1 ∧
    (∀ i s, (i,s) ∈ m.rays → o.ray (c.pose e.table i) = s) ∧
    (∀ i j, (i,j) ∈ m.orders → o.rank (c.label e.table i) ≤ o.rank (c.label e.table j))

theorem accept_sound {c data past e} (o : Observation) (hh : Accept c data past e = true)
    (ht : ∀ a ∈ past, Atom.TrueAt o a) (hb : e.box.Has o.p o.q) :
    Admissible c o data e := by
  unfold Accept at hh
  split at hh
  · contradiction
  · rename_i m hm
    obtain ⟨hs,ha⟩ := Bool.and_eq_true_iff.mp hh
    obtain ⟨_,htab,h0,h1,h2,h3⟩ := of_decide_eq_true hs
    rcases hb with ⟨hp0,hp1,hq0,hq1⟩
    have yes : ∀ a ∈ metaAtoms c e.table m, Atom.TrueAt o a := by
      intro a h
      exact ht a (List.contains_iff_mem.mp (List.all_eq_true.mp ha a h))
    refine ⟨m,hm,htab,Nat.le_trans h0 (slot_mono _ hp0),Nat.le_trans (slot_mono _ hp1) h1,
      Nat.le_trans h2 (slot_mono _ hq0),Nat.le_trans (slot_mono _ hq1) h3,?_,?_⟩
    · intro i s hi
      apply yes (.ray (c.pose e.table i) s)
      exact List.mem_append_left _ (List.mem_map.mpr ⟨(i,s),hi,rfl⟩)
    · intro i j hj
      apply yes (.order (c.label e.table i) (c.label e.table j))
      exact List.mem_append_right _ (List.mem_map.mpr ⟨(i,j),hj,rfl⟩)

theorem audit_sound {c data t b} (tr : Tree t b) (o : Observation) (past : List Atom)
    (hh : audit c data tr past = true) (ht : ∀ a ∈ past, Atom.TrueAt o a)
    (hb : b.Has o.p o.q) : Admissible c o data (tr.run (o.world c)) := by
  induction tr generalizing past with
  | leaf => exact accept_sound o hh ht hb
  | dense _ _ ih => exact ih past hh ht hb
  | choice g l r il ir =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hh
    have hgood := branch_true o c g
    simp only [Tree.run]
    split <;> rename_i he
    · apply ir _ hr _ hb
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · simpa [he] using hgood
      · exact ht a ha
    · apply il _ hl _ hb
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · simpa [he] using hgood
      · exact ht a ha
  | x k l r il ir =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hh
    rcases hb with ⟨h0,h1,h2,h3⟩
    by_cases test : o.p ≤ k
    · have eqn : Tree.run (o.world c) (Tree.x k l r) = Tree.run (o.world c) l := if_pos test
      rw [eqn]
      exact il past hl ht ⟨h0,test,h2,h3⟩
    · have eqn : Tree.run (o.world c) (Tree.x k l r) = Tree.run (o.world c) r := if_neg test
      rw [eqn]
      exact ir past hr ht ⟨by dsimp; omega,h1,h2,h3⟩
  | y k l r il ir =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hh
    rcases hb with ⟨h0,h1,h2,h3⟩
    by_cases test : o.q ≤ k
    · have eqn : Tree.run (o.world c) (Tree.y k l r) = Tree.run (o.world c) l := if_pos test
      rw [eqn]
      exact il past hl ht ⟨h0,h1,h2,test⟩
    · have eqn : Tree.run (o.world c) (Tree.y k l r) = Tree.run (o.world c) r := if_neg test
      rw [eqn]
      exact ir past hr ht ⟨h0,h1,by dsimp; omega,h3⟩

end WormInterface
