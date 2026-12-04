import SealRoute
import SealPrimitiveChecks
import MoserWorm.UpperBound.Certificate.Spec
namespace UpperSeal
open MoserWorm.UpperBound.Certificate UpperSealRoute UpperSealData

/-- Two columns link a ray coefficient to the very isometry used by its guard. -/
def Attached (P : Nat → QMat) (sz : Nat) (m : Meta) (t : WeightedPrimitive) (p : Primitive) : Prop :=
  match p.kind with
  | .escape r =>
    let M := P t.occurrence
    t.occurrence < sz ∧ (t.occurrence,r.side) ∈ m.rays ∧
      r.colX = (M.1.1,M.2.1) ∧ r.colY = (M.1.2,M.2.2)
  | _ => True

instance (P sz m t p) : Decidable (Attached P sz m t p) := by
  unfold Attached
  split <;> infer_instance

def hasEscape (p : Primitive) := match p.kind with | .escape _ => true | _ => false

def RowJoined (P : Nat → QMat) (sz : Nat) (ps : Array Primitive) (m : Meta)
    (c : LeafRecipe) (l : Leaf) (tab : Table) : Prop :=
  c.table = m.geometry ∧ l.rightCount = tab.r.length ∧ l.leftCount = tab.l.length ∧
  l.rect.rightLo = m.local.p0 ∧ l.rect.rightHi = m.local.p1 ∧
  l.rect.leftLo = m.local.q0 ∧ l.rect.leftHi = m.local.q1 ∧
  l.orders = m.orders ∧
  l.orders.all (fun (a,b) => decide (a < labels l ∧ b < labels l)) = true ∧
  c.terms.all (fun t => decide (Attached P sz m t ps[t.id]!)) = true ∧
  c.terms.any (fun t => hasEscape ps[t.id]! && decide (0 < t.weight)) = true

instance (P sz ps m c l tab) : Decidable (RowJoined P sz ps m c l tab) := by
  unfold RowJoined
  infer_instance

def checkJoins (P : Nat → QMat) (sz : Nat) (ps : Array Primitive) (c : Config)
    (ms : Array Meta) (rows : Array (LeafRecipe × Leaf)) : Bool :=
  decide (rows.size = ms.size) &&
    (List.range ms.size).all (fun n => let m := ms[n]!
      let r := rows[n]!
      decide (m.geometry < c.tables.size ∧ RowJoined P sz ps m r.1 r.2 (c.table m.geometry)))

theorem checkedJoinAt {P sz ps cfg ms rows} (ok : checkJoins P sz ps cfg ms rows = true)
    {n : Nat} {m : Meta} (hm : ms[n]? = some m) :
    ∃ c l, rows[n]? = some (c,l) ∧ m.geometry < cfg.tables.size ∧
      RowJoined P sz ps m c l (cfg.table m.geometry) := by
  obtain ⟨h,e⟩ := Array.getElem?_eq_some_iff.mp hm
  subst m
  have both := Bool.and_eq_true_iff.mp ok
  have hs := of_decide_eq_true both.1
  have hrow : n < rows.size := hs.symm ▸ h
  have value := of_decide_eq_true (List.all_eq_true.mp both.2 n (List.mem_range.mpr h))
  refine ⟨rows[n].1,rows[n].2,?_,?_⟩
  · exact Array.getElem?_eq_getElem hrow
  · simpa only [getElem!_pos ms n h, getElem!_pos rows n hrow] using value

end UpperSeal
