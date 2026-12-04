
import MoserWorm.UpperBound.ContactOrder
import TerminalLabels

noncomputable section
open Finset

namespace MoserWorm.UpperBound.CandidateContact
open Certificate
open RefinedUpper RefinedUpper.Terminal

private def natCut (T : LabelTables) (rank : ℕ → ℕ) (j : ℕ) : Finset ℕ :=
  (range T.nLab).filter (fun i => rank i ≤ j)

private theorem mem_natCut {T : LabelTables} {rank : ℕ → ℕ} {j i : ℕ} :
    i ∈ natCut T rank j ↔ i < T.nLab ∧ rank i ≤ j := by
  simp [natCut]

private theorem mem_natCutCompl {T : LabelTables} {rank : ℕ → ℕ} {j i : ℕ} :
    i ∈ range T.nLab \ natCut T rank j ↔ i < T.nLab ∧ j < rank i := by
  simp [mem_sdiff, mem_natCut]
  omega

private inductive OrientedPrefix (T : LabelTables) (p q : ℕ) (P : Finset ℕ) : Prop
  | empty : P = ∅ → OrientedPrefix T p q P
  | full : P = range T.nLab → OrientedPrefix T p q P
  | leftStrip (a b : ℕ) : q ≤ a → a ≤ b → b ≤ T.kL →
      P = labelBlock (3 + T.kR) a b → OrientedPrefix T p q P
  | leftSuffix (j : ℕ) : j ≤ q →
      P = insert 0 (labelBlock (3 + T.kR) j T.kL) → OrientedPrefix T p q P
  | rightPrefix (j : ℕ) : p ≤ j → j ≤ T.kR →
      range T.nLab \ P = insert 1 (labelBlock 3 0 j) → OrientedPrefix T p q P
  | rightStrip (a b : ℕ) : a ≤ b → b ≤ p →
      range T.nLab \ P = labelBlock 3 a b → OrientedPrefix T p q P

private theorem oriented_prefix (T : LabelTables) (p q : ℕ) (rank : ℕ → ℕ)
    {m j : ℕ} (hj : j < m) (hp : p ≤ T.kR)
    (h01 : rank 0 ≤ rank 1)
    (hR : ∀ i < T.kR, i < p ↔ rank 1 ≤ rank (3 + i))
    (hL : ∀ i < T.kL, i < q ↔ rank 0 < rank (3 + T.kR + i))
    (hc : ContactPrefixes T p q rank m) :
    OrientedPrefix T p q (natCut T rank j) := by
  let P := natCut T rank j
  let C := range T.nLab \ P
  have hn0 : 0 < T.nLab := by unfold LabelTables.nLab; omega
  have hn1 : 1 < T.nLab := by unfold LabelTables.nLab; omega
  have heC (h : C = ∅) : P = range T.nLab := by
    apply Subset.antisymm (Finset.filter_subset _ _)
    intro i hi
    by_contra hn
    have hx : i ∈ C := mem_sdiff.mpr ⟨hi, hn⟩
    simp [h] at hx
  change OrientedPrefix T p q P
  have hf := hc j hj
  change P = ∅ ∨ P = range T.nLab ∨ PrefixFamily T p q P ∨ PrefixFamily T p q C at hf
  rcases hf with he | he | hf | hf
  · exact .empty he
  · exact .full he
  · rcases hf with ⟨a,b,hqa,hab,hb,he⟩ | ⟨s,hs,he⟩ | ⟨s,hs,hsk,he⟩ | ⟨a,b,hab,hbp,he⟩
    · exact .leftStrip a b hqa hab hb he
    · exact .leftSuffix s hs he
    · exfalso
      have h1 : 1 ∈ P := by rw [he]; simp
      have h0 : 0 ∈ P := mem_natCut.mpr ⟨hn0, h01.trans (mem_natCut.mp h1).2⟩
      rw [he, mem_insert, mem_labelBlock_iff] at h0
      omega
    · apply OrientedPrefix.empty
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have h1 : 1 ∉ P := by rw [he, mem_labelBlock_iff]; omega
      have h1j : ¬ rank 1 ≤ j := fun hh => h1 (mem_natCut.mpr ⟨hn1, hh⟩)
      have hxr := (mem_natCut.mp hx).2
      rw [he, mem_labelBlock_iff] at hx
      let i := x - 3
      have hxi : x = 3 + i := by dsimp [i]; omega
      have hip : i < p := by dsimp [i]; omega
      have hik : i < T.kR := hip.trans_le hp
      apply h1j
      exact ((hR i hik).mp hip).trans (hxi ▸ hxr)
  · rcases hf with ⟨a,b,hqa,hab,hb,he⟩ | ⟨s,hs,he⟩ | ⟨s,hs,hsk,he⟩ | ⟨a,b,hab,hbp,he⟩
    · apply OrientedPrefix.full
      apply heC
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have h0 : 0 ∉ C := by rw [he, mem_labelBlock_iff]; omega
      have h0j : ¬ j < rank 0 := fun hh => h0 (mem_natCutCompl.mpr ⟨hn0, hh⟩)
      have hxr := (mem_natCutCompl.mp hx).2
      rw [he, mem_labelBlock_iff] at hx
      let i := x - (3 + T.kR)
      have hxi : x = 3 + T.kR + i := by dsimp [i]; omega
      have hqi : q ≤ i := by dsimp [i]; omega
      have hik : i < T.kL := by dsimp [i]; omega
      have hri : rank (3 + T.kR + i) ≤ rank 0 := by
        exact Nat.le_of_not_gt (fun hh => (Nat.not_lt.mpr hqi) ((hL i hik).mpr hh))
      exact h0j ((hxi ▸ hxr).trans_le hri)
    · exfalso
      have h0 : 0 ∈ C := by rw [he]; simp
      have h1 : 1 ∈ C := mem_natCutCompl.mpr ⟨hn1, (mem_natCutCompl.mp h0).2.trans_le h01⟩
      rw [he, mem_insert, mem_labelBlock_iff] at h1
      omega
    · exact .rightPrefix s hs hsk he
    · exact .rightStrip a b hab hbp he

private theorem ordered_of_cut (l : Leaf) (T : LabelTables) (rank : ℕ → ℕ) (j : ℕ)
    (horders : ∀ ab ∈ l.orders, ab.1 < T.nLab ∧ ab.2 < T.nLab ∧ rank ab.1 ≤ rank ab.2)
    (contains : ℕ → Bool)
    (hC : ∀ i < T.nLab, contains i = true ↔ i ∈ natCut T rank j) :
    ordered l.orders contains = true := by
  apply List.all_eq_true.mpr
  rintro ⟨a,b⟩ hab
  obtain ⟨ha,hb,h⟩ := horders (a,b) hab
  change (!contains b || contains a) = true
  cases he : contains b
  · simp
  · have hb' := (mem_natCut.mp ((hC b hb).mp he)).2
    have ha' : contains a = true := (hC a ha).mpr (mem_natCut.mpr ⟨ha,h.trans hb'⟩)
    simp [ha']

private theorem boolOfCompl {b : Bool} {P C : Prop} (hb : b = true ↔ C)
    (hc : C ↔ ¬ P) : (!b) = true ↔ P := by
  classical
  cases b <;> simp_all

/-- The actual model's canonical prefixes give the selected leaf's guarded
four-way classification. The only extra inputs are membership of the local
split in the selected box and the true weak order of its traversed guards. -/
theorem classifiedBySets_of_contactPrefixes (l : Leaf) (T : LabelTables) (p q : ℕ)
    (rank : ℕ → ℕ) (m : ℕ) (hkr : T.kR = l.right.length) (hkl : T.kL = l.left.length)
    (hp : p ≤ T.kR) (hq : q ≤ T.kL)
    (hpLo : l.pLo ≤ p) (hpHi : p ≤ l.pHi) (hqLo : l.qLo ≤ q) (hqHi : q ≤ l.qHi)
    (h01 : rank 0 ≤ rank 1)
    (hR : ∀ i < T.kR, i < p ↔ rank 1 ≤ rank (3 + i))
    (hL : ∀ i < T.kL, i < q ↔ rank 0 < rank (3 + T.kR + i))
    (horders : ∀ ab ∈ l.orders, ab.1 < T.nLab ∧ ab.2 < T.nLab ∧ rank ab.1 ≤ rank ab.2)
    (hprefix : ContactPrefixes T p q rank m) :
    ClassifiedBySets l (fun k => rank k.val) m := by
  intro j hj
  let P := natCut T rank j
  let C := range T.nLab \ P
  let S := contactLabels l (fun k => rank k.val) j
  have hN : (forceList l).length = T.nLab := by
    simp [forceList, LabelTables.nLab, hkr, hkl] <;> omega
  have hvalid (i : Label l) : i.val < T.nLab := hN ▸ i.isLt
  have hP (i : Label l) : i ∈ S ↔ i.val ∈ P := by
    simp [S, contactLabels, P, mem_natCut, hvalid i]
  have hC (i : Label l) : i ∈ univ \ S ↔ i.val ∈ C := by
    simp [C, mem_sdiff, mem_range, hP, hvalid i]
  change S = ∅ ∨ S = univ ∨ FamilySet l S ∨ FamilySet l (univ \ S)
  have hh := oriented_prefix T p q rank hj hp h01 hR hL hprefix
  change OrientedPrefix T p q P at hh
  cases hh with
  | empty he =>
    left
    ext i
    simp [hP, he]
  | full he =>
    right
    left
    ext i
    simp [hP, he, hvalid i]
  | leftStrip a b hqa hab hb he =>
    by_cases hEq : a = b
    · left
      subst b
      ext i
      rw [hP, he, mem_labelBlock_iff]
      simp <;> omega
    · right
      right
      left
      have hSet : S = block l (3 + l.right.length) a b := by
        ext i
        rw [hP, he]
        simp [block, mem_labelBlock_iff, hkr]
      rw [hSet]
      apply FamilySet.leftStrip (hqLo.trans hqa) (lt_of_le_of_ne hab hEq)
        (by simpa [hkl] using hb)
      apply ordered_of_cut l T rank j horders
      intro i _
      change (3 + l.right.length + a ≤ i && i < 3 + l.right.length + b) = true ↔ i ∈ P
      rw [he]
      simp [mem_labelBlock_iff, hkr]
  | leftSuffix s hs he =>
    right
    right
    left
    have hSet : S = insert (anchor0 l) (block l (3 + l.right.length) s l.left.length) := by
      ext i
      rw [hP, he]
      simp [block, anchor0, Fin.ext_iff, mem_labelBlock_iff, hkr, hkl]
    rw [hSet]
    apply FamilySet.leftSuffix (hs.trans hqHi) (by simpa [hkl] using hs.trans hq)
    apply ordered_of_cut l T rank j horders
    intro i hi
    change _ ↔ i ∈ P
    rw [he]
    unfold LabelTables.nLab at hi
    simp [mem_labelBlock_iff, hkr, hkl] <;> omega
  | rightPrefix s hps hsk he =>
    right
    right
    right
    have hSet : univ \ S = insert (anchor1 l) (block l 3 0 s) := by
      ext i
      rw [hC, show C = range T.nLab \ P from rfl, he]
      simp [block, anchor1, Fin.ext_iff, mem_labelBlock_iff]
    rw [hSet]
    apply FamilySet.rightPrefix (hpLo.trans hps) (by simpa [hkr] using hsk)
    apply ordered_of_cut l T rank j horders
    intro i hi
    apply boolOfCompl (C := i ∈ range T.nLab \ P)
    · rw [he]
      simp [mem_labelBlock_iff]
    · simp [mem_sdiff, hi, P]
  | rightStrip a b hab hbp he =>
    by_cases hEq : a = b
    · right
      left
      subst b
      ext i
      have hnot : i ∉ univ \ S := by
        rw [hC, show C = range T.nLab \ P from rfl, he, mem_labelBlock_iff]
        omega
      simpa using hnot
    · right
      right
      right
      have hSet : univ \ S = block l 3 a b := by
        ext i
        rw [hC, show C = range T.nLab \ P from rfl, he]
        simp [block, mem_labelBlock_iff]
      rw [hSet]
      apply FamilySet.rightStrip (lt_of_le_of_ne hab hEq) (hbp.trans hpHi)
        (by simpa [hkr] using hbp.trans hp)
      apply ordered_of_cut l T rank j horders
      intro i hi
      apply boolOfCompl (C := i ∈ range T.nLab \ P)
      · rw [he]
        simp [mem_labelBlock_iff]
      · simp [mem_sdiff, hi, P]

#print axioms classifiedBySets_of_contactPrefixes

end MoserWorm.UpperBound.CandidateContact





