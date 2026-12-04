import SealRealTerminal
import SealShortRoute
import SealCornerAttach
import SealJoinedData

open Set MoserWorm MoserWorm.UpperBound
open MoserWorm.UpperBound.Certificate MoserWorm.UpperBound.CandidateContact
open RefinedUpper.Terminal
open WormRouting UpperSealRoute UpperSealRoute.Data UpperSealData

namespace UpperSeal
noncomputable section

/-- The queried route terminal, all of its contact labels, and every contribution
to the packed numerical row refer to the same normalized polygonal witness. -/
theorem selected_world_impossible (W : GeometricWorld P4 globalLabels) : False := by
  let C := convexHull ℝ W.witness.vertices
  let obs : Observation :=
    ⟨W.model.p,W.model.q,fun i => (routedCorner i).branch C,W.model.rank⟩
  let e := whole.run (obs.world config)
  obtain ⟨m,hm,ht,hg,hplo,hphi,hqlo,hqhi,hray,horder⟩ := selected_leaf W routedCorner
  change records[e.terminal]? = some m at hm
  change e.table < config.tables.size at ht
  change (config.table e.table).geometry = m.geometry at hg
  obtain ⟨hgeom,hn,hnorm⟩ := layout_match_at layouts_match ht
  have htable : e.table = m.geometry := hgeom.symm.trans hg
  obtain ⟨c,l,hrow,_,join⟩ := checkedJoinAt joined_all hm
  rw [← htable] at join
  obtain ⟨hc,hr,hl,hpl,hph,hql,hqh,ho,hin,hattach,_⟩ := join
  obtain ⟨hidx,hpacked⟩ := Array.getElem?_eq_some_iff.mp hrow
  have checked : leafRecipeCheck primitives c l = true := by
    simpa only [hpacked] using packedRow_checked e.terminal hidx
  obtain ⟨L,hW,hp,hq,hrank⟩ := ranks_for_table W ht
  have hnlab : labels l = (subTable (config.table e.table)).nLab := by
    simp [labels,LabelTables.nLab,subTable,hr,hl]
  have hkr : (subTable (config.table e.table)).kR =
      (terminal (packedLeaf primitives c l)).right.length := by
    simp [subTable,terminal,packedLeaf,hr]
  have hkl : (subTable (config.table e.table)).kL =
      (terminal (packedLeaf primitives c l)).left.length := by
    simp [subTable,terminal,packedLeaf,hl]
  have ho' (ab : ℕ × ℕ) (hab : ab ∈ l.orders) :
      ab.1 < (subTable (config.table e.table)).nLab ∧
      ab.2 < (subTable (config.table e.table)).nLab ∧
      L.model.rank ab.1 ≤ L.model.rank ab.2 := by
    have h := of_decide_eq_true (List.all_eq_true.mp hin ab hab)
    have h₁ := hnlab ▸ h.1
    have h₂ := hnlab ▸ h.2
    refine ⟨h₁,h₂,?_⟩
    rw [hrank _ h₁,hrank _ h₂]
    exact horder _ _ (ho ▸ hab)
  have hpLo : l.rect.rightLo ≤ L.model.p := by simpa only [hpl,hp] using hplo
  have hpHi : L.model.p ≤ l.rect.rightHi := by simpa only [hph,hp] using hphi
  have hqLo : l.rect.leftLo ≤ L.model.q := by simpa only [hql,hq] using hqlo
  have hqHi : L.model.q ≤ l.rect.leftHi := by simpa only [hqh,hq] using hqhi
  apply terminal_from_primitives L checked hkr hkl hpLo hpHi hqLo hqHi ho'
    (layoutNormals e.table) hn hnorm
  · intro t hterm
    obtain ⟨hi,_,hpic,_⟩ := recipe_term_accepted checked hterm
    have hpt : primitives[t.id]!.table = e.table :=
      hpic.trans (hc.trans htable.symm)
    have hv : exactRowCheck (layoutNormals primitives[t.id]!.table) primitives[t.id]! = true := by
      simpa only [getElem!_pos primitives t.id hi] using
        (Array.all_eq_true.mp primitives_checked) t.id hi
    rwa [hpt] at hv
  · intro t hterm r hkind
    have ha := of_decide_eq_true (List.all_eq_true.mp hattach t hterm)
    change Attached lookupPose nodePolicy.size m t primitives[t.id]! at ha
    simp only [Attached,hkind] at ha
    obtain ⟨hi,hside,hx,hy⟩ := ha
    have hM : lookupPose t.occurrence = recipeMatrix r := by
      exact Prod.ext
        (Prod.ext (congrArg Prod.fst hx).symm (congrArg Prod.fst hy).symm)
        (Prod.ext (congrArg Prod.snd hx).symm (congrArg Prod.snd hy).symm)
    have hEscape := routedCorner_primitive_escape hi r hM (hray _ _ hside)
    simpa only [hW] using hEscape

#print axioms selected_world_impossible
end
end UpperSeal

