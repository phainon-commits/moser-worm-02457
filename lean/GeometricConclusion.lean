import JoinedContact
import CandidateWorldClassification
import ActualEscapes
import MeasuredCandidate
open RefinedUpper RefinedUpper.Terminal WormInterface WormInterface.Frozen WormRouting WormRouting.Data
open MoserWorm MoserWorm.UpperBound MoserWorm.UpperBound.Certificate MoserWorm.UpperBound.CandidateContact
open WormRecipes
namespace CheckedWorm
open Leaves
noncomputable section

theorem selected_impossible (W : Actual) {m : Meta} (sel : Selected W m)
    {p : Packet} (good : Valid (encounter W).terminal p m) : False := by
  let t := (encounter W).table
  let tab := config.table t
  let T := subTable tab
  let l := makeLeaf m p
  have gt := selected_range W
  have route := (geometryOfRoute gt).2
  have he : tab.geometry = m.geometry := sel.geometry
  have route0 : (byGeometry tab.geometry).rt = t := route
  have rt : (byGeometry m.geometry).rt = t := by simpa only [← he] using route0
  have shape := of_decide_eq_true good.shape
  rcases shape with ⟨_,_,_,hrt,hr,hl,hpl,hph,hql,hqh,horder,_,_,_⟩
  have key : p.t = t := hrt.symm.trans rt
  rw [key] at hr hl
  obtain ⟨L,hw,hp,hq,rankEq⟩ := ranks_for_table W gt
  have hR : T.kR = l.right.length := hr.symm
  have hL : T.kL = l.left.length := hl.symm
  have hN : (forceList l).length = T.nLab := by
    simp only [LabelTables.nLab,forceList,List.length_append,List.length_cons,List.length_nil,hR,hL]
  have horders : ∀ ab ∈ l.orders, ab.1 < T.nLab ∧ ab.2 < T.nLab ∧
      L.model.rank ab.1 ≤ L.model.rank ab.2 := by
    rintro ⟨a,b⟩ hab
    have hmem : (a,b) ∈ m.orders := by simpa only [← horder] using hab
    have bounds := List.all_eq_true.mp (orderBoundsAt good.meta_at) (a,b) hmem
    let tab0 := config.table (byGeometry m.geometry).rt
    have bb : a < 3+tab0.r.length+tab0.l.length ∧ b < 3+tab0.r.length+tab0.l.length :=
      of_decide_eq_true bounds
    have bb' : a < T.nLab ∧ b < T.nLab := by
      change a < 3+(config.table t).r.length+(config.table t).l.length ∧ b < 3+(config.table t).r.length+(config.table t).l.length
      simpa only [tab0,rt] using bb
    exact ⟨bb'.1,bb'.2,by rw [rankEq a bb'.1,rankEq b bb'.2]; exact sel.orders _ _ hmem⟩
  have classifies := classified_world l T L hR hL
    (by rw [hpl,hp]; exact sel.pLo) (by rw [hph,hp]; exact sel.pHi)
    (by rw [hql,hq]; exact sel.qLo) (by rw [hqh,hq]; exact sel.qHi) horders
  let C := convexHull ℝ L.witness.vertices
  let v := natExt L.witness.path.vertex
  have validIndex (k : Label l) : k.val < T.nLab := hN ▸ k.isLt
  apply contradiction_of_recipe_terminal good.accepted (rows p) good.projection (normals m.geometry)
    (fun j => recAt (useAt p j).1) (scaled_checked good) (fun k => L.model.rank k.val)
    v L.witness.path.edges (fun k => L.model.rank_le _ (validIndex k)) classifies
    L.witness.length_le C
  · intro k x hx
    have equal : tableNormal (normals tab.geometry) k.val = T.normalOf k.val := normalJoin gt (validIndex k)
    rw [he] at equal
    change inner ℝ (qPlane (tableNormal (normals m.geometry) k.val)) x ≤
      inner ℝ (qPlane (tableNormal (normals m.geometry) k.val)) (v (L.model.rank k.val))
    rw [equal,L.model.contacts.supp _ (validIndex k)]
    exact le_support (L.witness.finite.isCompact_convexHull ℝ) hx _
  · exact fun k => L.model.contacts.mem _ (validIndex k)
  · exact L.model.floor_order
  · change ∀ j, RecipeEscapes _ (convexHull ℝ L.witness.vertices)
    rw [hw]
    exact actualEscapes W m sel p good rt

theorem covers_variation_of_cases
    (allValid : ∀ i < 22518, ∃ p m, Valid i p m)
    {γ : ℝ → Plane} (h : eVariationOn γ (Set.Icc (0 : ℝ) 1) ≤ 1) : Covers candidate γ := by
  by_contra miss
  obtain ⟨W,m,sel⟩ := variation_to_certificate h miss
  obtain ⟨p,m',good⟩ := allValid _ (inCheckedRange ((observe W).world config))
  have eqm : m' = m := Option.some.inj (good.meta_at.symm.trans sel.attached)
  subst m'
  exact selected_impossible W sel good

#print axioms selected_impossible
#print axioms covers_variation_of_cases
end
end CheckedWorm
