import MoserWorm.Common.Area
import SealDataBase
import MoserWorm.UpperBound.Shape
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

namespace UpperSeal
open MoserWorm Set MeasureTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
attribute [local simp] Matrix.cons_val_zero Matrix.cons_val_one Matrix.cons_val_two
  Matrix.cons_val_three Matrix.head_cons Matrix.tail_cons

abbrev QuadPointQ := ℚ × ℚ
def p4VertexQ : Fin 4 → QuadPointQ := ![(0, 0), ((63772727316802641322137748941757 / 82800637054953571530000000000000), 0), ((14215185050385581487117132648034081712715385656971 / 31048991844389842476964761588008183750000000000000), (19845975327855926735803735072727700892922465029463 / 68751339084006079770421972087732406875000000000000)), ((-91733215547533901542633391192861475271 / 941688299909268278267789610000000000000), (659708149780857637527133266713447580971 / 1255584399879024371023719480000000000000))]
def p4NormalQ (i : Fin 4) : QuadPointQ := UpperSealData.normals[i.val]!
def p4OffsetQ : Fin 4 → ℚ := ![0, 0, (26136363654097 / 50000000000000), (22255351628849 / 50000000000000)]
def p4AreaQ : ℚ := (33423578315272895280168490841525082368676736756235676445124726433242658246470755653871729379671121018004349 / 136144921966606674972269851941361065708932537859790786021281434232297048096554100000000000000000000000000000)
def p4EllipseCenterQ : QuadPointQ := ((3332419054321512207411207762192767271177 / 10000000002506950672226090000000000000000), (162041081568076267414491386914823434037 / 625000000156684417014130625000000000000))
def p4EllipseAxisQ : QuadPointQ := ((92292178362073433148997380831736506323182385597046039121 / 107709580165587125394566636591674506323182385597046039121), (-55529338845607228003202747392422549548952114000000000000 / 107709580165587125394566636591674506323182385597046039121))
def p4FrozenVertexQ : Fin 4 → QuadPointQ := ![((11527971 / 50000000000), (24954751 / 250000000000)), ((733239284685918846550956473405716179752953478825953901 / 951731460640359572443292359893894277180710000000000000), (156140122917590368453573070732773556473065520462927 / 2070015926892782070064160882769220052868044250000000000)), ((440901452608946591227770614481070660954345955345770296638018110551001197491 / 962518747417383818812237664168720760763880985657083725818516250000000000000), (138962888796184980322128684328531101144610823797459651719088528251063304731 / 481259373708691909406118832084360380381940492828541862909258125000000000000)), ((-10166714703135094942605851749750839867848843444281270958849129 / 104632033349482765546254222855091162486418694143610000000000000), (1979512061954280734780486931445344325402811343855074380365799823 / 3766753200581379559665152022783281849511072989169960000000000000))]
def p4ToFrozenMatrix : MoserWorm.UpperBound.Certificate.QMat :=
  (((999999999749304932777391 / 1000000000250695067222609), (31666706000000000000 / 1000000000250695067222609)), ((-31666706000000000000 / 1000000000250695067222609), (999999999749304932777391 / 1000000000250695067222609)))
def p4ToFrozenTranslationQ : QuadPointQ := ((11527971 / 50000000000), (24954751 / 250000000000))
private def edgeScaleQ : Fin 4 → ℚ := ![(63772727316802641322137748941757 / 82800637054953571530000000000000), (48424179800580447230277609989759614816150537856958274504093709078603 / 113853093490736630939999316625584659924000912634087525375000000000000), (43768897140090217322919499505103150719795980883695145754046104254691605905949 / 72511411412723712892048518444050757377847918260611121263987677000000000000000), (80514081365590578319921028250098265169 / 150670127985482924522846337600000000000)]
private def liftQ (p : QuadPointQ) : Plane := ⟨p.1,p.2⟩
private def detQ (a b : QuadPointQ) : ℚ := a.1*b.2 - a.2*b.1
private def v (i : Fin 4) := liftQ (p4VertexQ i)
def p4Normal (i : Fin 4) : ℂ := liftQ (p4NormalQ i)
def p4Offset (i : Fin 4) : ℝ := p4OffsetQ i
def p4ExactArea : ℝ := p4AreaQ
def P4 : Set ℂ := {z | ∀ i : Fin 4, (p4Normal i).re*z.re+(p4Normal i).im*z.im ≤ p4Offset i}
theorem p4_mem_iff (p : ℂ) : p ∈ P4 ↔ ∀ i : Fin 4,
    (p4Normal i).re*p.re+(p4Normal i).im*p.im ≤ p4Offset i := Iff.rfl

theorem p4_convex : Convex ℝ P4 := by
  intro a ha b hb s t hs ht hst i
  have h1 := mul_le_mul_of_nonneg_left (ha i) hs
  have h2 := mul_le_mul_of_nonneg_left (hb i) ht
  simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  calc
    _ = s*((p4Normal i).re*a.re+(p4Normal i).im*a.im) +
        t*((p4Normal i).re*b.re+(p4Normal i).im*b.im) := by ring
    _ ≤ s*p4Offset i+t*p4Offset i := add_le_add h1 h2
    _ = p4Offset i := by rw [← add_mul,hst,one_mul]

private theorem vertices_inside (i : Fin 4) : v i ∈ P4 := by
  intro k
  have h : ∀ i k : Fin 4, (p4NormalQ k).1*(p4VertexQ i).1 + (p4NormalQ k).2*(p4VertexQ i).2 ≤ p4OffsetQ k := by native_decide
  change ((p4NormalQ k).1:ℝ)*((p4VertexQ i).1:ℝ)+((p4NormalQ k).2:ℝ)*((p4VertexQ i).2:ℝ) ≤ (p4OffsetQ k:ℝ)
  exact_mod_cast h i k

private theorem origin : v 0 = 0 := by
  have h : p4VertexQ 0 = (0,0) := by native_decide
  simp [v,h,liftQ,Complex.ext_iff]

private theorem det_lift (i j : Fin 4) : cross (v i) (v j) = (detQ (p4VertexQ i) (p4VertexQ j) : ℝ) := by
  simp [v,liftQ,detQ,cross_apply]

private theorem ordered (i j : Fin 4) (hi : 0 < i) (hij : i < j) : 0 < cross (v i) (v j) := by
  have h : ∀ i j : Fin 4, 0 < i → i < j → 0 < detQ (p4VertexQ i) (p4VertexQ j) := by native_decide
  rw [det_lift]
  exact_mod_cast h i j hi hij


theorem p4_eq_fourWalls : P4 =
    MoserWorm.UpperBound.fourWalls (p4Normal 0) (p4Normal 1) (p4Normal 2) (p4Normal 3)
      (p4Offset 2) (p4Offset 3) := by
  ext p
  change (∀ i : Fin 4, _) ↔ (_ ∧ _ ∧ _ ∧ _)
  simp only [MoserWorm.UpperBound.inner_plane]
  constructor
  · intro h
    exact ⟨by simpa [p4Offset, p4OffsetQ] using h 0,
      by simpa [p4Offset, p4OffsetQ] using h 1, h 2, h 3⟩
  · rintro ⟨h0,h1,h2,h3⟩ i
    fin_cases i
    · simpa [p4Offset, p4OffsetQ] using h0
    · simpa [p4Offset, p4OffsetQ] using h1
    · exact h2
    · exact h3

private theorem edge (i : Fin 4) (p : Plane) (hp : p ∈ P4) :
    cross p (v (i+1)) + cross (v i) p ≤ cross (v i) (v (i+1)) := by
  have hn : ∀ k : Fin 4, 0 < edgeScaleQ k ∧
      edgeScaleQ k * (p4NormalQ (k+1)).1 = (p4VertexQ (k+1)).2 - (p4VertexQ k).2 ∧
      edgeScaleQ k * (p4NormalQ (k+1)).2 = (p4VertexQ k).1 - (p4VertexQ (k+1)).1 ∧
      edgeScaleQ k * p4OffsetQ (k+1) = detQ (p4VertexQ k) (p4VertexQ (k+1)) := by native_decide
  obtain ⟨hs,hx,hy,hd⟩ := hn i
  have hc : (0:ℝ) < edgeScaleQ i := by exact_mod_cast hs
  have hi := hp (i+1)
  change ((p4NormalQ (i+1)).1:ℝ)*p.re+((p4NormalQ (i+1)).2:ℝ)*p.im ≤ (p4OffsetQ (i+1):ℝ) at hi
  have hxr : (edgeScaleQ i:ℝ)*((p4NormalQ (i+1)).1:ℝ) =
      ((p4VertexQ (i+1)).2:ℝ)-((p4VertexQ i).2:ℝ) := by exact_mod_cast hx
  have hyr : (edgeScaleQ i:ℝ)*((p4NormalQ (i+1)).2:ℝ) =
      ((p4VertexQ i).1:ℝ)-((p4VertexQ (i+1)).1:ℝ) := by exact_mod_cast hy
  have hdr : (edgeScaleQ i:ℝ)*(p4OffsetQ (i+1):ℝ) =
      (detQ (p4VertexQ i) (p4VertexQ (i+1)):ℝ) := by exact_mod_cast hd
  have hh := mul_le_mul_of_nonneg_left hi hc.le
  rw [mul_add, ← mul_assoc, hxr, ← mul_assoc, hyr, hdr] at hh
  rw [det_lift]
  simp only [cross_apply,v,liftQ]
  linarith only [hh]
private theorem mem_triangle_of_cross {u v x : Plane}
    (hd : 0 < cross u v) (ha : 0 ≤ cross x v) (hb : 0 ≤ cross u x)
    (hab : cross x v + cross u x ≤ cross u v) :
    x ∈ convexHull ℝ ({0, u, v} : Set Plane) := by
  let a := cross x v / cross u v
  let b := cross u x / cross u v
  have ha' : 0 ≤ a := div_nonneg ha hd.le
  have hb' : 0 ≤ b := div_nonneg hb hd.le
  have hab' : a + b ≤ 1 := by
    dsimp [a, b]
    rw [← add_div]
    exact (div_le_one hd).mpr hab
  apply mem_convexHull_of_exists_fintype ![1 - a - b, a, b] ![0, u, v]
  · intro i
    fin_cases i
    · change 0 ≤ 1 - a - b
      linarith
    · exact ha'
    · exact hb'
  · simp [Fin.sum_univ_three]
    ring
  · intro i
    fin_cases i <;> simp
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_zero, zero_add]
    have hd' : cross u v ≠ 0 := hd.ne'
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        smul_eq_mul] <;>
      dsimp [a, b] <;>
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    · exact (div_eq_iff hd').mpr (by simp only [cross_apply]; ring)
    · exact (div_eq_iff hd').mpr (by simp only [cross_apply]; ring)


private def tri (i j : Fin 4) := convexHull ℝ ({0,v i,v j} : Set Plane)


private theorem split {p : Plane} (hp : p ∈ P4) : p ∈ tri 1 2 ∪ tri 2 3 := by
  have h₀ := edge 0 p hp
  change cross p (v 1) + cross (v 0) p ≤ cross (v 0) (v 1) at h₀
  rw [origin] at h₀
  simp only [cross_apply,Complex.zero_re,Complex.zero_im,zero_mul,sub_self,add_zero] at h₀
  have h₃ := edge 3 p hp
  change cross p (v 0) + cross (v 3) p ≤ cross (v 3) (v 0) at h₃
  rw [origin] at h₃
  simp only [cross_apply,Complex.zero_re,Complex.zero_im,mul_zero,sub_self,zero_add] at h₃
  by_cases h₂ : 0 ≤ cross p (v 2)
  · exact Or.inl (mem_triangle_of_cross (ordered 1 2 (by decide) (by decide))
      h₂ (by simp only [cross_apply]; linarith only [h₀]) (edge 1 p hp))
  · have d₂ : 0 ≤ cross (v 2) p := by rw [cross_swap]; linarith
    exact Or.inr (mem_triangle_of_cross (ordered 2 3 (by decide) (by decide))
      (by simp only [cross_apply]; linarith only [h₃]) d₂ (edge 2 p hp))
private theorem tri_sub (i j : Fin 4) : tri i j ⊆ P4 := by
  apply convexHull_min _ p4_convex
  rintro _ (rfl | rfl | rfl)
  · exact origin ▸ vertices_inside 0
  · exact vertices_inside i
  · exact vertices_inside j


private theorem fan : P4 = tri 1 2 ∪ tri 2 3 :=
  le_antisymm (fun _ => split) (union_subset (tri_sub 1 2) (tri_sub 2 3))

private theorem compact_tri (i j : Fin 4) : IsCompact (tri i j) :=
  (((finite_singleton (v j)).insert (v i)).insert 0).isCompact_convexHull ℝ

theorem p4_compact : IsCompact P4 := by
  rw [fan]
  exact (compact_tri 1 2).union (compact_tri 2 3)

theorem p4_eq_vertex_hull : P4 = convexHull ℝ (range v) := by
  apply le_antisymm
  · intro x hx
    rcases split hx with h | h
    · apply convexHull_mono (s := ({0,v 1,v 2} : Set Plane)) _ h
      rintro _ (rfl | rfl | rfl)
      exacts [⟨0,origin⟩,⟨1,rfl⟩,⟨2,rfl⟩]
    · apply convexHull_mono (s := ({0,v 2,v 3} : Set Plane)) _ h
      rintro _ (rfl | rfl | rfl)
      exacts [⟨0,origin⟩,⟨2,rfl⟩,⟨3,rfl⟩]
  · apply convexHull_min _ p4_convex
    rintro _ ⟨i,rfl⟩
    exact vertices_inside i
private theorem det_nonneg (i j : Fin 4) (hi : 0 < i) (hij : i ≤ j) :
    0 ≤ cross (v i) (v j) := by
  rcases lt_or_eq_of_le hij with h | rfl
  · exact (ordered i j hi h).le
  · rw [cross_self]

private theorem tri_left (i j k : Fin 4) (hi : 0 < i) (hj : 0 < j) (h1 : i ≤ k) (h2 : j ≤ k) :
    tri i j ⊆ {p | cross (v k) p ≤ 0} := by
  apply convexHull_min _ (convex_halfSpace_le (cross_isLinearMap_right (v k)) 0)
  rintro _ (rfl | rfl | rfl)
  · simp [cross_apply]
  · change cross (v k) (v i) ≤ 0
    rw [cross_swap]; exact neg_nonpos.mpr (det_nonneg i k hi h1)
  · change cross (v k) (v j) ≤ 0
    rw [cross_swap]; exact neg_nonpos.mpr (det_nonneg j k hj h2)

private theorem tri_right (k j : Fin 4) (hk : 0 < k) (h : k ≤ j) :
    tri k j ⊆ {p | 0 ≤ cross (v k) p} := by
  apply convexHull_min _ (convex_halfSpace_ge (cross_isLinearMap_right (v k)) 0)
  rintro _ (rfl | rfl | rfl)
  · simp [cross_apply]
  · exact (cross_self _).ge
  · exact det_nonneg k j hk h

private theorem attach (k j : Fin 4) (hk : 0 < k) (hkj : k < j) (S : Set Plane)
    (hS : S ⊆ {p | cross (v k) p ≤ 0}) :
    volume (S ∪ tri k j) = volume S + volume (tri k j) := by
  have hnull : volume (S ∩ tri k j) = 0 := by
    apply measure_mono_null (t := {p | cross (v k) p = 0})
    · rintro p ⟨ha,hb⟩
      exact le_antisymm (hS ha) (tri_right k j hk hkj.le hb)
    · apply volume_setOf_cross_eq
      intro hz
      have hh := ordered k j hk hkj
      rw [hz] at hh
      simp [cross_apply] at hh
  have h := measure_union_add_inter (μ := volume) S (compact_tri k j).isClosed.measurableSet
  rwa [hnull,add_zero] at h

private theorem tri_measure (i j : Fin 4) (hi : 0 < i) (hij : i < j) :
    volume (tri i j) = ENNReal.ofReal ((detQ (p4VertexQ i) (p4VertexQ j) : ℝ)/2) := by
  rw [tri,volume_triangle,sub_zero,sub_zero,abs_of_pos (ordered i j hi hij),det_lift]


theorem p4_volume : volume P4 = ENNReal.ofReal p4ExactArea := by
  rw [fan,attach 2 3 (by decide) (by decide) _ (tri_left 1 2 2 (by decide) (by decide) (by decide) (by decide))]
  rw [tri_measure 1 2 (by decide) (by decide)]
  have h1 := (ordered 1 2 (by decide) (by decide)).le
  rw [det_lift] at h1
  rw [tri_measure 2 3 (by decide) (by decide)]
  have h2 := (ordered 2 3 (by decide) (by decide)).le
  rw [det_lift] at h2
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  have h : detQ (p4VertexQ 1) (p4VertexQ 2) / 2 + detQ (p4VertexQ 2) (p4VertexQ 3) / 2 = p4AreaQ := by native_decide
  unfold p4ExactArea
  exact_mod_cast h

theorem p4_area_lt_tight : p4ExactArea < 245499999797797 / 10^15 := by
  have h : p4AreaQ < 245499999797797 / (10:ℚ)^15 := by native_decide
  unfold p4ExactArea
  simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr h

theorem p4_area_lt : p4ExactArea < 2455 / 10^4 :=
  p4_area_lt_tight.trans (by norm_num)

open MoserWorm.UpperBound MoserWorm.UpperBound.Certificate

theorem p4ToFrozenOrtho : isOrtho p4ToFrozenMatrix = true := by native_decide

def p4ToFrozen (p : Plane) : Plane :=
  matrixIsometry p4ToFrozenMatrix p4ToFrozenOrtho p + qPlane p4ToFrozenTranslationQ

private theorem qPlane_add_quad (a b : QuadPointQ) :
    qPlane (a.1+b.1,a.2+b.2) = qPlane a + qPlane b := by
  apply Complex.ext <;> simp [qPlane]

theorem p4ToFrozen_vertex (i : Fin 4) :
    p4ToFrozen (v i) = qPlane (p4FrozenVertexQ i) := by
  have h : ∀ i : Fin 4,
      let p := mApply p4ToFrozenMatrix (p4VertexQ i)
      (p.1+p4ToFrozenTranslationQ.1,p.2+p4ToFrozenTranslationQ.2) = p4FrozenVertexQ i := by native_decide
  change matrixIsometry p4ToFrozenMatrix p4ToFrozenOrtho (qPlane (p4VertexQ i)) +
    qPlane p4ToFrozenTranslationQ = qPlane (p4FrozenVertexQ i)
  rw [matrixIsometry_qPlane, ← qPlane_add_quad, h i]

theorem p4ToFrozen_isometry : Isometry p4ToFrozen := by
  intro x y
  rw [p4ToFrozen, p4ToFrozen, edist_add_right]
  exact (matrixIsometry p4ToFrozenMatrix p4ToFrozenOrtho).isometry.edist_eq x y

theorem p4ToFrozen_image : p4ToFrozen '' P4 =
    convexHull ℝ (range (fun i => qPlane (p4FrozenVertexQ i))) := by
  let M := matrixIsometry p4ToFrozenMatrix p4ToFrozenOrtho
  let F : Plane ≃ᵃⁱ[ℝ] Plane := M.toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.vaddConst ℝ (qPlane p4ToFrozenTranslationQ))
  rw [p4_eq_vertex_hull]
  change F.toAffineEquiv.toAffineMap '' convexHull ℝ (range v) = _
  rw [F.toAffineEquiv.toAffineMap.image_convexHull]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, (p4ToFrozen_vertex i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨v i, ⟨i, rfl⟩, p4ToFrozen_vertex i⟩

end
end UpperSeal
