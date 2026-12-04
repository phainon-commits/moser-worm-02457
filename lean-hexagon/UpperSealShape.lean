import MoserWorm.Common.Area
import SealDataBase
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

private abbrev PointQ := ℚ × ℚ
private def vertexQ (i : Fin 6) : PointQ := UpperSealData.polygonVertices[i.val]!
private def normalQ (i : Fin 6) : PointQ := UpperSealData.polygonNormals[i.val]!
private def offsetQ (i : Fin 6) : ℚ := UpperSealData.polygonOffsets[i.val]!
private def liftQ (p : PointQ) : Plane := ⟨p.1,p.2⟩
private def detQ (a b : PointQ) : ℚ := a.1*b.2 - a.2*b.1
private def v (i : Fin 6) := liftQ (vertexQ i)
def p6Normal (i : Fin 6) : ℂ := liftQ (normalQ i)
def p6Offset (i : Fin 6) : ℝ := offsetQ i
def p6ExactArea : ℝ := UpperSealData.polygonArea
def P6 : Set ℂ := {z | ∀ i : Fin 6, (p6Normal i).re*z.re+(p6Normal i).im*z.im ≤ p6Offset i}
theorem p6_mem_iff (p : ℂ) : p ∈ P6 ↔ ∀ i : Fin 6,
    (p6Normal i).re*p.re+(p6Normal i).im*p.im ≤ p6Offset i := Iff.rfl

theorem p6_convex : Convex ℝ P6 := by
  intro a ha b hb s t hs ht hst i
  have h1 := mul_le_mul_of_nonneg_left (ha i) hs
  have h2 := mul_le_mul_of_nonneg_left (hb i) ht
  simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  calc
    _ = s*((p6Normal i).re*a.re+(p6Normal i).im*a.im) +
        t*((p6Normal i).re*b.re+(p6Normal i).im*b.im) := by ring
    _ ≤ s*p6Offset i+t*p6Offset i := add_le_add h1 h2
    _ = p6Offset i := by rw [← add_mul,hst,one_mul]

private theorem vertices_inside (i : Fin 6) : v i ∈ P6 := by
  intro k
  have h : ∀ i k : Fin 6, (normalQ k).1*(vertexQ i).1 + (normalQ k).2*(vertexQ i).2 ≤ offsetQ k := by native_decide
  change ((normalQ k).1:ℝ)*((vertexQ i).1:ℝ)+((normalQ k).2:ℝ)*((vertexQ i).2:ℝ) ≤ (offsetQ k:ℝ)
  exact_mod_cast h i k

private theorem origin : v 0 = 0 := by
  have h : vertexQ 0 = (0,0) := by native_decide
  simp [v,h,liftQ,Complex.ext_iff]

private theorem det_lift (i j : Fin 6) : cross (v i) (v j) = (detQ (vertexQ i) (vertexQ j) : ℝ) := by
  simp [v,liftQ,detQ,cross_apply]

private theorem ordered (i j : Fin 6) (hi : 0 < i) (hij : i < j) : 0 < cross (v i) (v j) := by
  have h : ∀ i j : Fin 6, 0 < i → i < j → 0 < detQ (vertexQ i) (vertexQ j) := by native_decide
  rw [det_lift]
  exact_mod_cast h i j hi hij

private theorem edge (i : Fin 6) (p : Plane) (hp : p ∈ P6) :
    cross p (v (i+1)) + cross (v i) p ≤ cross (v i) (v (i+1)) := by
  have hn : ∀ k : Fin 6, (normalQ k).1 = (vertexQ (k+1)).2 - (vertexQ k).2 ∧
      (normalQ k).2 = (vertexQ k).1 - (vertexQ (k+1)).1 ∧
      offsetQ k = detQ (vertexQ k) (vertexQ (k+1)) := by native_decide
  obtain ⟨hx,hy,hd⟩ := hn i
  have h := hp i
  change ((normalQ i).1:ℝ)*p.re+((normalQ i).2:ℝ)*p.im ≤ (offsetQ i:ℝ) at h
  rw [hx,hy,hd] at h
  push_cast [detQ] at h
  simp only [cross_apply,v,liftQ]
  linarith only [h]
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


private def tri (i j : Fin 6) := convexHull ℝ ({0,v i,v j} : Set Plane)

private theorem split {p : Plane} (hp : p ∈ P6) :
    p ∈ ((tri 1 2 ∪ tri 2 3) ∪ tri 3 4) ∪ tri 4 5 := by
  have h₀ := edge 0 p hp
  change cross p (v 1) + cross (v 0) p ≤ cross (v 0) (v 1) at h₀
  rw [origin] at h₀
  simp only [cross_apply,Complex.zero_re,Complex.zero_im,zero_mul,sub_self,add_zero] at h₀
  have h₅ := edge 5 p hp
  change cross p (v 0) + cross (v 5) p ≤ cross (v 5) (v 0) at h₅
  rw [origin] at h₅
  simp only [cross_apply,Complex.zero_re,Complex.zero_im,mul_zero,sub_self,zero_add] at h₅
  by_cases h₂ : 0 ≤ cross p (v 2)
  · exact Or.inl (Or.inl (Or.inl (mem_triangle_of_cross (ordered 1 2 (by decide) (by decide))
      h₂ (by simp only [cross_apply]; linarith only [h₀]) (edge 1 p hp))))
  have d₂ : 0 ≤ cross (v 2) p := by rw [cross_swap]; linarith
  by_cases h₃ : 0 ≤ cross p (v 3)
  · exact Or.inl (Or.inl (Or.inr (mem_triangle_of_cross (ordered 2 3 (by decide) (by decide)) h₃ d₂ (edge 2 p hp))))
  have d₃ : 0 ≤ cross (v 3) p := by rw [cross_swap]; linarith
  by_cases h₄ : 0 ≤ cross p (v 4)
  · exact Or.inl (Or.inr (mem_triangle_of_cross (ordered 3 4 (by decide) (by decide)) h₄ d₃ (edge 3 p hp)))
  have d₄ : 0 ≤ cross (v 4) p := by rw [cross_swap]; linarith
  exact Or.inr (mem_triangle_of_cross (ordered 4 5 (by decide) (by decide))
    (by simp only [cross_apply]; linarith only [h₅]) d₄ (edge 4 p hp))

private theorem tri_sub (i j : Fin 6) : tri i j ⊆ P6 := by
  apply convexHull_min _ p6_convex
  rintro _ (rfl | rfl | rfl)
  · exact origin ▸ vertices_inside 0
  · exact vertices_inside i
  · exact vertices_inside j

private theorem fan : P6 = ((tri 1 2 ∪ tri 2 3) ∪ tri 3 4) ∪ tri 4 5 :=
  le_antisymm (fun _ => split) (union_subset (union_subset (union_subset (tri_sub 1 2) (tri_sub 2 3)) (tri_sub 3 4)) (tri_sub 4 5))

private theorem compact_tri (i j : Fin 6) : IsCompact (tri i j) :=
  (((finite_singleton (v j)).insert (v i)).insert 0).isCompact_convexHull ℝ

theorem p6_compact : IsCompact P6 := by
  rw [fan]
  exact (((compact_tri 1 2).union (compact_tri 2 3)).union (compact_tri 3 4)).union (compact_tri 4 5)

private theorem det_nonneg (i j : Fin 6) (hi : 0 < i) (hij : i ≤ j) :
    0 ≤ cross (v i) (v j) := by
  rcases lt_or_eq_of_le hij with h | rfl
  · exact (ordered i j hi h).le
  · rw [cross_self]

private theorem tri_left (i j k : Fin 6) (hi : 0 < i) (hj : 0 < j) (h1 : i ≤ k) (h2 : j ≤ k) :
    tri i j ⊆ {p | cross (v k) p ≤ 0} := by
  apply convexHull_min _ (convex_halfSpace_le (cross_isLinearMap_right (v k)) 0)
  rintro _ (rfl | rfl | rfl)
  · simp [cross_apply]
  · change cross (v k) (v i) ≤ 0
    rw [cross_swap]; exact neg_nonpos.mpr (det_nonneg i k hi h1)
  · change cross (v k) (v j) ≤ 0
    rw [cross_swap]; exact neg_nonpos.mpr (det_nonneg j k hj h2)

private theorem tri_right (k j : Fin 6) (hk : 0 < k) (h : k ≤ j) :
    tri k j ⊆ {p | 0 ≤ cross (v k) p} := by
  apply convexHull_min _ (convex_halfSpace_ge (cross_isLinearMap_right (v k)) 0)
  rintro _ (rfl | rfl | rfl)
  · simp [cross_apply]
  · exact (cross_self _).ge
  · exact det_nonneg k j hk h

private theorem attach (k j : Fin 6) (hk : 0 < k) (hkj : k < j) (S : Set Plane)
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
      simpa [cross_apply] using hh
  have h := measure_union_add_inter (μ := volume) S (compact_tri k j).isClosed.measurableSet
  rwa [hnull,add_zero] at h

private theorem tri_measure (i j : Fin 6) (hi : 0 < i) (hij : i < j) :
    volume (tri i j) = ENNReal.ofReal ((detQ (vertexQ i) (vertexQ j) : ℝ)/2) := by
  rw [tri,volume_triangle,sub_zero,sub_zero,abs_of_pos (ordered i j hi hij),det_lift]

theorem p6_volume : volume P6 = ENNReal.ofReal p6ExactArea := by
  rw [fan,attach 4 5 (by decide) (by decide) _ (union_subset (union_subset
    (tri_left 1 2 4 (by decide) (by decide) (by decide) (by decide))
    (tri_left 2 3 4 (by decide) (by decide) (by decide) (by decide)))
    (tri_left 3 4 4 (by decide) (by decide) (by decide) (by decide))),
    attach 3 4 (by decide) (by decide) _ (union_subset
    (tri_left 1 2 3 (by decide) (by decide) (by decide) (by decide))
    (tri_left 2 3 3 (by decide) (by decide) (by decide) (by decide))),
    attach 2 3 (by decide) (by decide) _ (tri_left 1 2 2 (by decide) (by decide) (by decide) (by decide))]
  rw [tri_measure 1 2 (by decide) (by decide)]
  have h1 := (ordered 1 2 (by decide) (by decide)).le
  rw [det_lift] at h1
  rw [tri_measure 2 3 (by decide) (by decide)]
  have h2 := (ordered 2 3 (by decide) (by decide)).le
  rw [det_lift] at h2
  rw [tri_measure 3 4 (by decide) (by decide)]
  have h3 := (ordered 3 4 (by decide) (by decide)).le
  rw [det_lift] at h3
  rw [tri_measure 4 5 (by decide) (by decide)]
  have h4 := (ordered 4 5 (by decide) (by decide)).le
  rw [det_lift] at h4
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  have h : detQ (vertexQ 1) (vertexQ 2) / 2 + detQ (vertexQ 2) (vertexQ 3) / 2 + detQ (vertexQ 3) (vertexQ 4) / 2 + detQ (vertexQ 4) (vertexQ 5) / 2 = UpperSealData.polygonArea := by native_decide
  unfold p6ExactArea
  exact_mod_cast h

theorem p6_area_lt : p6ExactArea < 245697246103941 / 10^15 := by
  have h : UpperSealData.polygonArea < 245697246103941 / (10:ℚ)^15 := by native_decide
  unfold p6ExactArea
  simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr h

end
end UpperSeal
