import MoserWorm.Common.Area
import CandidateShape
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/- Adapted from Keller, UpperBound/Shape.lean, for the new rational vertices. -/
namespace WormArea
open MoserWorm Set MeasureTheory
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1500000
attribute [local simp] Matrix.cons_val_zero Matrix.cons_val_one Matrix.cons_val_two
  Matrix.cons_val_three Matrix.head_cons Matrix.tail_cons

def region : Set ℂ := {z |
  (-394797/401525 : ℝ) * z.re + (-73196/401525 : ℝ) * z.im ≤ 0 ∧
  -z.im ≤ 0 ∧
  (207/305 : ℝ) * z.re + (224/305 : ℝ) * z.im ≤
    1095994750215971671339439312153799407 / 2096249761063000000000000000000000000 ∧
  (1767/4505 : ℝ) * z.re + (4144/4505 : ℝ) * z.im ≤
    466792865118419343459741643257362681 / 1048124880531500000000000000000000000}


def vK : Fin 4 → ℚ × ℚ := ![(0,0),(66855679763174271951705798041381763827/86784740108008200000000000000000000000,0),(10551182204675529978456075269754535457/23058747371693000000000000000000000000,746483835303375125901705655718404085443/2582579705629616000000000000000000000000),(-7696200217560561964938800909299798209356719/78960563130206974661700000000000000000000000,55347956305303699329142645000434129982684019/105280750840275966215600000000000000000000000)]
def qPlane (p : ℚ × ℚ) : ℂ := ⟨p.1,p.2⟩
def vtx (i : Fin 4) := qPlane (vK i)
def areaK : ℚ := 2765719675474588725652899701444064650465681617309670337234142499118783831245040214043/11256491523260756879785231855711970077440000000000000000000000000000000000000000000000

theorem convex_Kquad : Convex ℝ region := by
  have h (a b c : ℝ) : Convex ℝ {z : ℂ | a * z.re + b * z.im ≤ c} := by
    apply convex_halfSpace_le
    constructor
    · intro x y
      simp only [Complex.add_re,Complex.add_im]
      ring
    · intro t x
      simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul]
      ring
  have hv : Convex ℝ {z : ℂ | -z.im ≤ 0} := by
    simpa using h 0 (-1) 0
  exact (h _ _ _).inter (hv.inter ((h _ _ _).inter (h _ _ _)))

theorem vtx_mem_Kquad (i : Fin 4) : vtx i ∈ region := by
  fin_cases i <;> norm_num [region,vtx,vK,qPlane]

theorem vtx_zero : vtx 0 = 0 := by
  apply Complex.ext <;> norm_num [vtx,vK,qPlane]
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

/-- The diagonal from vertex 0 to vertex 2 splits the four half-planes into
two closed triangles. Every side condition is checked from the exact data. -/
theorem Kquad_mem_triangles {x : Plane} (hx : x ∈ region) :
    x ∈ convexHull ℝ ({0, vtx 1, vtx 2} : Set Plane) ∨
      x ∈ convexHull ℝ ({0, vtx 2, vtx 3} : Set Plane) := by
  change _ ∧ _ ∧ _ ∧ _ at hx
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hx
  rcases le_total (cross (vtx 2) x) 0 with hdiag | hdiag
  · left
    apply mem_triangle_of_cross
    · norm_num [cross_apply, vtx, qPlane, vK]
    · rw [cross_swap]
      linarith
    · norm_num [cross_apply, vtx, qPlane, vK]
      linarith
    · norm_num [cross_apply, vtx, qPlane, vK]
      linarith
  · right
    apply mem_triangle_of_cross
    · norm_num [cross_apply, vtx, qPlane, vK]
    · norm_num [cross_apply, vtx, qPlane, vK]
      linarith
    · exact hdiag
    · norm_num [cross_apply, vtx, qPlane, vK]
      linarith

theorem Kquad_eq_triangles :
    region = convexHull ℝ ({0, vtx 1, vtx 2} : Set Plane) ∪
      convexHull ℝ ({0, vtx 2, vtx 3} : Set Plane) := by
  apply le_antisymm
  · exact fun _ hx => Kquad_mem_triangles hx
  · apply union_subset <;> apply convexHull_min _ convex_Kquad <;>
      rintro _ (rfl | rfl | rfl)
    · exact vtx_zero ▸ vtx_mem_Kquad 0
    · exact vtx_mem_Kquad 1
    · exact vtx_mem_Kquad 2
    · exact vtx_zero ▸ vtx_mem_Kquad 0
    · exact vtx_mem_Kquad 2
    · exact vtx_mem_Kquad 3

theorem Kquad_eq_hull : region = convexHull ℝ (Set.range vtx) := by
  apply le_antisymm
  · intro x hx
    rcases Kquad_mem_triangles hx with h | h
    · apply convexHull_mono (s := ({0, vtx 1, vtx 2} : Set Plane)) _ h
      rintro _ (rfl | rfl | rfl)
      exacts [⟨0, vtx_zero⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    · apply convexHull_mono (s := ({0, vtx 2, vtx 3} : Set Plane)) _ h
      rintro _ (rfl | rfl | rfl)
      exacts [⟨0, vtx_zero⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  · apply convexHull_min _ convex_Kquad
    rintro _ ⟨i, rfl⟩
    exact vtx_mem_Kquad i

theorem isCompact_Kquad : IsCompact region := by
  rw [Kquad_eq_hull]
  exact (finite_range vtx).isCompact_convexHull ℝ

private theorem triangles_inter_null :
    volume (convexHull ℝ ({0, vtx 1, vtx 2} : Set Plane) ∩
      convexHull ℝ ({0, vtx 2, vtx 3} : Set Plane)) = 0 := by
  have hle : convexHull ℝ ({0, vtx 1, vtx 2} : Set Plane) ⊆
      {x : Plane | cross (vtx 2) x ≤ 0} := by
    apply convexHull_min _ (convex_halfSpace_le (cross_isLinearMap_right (vtx 2)) 0)
    rintro _ (rfl | rfl | rfl) <;> norm_num [cross_apply, vtx, qPlane, vK]
  have hge : convexHull ℝ ({0, vtx 2, vtx 3} : Set Plane) ⊆
      {x : Plane | 0 ≤ cross (vtx 2) x} := by
    apply convexHull_min _ (convex_halfSpace_ge (cross_isLinearMap_right (vtx 2)) 0)
    rintro _ (rfl | rfl | rfl) <;> norm_num [cross_apply, vtx, qPlane, vK]
  have hsub : convexHull ℝ ({0, vtx 1, vtx 2} : Set Plane) ∩
      convexHull ℝ ({0, vtx 2, vtx 3} : Set Plane) ⊆
      {x : Plane | cross (vtx 2) x = 0} := by
    rintro x ⟨hx, hy⟩
    exact le_antisymm (hle hx) (hge hy)
  apply measure_mono_null hsub
  apply volume_setOf_cross_eq
  intro h
  have he := congrArg Complex.re h
  norm_num [vtx, qPlane, vK] at he

/-- Exact Lebesgue area, obtained by adding the two triangle areas. -/
theorem volume_Kquad : volume region = ENNReal.ofReal (areaK : ℝ) := by
  have hm : MeasurableSet (convexHull ℝ ({0, vtx 2, vtx 3} : Set Plane)) :=
    (((finite_singleton (vtx 3)).insert (vtx 2)).insert 0).isCompact_convexHull ℝ
      |>.isClosed.measurableSet
  have hu := measure_union_add_inter (μ := volume)
    (convexHull ℝ ({0, vtx 1, vtx 2} : Set Plane)) hm
  rw [triangles_inter_null, add_zero] at hu
  rw [Kquad_eq_triangles, hu, volume_triangle, volume_triangle,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  norm_num [cross_apply, vtx, qPlane, vK, areaK]


/-- Enclosure of the actual Lebesgue measure, in exact decimal rationals. -/
theorem volume_interval :
    ENNReal.ofReal (2456999740780172368321 / 10^22 : ℝ) < volume region ∧
    volume region < ENNReal.ofReal (2456999740780172368322 / 10^22 : ℝ) := by
  rw [volume_Kquad]
  constructor
  · apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num [areaK])).2
    norm_num [areaK]
  · apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2
    norm_num [areaK]

theorem measured_candidate : MeasureTheory.volume MoserWorm.UpperBound.CandidateContact.candidate =
    ENNReal.ofReal (areaK : ℝ) := by
  have r : MoserWorm.UpperBound.CandidateContact.candidate = region :=
    Set.ext MoserWorm.UpperBound.CandidateContact.candidate_coordinates
  rw [r,volume_Kquad]
#print axioms measured_candidate
#print axioms volume_Kquad
#print axioms volume_interval
end
end WormArea
