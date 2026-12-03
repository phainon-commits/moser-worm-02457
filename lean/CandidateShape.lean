
import CandidateContact
import MoserWorm.UpperBound.Shape

noncomputable section
open Set

namespace MoserWorm.UpperBound.CandidateContact
open Certificate

/-- The two replacement offsets. All four normals are unchanged. -/
def offsetA : ℚ :=
  1095994750215971671339439312153799407 / 2096249761063000000000000000000000000

def offsetB : ℚ :=
  466792865118419343459741643257362681 / 1048124880531500000000000000000000000

def candidateOffset (r : Fin 2) : ℚ := if r = 0 then offsetA else offsetB

/-- The exact improved-area candidate region. -/
def candidate : Set Plane :=
  fourWalls (nK 0) (nK 1) (nK 2) (nK 3) (offsetA : ℝ) (offsetB : ℝ)

theorem candidate_coordinates (z : Plane) : z ∈ candidate ↔
    (-394797/401525 : ℝ) * z.re + (-73196/401525 : ℝ) * z.im ≤ 0 ∧
    -z.im ≤ 0 ∧
    (207/305 : ℝ) * z.re + (224/305 : ℝ) * z.im ≤
      1095994750215971671339439312153799407 / 2096249761063000000000000000000000000 ∧
    (1767/4505 : ℝ) * z.re + (4144/4505 : ℝ) * z.im ≤
      466792865118419343459741643257362681 / 1048124880531500000000000000000000000 := by
  norm_num [candidate, fourWalls, inner_plane, nK, qPlane, nLit, tLit, unitFromHalftan,
    offsetA, offsetB, Matrix.cons_val_two, Matrix.cons_val_three, mul_comm]

theorem candidate_convex : Convex ℝ candidate := by
  have h (u : Plane) (v : ℝ) : Convex ℝ {z | inner ℝ u z ≤ v} :=
    convex_halfSpace_le ⟨fun x y => inner_add_right _ _ _, fun c x => real_inner_smul_right _ _ c⟩ _
  exact (h _ _).inter ((h _ _).inter ((h _ _).inter (h _ _)))

theorem candidate_closed : IsClosed candidate := by
  have h (u : Plane) (v : ℝ) : IsClosed {z | inner ℝ u z ≤ v} :=
    isClosed_le (by fun_prop) continuous_const
  exact (h _ _).inter ((h _ _).inter ((h _ _).inter (h _ _)))

theorem candidate_compact : IsCompact candidate := by
  apply (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset candidate_closed
  intro z hz
  obtain ⟨h0, h1, h2, _⟩ := (candidate_coordinates z).mp hz
  have hxl : -1 ≤ z.re := by linarith
  have hxu : z.re ≤ 1 := by linarith
  have hyl : 0 ≤ z.im := by linarith
  have hyu : z.im ≤ 1 := by linarith
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans
    (by linarith [abs_le.mpr ⟨hxl, hxu⟩, abs_le.mpr ⟨show -1 ≤ z.im by linarith, hyu⟩])

private def diagA : Plane :=
  qPlane (-7696200217560561964938800909299798209356719/78960563130206974661700000000000000000000000,
    55347956305303699329142645000434129982684019/105280750840275966215600000000000000000000000)

private def diagB : Plane :=
  qPlane (66855679763174271951705798041381763827/86784740108008200000000000000000000000, 0)

theorem candidate_unit_segment : ContainsUnitSegment candidate := by
  have ha : diagA ∈ candidate := by
    rw [candidate_coordinates]
    norm_num [diagA, qPlane]
  have hb : diagB ∈ candidate := by
    rw [candidate_coordinates]
    norm_num [diagB, qPlane]
  have hsq : (1 : ℝ) < dist diagA diagB ^ 2 := by
    rw [dist_eq_norm, Complex.sq_norm]
    norm_num [Complex.normSq_apply, diagA, diagB, qPlane]
  have hd : 1 ≤ dist diagA diagB := by
    by_contra! h
    have ha' : 0 ≤ dist diagA diagB := dist_nonneg
    have hprod := mul_nonneg (sub_nonneg.mpr h.le) (show 0 ≤ 1 + dist diagA diagB by positivity)
    nlinarith only [hprod, hsq]
  exact containsUnitSegment_of_dist_ge_one candidate_convex ha hb hd

theorem candidate_normalized_witness {γ : ℝ → Plane} (hγ : IsUnitArc γ)
    (hmiss : ¬ Covers candidate γ) : Nonempty (NormalizedWitness candidate) :=
  normalized_witness_exists candidate_compact candidate_convex candidate_unit_segment hγ hmiss

theorem candidate_normalized_path (w : ℕ → Plane) (n : ℕ)
    (hlen : pathLen w n ≤ 1) (hmiss : ¬ CoversSet candidate (pathPoints w n : Set Plane)) :
    Nonempty (NormalizedWitness candidate) :=
  normalized_witness_of_uncovered_path candidate_convex candidate_unit_segment w n hlen hmiss

def candidateRayValue (C : Set Plane) (M : QMat) (r : Fin 2) : ℝ :=
  ∑ i : Fin 4, (ray r i : ℝ) * support C (qPlane (mApply M (nLit i)))

/-- Every truly uncovered hull escapes at least one ray of any orthogonal
placement. The right-hand side uses the improved candidate's exact offsets. -/
theorem candidate_escape_matrix {C : Set Plane} (hC : IsCompact C) (hne : C.Nonempty)
    (hmiss : ¬ CoversSet candidate C) (M : QMat) (hM : isOrtho M = true) :
    ∃ r : Fin 2, (candidateOffset r : ℝ) < candidateRayValue C M r := by
  have he (i : Fin 4) :
      matrixIsometry M hM (nK i) = qPlane (mApply M (nLit i)) :=
    matrixIsometry_qPlane M hM (nLit i)
  have h := escape_of_uncovered hC hne (nK 0) (nK 1) (nK 2) (nK 3)
    (rayA 0 : ℝ) (rayA 1 : ℝ) (rayB 0 : ℝ) (rayB 1 : ℝ) (offsetA : ℝ) (offsetB : ℝ)
    (by norm_num [rayA]) (by norm_num [rayA]) (by norm_num [rayB]) (by norm_num [rayB])
    normal_det_ne normal_balanceA normal_balanceB hmiss (matrixIsometry M hM)
  rcases h with ha | hb
  · refine ⟨0, ?_⟩
    simp only [he] at ha
    simpa [candidateRayValue, Fin.sum_univ_four, ray, rayA, candidateOffset] using ha
  · refine ⟨1, ?_⟩
    simp only [he] at hb
    simpa [candidateRayValue, Fin.sum_univ_four, ray, rayB, candidateOffset] using hb

/-- Boolean branch compatible with Routing.Guard.ray: false picks ray 0. -/
def candidateRayGuard (C : Set Plane) (M : QMat) : Bool :=
  if (candidateOffset 0 : ℝ) < candidateRayValue C M 0 then false else true

theorem candidate_ray_guard_sound {C : Set Plane} (hC : IsCompact C) (hne : C.Nonempty)
    (hmiss : ¬ CoversSet candidate C) (M : QMat) (hM : isOrtho M = true) :
    let r : Fin 2 := if candidateRayGuard C M then 1 else 0
    (candidateOffset r : ℝ) < candidateRayValue C M r := by
  classical
  by_cases ha : (candidateOffset 0 : ℝ) < candidateRayValue C M 0
  · simp [candidateRayGuard, ha]
  · obtain ⟨r, hr⟩ := candidate_escape_matrix hC hne hmiss M hM
    fin_cases r
    · exact (ha hr).elim
    · simpa [candidateRayGuard, ha] using hr


private theorem unitFromHalftan_norm (t : ℚ) :
    (unitFromHalftan t).1 * (unitFromHalftan t).1 +
      (unitFromHalftan t).2 * (unitFromHalftan t).2 = 1 := by
  have hn : 1 + t * t ≠ 0 := by nlinarith [mul_self_nonneg t]
  dsimp [unitFromHalftan]
  field_simp [hn]; ring

private theorem ortho_rotation (c s : ℚ) (hn : c*c + s*s = 1) :
    isOrtho ((c, -s), (s, c)) = true := by
  simp [isOrtho, hn, mul_comm, add_comm]

private theorem ortho_mirror (M : QMat) (h : isOrtho M = true) :
    isOrtho (mMirror M) = true := by
  simpa [isOrtho, mMirror] using h

/-- All three candidate placement constructors produce true orthogonal matrices,
for every rational slope, flush side and mirror flag. -/
theorem specMap_isOrtho (p : PSpec) : isOrtho (specMap p) = true := by
  cases p with
  | flush side flip mir =>
    let u := nLit side
    have hn : u.1*u.1 + u.2*u.2 = 1 := unitFromHalftan_norm (tLit side)
    let R : QMat := if flip then ((u.2, -u.1), (u.1, u.2))
      else ((-u.2, u.1), (-u.1, -u.2))
    have hR : isOrtho R = true := by
      cases flip
      · have hn' : (-u.2)*(-u.2) + (-u.1)*(-u.1) = 1 := by
          simpa [add_comm] using hn
        simpa [R] using ortho_rotation (-u.2) (-u.1) hn'
      · exact ortho_rotation u.2 u.1 (by simpa [add_comm] using hn)
    change isOrtho (if mir then mMirror R else R) = true
    cases mir
    · exact hR
    · exact ortho_mirror R hR
  | rot t mir =>
    have h := ortho_rotation (unitFromHalftan t).1 (unitFromHalftan t).2 (unitFromHalftan_norm t)
    cases mir
    · exact h
    · exact ortho_mirror _ h
  | vrot t mir =>
    have h := ortho_rotation (unitFromHalftan t).1 (unitFromHalftan t).2 (unitFromHalftan_norm t)
    cases mir
    · exact h
    · exact ortho_mirror _ h

theorem candidate_spec_ray_guard_sound {C : Set Plane} (hC : IsCompact C)
    (hne : C.Nonempty) (hmiss : ¬ CoversSet candidate C) (P : PSpec) :
    let r : Fin 2 := if candidateRayGuard C (specMap P) then 1 else 0
    (candidateOffset r : ℝ) < candidateRayValue C (specMap P) r :=
  candidate_ray_guard_sound hC hne hmiss (specMap P) (specMap_isOrtho P)


#print axioms candidate_coordinates
#print axioms candidate_unit_segment
#print axioms candidate_normalized_path
#print axioms candidate_escape_matrix
#print axioms candidate_ray_guard_sound
#print axioms specMap_isOrtho
#print axioms candidate_spec_ray_guard_sound
end MoserWorm.UpperBound.CandidateContact





