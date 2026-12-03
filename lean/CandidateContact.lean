
import MoserWorm.UpperBound.NormalForm

/- The finite-path and normal-form transport extends Keller's finite-witness
   argument to already sampled indexed paths, including repeated visits. -/
noncomputable section
open Set

namespace MoserWorm.UpperBound
namespace CandidateContact

/-- The point set represented by a finite indexed path. -/
def pathPoints (w : ℕ → Plane) (n : ℕ) : Finset Plane :=
  (Finset.range (n + 1)).image w

/-- The chord between ordered original indices fits within the intervening length budget. -/
theorem dist_le_path_budget (w : ℕ → Plane) {i j : ℕ} (hij : i ≤ j) :
    dist (w i) (w j) ≤ pathLen w j - pathLen w i := by
  induction j generalizing i with
  | zero =>
    have hi : i = 0 := by omega
    subst i
    simp
  | succ j ih =>
    by_cases hi : i = j + 1
    · subst i
      simp
    · have hij' : i ≤ j := by omega
      have htri := dist_triangle (w i) (w j) (w (j + 1))
      have hold := ih hij'
      simp only [pathLen, Finset.sum_range_succ] at hold ⊢
      linarith

/-- Skipping vertices in visiting order never increases the length of an indexed path. -/
theorem monotone_subpath_length (w : ℕ → Plane) (u : ℕ → ℕ) (hu : Monotone u)
    (k n : ℕ) (hkn : u k ≤ n) : pathLen (w ∘ u) k ≤ pathLen w n := by
  have h (j : ℕ) : pathLen (w ∘ u) j ≤ pathLen w (u j) - pathLen w (u 0) := by
    induction j with
    | zero => simp [pathLen]
    | succ j ih =>
      have hstep := dist_le_path_budget w (hu (Nat.le_succ j))
      have hlast : pathLen w (u (j + 1)) =
          pathLen w (u j) + (pathLen w (u (j + 1)) - pathLen w (u j)) := by ring
      rw [hlast]
      rw [pathLen, Finset.sum_range_succ]
      change pathLen (w ∘ u) j + dist (w (u j)) (w (u (j + 1))) ≤ _
      linarith
  have hlast := (dist_nonneg (x := w (u k)) (y := w n)).trans
    (dist_le_path_budget w hkn)
  have hfirst := (dist_nonneg (x := w 0) (y := w (u 0))).trans
    (dist_le_path_budget w (Nat.zero_le (u 0)))
  have hzero : pathLen w 0 = 0 := by simp [pathLen]
  linarith only [h k, hlast, hfirst, hzero]

/-- Extract a shortest Hamiltonian path through any specified nonempty subset
of a finite path, in particular through its convex hull's extreme vertices. -/
theorem shortest_path_of_path_subset (w : ℕ → Plane) (n : ℕ) (V : Finset Plane)
    (hV : V ⊆ pathPoints w n) (hne : V.Nonempty) :
    ∃ P : ShortestVertexPath (V : Set Plane), pathLen (natExt P.vertex) P.edges ≤ pathLen w n := by
  classical
  have hsel (v : {x // x ∈ V}) : ∃ i : ℕ, i ≤ n ∧ w i = (v : Plane) := by
    obtain ⟨i, hi, h⟩ := Finset.mem_image.mp (hV v.property)
    exact ⟨i, Nat.le_of_lt_succ (Finset.mem_range.mp hi), h⟩
  choose visit hvn hv using hsel
  have hinj : Function.Injective visit := by
    intro x y h
    apply Subtype.ext
    rw [← hv x, ← hv y, h]
  let indices := V.attach.image visit
  have hcard' : indices.card = V.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  let k := V.card - 1
  have hkcard : indices.card = k + 1 := by
    have hp := Finset.card_pos.mpr hne
    dsimp [k]
    omega
  let e := indices.orderIsoOfFin hkcard
  let v : Fin (k + 1) → Plane := fun i => w (e i)
  have hvval (i : Fin (k + 1)) : ∃ z : {z // z ∈ V},
      visit z = (e i : ℕ) ∧ v i = (z : Plane) := by
    obtain ⟨z, _, hz⟩ := Finset.mem_image.mp (e i).property
    exact ⟨z, hz, by change w (e i : ℕ) = (z : Plane); rw [← hz, hv]⟩
  have hvinj : Function.Injective v := by
    intro i j h
    obtain ⟨x, hx, hxv⟩ := hvval i
    obtain ⟨y, hy, hyv⟩ := hvval j
    have heq : x = y := Subtype.ext (by rw [← hxv, ← hyv, h])
    subst y
    exact e.injective (Subtype.ext (hx.symm.trans hy))
  have hrange : Set.range v = (V : Set Plane) := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨x, _, hx⟩ := hvval i
      rw [hx]
      exact x.property
    · intro hz
      let x : {z // z ∈ V} := ⟨z, hz⟩
      have hx : visit x ∈ indices :=
        Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, rfl⟩
      refine ⟨e.symm ⟨visit x, hx⟩, ?_⟩
      dsimp [v]
      rw [e.apply_symm_apply]
      exact hv x
  let u : ℕ → ℕ := fun i => (e ⟨min i k, by omega⟩ : ℕ)
  have hu : Monotone u := fun a b hab =>
    e.monotone (by change min a k ≤ min b k; exact min_le_min_right _ hab)
  have hulast : u k ≤ n := by
    obtain ⟨x, hx, _⟩ := hvval ⟨min k k, by omega⟩
    change (e ⟨min k k, by omega⟩ : ℕ) ≤ n
    rw [← hx]
    exact hvn x
  have hpath : pathLen (natExt v) k ≤ pathLen w n :=
    monotone_subpath_length w u hu k n hulast
  obtain ⟨σ, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun σ : Equiv.Perm (Fin (k + 1)) => pathLen (permChain v σ) k)
    Finset.univ_nonempty
  let P : ShortestVertexPath (V : Set Plane) := {
    edges := k
    vertex := v ∘ σ
    injective := hvinj.comp σ.injective
    range_eq := by rw [Set.range_comp, σ.surjective.range_eq, Set.image_univ, hrange]
    minimal := fun ρ => by
      simpa only [permChain, Function.comp_def, Equiv.Perm.mul_apply] using
        hmin (σ * ρ) (Finset.mem_univ _) }
  refine ⟨P, ?_⟩
  have hcompare := hmin (1 : Equiv.Perm (Fin (k + 1))) (Finset.mem_univ _)
  change pathLen (permChain v σ) k ≤ pathLen w n
  exact hcompare.trans (by simpa [permChain] using hpath)

theorem pathPoints_dist_le_one (w : ℕ → Plane) (n : ℕ) (hlen : pathLen w n ≤ 1)
    {x y : Plane} (hx : x ∈ pathPoints w n) (hy : y ∈ pathPoints w n) :
    dist x y ≤ 1 := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hj' : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have bound {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) : dist (w a) (w b) ≤ 1 := by
    have hab' := dist_le_path_budget w hab
    have hbn := (dist_nonneg (x := w b) (y := w n)).trans (dist_le_path_budget w hb)
    have h0a := (dist_nonneg (x := w 0) (y := w a)).trans
      (dist_le_path_budget w (Nat.zero_le a))
    have h0 : pathLen w 0 = 0 := by simp [pathLen]
    linarith
  rcases le_total i j with hij | hji
  · exact bound hij hj'
  · rw [dist_comm]; exact bound hji hi'

/-- A finite uncovered indexed path gives the same normalized witness as the
continuous upper-bound proof. All fields are obtained from actual geometry. -/
theorem normalized_witness_of_uncovered_path {K : Set Plane} (hconv : Convex ℝ K)
    (hsegment : ContainsUnitSegment K) (w : ℕ → Plane) (n : ℕ)
    (hlen : pathLen w n ≤ 1) (hmiss : ¬ CoversSet K (pathPoints w n : Set Plane)) :
    Nonempty (NormalizedWitness K) := by
  obtain ⟨V, hVE, hVF, hHull⟩ := finite_hull_extreme_vertices (pathPoints w n)
  have hmissV : ¬ CoversSet K (convexHull ℝ (V : Set Plane)) := by
    rw [hHull]
    exact fun hp => hmiss (hp.mono (subset_convexHull ℝ _))
  have hne : V.Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    exact hmissV ⟨IsometryEquiv.refl Plane, by simp [he]⟩
  have hext : (V : Set Plane) ⊆ extremePoints ℝ (convexHull ℝ (V : Set Plane)) := by
    rw [hHull, ← hVE]
  have hnc : ¬ Collinear ℝ (V : Set Plane) := by
    intro hcol
    obtain ⟨a, ha⟩ := hne
    have hcovered : CoversSet K (V : Set Plane) := by
      by_cases hb : ∃ b ∈ (V : Set Plane), b ≠ a
      · obtain ⟨b, hb, hba⟩ := hb
        have hsubset := collinear_extreme_subset_pair hext hcol ha hb hba.symm
        exact (coversSet_pair_of_unit_segment hsegment
          (pathPoints_dist_le_one w n hlen (hVF ha) (hVF hb))).mono hsubset
      · refine (coversSet_pair_of_unit_segment hsegment (a := a) (b := a) (by simp)).mono ?_
        intro x hx
        have hxa : x = a := by by_contra hn; exact hb ⟨x, hx, hn⟩
        simp [hxa]
    exact hmissV ((coversSet_convexHull_iff hconv).mpr hcovered)
  obtain ⟨P, hlenP⟩ := shortest_path_of_path_subset w n V (fun _ hx => hVF hx) hne
  have hncP : ¬ Collinear ℝ (range P.vertex) := by simpa only [P.range_eq] using hnc
  have hexP (i : Fin (P.edges + 1)) :
      P.vertex i ∈ extremePoints ℝ (convexHull ℝ (range P.vertex)) := by
    rw [P.range_eq]
    exact hext (P.range_eq.subset (mem_range_self i))
  obtain ⟨g, F, top, hF, hbt, htt, htp, htm⟩ :=
    floorPolygon_exists P.vertex P.injective (fun i => i.val) Fin.val_injective hncP hexP
  have hHullg : convexHull ℝ (g '' (V : Set Plane)) = g '' convexHull ℝ (V : Set Plane) :=
    (g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap.image_convexHull _).symm
  refine ⟨{
    vertices := g '' (V : Set Plane), finite := V.finite_toSet.image g
    path := P.mapIsometry g, polygon := F, vertex_eq := fun i => (hF i).symm
    top := top, base_before_top := hbt, top_before_tip := htt, top_pos := htp, top_max := htm
    uncovered := ?_, length_le := ?_ }⟩
  · intro hc
    rw [hHullg] at hc
    exact hmissV ((coversSet_isometry_image_iff K _ g).mp hc)
  · simpa only [P.mapIsometry_length g] using hlenP.trans hlen

#print axioms dist_le_path_budget
#print axioms monotone_subpath_length
#print axioms shortest_path_of_path_subset
#print axioms normalized_witness_of_uncovered_path

end CandidateContact
end MoserWorm.UpperBound


