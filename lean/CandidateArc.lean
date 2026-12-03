
import CandidateContact

noncomputable section
open Set
open scoped BigOperators

namespace MoserWorm.UpperBound.CandidateContact

/-- A real curve of variation at most one has a finite indexed uncovered
subpath whenever the entire curve is uncovered by a compact region. -/
theorem exists_uncovered_path_of_variation {K : Set Plane} (hK : IsCompact K)
    {γ : ℝ → Plane} (hlen : eVariationOn γ (Icc (0 : ℝ) 1) ≤ 1)
    (hmiss : ¬ Covers K γ) :
    ∃ (w : ℕ → Plane) (n : ℕ),
      pathLen w n ≤ 1 ∧ ¬ CoversSet K (pathPoints w n : Set Plane) := by
  have hmiss' : ¬ CoversSet K (trace γ) := by simpa only [coversSet_trace_iff] using hmiss
  obtain ⟨F, hF, hmissF⟩ := exists_finite_uncovered hK hmiss'
  have hne : F.Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    exact hmissF ⟨IsometryEquiv.refl Plane, by simp [he]⟩
  obtain ⟨n, τ, hmono, ht, _, hF_eq⟩ := exists_parameter_enumeration F hF hne
  let u : ℕ → ℝ := fun j => τ ⟨min j n, by omega⟩
  have hu : Monotone u := by
    intro i j hij
    exact hmono (by change min i n ≤ min j n; exact min_le_min_right _ hij)
  have hdom (j : ℕ) : u j ∈ Icc (0 : ℝ) 1 := ht _
  have hsum := eVariationOn.sum_le (f := γ) (n := n) hu hdom
  have hdist :
      ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i)) =
        ENNReal.ofReal (pathLen (γ ∘ u) n) := by
    unfold pathLen
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
    exact Finset.sum_congr rfl (fun _ _ => by rw [edist_comm, edist_dist]; rfl)
  rw [hdist] at hsum
  refine ⟨γ ∘ u, n, ENNReal.ofReal_le_one.mp (hsum.trans hlen), ?_⟩
  intro hcovered
  apply hmissF (hcovered.mono ?_)
  intro z hz
  have hz' : z ∈ Set.range (γ ∘ τ) := hF_eq ▸ hz
  obtain ⟨i, hi⟩ := hz'
  refine Finset.mem_image.mpr ⟨i.val, Finset.mem_range.mpr i.isLt, ?_⟩
  change γ (τ ⟨min i.val n, by omega⟩) = z
  have hidx : (⟨min i.val n, by omega⟩ : Fin (n + 1)) = i :=
    Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ i.isLt))
  rw [hidx]
  exact hi

#print axioms exists_uncovered_path_of_variation

end MoserWorm.UpperBound.CandidateContact


