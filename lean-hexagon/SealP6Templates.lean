import SealTemplateDual

namespace UpperSeal
open MoserWorm MoserWorm.UpperBound Set UpperSealData
noncomputable section
set_option maxRecDepth 200000
set_option maxHeartbeats 500000

private theorem template_in (t : Fin 31) :
    fourWalls (cornerNormal 0) (cornerNormal 1) (cornerNormal 2) (cornerNormal 3)
      ((offs t).1:ℝ) ((offs t).2:ℝ) ⊆ P6 := by
  intro p hp k
  have hwalls (i : Fin 4) : inner ℝ (cornerNormal i) p ≤ (costs (offs t) i : ℝ) := by
    rcases hp with ⟨h0,h1,h2,h3⟩
    fin_cases i
    · simpa [costs] using h0
    · simpa [costs] using h1
    · simpa [costs] using h2
    · simpa [costs] using h3
  obtain ⟨i,j,ha,hb,hx,hy,hh⟩ := duals t k
  have ha' : 0 ≤ (wA k i j:ℝ) := by exact_mod_cast ha
  have hb' : 0 ≤ (wB k i j:ℝ) := by exact_mod_cast hb
  have hcost : (wA k i j:ℝ)*(costs (offs t) i:ℝ) + (wB k i j:ℝ)*(costs (offs t) j:ℝ) ≤ (limitQ k:ℝ) := by exact_mod_cast hh
  change ((outerQ k).1:ℝ)*p.re+((outerQ k).2:ℝ)*p.im ≤ (limitQ k:ℝ)
  rw [hx,hy]
  push_cast
  have hi := hwalls i
  have hj := hwalls j
  rw [inner_plane] at hi hj
  change ((innerQ i).1:ℝ)*p.re+((innerQ i).2:ℝ)*p.im ≤ _ at hi
  change ((innerQ j).1:ℝ)*p.re+((innerQ j).2:ℝ)*p.im ≤ _ at hj
  apply le_trans _ hcost
  calc
    _ = (wA k i j:ℝ)*(((innerQ i).1:ℝ)*p.re+((innerQ i).2:ℝ)*p.im)
       + (wB k i j:ℝ)*(((innerQ j).1:ℝ)*p.re+((innerQ j).2:ℝ)*p.im) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hi ha') (mul_le_mul_of_nonneg_left hj hb')

private theorem index_bound (xs : Array Nat) (n i : Nat) (h : xs.all (fun x => decide (x < n)) = true)
    (hi : i < xs.size) : xs[i]! < n := by
  rw [getElem!_pos xs i hi]
  exact of_decide_eq_true (Array.all_eq_true.mp h i hi)

private theorem bounds : nodePolicy.all (fun x => decide (x < 30)) = true := by native_decide

attribute [local irreducible] nodePolicy templates

private theorem member_template (j : Nat) (hj : j < 30) :
    fourWalls (cornerNormal 0) (cornerNormal 1) (cornerNormal 2) (cornerNormal 3)
      (templates[j]!.offsets.1:ℝ) (templates[j]!.offsets.2:ℝ) ⊆ P6 := by
  let t : Fin 31 := ⟨j, Nat.lt_trans hj (by decide : 30 < 31)⟩
  have h : offs t = templates[j]!.offsets := if_neg (Nat.ne_of_lt hj)
  simpa only [h] using template_in t

theorem node_template_contained (i : Nat) (hi : i < nodePolicy.size) :
    fourWalls (cornerNormal 0) (cornerNormal 1) (cornerNormal 2) (cornerNormal 3)
      ((nodeOffsets i).1:ℝ) ((nodeOffsets i).2:ℝ) ⊆ P6 := by
  by_cases iz : i = 0
  · subst i
    have hz : nodeOffsets 0 = (0,0) := if_pos rfl
    rw [hz]
    have h : offs (30 : Fin 31) = (0,0) := if_pos rfl
    simpa only [h] using template_in 30
  · simp only [nodeOffsets, if_neg iz]
    exact member_template _ (index_bound nodePolicy 30 i bounds hi)

#print axioms node_template_contained
end
end UpperSeal
