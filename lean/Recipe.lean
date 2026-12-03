import TerminalGeometry
import SparseProjection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

namespace RefinedUpper.Terminal

open Finset

noncomputable section

abbrev QVec := ℚ × ℚ

def qplane (x : QVec) : ℂ := ⟨x.1, x.2⟩
def qscale (c : ℚ) (x : QVec) : QVec := (c*x.1,c*x.2)
def qsub (x y : QVec) : QVec := (x.1-y.1,x.2-y.2)
def qint (x : Vec) : QVec := (x.1,x.2)
def qdot (x y : QVec) : ℚ := x.1*y.1+x.2*y.2

@[simp] theorem qplane_zero : qplane (0,0) = 0 := by apply Complex.ext <;> simp [qplane]
@[simp] theorem qplane_int (x : Vec) : qplane (qint x) = plane x := by
  apply Complex.ext <;> simp [qplane,qint,plane]
@[simp] theorem qplane_scale (c : ℚ) (x : QVec) : qplane (qscale c x) = (c : ℝ) • qplane x := by
  apply Complex.ext <;> simp [qplane,qscale]
@[simp] theorem qplane_sub (x y : QVec) : qplane (qsub x y) = qplane x - qplane y := by
  apply Complex.ext <;> simp [qplane,qsub]

def sumN {α : Type*} [AddMonoid α] (n : Nat) (f : Nat → α) : α :=
  ((List.finRange n).map (fun k => f k.val)).sum

theorem sumN_eq {α : Type*} [AddCommMonoid α] (n : Nat) (f : Nat → α) :
    sumN n f = ∑ k : Fin n, f k.val := by
  unfold sumN List.finRange
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

structure Pose where
  ex : QVec
  ey : QVec

def Pose.direction (p : Pose) (normal : QVec) : QVec := (qdot p.ex normal,qdot p.ey normal)

def Pose.point (p : Pose) (z : ℂ) : ℂ :=
  ⟨(p.ex.1 : ℝ) * z.re + (p.ey.1 : ℝ) * z.im,
    (p.ex.2 : ℝ) * z.re + (p.ey.2 : ℝ) * z.im⟩

@[simp] theorem pose_direction_inner (p : Pose) (n : QVec) (z : ℂ) :
    inner ℝ (qplane (p.direction n)) z = inner ℝ (qplane n) (p.point z) := by
  simp [Complex.mul_re, qplane, Pose.direction, qdot, Pose.point]
  ring

def Pose.valid (p : Pose) : Bool :=
  qdot p.ex p.ex == 1 && qdot p.ey p.ey == 1 && qdot p.ex p.ey == 0

def wallQ (i : Nat) : QVec :=
  #[(-394797/401525,-73196/401525),(0,-1),(207/305,224/305),(1767/4505,4144/4505)][i]?.getD (0,0)

def rayQ (ray : Bool) (i : Nat) : ℚ :=
  (if ray then #[47299645/118570699,502233812/592853495,0,1] else
    #[5541045/8027539,24427652/40137695,1,0])[i]?.getD 0

def offsetDenom : Int := 2096249761063000000000000000000000000
def exitNum (ray : Bool) : Nat :=
  if ray then 933585730236838686919483286514725362 else 1095994750215971671339439312153799407

def poseOffset (ray : Bool) : ℝ := (exitNum ray : ℝ) / offsetDenom

def tableNormal (ns : Array QVec) (i : Nat) : QVec := ns[i]?.getD (0,0)

def coefficient (es : Array (Array ℚ)) (a i : Nat) : ℚ :=
  ((es[a]?.getD #[])[i]?).getD 0

inductive RowRecipe where
  | support (i j : Nat)
  | anchor
  | escape (pose : Pose) (ray : Bool) (expansions : Array (Array ℚ))

def recipeEscape : RowRecipe → Nat
  | .support _ _ | .anchor => 0
  | .escape _ ray _ => exitNum ray

def recipeTerms (l : Leaf) (ns : Array QVec) (recipe : RowRecipe) (k : Nat) : QVec :=
  qscale l.forceFactor (match recipe with
  | .support i j =>
      let n := tableNormal ns i
      qsub (if k = i then n else (0,0)) (if k = j then n else (0,0))
  | .anchor => qsub (if k = 1 then (1,0) else (0,0)) (if k = 0 then (1,0) else (0,0))
  | .escape _ ray es =>
      qscale (sumN 4 (fun a => rayQ ray a * coefficient es a k)) (tableNormal ns k))

def expansionQ (l : Leaf) (ns : Array QVec) (es : Array (Array ℚ)) (a : Nat) : QVec :=
  (sumN (forceList l).length (fun k => coefficient es a k * (tableNormal ns k).1),
   sumN (forceList l).length (fun k => coefficient es a k * (tableNormal ns k).2))

def validRecipe (l : Leaf) (ns : Array QVec) : RowRecipe → Bool
  | .support i j => i < (forceList l).length && j < (forceList l).length
  | .anchor => true
  | .escape pose _ es =>
      pose.valid && (List.range 4).all (fun a =>
        expansionQ l ns es a == pose.direction (wallQ a) &&
        (List.range (forceList l).length).all (fun k => 0 ≤ coefficient es a k))

def checkRecipe (l : Leaf) (ns : Array QVec)
    (row : SparseProjectionRow) (recipe : RowRecipe) : Bool :=
  l.offsetDen == offsetDenom && row.escape == recipeEscape recipe && validRecipe l ns recipe &&
    (List.range (forceList l).length).all (fun k =>
      qint (sparseEntry row k) == recipeTerms l ns recipe k)

theorem checked_coeff {l : Leaf} {ns : Array QVec} {row : SparseProjectionRow} {recipe : RowRecipe}
    (checked : checkRecipe l ns row recipe = true) (k : Label l) :
    plane (sparseEntry row k.val) = qplane (recipeTerms l ns recipe k.val) := by
  simp only [checkRecipe, Bool.and_eq_true] at checked
  have hr := eq_of_beq (List.all_eq_true.mp checked.2 k.val (List.mem_range.mpr k.isLt))
  simpa only [qplane_int] using congrArg qplane hr

def geoNormal (l : Leaf) (ns : Array QVec) (k : Label l) : ℂ :=
  qplane (tableNormal ns k.val)

def geometricExpansion {l : Leaf} {ns : Array QVec} {row : SparseProjectionRow}
    {pose : Pose} {ray : Bool} {es : Array (Array ℚ)}
    (checked : checkRecipe l ns row (.escape pose ray es) = true) (a : Fin 4) :
    Expansion (geoNormal l ns) (qplane (pose.direction (wallQ a.val))) where
  weight := fun k => coefficient es a.val k.val
  nonneg := by
    intro k
    simp only [checkRecipe, validRecipe, Bool.and_eq_true] at checked
    have hh := List.all_eq_true.mp checked.1.2.2 a.val (List.mem_range.mpr a.isLt)
    simp only [Bool.and_eq_true] at hh
    have h : 0 ≤ coefficient es a.val k.val := of_decide_eq_true
      (List.all_eq_true.mp hh.2 k.val (List.mem_range.mpr k.isLt))
    exact_mod_cast h
  equation := by
    simp only [checkRecipe, validRecipe, Bool.and_eq_true] at checked
    have hh := List.all_eq_true.mp checked.1.2.2 a.val (List.mem_range.mpr a.isLt)
    simp only [Bool.and_eq_true] at hh
    have hb := eq_of_beq hh.1
    rw [← hb]
    apply Complex.ext
    · simp [geoNormal, qplane, expansionQ, sumN_eq, Complex.re_sum]
    · simp [geoNormal, qplane, expansionQ, sumN_eq, Complex.im_sum]


def floor0 (l : Leaf) : Label l := ⟨0, by simp [forceList]⟩
def floor1 (l : Leaf) : Label l := ⟨1, by simp [forceList]⟩

/-- A strict violation of the specified real placement escape ray. -/
def EscapeFor (pose : Pose) (ray : Bool) (C : Set ℂ) : Prop :=
  ∃ point : Fin 4 → ℂ, (∀ a, point a ∈ C) ∧
    poseOffset ray < ∑ a : Fin 4, (rayQ ray a.val : ℝ) *
      inner ℝ (qplane (pose.direction (wallQ a.val))) (point a)

def RecipeEscapes (recipe : RowRecipe) (C : Set ℂ) : Prop :=
  match recipe with
  | .escape pose ray _ => EscapeFor pose ray C
  | _ => True

theorem rayQ_nonneg (ray : Bool) (a : Fin 4) : 0 ≤ rayQ ray a.val := by
  cases ray <;> fin_cases a <;> norm_num [rayQ]

@[simp] theorem qplane_ite (b : Prop) [Decidable b] (x y : QVec) :
    qplane (if b then x else y) = if b then qplane x else qplane y := by
  split_ifs <;> rfl

/-- Soundness of a checked row recipe on the actual support contacts and
on the physical strict escape of its selected placement, if any. -/
theorem checked_recipe_holds {l : Leaf} (accepted : check l = true)
    (rows : List SparseProjectionRow) (projection : checkSparseProjection l rows = true)
    (r : Fin rows.length) (ns : Array QVec) (recipe : RowRecipe)
    (h : checkRecipe l ns rows[r.val] recipe = true)
    (z : Label l → ℂ) (C : Set ℂ) (contacts : IsContact (geoNormal l ns) z C)
    (contact_mem : ∀ k, z k ∈ C) (floor : (z (floor0 l)).re ≤ (z (floor1 l)).re)
    (escape : RecipeEscapes recipe C) :
    let p := projectSparse l rows projection
    rowThreshold p r ≤ rowObjective p r z ∧
      (0 < p.escapes r → rowThreshold p r < rowObjective p r z) := by
  let p := projectSparse l rows projection
  change rowThreshold p r ≤ rowObjective p r z ∧ _
  have coeff (k : Label l) := checked_coeff h k
  have hForce : (0 : ℝ) < (l.forceFactor : ℝ) := by
    exact_mod_cast (check_data accepted).2.2.1
  have hParts := h
  simp only [checkRecipe, Bool.and_eq_true] at hParts
  have hDen : l.offsetDen = offsetDenom := eq_of_beq hParts.1.1.1
  have hEsc : p.escapes r = recipeEscape recipe := eq_of_beq hParts.1.1.2
  cases recipe with
  | support i j =>
    have hh := hParts.1.2
    simp only [validRecipe, Bool.and_eq_true] at hh
    let i' : Label l := ⟨i, of_decide_eq_true hh.1⟩
    let j' : Label l := ⟨j, of_decide_eq_true hh.2⟩
    apply difference_row_holds p r z (geoNormal l ns i') i' j' l.forceFactor
      hForce.le hEsc _ (contacts i' _ (contact_mem j'))
    intro k
    simpa [recipeTerms, differenceRow, geoNormal, i', j', Fin.ext_iff, p, projectSparse] using coeff k
  | anchor =>
    have hfloor : inner ℝ (qplane (1,0)) (z (floor0 l)) ≤
        inner ℝ (qplane (1,0)) (z (floor1 l)) := by
      simpa [Complex.mul_re, qplane] using floor
    apply difference_row_holds p r z (qplane (1,0)) (floor1 l) (floor0 l) l.forceFactor
      hForce.le hEsc _ hfloor
    intro k
    simpa [recipeTerms, differenceRow, floor0, floor1, Fin.ext_iff, p, projectSparse] using coeff k
  | escape pose ray es =>
    obtain ⟨point, hp, he⟩ := escape
    let exp := geometricExpansion h
    have hrhs : rowThreshold p r / (l.forceFactor : ℝ) = poseOffset ray := by
      unfold rowThreshold poseOffset
      rw [hEsc, hDen]
      change (exitNum ray : ℝ) * ((l.forceFactor : ℝ) / offsetDenom) /
        (l.forceFactor : ℝ) = (exitNum ray : ℝ) / offsetDenom
      field_simp [ne_of_gt hForce]
    apply escape_row_holds p r z (geoNormal l ns) C contacts
      (fun a : Fin 4 => qplane (pose.direction (wallQ a.val))) point (fun a => rayQ ray a.val)
      exp l.forceFactor hForce (fun a => by
        change (0 : ℝ) ≤ (rayQ ray a.val : ℝ)
        exact_mod_cast rayQ_nonneg ray a) hp _ _
    · intro k
      simpa [recipeTerms, qplane_scale, geoNormal, sumN_eq, Rat.cast_sum,
        smul_smul, mul_assoc, exp, geometricExpansion, p, projectSparse] using coeff k
    · rw [hrhs]
      exact he

theorem checked_recipes_hold {l : Leaf} (accepted : check l = true)
    (rows : List SparseProjectionRow) (projection : checkSparseProjection l rows = true)
    (ns : Array QVec) (recipes : Fin rows.length → RowRecipe)
    (checks : ∀ r, checkRecipe l ns rows[r.val] (recipes r) = true)
    (z : Label l → ℂ) (C : Set ℂ) (contacts : IsContact (geoNormal l ns) z C)
    (contact_mem : ∀ k, z k ∈ C) (floor : (z (floor0 l)).re ≤ (z (floor1 l)).re)
    (escapes : ∀ r, RecipeEscapes (recipes r) C) :
    RowsHold (projectSparse l rows projection) z := by
  intro r
  exact checked_recipe_holds accepted rows projection r ns (recipes r) (checks r)
    z C contacts contact_mem floor (escapes r)

#print axioms checked_recipe_holds
#print axioms checked_recipes_hold

end
end RefinedUpper.Terminal



