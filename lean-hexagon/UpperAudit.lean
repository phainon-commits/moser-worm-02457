import UpperSealMain
import Lean.Util.CollectAxioms

open MoserWorm UpperSeal MeasureTheory
open Lean Elab Command

example : IsCompact P6 ∧ Convex ℝ P6 ∧ volume P6 = ENNReal.ofReal p6ExactArea ∧
    ∀ (γ : ℝ → Plane), eVariationOn γ (Set.Icc (0 : ℝ) 1) ≤ 1 → Covers P6 γ :=
  @UpperSeal.worm_upper_bound

example : optimalArea < ENNReal.ofReal (245697246103941 / 10^15 : ℝ) :=
  @UpperSeal.moser_optimalArea_lt

#print axioms UpperSeal.worm_upper_bound
#print axioms UpperSeal.moser_optimalArea_lt

run_cmd
  let a ← collectAxioms ``UpperSeal.worm_upper_bound
  let b ← collectAxioms ``UpperSeal.moser_optimalArea_lt
  for name in (a ++ b).toList.eraseDups do
    let n := name.toString
    unless ["propext","Classical.choice","Quot.sound"].contains n ||
        n.contains "._native.native_decide.ax_" do
      throwError "unexpected dependency {n}"
    logInfo m!"AXIOM_DEPENDENCY {n}"
  logInfo m!"UPPER_AUDIT_OK coverage={a.size} bound={b.size}"
