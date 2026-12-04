import UpperSealMain
import Lean.Util.CollectAxioms

open MoserWorm UpperSeal MeasureTheory
open Lean Elab Command

example : IsCompact P4 ∧ Convex ℝ P4 ∧ volume P4 = ENNReal.ofReal p4ExactArea ∧
    ∀ (γ : ℝ → Plane), eVariationOn γ (Set.Icc (0 : ℝ) 1) ≤ 1 → Covers P4 γ :=
  @UpperSeal.worm_upper_bound

example : optimalArea < ENNReal.ofReal (2455 / 10^4 : ℝ) :=
  @UpperSeal.moser_optimalArea_lt

example : optimalArea < ENNReal.ofReal (245499999797797 / 10^15 : ℝ) :=
  @UpperSeal.moser_optimalArea_lt_tight

#check UpperSeal.worm_upper_bound
#check UpperSeal.moser_optimalArea_lt
#check UpperSeal.moser_optimalArea_lt_tight
#print axioms UpperSeal.worm_upper_bound
#print axioms UpperSeal.moser_optimalArea_lt
#print axioms UpperSeal.moser_optimalArea_lt_tight

run_cmd
  let a ← collectAxioms ``UpperSeal.worm_upper_bound
  let b ← collectAxioms ``UpperSeal.moser_optimalArea_lt
  let c ← collectAxioms ``UpperSeal.moser_optimalArea_lt_tight
  for name in (a ++ b ++ c).toList.eraseDups do
    let n := name.toString
    unless ["propext","Classical.choice","Quot.sound"].contains n ||
        n.contains "._native.native_decide.ax_" do
      throwError "unexpected dependency {n}"
    logInfo m!"AXIOM_DEPENDENCY {n}"
  logInfo m!"UPPER_AUDIT_OK coverage={a.size} bound={b.size} tight={c.size}"
