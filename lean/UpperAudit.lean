import WormUpperBound
import Lean.Util.CollectAxioms
open Lean Elab Command
run_cmd
  let xs ← collectAxioms ``CheckedWorm.worm_upper_bound
  let ys ← collectAxioms ``CheckedWorm.moser_optimalArea_lt
  for x in (xs ++ ys).toList.eraseDups do
    let n := x.toString
    unless n == "propext" || n == "Classical.choice" || n == "Quot.sound" ||
        n.contains "._native.native_decide.ax_" do
      throwError "unrecognized axiom {n}"
    logInfo m!"dependency {n}"
  logInfo m!"audited {xs.size} dependencies for coverage and {ys.size} for the area bound"
