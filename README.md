# Rational quadrilateral universal cover

The rational quadrilateral `UpperSeal.P4` covers every planar path of total variation at most one, allowing rotations and reflections. Its exact area is approximately `0.24549999979779603214`, giving the strict bound `optimalArea < 245499999797797 / 10^15`. The result is independent of the five-worm hypothesis H.

The [main theorem and upper bounds](lean-quad/UpperSealMain.lean), [axiom audit](lean-quad/UpperAudit.lean), and [exact geometry](paper/exact-quad-24550.json) bind the proof and numerical data. The shorter bound is stated by `UpperSeal.moser_optimalArea_lt_tight`; `UpperSeal.moser_optimalArea_lt` gives the simpler bound below `0.2455`.

With Lean 4.33.1 and the pinned Mathlib cache installed, run:

```sh
python3 -B lean-quad/replay.py --check-inputs
python3 -B lean-quad/replay.py --lean "$(command -v lean)" --mathlib /path/to/mathlib4 --work-parent /path/to/build --jobs 2
```

The replay rebuilds project modules from a fresh directory and calls `leanchecker` on each. Its audit reports the standard Lean axioms and `native_decide` axioms; the finite checks behind the latter rely on Lean native evaluation. The [Ubuntu 24.04 workflow](.github/workflows/verify-quad.yml) gives a second reproducibility route.

---

# Lean-verified upper bounds for Moser's worm problem

A compact convex rational hexagon covers every planar curve of variation at
most one, by a planar isometry that may include reflection. The formal upper
bound for the least area of a convex universal cover is

$$\alpha < 0.245697246103941.$$

The hexagon has area approximately `0.24569724610394088847`. Its exact rational area,
six rational vertices, and six half-planes are recorded in
[`paper/exact-hexagon.json`](paper/exact-hexagon.json).

## Hexagon proof and replay

- [`UpperSeal.worm_upper_bound`](lean-hexagon/UpperSealMain.lean) states compactness,
  convexity, exact Lebesgue area, and coverage together.
- [`UpperSeal.moser_optimalArea_lt`](lean-hexagon/UpperSealMain.lean) states the
  strict upper bound using the upstream `optimalArea` definition.
- [`UpperAudit.lean`](lean-hexagon/UpperAudit.lean) specifies the axiom audit.
  The source manifest and audit are part of the replay.

The replay requires Lean `4.33.1` (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib at commit
`0df444a360eaa60ab8c11dca51a86af692955474`. From the repository root, with Lean on the path and the pinned
Mathlib checkout's import cache available:

```sh
python3 -B lean-hexagon/replay.py --check-inputs
python3 -B lean-hexagon/replay.py --lean "$(command -v lean)" \
  --mathlib /path/to/mathlib4 --work-parent /path/to/replay-work --jobs 1
```

The second command compiles from a fresh work directory, runs the axiom audit,
and independently replays all 74 project modules with the matching `leanchecker`. The
[hexagon workflow](.github/workflows/verify-hexagon.yml) shows how to fetch the
pinned cache for the imported Mathlib modules.

## Trust base

The development audit recorded the standard Lean axioms `propext`,
`Classical.choice`, and `Quot.sound` for both theorems, plus 24
`native_decide` entries for `worm_upper_bound` and 25 for
`moser_optimalArea_lt`. The native entries cover finite certificate
and exact arithmetic checks, including routing, geometric templates, and
terminal data. Their results rely on Lean's native evaluation. The geometric
arguments, the transfer from the certificate to curve coverage, and the
connection to `optimalArea` are Lean proofs. Replay prints the actual
dependencies of both main theorems.

## Earlier quadrilateral proof and manuscripts

[`lean/`](lean/) retains the earlier quadrilateral proof, with
`optimalArea < 0.245699974078018`; its independent replay remains available.
[`paper/`](paper/) retains the earlier quadrilateral manuscripts, Chinese PDF,
and [quadrilateral exact data](paper/exact-data.json). The historical manuscripts
describe the quadrilateral result and its related research. The hexagon theorem
and its exact geometry are available separately in the paths above.

## Credits

The common definitions and geometric framework build on Ethan Keller's
[moser-worm-improved-bounds](https://github.com/ethan-keller/moser-worm-improved-bounds).
