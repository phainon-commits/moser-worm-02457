# A Lean 4 Certified Rational Quadrilateral Cover for Moser's Worm Problem ($\alpha < 0.2457$)

This repository contains the Lean 4.33.1 formal proof, finite certificate data, and draft manuscripts establishing an improved upper bound for **Moser's worm problem** (convex universal covers under full planar isometries, allowing translations, rotations, and reflections):

$$\alpha \le \operatorname{area}(K) = \frac{2765719675474588725652899701444064650465681617309670337234142499118783831245040214043}{11256491523260756879785231855711970077440000000000000000000000000000000000000000000000} \approx 0.24569997407801723683\ldots < 0.245699974078018.$$

This improves upon Ethan Keller's formally verified bound $0.24633\ldots$ ([arXiv:2609.21968](https://arxiv.org/abs/2609.21968)) while reusing the exact problem definitions (`MoserWorm.Common.Defs`) and upstream geometric framework without modification.

## Repository Layout

* `lean/` — Complete self-contained Lean 4.33.1 proof modules (104 modules), 30 terminal certificate blocks (`CheckedBlock00`–`29`, covering 22,518 terminal leaves, 8,715 distinct sparse rows, and 5,946,669 weighted row references), `replay.py`, and `UpperAudit.lean`.
* `paper/` — Draft manuscripts and exact geometric data:
  * `moser-worm-upper-only-arxiv.tex`: Concise English `amsart` LaTeX draft focused solely on the Lean 4 certified upper bound.
  * `moser-worm-arxiv-draft.tex`: Full English `amsart` LaTeX draft including the upper bound and the fifth-worm lower-bound / strict-separation study.
  * `paper-zh.txt` / `moser-worm-zh.pdf`: Chinese manuscript source and compiled PDF.
  * `exact-data.json`: Exact rational vertices, half-planes, and area of $K$.

## Verification & Trust Base

* **Toolchain**: Lean `4.33.1` + Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`.
* **Main Theorems** (`lean/WormUpperBound.lean`):
  * `CheckedWorm.candidate_covers`: Every planar curve $\gamma : [0,1] \to \mathbb{C}$ with `eVariationOn γ (Icc 0 1) ≤ 1` fits inside $K$ via a planar isometry.
  * `CheckedWorm.moser_optimalArea_lt`: `optimalArea < ENNReal.ofReal (245699974078018 / 10^15 : ℝ)`.
* **Clean Cold Build & Kernel Replay**:
  * All 104 modules compile cleanly from scratch (exit code `0`).
  * `leanchecker --verbose WormUpperBound` exits with code `0` (~35 seconds).
* **Axiom Audit** (`lean/UpperAudit.lean`):
  * Zero `sorry`, zero custom axioms.
  * Transitive dependencies: **3 standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) + **41 `native_decide` axioms** (30 terminal leaf blocks + 11 table/routing/normal/recipe checks).

## Quick Reproduction

From the `lean/` directory, given Lean 4.33.1 and a built Mathlib checkout at commit `0df444a360eaa60ab8c11dca51a86af692955474`:

```bash
python -B replay.py --lean <path-to-lean> --mathlib <path-to-mathlib> --jobs 2
```

Then run an independent kernel check on the built environment:

```bash
leanchecker --verbose WormUpperBound
```

## Acknowledgments & License

The shared definitions (`MoserWorm.Common.Defs`, `Area`) and geometric normal-form / boundary-order framework are adapted from Ethan Keller's [`moser-worm-improved-bounds`](https://github.com/ethan-keller/moser-worm-improved-bounds) under the Apache-2.0 license (see `LICENSE`).
