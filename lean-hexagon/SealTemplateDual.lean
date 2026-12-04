import UpperSealShape
import SealTemplateChecks
import MoserWorm.UpperBound.Escape
import Mathlib.Tactic.FinCases

namespace UpperSeal
open MoserWorm MoserWorm.UpperBound Set UpperSealData
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def innerQ (i : Fin 4) : Point := normals[i.val]!
def outerQ (k : Fin 6) : Point := polygonNormals[k.val]!
def limitQ (k : Fin 6) : ℚ := polygonOffsets[k.val]!
def cornerNormal (i : Fin 4) : Plane := ⟨(innerQ i).1,(innerQ i).2⟩
def costs (o : Point) (i : Fin 4) : ℚ := ![0,0,o.1,o.2] i
def offs (t : Fin 31) : Point := if t.val = 30 then (0,0) else templates[t.val]!.offsets
def det (p q : Point) : ℚ := p.1*q.2-p.2*q.1
def wA (k : Fin 6) (i j : Fin 4) : ℚ := det (outerQ k) (innerQ j) / det (innerQ i) (innerQ j)
def wB (k : Fin 6) (i j : Fin 4) : ℚ := det (innerQ i) (outerQ k) / det (innerQ i) (innerQ j)

theorem duals : ∀ (t : Fin 31) (k : Fin 6), ∃ i j : Fin 4,
    0 ≤ wA k i j ∧ 0 ≤ wB k i j ∧
    (outerQ k).1 = wA k i j * (innerQ i).1 + wB k i j * (innerQ j).1 ∧
    (outerQ k).2 = wA k i j * (innerQ i).2 + wB k i j * (innerQ j).2 ∧
    wA k i j * costs (offs t) i + wB k i j * costs (offs t) j ≤ limitQ k := by
  native_decide

end
end UpperSeal
