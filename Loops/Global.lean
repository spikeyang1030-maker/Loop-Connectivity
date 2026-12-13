import Loops.Splicing
import Loops.Picard
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

open MeasureTheory
open scoped ENNReal
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
namespace PathSpace

open scoped NNReal

namespace Fields
variable [CompleteSpace X] [CompleteSpace W] (D : Fields X W)

def model {L : ℝ≥0} (h : LipschitzWith L D.A) : Evolution X W :=
  (D.wellPosed h).system

/-- For autonomous control-affine C¹ systems with globally Lipschitz field
    matrix and f₀(0)=0. All well-posedness, variational and concatenation
    results used here have been proved in the preceding files. -/
theorem globalFive [FiniteDimensional ℝ X] {L : ℝ≥0} (h : LipschitzWith L D.A)
    (stlc : (D.model h).STLC) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    let M := (D.model h).flow p
    (M.A ↔ M.B) ∧ (M.B ↔ M.C) ∧ (M.C ↔ M.D) ∧ (M.D ↔ M.E) ∧
      (M.E ↔ M.A) ∧ (M.A ↔ M.D) ∧ (M.Joint ↔ M.E) :=
  (D.model h).five stlc p

end Fields
end PathSpace
end Loops
