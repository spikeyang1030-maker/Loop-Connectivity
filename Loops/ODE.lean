import Loops.Main
import Loops.Solutions
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

open MeasureTheory
open scoped ENNReal
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
namespace PathSpace

namespace Fields.WellPosed
variable [CompleteSpace X] [CompleteSpace W] {D : Fields X W} (H : D.WellPosed)

/-- Concatenation at a fractional time for the normalised IVP.
    This equality is a separate hypothesis at this level. -/
def TimeLaw : Prop := ∀ t > 0, ∀ s > 0, ∀ x a u v,
  H.sol (t+s) 0 (x,timed t s a (u,v)) 1 =
    H.sol ((1-(a:ℝ))*t) 0 (H.sol s 0 (H.sol t 0 (x,u) a,v) 1,0) 1

def evolution (law : H.TimeLaw) : Evolution X W where
  F := fun t x u => H.sol t 0 (x,u) 1
  G := fun t z u => H.sol t 1 (z,u) 0
  trace := fun t x p => H.sol t 0 (x,p.2) p.1
  initial := fun x u => H.zeroTime 0 x u 1
  zero := fun t _ => by rw [H.stationary]; rfl
  undo := fun t _ x u => by rw [H.changeAnchor,H.anchor]
  redo := fun t _ z u => by rw [H.changeAnchor,H.anchor]
  smooth := fun t _ => (ContinuousMap.evalCLM (M := X) ℝ (1:I)).contDiff.comp (H.sol_smooth t 0)
  back := fun t _ => (ContinuousMap.evalCLM (M := X) ℝ (0:I)).contDiff.comp (H.sol_smooth t 1)
  continuous := fun t _ => H.trace_cont t 0
  start := fun t _ x u => H.anchor t 0 x u
  finish := fun _ _ _ _ => rfl
  rest := fun t _ a => by rw [H.stationary]; rfl
  splice := law

theorem five [FiniteDimensional ℝ X] (law : H.TimeLaw) (h : (H.evolution law).STLC)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    let M := (H.evolution law).flow p
    (M.A ↔ M.B) ∧ (M.B ↔ M.C) ∧ (M.C ↔ M.D) ∧ (M.D ↔ M.E) ∧
      (M.E ↔ M.A) ∧ (M.A ↔ M.D) ∧ (M.Joint ↔ M.E) :=
  (H.evolution law).five h p

end Fields.WellPosed
end PathSpace
end Loops
