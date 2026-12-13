import Loops.Steering
import Loops.Contraction
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

variable {X U V : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace Flow
variable (M : Flow X U V)

/-- The important direction uses neither small-control reachability nor moving cuts. -/
theorem D_Joint [FiniteDimensional ℝ X] [CompleteSpace U] (hd : M.D) : M.Joint :=
  M.E_Joint (M.D_E hd)

/-- Five-way equivalence for endpoint flows. No part of the cycle is a
    structure field. In particular regular returns are *derived* from Small. -/
theorem equivalence [FiniteDimensional ℝ X] [CompleteSpace U] (Z : M.Splice)
    (h : M.Small) : (M.A ↔ M.B) ∧ (M.B ↔ M.C) ∧ (M.C ↔ M.D) ∧ (M.D ↔ M.E) ∧
      (M.E ↔ M.A) ∧ (M.A ↔ M.D) ∧ (M.Joint ↔ M.E) := by
  have ab := M.A_B Z
  have bc := M.B_C
  have cd := M.C_D h
  have de := M.D_E
  have ej := M.E_Joint
  have ja := M.Joint_A
  have ea := ja ∘ ej
  have ad := cd ∘ bc ∘ ab
  exact ⟨⟨ab,ea ∘ de ∘ cd ∘ bc⟩,⟨bc,ab ∘ ea ∘ de ∘ cd⟩,⟨cd,bc ∘ ab ∘ ea ∘ de⟩,
    ⟨de,ad ∘ ea⟩,⟨ea,de ∘ ad⟩,⟨ad,ea ∘ de⟩,⟨de ∘ ad ∘ ja,ej⟩⟩

end Flow
end Loops
