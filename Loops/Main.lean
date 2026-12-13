import Loops.Evolution
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

open MeasureTheory
open scoped ENNReal
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace Evolution

omit [NormedSpace ℝ W] in
def lower (p : ℝ≥0∞) (u : Ctrl W ∞) : Ctrl W p :=
  ⟨u.val,Lp.antitone le_top u.property⟩

omit [NormedSpace ℝ W] in
lemma lower_le (p : ℝ≥0∞) (u : Ctrl W ∞) : ‖lower p u‖ ≤ ‖u‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp u).2.ne
    (eLpNorm_le_eLpNorm_of_exponent_le le_top (Lp.memLp u).1)

lemma lower_eq (u : Ctrl W ∞) : inclusion (lower p u) = inclusion u := rfl

variable (N : Evolution X W)

theorem small (h : N.STLC) (p : ℝ≥0∞) [Fact (1 ≤ p)] : (N.flow p).Small := by
  intro t ht e he
  let a := min t e / 2
  have ha : 0 < a := half_pos (lt_min ht he)
  have ha' : a < min t e := half_lt_self (lt_min ht he)
  let b := t-a
  have hb : 0 < b := sub_pos.mpr (lt_min_iff.mp ha').1
  have ae := (lt_min_iff.mp ha').2
  obtain ⟨δ,hδ,H⟩ := h a ha
  have eu : ∀ᶠ x : X in 𝓝 0, ‖x‖ < δ :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)
  have h0 : ‖(0:X)‖ < δ := by simpa using hδ
  constructor
  · filter_upwards [eu] with z hz
    obtain ⟨u,hu,hf⟩ := H 0 z h0 hz
    refine ⟨timed b a 1 (0,lower p u), (timed_bound _ _ _ _ _).trans_lt ?_,?_⟩
    · rw [norm_zero,zero_add]
      exact (lower_le p u).trans_lt (hu.trans_lt ae)
    · change N.F t 0 (inclusion (timed b a 1 (0,lower p u))) = z
      rw [show t = b+a from (sub_add_cancel t a).symm,timed_observed,map_zero,
        N.full hb ha,N.zero b hb.le,lower_eq,hf]
  · filter_upwards [eu] with x hx
    obtain ⟨u,hu,hf⟩ := H x 0 hx h0
    refine ⟨timed a b 1 (lower p u,0), (timed_bound _ _ _ _ _).trans_lt ?_,?_⟩
    · rw [norm_zero,add_zero]
      exact (lower_le p u).trans_lt (hu.trans_lt ae)
    · change N.F t x (inclusion (timed a b 1 (lower p u,0))) = 0
      rw [show t = a+b from (add_sub_cancel a t).symm,timed_observed,map_zero,
        N.full ha hb,lower_eq,hf,N.zero b hb.le]

variable [FiniteDimensional ℝ X] [CompleteSpace W]

/-- The five assertions for a C¹ endpoint evolution on L¹. This includes
    p=∞ and p=1. The control bounds are in Lᵖ and the loop topology is L¹. -/
theorem five (h : N.STLC) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    let M := N.flow p
    (M.A ↔ M.B) ∧ (M.B ↔ M.C) ∧ (M.C ↔ M.D) ∧ (M.D ↔ M.E) ∧
      (M.E ↔ M.A) ∧ (M.A ↔ M.D) ∧ (M.Joint ↔ M.E) :=
  (N.flow p).equivalence (N.cuts p) (N.small h p)

theorem infinity (h : N.STLC) : (N.flow ∞).A ↔ (N.flow ∞).D :=
  (N.five h ∞).2.2.2.2.2.1

theorem one (h : N.STLC) : (N.flow 1).A ↔ (N.flow 1).D :=
  (N.five h 1).2.2.2.2.2.1

end Evolution
end Loops
