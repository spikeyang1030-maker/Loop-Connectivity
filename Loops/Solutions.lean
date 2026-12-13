import Loops.Residual
import Loops.Implicit
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

open MeasureTheory
open scoped ENNReal
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
namespace PathSpace

namespace Fields
variable [CompleteSpace X] (D : Fields X W)

/-- The analytic hypotheses left at the integral equation level.
    The anchor can be either endpoint or any intermediate time. -/
structure WellPosed : Prop where
  unique : ∀ T b p, ∃! y : C(I,X), D.residual T b (p,y) = 0
  variational : ∀ T b p y, D.residual T b (p,y) = 0 →
    Function.Bijective (fun w : C(I,X) => fderiv ℝ (D.residual T b) (p,y) (0,w))

variable {D}
namespace WellPosed
variable (H : D.WellPosed)

def sol (T : ℝ) (b : I) (p : X × Ctrl W 1) : C(I,X) := (H.unique T b p).choose

lemma solves (T : ℝ) (b : I) (p : X × Ctrl W 1) :
    D.residual T b (p,H.sol T b p) = 0 := (H.unique T b p).choose_spec.1

lemma single {T : ℝ} {b : I} {p : X × Ctrl W 1} {y : C(I,X)}
    (hy : D.residual T b (p,y) = 0) : y = H.sol T b p :=
  (H.unique T b p).choose_spec.2 y hy

theorem sol_smooth [CompleteSpace W] (T : ℝ) (b : I) : ContDiff ℝ 1 (H.sol T b) := by
  apply solution_smooth (D.residual T b) (D.residual_smooth T b) _ (H.solves T b)
    (fun _ _ h => H.single h)
  intro p
  let R := fderiv ℝ (D.residual T b) (p,H.sol T b p)
  let L := R.comp (ContinuousLinearMap.inr ℝ (X × Ctrl W 1) C(I,X))
  have h : Function.Bijective L := H.variational T b p _ (H.solves T b p)
  let E := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h.1)
    (LinearMap.range_eq_top.mpr h.2)
  exact ⟨E.symm.toContinuousLinearMap,fun w => E.apply_symm_apply w⟩

lemma formula (T : ℝ) (b : I) (x : X) (u : Ctrl W 1) (a : I) :
    H.sol T b (x,u) a =
      x + (D.increment T (H.sol T b (x,u)) u a - D.increment T (H.sol T b (x,u)) u b) := by
  have eq := sub_eq_zero.mp (H.solves T b (x,u))
  exact congrArg (fun y : C(I,X) => y a) eq

lemma anchor (T : ℝ) (b : I) (x : X) (u : Ctrl W 1) : H.sol T b (x,u) b = x := by
  rw [H.formula T b x u b,sub_self,add_zero]

lemma changeAnchor (T : ℝ) (b : I) (x : X) (u : Ctrl W 1) (a : I) :
    H.sol T a (H.sol T b (x,u) a,u) = H.sol T b (x,u) := by
  symm
  apply H.single
  apply sub_eq_zero.mpr
  apply ContinuousMap.ext
  intro c
  let y := H.sol T b (x,u)
  change y c = y a + (D.increment T y u c - D.increment T y u a)
  have hv (r : I) : y r = x + (D.increment T y u r - D.increment T y u b) :=
    H.formula T b x u r
  rw [hv c,hv a,add_assoc,add_comm (_ - _) (_ - _),sub_add_sub_cancel]

lemma stationary (T : ℝ) (b : I) : H.sol T b (0,0) = 0 := by
  symm
  apply H.single
  simp [residual,increment_rest]

lemma zeroTime (b : I) (x : X) (u : Ctrl W 1) (a : I) : H.sol 0 b (x,u) a = x := by
  rw [H.formula]
  simp [increment]

lemma trace_cont [CompleteSpace W] (T : ℝ) (x : X) :
    Continuous (fun p : I × Ctrl W 1 => H.sol T 0 (x,p.2) p.1) :=
  ((H.sol_smooth T 0).continuous.comp (continuous_const.prodMk continuous_snd)).eval continuous_fst

end WellPosed
end Fields
end PathSpace
end Loops
