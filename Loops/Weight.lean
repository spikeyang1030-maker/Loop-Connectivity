import Loops.Conjugate
import Loops.Controls
import Mathlib.Analysis.SpecialFunctions.Exp
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace PathSpace
open Real

def factor (k b : ℝ) : C(I,ℝ) := ⟨fun t => exp (k * |(t:ℝ)-b|), by fun_prop⟩

def boost (k b : ℝ) : C(I,X) →L[ℝ] C(I,X) :=
  LinearMap.mkContinuous
    { toFun := fun y => factor k b • y
      map_add' := by intro y z; exact smul_add _ _ _
      map_smul' := by intro c y; apply ContinuousMap.ext; intro a; exact smul_comm (factor k b a) c (y a) }
    ‖factor k b‖ (fun y => (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg (factor k b)) (norm_nonneg y))).mpr
      (fun t => (norm_smul (factor k b t) (y t)).trans_le (mul_le_mul
        ((factor k b).norm_coe_le_norm t) (y.norm_coe_le_norm t) (norm_nonneg _) (norm_nonneg (factor k b)))))

lemma boost_eval (k b : ℝ) (y : C(I,X)) (a : I) :
    boost k b y a = exp (k * |(a:ℝ)-b|) • y a := rfl

lemma boost_inv (k b : ℝ) (y : C(I,X)) : boost (-k) b (boost k b y) = y := by
  apply ContinuousMap.ext
  intro a
  rw [boost_eval,boost_eval,smul_smul,← exp_add,neg_mul,neg_add_cancel,exp_zero,one_smul]

lemma boost_inv' (k b : ℝ) (y : C(I,X)) : boost k b (boost (-k) b y) = y := by
  simpa using boost_inv (-k) b y

lemma boost_norm (k b : ℝ) (y : C(I,X)) (a : I) :
    ‖boost k b y a‖ = exp (k * |(a:ℝ)-b|) * ‖y a‖ := by
  rw [boost_eval,norm_smul,Real.norm_of_nonneg (exp_pos _).le]

lemma boost_sub (k b : ℝ) (y z : C(I,X)) (a : I) :
    ‖boost k b y a - boost k b z a‖ ≤ exp (k * |(a:ℝ)-b|) * ‖y-z‖ := by
  rw [← ContinuousMap.sub_apply,← map_sub,boost_norm]
  exact mul_le_mul_of_nonneg_left ((y-z).norm_coe_le_norm a) (exp_pos _).le

end PathSpace
end Loops
