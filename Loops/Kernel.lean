import Loops.Damping
import Loops.Weight
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

open MeasureTheory
open scoped ENNReal
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
namespace PathSpace

open Real
open scoped NNReal

lemma between {a b x : ℝ} (hx : x ∈ uIoc b a) :
    |x-b| + |x-a| = |a-b| := by
  rcases mem_uIoc.mp hx with h|h
  · rw [abs_of_pos (sub_pos.mpr h.1),abs_of_nonpos (sub_nonpos.mpr h.2),
      abs_of_pos (sub_pos.mpr (h.1.trans_le h.2))]; ring
  · rw [abs_of_nonpos (sub_nonpos.mpr h.2),abs_of_pos (sub_pos.mpr h.1),
      abs_of_neg (sub_neg.mpr (h.1.trans_le h.2))]; ring

lemma within {a b : I} : uIoc (b:ℝ) (a:ℝ) ⊆ Ioc (0:ℝ) 1 :=
  Ioc_subset_Ioc (le_min b.2.1 a.2.1) (max_le b.2.2 a.2.2)

lemma kernel_est {k : ℝ} (hk : 0 ≤ k) (a b : I) (g : ℝ → ℝ)
    (hg : Integrable g clockMeasure) (hn : ∀ x, 0 ≤ g x) (F : ℝ → X) (d : ℝ) (hd : 0 ≤ d)
    (h : ∀ x ∈ uIoc (b:ℝ) (a:ℝ), ‖F x‖ ≤ exp (k*|x-b|) * g x * d) :
    exp (-k * |(a:ℝ)-b|) * ‖∫ x in (b:ℝ)..(a:ℝ), F x‖ ≤
    (∫ x, kernel k a x * g x ∂clockMeasure) * d := by
  let c := exp (-k * |(a:ℝ)-b|)
  let f := fun x => kernel k a x * g x * d
  have hi : Integrable f clockMeasure := (kernel_int hg hk a).mul_const d
  have hμ : (volume : Measure ℝ).restrict (uIoc (b:ℝ) (a:ℝ)) ≤ clockMeasure :=
    Measure.restrict_mono within le_rfl
  have hf : ∀ x, 0 ≤ f x := fun x => mul_nonneg (mul_nonneg (exp_pos _).le (hn _)) hd
  rw [← integral_mul_const]
  refine (mul_le_mul_of_nonneg_left intervalIntegral.norm_integral_le_integral_norm_uIoc
    (exp_pos _).le).trans ?_
  rw [← integral_const_mul]
  refine le_trans ?_ (integral_mono_measure hμ (Eventually.of_forall hf) hi)
  refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
    mul_nonneg (exp_pos _).le (norm_nonneg _)) (hi.mono_measure hμ) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  refine (mul_le_mul_of_nonneg_left (h x hx) (exp_pos _).le).trans ?_
  change c * (exp (k*|x-b|) * g x * d) ≤ f x
  unfold f c kernel
  rw [← mul_assoc,← mul_assoc,← exp_add,← between hx]
  exact le_of_eq (by congr 3; ring)

def mass (T : ℝ) (L : ℝ≥0) (u : Ctrl W 1) (x : ℝ) :=
  |T| * L * ‖((1:ℝ),u x)‖

omit [NormedSpace ℝ W] in
lemma mass_nonneg (T : ℝ) (L : ℝ≥0) (u : Ctrl W 1) (x : ℝ) :
    0 ≤ mass T L u x := by unfold mass; positivity

lemma mass_int (T : ℝ) (L : ℝ≥0) (u : Ctrl W 1) : Integrable (mass T L u) clockMeasure := by
  refine (((memLp_one_iff_integrable.mp (Lp.memLp (drive u))).norm).const_mul (|T| * L)).congr ?_
  filter_upwards [drive_ae u] with x hx
  exact congrArg (fun w => |T| * (L:ℝ) * ‖w‖) hx

namespace Fields
variable (D : Fields X W)

lemma rate_bound {L : ℝ≥0} (h : LipschitzWith L D.A) (T k : ℝ) (b : I)
    (u : Ctrl W 1) (y z : C(I,X)) (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) :
    ‖T • (D.rate (boost k b y) u x - D.rate (boost k b z) u x)‖ ≤
      exp (k * |x-b|) * mass T L u x * ‖y-z‖ := by
  have se : (sample x : ℝ) = x := congrArg Subtype.val
    (projIcc_of_mem zero_le_one (show x ∈ Icc (0:ℝ) 1 from ⟨hx.1.le,hx.2⟩))
  have hd := h.dist_le_mul (boost k b y (sample x)) (boost k b z (sample x))
  rw [dist_eq_norm,dist_eq_norm] at hd
  have hq := hd.trans (mul_le_mul_of_nonneg_left (boost_sub k b y z (sample x)) L.coe_nonneg)
  rw [se] at hq
  rw [norm_smul,Real.norm_eq_abs]
  let R := D.A (boost k b y (sample x)) - D.A (boost k b z (sample x))
  have he : ‖R ((1:ℝ),u x)‖ ≤ _ :=
    (R.le_opNorm ((1:ℝ),u x)).trans (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left he (abs_nonneg T)).trans ?_
  unfold mass
  exact le_of_eq (by ring)

end Fields
end PathSpace
end Loops
