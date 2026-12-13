import Loops.Pack
import Loops.Superposition
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

open MeasureTheory
open scoped ENNReal
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
namespace PathSpace


def sample : ℝ → I := Set.projIcc 0 1 zero_le_one
lemma sample_cont : Continuous sample := continuous_projIcc

def forcing (A : C(I,W →L[ℝ] X)) (u : Ctrl W 1) (x : ℝ) := A (sample x) (u x)

lemma forcing_le (A : C(I,W →L[ℝ] X)) (u : Ctrl W 1) (x : ℝ) :
    ‖forcing A u x‖ ≤ ‖A‖ * ‖u x‖ :=
  ((A (sample x)).le_opNorm (u x)).trans
    (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm _) (norm_nonneg _))

lemma forcing_int (A : C(I,W →L[ℝ] X)) (u : Ctrl W 1) :
    Integrable (forcing A u) clockMeasure := by
  have cont : Continuous (Function.uncurry (fun (L : W →L[ℝ] X) (w : W) => L w)) :=
    continuous_fst.clm_apply continuous_snd
  exact (((memLp_one_iff_integrable.mp (Lp.memLp u)).norm).const_mul ‖A‖).mono'
    (cont.comp_aestronglyMeasurable₂ (A.continuous.comp sample_cont).aestronglyMeasurable
      (Lp.aestronglyMeasurable u)) (Eventually.of_forall (forcing_le A u))

def act (A : C(I,W →L[ℝ] X)) (u : Ctrl W 1) : Ctrl X 1 :=
  (memLp_one_iff_integrable.mpr (forcing_int A u)).toLp _

lemma act_ae (A : C(I,W →L[ℝ] X)) (u : Ctrl W 1) :
    ⇑(act A u) =ᵐ[clockMeasure] forcing A u := MemLp.coeFn_toLp _

lemma act_le (A : C(I,W →L[ℝ] X)) (u : Ctrl W 1) : ‖act A u‖ ≤ ‖A‖ * ‖u‖ := by
  rw [L1.norm_eq_integral_norm,L1.norm_eq_integral_norm,← integral_const_mul]
  apply integral_mono_ae (memLp_one_iff_integrable.mp (Lp.memLp _)).norm
    ((memLp_one_iff_integrable.mp (Lp.memLp _)).norm.const_mul _)
  filter_upwards [act_ae A u] with x hx
  exact (congrArg norm hx).trans_le (forcing_le A u x)

def lin : C(I,W →L[ℝ] X) →ₗ[ℝ] Ctrl W 1 →ₗ[ℝ] Ctrl X 1 where
  toFun A :=
    { toFun := act A
      map_add' := by
        intro u v
        apply Lp.ext
        refine (act_ae A _).trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_add (act A u) (act A v)).symm)
        filter_upwards [Lp.coeFn_add u v,act_ae A u,act_ae A v] with x h1 h2 h3
        simp only [forcing,h1,h2,h3,Pi.add_apply,map_add]
      map_smul' := by
        intro c u
        apply Lp.ext
        refine (act_ae A _).trans (Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul c (act A u)).symm)
        filter_upwards [Lp.coeFn_smul c u,act_ae A u] with x h1 h2
        simp only [forcing,h1,h2,Pi.smul_apply,map_smul] }
  map_add' := by
    intro A B
    apply LinearMap.ext
    intro u
    apply Lp.ext
    exact (act_ae (A+B) u).trans (((act_ae A u).add (act_ae B u)).symm.trans
      (Lp.coeFn_add _ _).symm)
  map_smul' := by
    intro c A
    apply LinearMap.ext
    intro u
    apply Lp.ext
    exact (act_ae (c • A) u).trans (((act_ae A u).const_smul c).symm.trans
      (Lp.coeFn_smul _ _).symm)

def weight : C(I,W →L[ℝ] X) →L[ℝ] Ctrl W 1 →L[ℝ] Ctrl X 1 :=
  LinearMap.mkContinuous₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ)
    (E := C(I,W →L[ℝ] X)) (F := Ctrl W 1) (G := Ctrl X 1)
    (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) lin 1
    (fun A u => by rw [one_mul]; exact act_le A u)

variable [CompleteSpace X]

def unitWidth : Width := ⟨1,zero_lt_one,le_rfl⟩
def primitiveFun (u : Ctrl X 1) : C(I,X) :=
  ⟨fun a => L1.integralCLM (stop (a:ℝ) (pack unitWidth u)),
   L1.integralCLM.continuous.comp (trunc_continuous.comp
    (continuous_subtype_val.prodMk continuous_const))⟩

lemma primitiveFun_le (u : Ctrl X 1) : ‖primitiveFun u‖ ≤ ‖u‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg u)).mpr fun a =>
    (congrArg norm (L1.integral_eq (stop (a:ℝ) (pack unitWidth u))).symm).trans_le
      ((L1.norm_integral_le _).trans ((stop_le _ _).trans (pack_le _ _)))

def primitive : Ctrl X 1 →L[ℝ] C(I,X) :=
  LinearMap.mkContinuous
    { toFun := primitiveFun
      map_add' := by
        intro u v
        apply ContinuousMap.ext
        intro a
        simp only [primitiveFun,ContinuousMap.coe_mk,ContinuousMap.add_apply,map_add]
      map_smul' := by
        intro c u
        apply ContinuousMap.ext
        intro a
        simp only [primitiveFun,ContinuousMap.coe_mk,ContinuousMap.smul_apply,map_smul,
          RingHom.id_apply] }
    1 (fun u => by rw [one_mul]; exact primitiveFun_le u)

lemma primitive_eval (u : Ctrl X 1) (a : I) :
    primitive u a = ∫ x in Iic (a:ℝ), u x ∂clockMeasure := by
  change L1.integralCLM (stop (a:ℝ) (pack unitWidth u)) = _
  rw [← L1.integral_eq,L1.integral_eq_integral,← integral_indicator measurableSet_Iic]
  refine Eq.trans ?_ (integral_indicator (μ := volume) (s := Ioc (0:ℝ) 1)
    (f := (Iic (a:ℝ)).indicator (⇑u)) measurableSet_Ioc)
  apply integral_congr_ae
  refine (freeze_ae _ _).trans ?_
  filter_upwards [pack_ae unitWidth u] with x hx
  simp only [indicator_apply,hx,raw]
  simp only [unitWidth,div_one]
  split_ifs <;> rfl

end PathSpace
end Loops
