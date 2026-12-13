import Loops.Controls
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

variable {X U V : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace PathSpace

def pointwise : C(I,X →L[ℝ] U) →ₗ[ℝ] C(I,X) →ₗ[ℝ] C(I,U) where
  toFun A :=
    { toFun := fun y => ⟨fun t => A t (y t),A.continuous.clm_apply y.continuous⟩
      map_add' := by intro y z; ext t; exact map_add (A t) _ _
      map_smul' := by intro c y; ext t; exact map_smul (A t) _ _ }
  map_add' := by intro A B; ext y t; rfl
  map_smul' := by intro c A; ext y t; rfl

def action : C(I,X →L[ℝ] U) →L[ℝ] C(I,X) →L[ℝ] C(I,U) :=
  LinearMap.mkContinuous₂ (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ)
    (E := C(I,X →L[ℝ] U)) (F := C(I,X)) (G := C(I,U))
    (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ) pointwise 1 (by
    intro A y
    rw [one_mul,ContinuousMap.norm_le _ (by positivity)]
    intro t
    exact ((A t).le_opNorm (y t)).trans
      (mul_le_mul (A.norm_coe_le_norm t) (y.norm_coe_le_norm t) (norm_nonneg (y t)) (norm_nonneg A)))

/-- C¹ superposition on continuous paths. The small-o estimate is uniform
    in time: all intermediate paths belong to a single sup-norm ball. -/
theorem superposition (f : X → U) (h : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (ContinuousMap.comp (⟨f,h.continuous⟩ : C(X,U)) : C(I,X) → C(I,U)) := by
  let D : C(X,X →L[ℝ] U) := ⟨_, (contDiff_one_iff_fderiv.mp h).2⟩
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨fun y => (action (X := X) (U := U)) (D.comp y), (action (X := X) (U := U)).continuous.comp D.continuous_postcomp, ?_⟩
  intro y
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε he
  obtain ⟨r,hr,hD⟩ := (Metric.continuousAt_iff (f := fun z : C(I,X) => D.comp z)).mp (D.continuous_postcomp.continuousAt
    (x := y)) ε he
  filter_upwards [ball_mem_nhds (0:C(I,X)) hr] with k hk
  rw [mem_ball,dist_zero_right] at hk
  apply (ContinuousMap.norm_le _ (mul_nonneg he.le (norm_nonneg _))).mpr
  intro t
  let E : C(I,X) →L[ℝ] X := ContinuousMap.evalCLM ℝ t
  have bd (z : C(I,X)) (hz : z ∈ ball y r) :
      ‖fderiv ℝ (f ∘ E) z - (fderiv ℝ f (y t)).comp E‖ ≤ ε := by
    rw [fderiv_comp _ (h.differentiable le_rfl _) E.differentiableAt, E.hasFDerivAt.fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ he.le
    intro v
    have est := (D.comp z - D.comp y).norm_coe_le_norm t
    have hz' := hD hz
    have hz'' : ‖D.comp z - D.comp y‖ < ε :=
      (dist_eq_norm (D.comp z) (D.comp y)).symm.trans_lt hz'
    exact ((D (z t) - D (y t)).le_opNorm (v t)).trans
      (mul_le_mul (est.trans hz''.le) (v.norm_coe_le_norm t) (norm_nonneg _) he.le)
  have h0 := (convex_ball y r).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => (h.differentiable le_rfl (E z)).comp z E.differentiableAt)
    bd (mem_ball_self hr) (show y+k ∈ ball y r by simpa [mem_ball,dist_eq_norm] using hk)
  rw [add_sub_cancel_left] at h0
  exact h0

end PathSpace
end Loops
