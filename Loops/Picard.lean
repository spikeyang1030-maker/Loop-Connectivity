import Loops.Kernel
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
namespace Fields
variable [CompleteSpace X] (D : Fields X W)

/-- The integral equation, anchored at b, including the terminal value problem. -/
def pic (T : ℝ) (b : I) (p : X × Ctrl W 1) (y : C(I,X)) :=
  constPath p.1 + (D.increment T y p.2 - constPath (D.increment T y p.2 b))

lemma pic_eval (T : ℝ) (a b : I) (p : X × Ctrl W 1) (y : C(I,X)) :
    D.pic T b p y a = p.1 + T • ∫ x in (b:ℝ)..(a:ℝ), D.rate y p.2 x := by
  change p.1 + (D.increment T y p.2 a - D.increment T y p.2 b) = _
  rw [D.interval,D.interval,← smul_sub,intervalIntegral.integral_interval_sub_left
    (D.rate_interval _ _ _) (D.rate_interval _ _ _)]

lemma pic_sub (T : ℝ) (a b : I) (p : X × Ctrl W 1) (y z : C(I,X)) :
    (D.pic T b p y - D.pic T b p z) a =
      ∫ x in (b:ℝ)..(a:ℝ), T • (D.rate y p.2 x - D.rate z p.2 x) := by
  have hi (v : C(I,X)) : IntervalIntegrable (D.rate v p.2) volume (b:ℝ) (a:ℝ) :=
    intervalIntegrable_iff.mpr ((show IntegrableOn (D.rate v p.2) (Ioc 0 1) volume from
      D.rate_int v p.2).mono_set within)
  rw [ContinuousMap.sub_apply,D.pic_eval,D.pic_eval,add_sub_add_left_eq_sub,
    intervalIntegral.integral_smul,intervalIntegral.integral_sub (hi y) (hi z),smul_sub]

lemma pic_smooth (T : ℝ) (b : I) (p : X × Ctrl W 1) : ContDiff ℝ 1 (D.pic T b p) := by
  have h : ContDiff ℝ 1 (fun y : C(I,X) => (y,p.2)) := contDiff_id.prodMk contDiff_const
  have g := (D.increment_smooth T).comp h
  let E : C(I,X) →L[ℝ] X := ContinuousMap.evalCLM ℝ b
  let Z : X →L[ℝ] C(I,X) := constPath
  exact contDiff_const.add (g.sub (Z.contDiff.comp (E.contDiff.comp g)))

theorem weighted {L : ℝ≥0} (h : LipschitzWith L D.A)
    (T : ℝ) (b : I) (p : X × Ctrl W 1) :
    ∃ k : ℝ, LipschitzWith half (boost (-k) b ∘ D.pic T b p ∘ boost k b) := by
  obtain ⟨k,hk,ht⟩ := damping (mass_int T L p.2)
  refine ⟨k,LipschitzWith.of_dist_le_mul ?_⟩
  intro y z
  rw [dist_eq_norm,dist_eq_norm]
  apply (ContinuousMap.norm_le _ (mul_nonneg half.coe_nonneg (norm_nonneg (y-z)))).mpr
  intro a
  change ‖(boost (-k) b (D.pic T b p (boost k b y)) -
    boost (-k) b (D.pic T b p (boost k b z))) a‖ ≤ _
  rw [← map_sub,boost_norm,D.pic_sub]
  exact (kernel_est hk.le a b (mass T L p.2) (mass_int T L p.2) (mass_nonneg T L p.2) _
    ‖y-z‖ (norm_nonneg _) (fun x hx => D.rate_bound h T k b p.2 y z x (within hx))).trans
    (mul_le_mul_of_nonneg_right (ht a).le (norm_nonneg _))

/-- A globally Lipschitz field matrix suffices, for every finite signed
    duration. Neither existence nor linearisation invertibility is assumed. -/
theorem wellPosed {L : ℝ≥0} (h : LipschitzWith L D.A) : D.WellPosed := by
  constructor
  · intro T b p
    obtain ⟨k,hk⟩ := D.weighted h T b p
    have hi := conjBij (X := C(I,X)) (boost (X := X) k b) (boost (X := X) (-k) b)
      (boost_inv (X := X) k b) (boost_inv' (X := X) k b)
      (D.pic T b p) hk
    change ∃! y, y - D.pic T b p y = 0
    exact (Function.bijective_iff_existsUnique _).mp hi 0
  · intro T b p y _
    obtain ⟨k,hk⟩ := D.weighted h T b p
    have hi := conjDerivative (X := C(I,X)) (boost (X := X) k b) (boost (X := X) (-k) b)
      (boost_inv (X := X) k b) (boost_inv' (X := X) k b)
      (D.pic T b p) hk y ((D.pic_smooth T b p).differentiable le_rfl _)
    let g := fun w : C(I,X) => (p,w)
    have dg : HasFDerivAt g (ContinuousLinearMap.inr ℝ (X × Ctrl W 1) C(I,X)) y :=
      (hasFDerivAt_const p y).prodMk (hasFDerivAt_id _)
    have dr := ((D.residual_smooth T b).differentiable le_rfl (g y)).hasFDerivAt
    change Function.Bijective (fderiv ℝ (D.residual T b ∘ g) y) at hi
    rw [(dr.comp y dg).fderiv] at hi
    exact hi

end Fields
end PathSpace
end Loops
