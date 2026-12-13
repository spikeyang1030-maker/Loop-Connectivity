import Loops.Integral
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

open MeasureTheory
open scoped ENNReal
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
namespace PathSpace


def constPath : X →L[ℝ] C(I,X) :=
  LinearMap.mkContinuous
    { toFun := ContinuousMap.const I
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    1 (fun x => by rw [one_mul]; exact
      (ContinuousMap.norm_le (ContinuousMap.const I x) (norm_nonneg x)).mpr (fun _ => le_rfl))

def drive (u : Ctrl W 1) : Ctrl (ℝ × W) 1 :=
  Lp.const 1 clockMeasure (1,0) + (ContinuousLinearMap.inr ℝ ℝ W).compLpL 1 clockMeasure u

lemma drive_smooth : ContDiff ℝ 1 (drive (W := W)) :=
  contDiff_const.add (((ContinuousLinearMap.inr ℝ ℝ W).compLpL 1 clockMeasure).contDiff)

lemma drive_ae (u : Ctrl W 1) :
    ⇑(drive u) =ᵐ[clockMeasure] fun x => ((1:ℝ),u x) := by
  let L := ContinuousLinearMap.inr ℝ ℝ W
  refine (Lp.coeFn_add _ _).trans ?_
  filter_upwards [Lp.coeFn_const 1 clockMeasure ((1:ℝ),(0:W)),
    L.coeFn_compLpL u] with x h1 h2
  change Lp.const 1 clockMeasure ((1:ℝ),(0:W)) x + (L.compLpL 1 clockMeasure u) x = _
  rw [h1,h2]
  change ((1:ℝ),(0:W)) + (0,u x) = _
  simp

/-- A(x)(1,u) is the drift plus the linear combination of controlled fields. -/
structure Fields (X W : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] where
  A : X → (ℝ × W) →L[ℝ] X
  c1 : ContDiff ℝ 1 A
  equilibrium : A 0 (1,0) = 0

namespace Fields
variable [CompleteSpace X] (D : Fields X W)

def along (y : C(I,X)) : C(I,(ℝ × W) →L[ℝ] X) :=
  (⟨D.A,D.c1.continuous⟩ : C(X,(ℝ × W) →L[ℝ] X)).comp y

def increment (T : ℝ) (y : C(I,X)) (u : Ctrl W 1) : C(I,X) :=
  T • primitive (weight (D.along y) (drive u))

lemma increment_eval (T : ℝ) (y : C(I,X)) (u : Ctrl W 1) (a : I) :
    D.increment T y u a = T • ∫ x in Iic (a:ℝ),
      D.A (y (sample x)) (1,u x) ∂clockMeasure := by
  change T • primitive (act (D.along y) (drive u)) a = _
  rw [primitive_eval]
  congr 1
  apply integral_congr_ae
  refine ae_restrict_of_ae ?_
  filter_upwards [act_ae (D.along y) (drive u),drive_ae u] with x h1 h2
  rw [h1,forcing,h2]; rfl

lemma increment_smooth (T : ℝ) :
    ContDiff ℝ 1 (fun q : C(I,X) × Ctrl W 1 => D.increment T q.1 q.2) := by
  have h : ContDiff ℝ 1 D.along := superposition D.A D.c1
  have b : ContDiff ℝ 1 (fun q : C(I,X) × Ctrl W 1 =>
      weight (D.along q.1) (drive q.2)) :=
    (weight.contDiff.comp (h.comp contDiff_fst)).clm_apply (drive_smooth.comp contDiff_snd)
  exact contDiff_const.smul ((primitive (X := X)).contDiff.comp b)

lemma increment_start (T : ℝ) (y : C(I,X)) (u : Ctrl W 1) :
    D.increment T y u 0 = 0 := by
  rw [D.increment_eval]
  have he : clockMeasure.restrict (Iic ((0:I):ℝ)) = 0 := by
    have he' : Iic (0:ℝ) ∩ Ioc 0 1 = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h => (not_lt.mpr h.1) h.2.1
    simp [clockMeasure,Measure.restrict_restrict measurableSet_Iic,he']
  simp only [he,integral_zero_measure,smul_zero]

lemma increment_rest (T : ℝ) : D.increment T 0 0 = 0 := by
  apply ContinuousMap.ext
  intro a
  rw [D.increment_eval]
  have he : (fun x : ℝ => D.A ((0:C(I,X)) (sample x)) (1,(0:Ctrl W 1) x)) =ᵐ[clockMeasure]
      (fun _ => (0:X)) := by
    filter_upwards [Lp.coeFn_zero W 1 clockMeasure] with x h
    rw [h]; exact D.equilibrium
  rw [integral_congr_ae (ae_restrict_of_ae he),integral_zero,smul_zero]
  rfl

/-- Residual of the actual normalised integral equation anchored at b.
    b=0 specifies an initial state, b=1 specifies a final state. -/
def residual (T : ℝ) (b : I) (q : (X × Ctrl W 1) × C(I,X)) : C(I,X) :=
  q.2 - (constPath q.1.1 + (D.increment T q.2 q.1.2 -
    constPath (D.increment T q.2 q.1.2 b)))

set_option maxHeartbeats 600000 in
theorem residual_smooth (T : ℝ) (b : I) : ContDiff ℝ 1 (D.residual T b) := by
  let g : ((X × Ctrl W 1) × C(I,X)) → C(I,X) × Ctrl W 1 := fun q => (q.2,q.1.2)
  have cg : ContDiff ℝ 1 g := contDiff_snd.prodMk contDiff_fst.snd
  have h := (D.increment_smooth T).comp cg
  let Z : X →L[ℝ] C(I,X) := constPath
  let E : C(I,X) →L[ℝ] X := ContinuousMap.evalCLM ℝ b
  have c : ContDiff ℝ 1 (fun q : ((X × Ctrl W 1) × C(I,X)) => q.1.1) := contDiff_fst.fst
  have l : ContDiff ℝ 1 (fun q : ((X × Ctrl W 1) × C(I,X)) => q.2) := contDiff_snd
  exact l.sub ((Z.contDiff.comp c).add (h.sub (Z.contDiff.comp (E.contDiff.comp h))))

end Fields
end PathSpace
end Loops
