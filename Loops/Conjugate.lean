import Loops.Base
import Mathlib.Topology.MetricSpace.Contracting
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

variable {X U V : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

open scoped NNReal
open Function
namespace PathSpace

def half : ℝ≥0 := ⟨1/2,by norm_num⟩

/-- A weighted contraction solves all additive right hand sides. -/
lemma conjBij [CompleteSpace X] (A B : X →L[ℝ] X) (h1 : LeftInverse B A) (h2 : LeftInverse A B)
    (F : X → X) (h : LipschitzWith half (B ∘ F ∘ A)) :
    Bijective (fun x => x - F x) := by
  rw [bijective_iff_existsUnique]
  intro y
  let G := fun z => B (F (A z)) + B y
  have hc : ContractingWith half G := by
    refine ⟨by rw [← NNReal.coe_lt_coe,NNReal.coe_one]; change (1:ℝ)/2 < 1; norm_num,?_⟩
    apply LipschitzWith.of_dist_le_mul
    intro u v
    unfold G
    rw [dist_add_right]
    exact h.dist_le_mul u v
  let z := hc.fixedPoint G
  have he : G z = z := hc.fixedPoint_isFixedPt
  refine ⟨A z,?_,?_⟩
  · apply h2.injective
    rw [map_sub,h1 z]
    exact sub_eq_iff_eq_add'.mpr he.symm
  · intro x hx
    have hx' : G (B x) = B x := by
      change x - F x = y at hx
      unfold G
      rw [h2 x,← map_add,(sub_eq_iff_eq_add'.mp hx).symm]
    exact (h2 x).symm.trans (congrArg A (hc.fixedPoint_unique hx'))

lemma conjDerivative [CompleteSpace X] (A B : X →L[ℝ] X)
    (h1 : LeftInverse B A) (h2 : LeftInverse A B)
    (F : X → X) (h : LipschitzWith half (B ∘ F ∘ A))
    (x : X) (df : DifferentiableAt ℝ F x) :
    Bijective (fderiv ℝ (fun y => y - F y) x) := by
  have dh := (hasFDerivAt_id (𝕜 := ℝ) x).sub df.hasFDerivAt
  change Bijective (fderiv ℝ (id - F) x)
  rw [dh.fderiv]
  apply conjBij A B h1 h2 (fderiv ℝ F x)
  let L := B.comp ((fderiv ℝ F x).comp A)
  have eq : fderiv ℝ (B ∘ F ∘ A) (B x) = L := by
    have d : HasFDerivAt F (fderiv ℝ F x) (A (B x)) := by rw [h2 x]; exact df.hasFDerivAt
    exact (B.hasFDerivAt.comp _ (d.comp _ A.hasFDerivAt)).fderiv
  have bd : ‖L‖ ≤ (half:ℝ) := by rw [← eq]; exact norm_fderiv_le_of_lipschitz ℝ h
  apply LipschitzWith.of_dist_le_mul
  intro u v
  change dist (L u) (L v) ≤ _
  rw [dist_eq_norm,← map_sub,dist_eq_norm]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right bd (norm_nonneg _))

end PathSpace
end Loops
