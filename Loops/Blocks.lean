import Loops.Controls
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

open MeasureTheory
open scoped ENNReal
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
abbrev Line (W : Type*) [NormedAddCommGroup W] (p : ℝ≥0∞) := Lp W p (volume : Measure ℝ)

def clip : Line W p →L[ℝ] Ctrl W p :=
  LinearMap.mkContinuous
    { toFun := fun u => ((Lp.memLp u).mono_measure
        (show clockMeasure ≤ volume from Measure.restrict_le_self)).toLp _
      map_add' := by
        intro u v
        apply Lp.ext
        exact ((MemLp.coeFn_toLp _).trans (ae_restrict_of_ae (Lp.coeFn_add u v))).trans
          (((MemLp.coeFn_toLp _).add (MemLp.coeFn_toLp _)).symm.trans (Lp.coeFn_add _ _).symm)
      map_smul' := by
        intro c u
        apply Lp.ext
        exact ((MemLp.coeFn_toLp _).trans (ae_restrict_of_ae (Lp.coeFn_smul c u))).trans
          (((MemLp.coeFn_toLp _).const_smul c).symm.trans (Lp.coeFn_smul _ _).symm) }
    1 (by
      intro u
      rw [one_mul]
      exact (show ‖((Lp.memLp u).mono_measure (show clockMeasure ≤ volume from
        Measure.restrict_le_self)).toLp _‖ ≤ ‖u‖ by
          rw [Lp.norm_toLp,Lp.norm_def]
          exact ENNReal.toReal_mono (Lp.memLp u).2.ne (eLpNorm_mono_measure _ Measure.restrict_le_self)))

lemma clip_le (u : Line W p) : ‖clip u‖ ≤ ‖u‖ := by
  change ‖((Lp.memLp u).mono_measure (show clockMeasure ≤ volume from
    Measure.restrict_le_self)).toLp _‖ ≤ ‖u‖
  rw [Lp.norm_toLp,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp u).2.ne (eLpNorm_mono_measure _ Measure.restrict_le_self)

def freeze (a : ℝ) (u : Line W p) : Line W p :=
  ((Lp.memLp u).indicator (measurableSet_Iic (a := a))).toLp _

omit [NormedSpace ℝ W] [Fact (1 ≤ p)] in
lemma freeze_ae (a : ℝ) (u : Line W p) :
    ⇑(freeze a u) =ᵐ[volume] (Iic a).indicator (⇑u) := MemLp.coeFn_toLp _

omit [NormedSpace ℝ W] hp in
lemma freeze_le (a : ℝ) (u : Line W p) : ‖freeze a u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [freeze_ae a u] with x hx
  exact (congrArg norm hx).trans_le (norm_indicator_le_norm_self _ _)

def stop (a : ℝ) : Line W p →L[ℝ] Line W p :=
  LinearMap.mkContinuous
    { toFun := freeze a
      map_add' := by
        intro u v
        apply Lp.ext
        refine (freeze_ae a (u+v)).trans (Filter.EventuallyEq.trans ?_
          (Lp.coeFn_add (freeze a u) (freeze a v)).symm)
        filter_upwards [Lp.coeFn_add u v,freeze_ae a u,freeze_ae a v] with x h1 h2 h3
        by_cases hx : x ∈ Iic a <;> simp only [h1,h2,h3,Pi.add_apply,indicator_apply,hx] <;> simp
      map_smul' := by
        intro c u
        apply Lp.ext
        refine (freeze_ae a (c • u)).trans (Filter.EventuallyEq.trans ?_
          (Lp.coeFn_smul c (freeze a u)).symm)
        filter_upwards [Lp.coeFn_smul c u,freeze_ae a u] with x h1 h2
        by_cases hx : x ∈ Iic a <;> simp only [h1,h2,Pi.smul_apply,indicator_apply,hx] <;> simp }
    1 (by intro u; rw [one_mul]; exact freeze_le a u)

lemma stop_le (a : ℝ) (u : Line W p) : ‖stop a u‖ ≤ ‖u‖ := freeze_le a u

def move (a : ℝ) : Line W p →L[ℝ] Line W p :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun x => x-a) (measurePreserving_sub_right volume a)).toContinuousLinearMap

lemma move_norm (a : ℝ) (u : Line W p) : ‖move a u‖ = ‖u‖ :=
  Lp.norm_compMeasurePreserving _ _

/-- Push volume forward by x ↦ x/a, with 0 < a ≤ 1. -/
lemma shorter {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    Measure.map (fun x : ℝ => x/a) volume ≤ volume := by
  simp only [div_eq_mul_inv]
  rw [Real.map_volume_mul_right (inv_ne_zero ha.ne'),inv_inv,abs_of_pos ha]
  exact Measure.le_iff.mpr fun s _ => by
    rw [Measure.smul_apply,smul_eq_mul]
    exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.mpr ha')

end Loops
