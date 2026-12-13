import Loops.Equivalence
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

open MeasureTheory
open scoped ENNReal
variable {W : Type*} [NormedAddCommGroup W]

/-- Normalised time. The spaces below use a.e. equivalence, including
    at the two ends of the interval. -/
def clockMeasure : Measure ℝ := volume.restrict (Ioc 0 1)
instance clockProbability : IsProbabilityMeasure clockMeasure :=
  ⟨by simp [clockMeasure,Real.volume_Ioc]⟩
abbrev Ctrl (W : Type*) [NormedAddCommGroup W] (p : ℝ≥0∞) := Lp W p clockMeasure
abbrev Signal (W : Type*) [NormedAddCommGroup W] := Lp W 1 (volume : Measure ℝ)

variable {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]

section
variable [NormedSpace ℝ W]

def inclusion : Ctrl W p →L[ℝ] Ctrl W 1 :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨u.val,Lp.antitone hp.out u.property⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    1 (by
      intro u
      rw [one_mul,Lp.norm_def,Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.memLp u).2.ne
        (eLpNorm_le_eLpNorm_of_exponent_le hp.out (Lp.memLp u).1))

lemma inclusion_inj : Function.Injective (inclusion (p := p) (W := W)) := by
  intro u v h
  exact Subtype.ext (congrArg (fun x : Ctrl W 1 => x.val) h)

lemma inclusion_eq (u : Ctrl W p) (x : ℝ) : inclusion u x = u x := rfl

lemma inclusion_le (u : Ctrl W p) : ‖inclusion u‖ ≤ ‖u‖ := by
  rw [Lp.norm_def,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp u).2.ne
    (eLpNorm_le_eLpNorm_of_exponent_le hp.out (Lp.memLp u).1)

end
def extend (u : Ctrl W 1) : Signal W :=
  ((memLp_indicator_iff_restrict measurableSet_Ioc).mpr (Lp.memLp u)).toLp _

lemma extend_ae (u : Ctrl W 1) :
    ⇑(extend u) =ᵐ[volume] (Ioc (0:ℝ) 1).indicator (⇑u) := MemLp.coeFn_toLp _

lemma extend_isometry : Isometry (extend (W := W)) := by
  apply Isometry.of_dist_eq
  intro u v
  rw [dist_eq_norm,dist_eq_norm,Lp.norm_def,Lp.norm_def]
  congr 1
  have ae : ⇑(extend u - extend v) =ᵐ[volume] (Ioc (0:ℝ) 1).indicator (⇑(u-v)) := by
    filter_upwards [Lp.coeFn_sub (extend u) (extend v),extend_ae u,extend_ae v,
      (ae_restrict_iff' measurableSet_Ioc).mp (Lp.coeFn_sub u v)] with x h1 h2 h3 h4
    by_cases hx : x ∈ Ioc (0:ℝ) 1
    · simp only [h1,Pi.sub_apply,h2,h3,h4 hx,indicator_apply, hx]; simp
    · simp only [h1,Pi.sub_apply,h2,h3,indicator_apply, hx]; simp
  exact (eLpNorm_congr_ae ae).trans (eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc)

/-- A time translation on the zero-extended L¹ space. -/
def shift (r : ℝ) (u : Signal W) : Signal W :=
  Lp.compMeasurePreserving (fun x => x-r) (measurePreserving_sub_right volume r) u

lemma shift_continuous : Continuous (fun z : ℝ × Signal W => shift z.1 z.2) := by
  let g : C(ℝ × ℝ,ℝ) := ⟨fun z => z.2 - z.1,by fun_prop⟩
  exact continuous_snd.compMeasurePreservingLp (g.curry.continuous.comp continuous_fst)
    (fun z => measurePreserving_sub_right volume z.1) (by simp)

def trunc (a : ℝ) (u : Signal W) : Signal W :=
  ((Lp.memLp u).indicator (measurableSet_Iic (a := a))).toLp _

lemma trunc_ae (a : ℝ) (u : Signal W) :
    ⇑(trunc a u) =ᵐ[volume] (Iic a).indicator (⇑u) := MemLp.coeFn_toLp _

lemma trunc_dist (a : ℝ) (u v : Signal W) : dist (trunc a u) (trunc a v) ≤ dist u v := by
  rw [dist_eq_norm,dist_eq_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (trunc a u) (trunc a v),trunc_ae a u,trunc_ae a v,
    Lp.coeFn_sub u v] with x h1 h2 h3 h4
  by_cases hx : x ∈ Iic a <;> simp only [h1,Pi.sub_apply,h2,h3,h4,indicator_apply, hx] <;> simp

lemma trunc_continuous_fixed (u : Signal W) : Continuous (fun a => trunc a u) := by
  rw [continuous_iff_continuousAt]
  intro a
  let F := fun b x => ‖(Iic b).indicator (⇑u) x - (Iic a).indicator (⇑u) x‖
  have eq (b : ℝ) : dist (trunc b u) (trunc a u) = ∫ x, F b x := by
    rw [dist_eq_norm,L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (trunc b u) (trunc a u),trunc_ae b u,trunc_ae a u]
      with x hx hy hz
    simp only [F,hx,Pi.sub_apply,hy,hz]
  have lim : Tendsto (fun b => ∫ x, F b x) (𝓝 a) (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖u x‖)
    · exact Eventually.of_forall fun b =>
        (((Lp.memLp u).indicator measurableSet_Iic).1.sub
          ((Lp.memLp u).indicator measurableSet_Iic).1).norm
    · refine Eventually.of_forall fun b => Eventually.of_forall fun x => ?_
      by_cases h : x ∈ Iic a <;> by_cases k : x ∈ Iic b <;> simp [F,h,k]
    · exact (memLp_one_iff_integrable.mp (Lp.memLp u)).norm
    · have hn : ∀ᵐ x : ℝ, x ≠ a := by simp [ae_iff]
      filter_upwards [hn] with x hx
      apply tendsto_const_nhds.congr'
      rcases lt_or_gt_of_ne hx with h|h
      · filter_upwards [lt_mem_nhds h] with y hy
        simp [F,mem_Iic,h.le,(show x < y from hy).le]
      · filter_upwards [gt_mem_nhds h] with y hy
        simp [F,mem_Iic,not_le.mpr h,not_le.mpr (show y < x from hy)]
  simp only [integral_zero] at lim
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [eq] using lim)

lemma trunc_continuous : Continuous (fun z : ℝ × Signal W => trunc z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a,u⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  have l : Tendsto (fun z : ℝ × Signal W => dist z.2 u + dist (trunc z.1 u) (trunc a u))
      (𝓝 (a,u)) (𝓝 0) := by
    have c := (continuous_snd (X := ℝ) (Y := Signal W)).dist (continuous_const (y := u))
    simpa using (c.add (((trunc_continuous_fixed u).comp continuous_fst).dist
      (continuous_const (y := trunc a u)))).tendsto (a,u)
  apply squeeze_zero (fun _ => dist_nonneg) _ l
  exact fun z => (dist_triangle _ (trunc z.1 u) _).trans
    (add_le_add_right (trunc_dist z.1 z.2 u) _)

end Loops
