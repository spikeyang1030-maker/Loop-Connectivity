import Loops.Restrict
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecialFunctions.Exp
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

def kernel (k a x : ℝ) := exp (-(k * |x-a|))

lemma kernel_le {k : ℝ} (hk : 0 ≤ k) (a x : ℝ) : kernel k a x ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hk (abs_nonneg _)))

lemma kernel_int {g : ℝ → ℝ} (hg : Integrable g clockMeasure)
    {k : ℝ} (hk : 0 ≤ k) (a : ℝ) :
    Integrable (fun x => kernel k a x * g x) clockMeasure := by
  have c : Continuous (kernel k a) := by unfold kernel; fun_prop
  refine hg.norm.mono' (c.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun x => by
    rw [norm_mul,kernel,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (kernel_le hk _ _)

lemma locPremise {g : ℝ → ℝ} (hg : Integrable g clockMeasure) (a : ℝ) :
    ∀ᶠ q : ℝ × ℝ in ((atTop : Filter ℝ) ×ˢ 𝓝 a), (∫ x, kernel q.1 q.2 x * g x ∂clockMeasure) < 1/2 := by
  let l := (atTop : Filter ℝ) ×ˢ 𝓝 a
  have pos : ∀ᶠ q : ℝ × ℝ in l, 0 ≤ q.1 := tendsto_fst.eventually (eventually_ge_atTop _)
  have lim : Tendsto (fun q : ℝ × ℝ => ∫ x, kernel q.1 q.2 x * g x ∂clockMeasure)
      l (𝓝 (∫ _ : ℝ, (0:ℝ) ∂clockMeasure)) := by
    apply tendsto_integral_filter_of_dominated_convergence (l := l) (μ := clockMeasure)
      (F := fun q : ℝ × ℝ => fun x => kernel q.1 q.2 x * g x)
      (f := fun _ => (0:ℝ)) (fun x => ‖g x‖)
    · exact pos.mono fun q h => (kernel_int hg h q.2).aestronglyMeasurable
    · filter_upwards [pos] with q h
      exact Eventually.of_forall fun x => by
        rw [norm_mul,kernel,Real.norm_of_nonneg (exp_pos _).le]
        exact mul_le_of_le_one_left (norm_nonneg _) (kernel_le h _ _)
    · exact hg.norm
    · have hn : ∀ᵐ x ∂clockMeasure, x ≠ a :=
        ae_restrict_of_ae (show ∀ᵐ x : ℝ, x ≠ a by simp [ae_iff])
      filter_upwards [hn] with x hx
      have ht : Tendsto (fun q : ℝ × ℝ => |x-q.2|) l (𝓝 |x-a|) :=
        (tendsto_const_nhds.sub tendsto_snd).abs
      have hf : Tendsto (fun q : ℝ × ℝ => q.1) l atTop := tendsto_fst
      have hk := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (hf.atTop_mul_pos (abs_pos.mpr (sub_ne_zero.mpr hx)) ht)
      simpa only [zero_mul,Function.comp_def,kernel] using hk.mul_const (g x)
  rw [integral_zero] at lim
  exact lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))

lemma uniformK {P : ℝ × ℝ → Prop} (h : ∀ a : ℝ, ∀ᶠ q in (atTop : Filter ℝ) ×ˢ 𝓝 a, P q) :
    ∃ k : ℝ, 0 < k ∧ ∀ a : I, P (k,(a:ℝ)) := by
  let S := {q | P q}
  have hS : S ∈ (atTop : Filter ℝ) ×ˢ 𝓝ˢ (Icc (0:ℝ) 1) :=
    IsCompact.mem_prod_nhdsSet_of_forall (K := Icc (0:ℝ) 1) (s := S) (l := atTop)
      isCompact_Icc (fun a _ => h a)
  obtain ⟨A,hA,B,hB,hab⟩ := Filter.mem_prod_iff.mp hS
  have hb : Icc (0:ℝ) 1 ⊆ B := subset_of_mem_nhdsSet hB
  obtain ⟨k,hk,hk'⟩ := ((show ∀ᶠ k in (atTop : Filter ℝ), k ∈ A from hA).and
    (eventually_gt_atTop 0)).exists
  exact ⟨k,hk',fun a => hab (show (k,(a:ℝ)) ∈ A ×ˢ B from ⟨hk,hb a.2⟩)⟩

/-- The mass of a shrinking exponential kernel is small uniformly in its
    centre, even for unbounded L¹ data. Use dominated convergence in the
    product filter and compactness, without a pointwise bound on g. -/
theorem damping {g : ℝ → ℝ} (hg : Integrable g clockMeasure) :
    ∃ k : ℝ, 0 < k ∧ ∀ a : I, (∫ x, kernel k a x * g x ∂clockMeasure) < 1/2 := by
  exact uniformK (P := fun q => (∫ x, kernel q.1 q.2 x * g x ∂clockMeasure) < 1/2)
    (locPremise hg)

end PathSpace
end Loops
