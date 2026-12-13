import Loops.ODE
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

open MeasureTheory
open scoped ENNReal
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
namespace PathSpace

structure Slot where
  a : ℝ
  d : ℝ
  start : 0 ≤ a
  len : 0 ≤ d
  finish : a + d ≤ 1

namespace Slot
def run (S : Slot) (x : ℝ) := S.a + S.d*x
def atTime (S : Slot) (x : I) : I :=
  ⟨S.run x,add_nonneg S.start (mul_nonneg S.len x.2.1),
    (add_le_add_left (mul_le_of_le_one_right S.len x.2.2) _).trans S.finish⟩

lemma cont (S : Slot) : Continuous S.atTime := by
  unfold atTime run
  fun_prop

lemma start_eq (S : Slot) : (S.atTime 0 : ℝ) = S.a := by simp [atTime,run]
lemma end_eq (S : Slot) : (S.atTime 1 : ℝ) = S.a + S.d := by simp [atTime,run]

lemma into (S : Slot) (hd : 0 < S.d) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 1) :
    S.run x ∈ Ioc (0:ℝ) 1 :=
  ⟨add_pos_of_nonneg_of_pos S.start (mul_pos hd hx.1),
    (add_le_add_left (mul_le_of_le_one_right S.len hx.2) _).trans S.finish⟩

lemma transfer (S : Slot) (hd : 0 < S.d) {P : ℝ → Prop}
    (h : ∀ᵐ x ∂clockMeasure, P x) : ∀ᵐ x ∂clockMeasure, P (S.run x) := by
  have h1 := (measurePreserving_add_left (volume : Measure ℝ) S.a).quasiMeasurePreserving.ae
    ((ae_restrict_iff' measurableSet_Ioc).mp h)
  have h2 : Measure.QuasiMeasurePreserving (fun x : ℝ => S.d*x) volume volume := by
    refine ⟨by fun_prop,?_⟩
    rw [Real.map_volume_mul_left hd.ne']
    intro s hs
    rw [Measure.smul_apply,smul_eq_mul,hs,mul_zero]
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  filter_upwards [h2.ae h1] with x hx hy using hx (S.into hd hy)

omit [NormedSpace ℝ W] in
lemma prefixControl {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (u : Ctrl W 1) :
    ∃ v : Ctrl W 1, ∀ᵐ x ∂clockMeasure, v x = u (a*x) := by
  have h : MemLp ((Ioc (0:ℝ) 1).indicator (⇑u)) 1 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioc).mpr (Lp.memLp _)
  have h' : MemLp ((Ioc (0:ℝ) 1).indicator (⇑u)) 1 (Measure.map (fun x => a*x) volume) := by
    rw [Real.map_volume_mul_left ha.ne']
    exact h.smul_measure ENNReal.ofReal_ne_top
  have hv := ((memLp_map_measure_iff h'.1 (by fun_prop)).mp h').mono_measure
    (show clockMeasure ≤ volume from Measure.restrict_le_self)
  refine ⟨hv.toLp _, ?_⟩
  filter_upwards [hv.coeFn_toLp,ae_restrict_mem (μ := volume) (measurableSet_Ioc
    (a := (0:ℝ)) (b := 1))] with x hx hy
  exact hx.trans (indicator_of_mem (show a*x ∈ Ioc (0:ℝ) 1 from
    ⟨mul_pos ha hy.1,(mul_le_of_le_one_right ha.le hy.2).trans ha'⟩) _)

end Slot

namespace Fields
variable [CompleteSpace X] (D : Fields X W)
def rate (y : C(I,X)) (u : Ctrl W 1) (x : ℝ) := D.A (y (sample x)) (1,u x)

omit [CompleteSpace X] in
lemma rate_int (y : C(I,X)) (u : Ctrl W 1) : Integrable (D.rate y u) clockMeasure := by
  apply (forcing_int (D.along y) (drive u)).congr
  filter_upwards [drive_ae u] with x h
  simp only [forcing,h,rate]; rfl

omit [CompleteSpace X] in
lemma rate_interval (y : C(I,X)) (u : Ctrl W 1) (a : I) :
    IntervalIntegrable (D.rate y u) volume 0 a :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le a.2.1).mpr
    ((show IntegrableOn (D.rate y u) (Ioc 0 1) volume from D.rate_int y u).mono_set
      (Ioc_subset_Ioc_right a.2.2))

lemma interval (T : ℝ) (y : C(I,X)) (u : Ctrl W 1) (a : I) :
    D.increment T y u a = T • ∫ x in (0:ℝ)..(a:ℝ), D.rate y u x := by
  have eq : clockMeasure.restrict (Iic (a:ℝ)) = volume.restrict (Ioc 0 (a:ℝ)) := by
    unfold clockMeasure
    rw [Measure.restrict_restrict measurableSet_Iic]
    congr 1
    ext x
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans a.2.2⟩⟩
  rw [D.increment_eval,intervalIntegral.integral_of_le a.2.1,eq]
  rfl

end Fields
end PathSpace
end Loops
