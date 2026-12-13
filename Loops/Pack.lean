import Loops.Blocks
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

open MeasureTheory
open scoped ENNReal
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]

structure Width where
  d : ℝ
  pos : 0 < d
  le : d ≤ 1

def raw (a : Width) (u : Ctrl W p) (x : ℝ) :=
  (Ioc (0:ℝ) 1).indicator (⇑u) (x/a.d)

omit [NormedSpace ℝ W] hp in
lemma raw_mem (a : Width) (u : Ctrl W p) : MemLp (raw a u) p volume ∧
    eLpNorm (raw a u) p volume ≤ eLpNorm (⇑u) p clockMeasure := by
  have h : MemLp ((Ioc (0:ℝ) 1).indicator (⇑u)) p volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioc).mpr (Lp.memLp _)
  have h' := h.mono_measure (shorter a.pos a.le)
  have hm : AEMeasurable (fun x : ℝ => x/a.d) volume := by fun_prop
  refine ⟨(memLp_map_measure_iff h'.1 hm).mp h', ?_⟩
  exact (eLpNorm_map_measure h'.1 hm).symm.trans_le
    ((eLpNorm_mono_measure _ (shorter a.pos a.le)).trans_eq
      (eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioc))

def batch (a : Width) (u : Ctrl W p) : Line W p :=
  (raw_mem a u).1.toLp _

omit [NormedSpace ℝ W] hp in
lemma batch_ae (a : Width) (u : Ctrl W p) :
    ⇑(batch a u) =ᵐ[volume] raw a u := MemLp.coeFn_toLp _

omit [NormedSpace ℝ W] hp in
lemma batch_le (a : Width) (u : Ctrl W p) : ‖batch a u‖ ≤ ‖u‖ := by
  rw [batch,Lp.norm_toLp,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp u).2.ne (raw_mem a u).2

lemma Width.transport (a : Width) {P : ℝ → Prop} (h : ∀ᵐ x ∂clockMeasure, P x) :
    ∀ᵐ x ∂(volume : Measure ℝ), x/a.d ∈ Ioc (0:ℝ) 1 → P (x/a.d) := by
  apply ae_of_ae_map (f := fun x : ℝ => x / a.d) (p := fun y => y ∈ Ioc (0:ℝ) 1 → P y)
    (by fun_prop)
  exact ((ae_restrict_iff' measurableSet_Ioc).mp h).filter_mono (ae_mono (shorter a.pos a.le))

def pack (a : Width) : Ctrl W p →L[ℝ] Line W p :=
  LinearMap.mkContinuous
    { toFun := batch a
      map_add' := by
        intro u v
        apply Lp.ext
        refine (batch_ae a (u+v)).trans (Filter.EventuallyEq.trans ?_
          (Lp.coeFn_add (batch a u) (batch a v)).symm)
        filter_upwards [a.transport (Lp.coeFn_add u v),batch_ae a u,batch_ae a v] with x h1 h2 h3
        simp only [Pi.add_apply,h2,h3,raw]
        by_cases hx : x/a.d ∈ Ioc (0:ℝ) 1
        · simp only [indicator_of_mem hx,h1 hx,Pi.add_apply]
        · simp only [indicator_of_notMem hx,add_zero]
      map_smul' := by
        intro c u
        apply Lp.ext
        refine (batch_ae a (c • u)).trans (Filter.EventuallyEq.trans ?_
          (Lp.coeFn_smul c (batch a u)).symm)
        filter_upwards [a.transport (Lp.coeFn_smul c u),batch_ae a u] with x h1 h2
        simp only [Pi.smul_apply,h2,raw]
        by_cases hx : x/a.d ∈ Ioc (0:ℝ) 1
        · simp only [indicator_of_mem hx,h1 hx,Pi.smul_apply]
        · simp only [indicator_of_notMem hx,smul_zero] }
    1 (by intro u; rw [one_mul]; exact batch_le a u)

lemma pack_ae (a : Width) (u : Ctrl W p) : ⇑(pack a u) =ᵐ[volume] raw a u := batch_ae a u

lemma pack_le (a : Width) (u : Ctrl W p) : ‖pack a u‖ ≤ ‖u‖ := batch_le a u

lemma stop_zero_pack (a : Width) (u : Ctrl W p) : stop 0 (pack a u) = 0 := by
  apply Lp.ext
  refine (freeze_ae 0 (pack a u)).trans (Filter.EventuallyEq.trans ?_
    (Lp.coeFn_zero W p volume).symm)
  filter_upwards [pack_ae a u] with x hx
  by_cases h : x ∈ Iic (0:ℝ)
  · have hn : x/a.d ∉ Ioc (0:ℝ) 1 := fun z => (not_lt.mpr
      (div_nonpos_of_nonpos_of_nonneg h a.pos.le)) z.1
    simp only [indicator_of_mem h,hx,raw,indicator_of_notMem hn,Pi.zero_apply]
  · simp only [indicator_of_notMem h,Pi.zero_apply]

end Loops
