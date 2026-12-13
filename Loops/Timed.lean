import Loops.Pack
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

open MeasureTheory
open scoped ENNReal
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]

/-- The value for invalid durations is immaterial. -/
def width (t s : ℝ) : Width :=
  if h : 0 < t ∧ 0 < s then
    ⟨t/(t+s),div_pos h.1 (add_pos h.1 h.2),
      (div_le_one (add_pos h.1 h.2)).mpr (le_add_of_nonneg_right h.2.le)⟩
  else ⟨1,zero_lt_one,le_rfl⟩

lemma width_spec {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    (width t s).d = t/(t+s) := by simp [width,ht,hs]

/-- The first input occupies the initial fraction α of its own slot, the second
    starts immediately afterwards and is followed by zeroes. -/
def timed (t s : ℝ) (α : I) : Ctrl W p × Ctrl W p →L[ℝ] Ctrl W p :=
  let r := (α:ℝ)*(width t s).d
  clip.comp (((stop r).comp (pack (width t s))).comp (ContinuousLinearMap.fst ℝ _ _) +
    ((move r).comp (pack (width s t))).comp (ContinuousLinearMap.snd ℝ _ _))

lemma timed_eval (t s : ℝ) (α : I) (u v : Ctrl W p) :
    timed t s α (u,v) = clip (stop ((α:ℝ)*(width t s).d) (pack (width t s) u) +
        move ((α:ℝ)*(width t s).d) (pack (width s t) v)) := rfl

lemma timed_bound (t s : ℝ) (α : I) (u v : Ctrl W p) :
    ‖timed t s α (u,v)‖ ≤ ‖u‖ + ‖v‖ := by
  rw [timed_eval]
  refine (clip_le _).trans ((norm_add_le _ _).trans (add_le_add
    ((stop_le _ _).trans (pack_le _ _)) ?_))
  rw [move_norm]
  exact pack_le _ _

lemma timed_start (t s : ℝ) (u : Ctrl W p) : timed t s 0 (u,0) = 0 := by
  simp [timed_eval,stop_zero_pack]

lemma clip_ae (u : Line W p) : ⇑(clip u) =ᵐ[clockMeasure] ⇑u := MemLp.coeFn_toLp ((Lp.memLp u).mono_measure (show clockMeasure ≤ volume from Measure.restrict_le_self))

lemma timed_ae (t s : ℝ) (α : I) (u v : Ctrl W p) :
    ⇑(timed t s α (u,v)) =ᵐ[clockMeasure]
      fun x => (Iic ((α:ℝ)*(width t s).d)).indicator (raw (width t s) u) x +
        raw (width s t) v (x-(α:ℝ)*(width t s).d) := by
  rw [timed_eval]
  refine (clip_ae _).trans (ae_restrict_of_ae ((Lp.coeFn_add _ _).trans ?_))
  let r := (α:ℝ)*(width t s).d
  have left : ⇑(stop r (pack (width t s) u)) =ᵐ[volume]
      (Iic r).indicator (raw (width t s) u) := by
    refine (freeze_ae r _).trans ?_
    filter_upwards [pack_ae (width t s) u] with x hx
    simp only [indicator_apply,hx]
  have right : ⇑(move r (pack (width s t) v)) =ᵐ[volume]
      fun x => raw (width s t) v (x-r) := by
    have mp := measurePreserving_sub_right (volume : Measure ℝ) r
    exact (Lp.coeFn_compMeasurePreserving _ mp).trans
      (mp.quasiMeasurePreserving.ae (pack_ae (width s t) v))
  exact left.add right

lemma timed_observed (t s : ℝ) (α : I) (u v : Ctrl W p) :
    inclusion (timed t s α (u,v)) = timed t s α (inclusion u,inclusion v) := by
  apply Lp.ext
  exact (timed_ae t s α u v).trans (timed_ae t s α (inclusion u) (inclusion v)).symm

lemma timed_continuous (t s : ℝ) :
    Continuous (fun y : (I × Ctrl W 1) × Ctrl W 1 => timed t s y.1.1 (y.1.2,y.2)) := by
  let r := fun y : (I × Ctrl W 1) × Ctrl W 1 => (y.1.1 : ℝ)*(width t s).d
  have cr : Continuous r := by unfold r; fun_prop
  have ca := ((pack (W := W) (p := 1) (width t s)).continuous.comp
    ((continuous_fst (X := I × Ctrl W 1) (Y := Ctrl W 1)).snd))
  have cb := ((pack (W := W) (p := 1) (width s t)).continuous.comp
    (continuous_snd (X := I × Ctrl W 1)))
  exact clip.continuous.comp ((trunc_continuous.comp (cr.prodMk ca)).add
    (shift_continuous.comp (cr.prodMk cb)))

end Loops
