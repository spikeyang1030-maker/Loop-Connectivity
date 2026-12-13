import Loops.Restrict
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

open MeasureTheory
open scoped ENNReal
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
namespace PathSpace

variable {t s : ℝ}

lemma widths (ht : 0 < t) (hs : 0 < s) :
    (width t s).d + (width s t).d = 1 := by
  rw [width_spec ht hs,width_spec hs ht,add_comm s t,← add_div,div_self (add_pos ht hs).ne']

lemma cutFirst (a : I) (u v : Ctrl W 1) (S : Slot) (h0 : S.a = 0)
    (hd : S.d = (a:ℝ)*(width t s).d) (h : 0 < S.d) :
    ∀ᵐ r ∂clockMeasure, timed t s a (u,v) (S.run r) = u ((a:ℝ)*r) := by
  let b := (width t s).d
  have hb : 0 < b := (width t s).pos
  have pa : 0 < (a:ℝ) := pos_of_mul_pos_left (hd ▸ h : 0 < (a:ℝ)*b) hb.le
  filter_upwards [S.transfer h (timed_ae t s a u v),
    ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with r hr hx
  have he : S.run r / b = (a:ℝ)*r := by
    unfold Slot.run
    rw [h0,zero_add,hd,div_eq_iff hb.ne']
    exact mul_right_comm _ _ _
  have le : S.run r ≤ (a:ℝ)*b := by
    unfold Slot.run
    rw [h0,zero_add,← show S.d = (a:ℝ)*b from hd]
    exact mul_le_of_le_one_right h.le hx.2
  have h1 : S.run r / b ∈ Ioc (0:ℝ) 1 := by
    rw [he]; exact ⟨mul_pos pa hx.1,(mul_le_of_le_one_right pa.le hx.2).trans a.2.2⟩
  have h2 : (S.run r - (a:ℝ)*b)/(width s t).d ∉ Ioc (0:ℝ) 1 := fun hh =>
    (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le) (width s t).pos.le)) hh.1
  rw [hr,indicator_of_mem (show S.run r ∈ Iic ((a:ℝ)*b) from le)]
  unfold raw
  rw [indicator_of_mem h1,indicator_of_notMem h2,add_zero,he]

lemma cutMiddle (a : I) (u v : Ctrl W 1) (S : Slot)
    (h0 : S.a = (a:ℝ)*(width t s).d) (hd : S.d = (width s t).d) (h : 0 < S.d) :
    ∀ᵐ r ∂clockMeasure, timed t s a (u,v) (S.run r) = v r := by
  filter_upwards [S.transfer h (timed_ae t s a u v),
    ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with r hr hx
  have he : (S.run r - (a:ℝ)*(width t s).d)/(width s t).d = r := by
    rw [← h0,← hd,Slot.run,add_sub_cancel_left,mul_div_cancel_left₀ _ h.ne']
  have h1 : S.run r ∉ Iic ((a:ℝ)*(width t s).d) := by
    rw [← h0]; exact not_le.mpr (lt_add_of_pos_right _ (mul_pos h hx.1))
  rw [hr,indicator_of_notMem h1,zero_add,raw,he,indicator_of_mem hx]

lemma cutTail (a : I) (u v : Ctrl W 1) (S : Slot)
    (h0 : S.a = (a:ℝ)*(width t s).d + (width s t).d) (h : 0 < S.d) :
    ∀ᵐ r ∂clockMeasure, timed t s a (u,v) (S.run r) = (0:Ctrl W 1) r := by
  filter_upwards [S.transfer h (timed_ae t s a u v),Lp.coeFn_zero W 1 clockMeasure,
    ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))] with r hr hz hx
  have le : (a:ℝ)*(width t s).d + (width s t).d < S.run r := by
    rw [← h0]; exact lt_add_of_pos_right _ (mul_pos h hx.1)
  have h1 : S.run r ∉ Iic ((a:ℝ)*(width t s).d) :=
    not_le.mpr ((lt_add_of_pos_right _ (width s t).pos).trans le)
  have h2 : (S.run r - (a:ℝ)*(width t s).d)/(width s t).d ∉ Ioc (0:ℝ) 1 := by
    intro bad
    have hle := (div_le_one (width s t).pos).mp bad.2
    linarith
  rw [hr,indicator_of_notMem h1,zero_add,raw,indicator_of_notMem h2,hz]
  rfl

end PathSpace
end Loops
