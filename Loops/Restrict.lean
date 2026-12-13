import Loops.Slot
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

open MeasureTheory
open scoped ENNReal
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
namespace PathSpace

namespace Fields
variable [CompleteSpace X] (D : Fields X W)
lemma slot_integral (T : ℝ) (S : Slot) (hd : 0 < S.d)
    (y : C(I,X)) (u v : Ctrl W 1)
    (h : ∀ᵐ t ∂clockMeasure, u (S.run t) = v t) (a : I) :
    D.increment T y u (S.atTime a) - D.increment T y u (S.atTime 0) =
      D.increment (T*S.d) (y.comp ⟨S.atTime,S.cont⟩) v a := by
  have eq : (∫ t in (0:ℝ)..(a:ℝ), D.rate (y.comp ⟨S.atTime,S.cont⟩) v t) =
      ∫ t in (0:ℝ)..(a:ℝ), D.rate y u (S.a + S.d*t) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp h] with t ht ht'
    rw [uIoc_of_le a.2.1] at ht'
    have hm : t ∈ Ioc (0:ℝ) 1 := ⟨ht'.1,ht'.2.trans a.2.2⟩
    have st : (sample t : ℝ) = t :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one (show t ∈ Icc (0:ℝ) 1 from ⟨hm.1.le,hm.2⟩))
    have ss : sample (S.a + S.d*t) = S.atTime (sample t) := by
      apply Subtype.ext
      change (sample (S.run t) : ℝ) = S.run (sample t)
      rw [st]
      have z := S.into hd hm
      exact congrArg Subtype.val (projIcc_of_mem zero_le_one (show S.run t ∈ Icc (0:ℝ) 1 from
        ⟨z.1.le,z.2⟩))
    unfold rate
    rw [ss,← ht hm]
    rfl
  rw [D.interval,D.interval,D.interval,← smul_sub,intervalIntegral.integral_interval_sub_left
    (D.rate_interval _ _ _) (D.rate_interval _ _ _),eq,
    intervalIntegral.integral_comp_add_mul _ hd.ne',smul_smul,mul_assoc,mul_inv_cancel₀ hd.ne',mul_one]
  rfl

namespace WellPosed
variable {D} (H : D.WellPosed)

lemma span (T : ℝ) (x : X) (u : Ctrl W 1) (a b : I) :
    H.sol T 0 (x,u) b = H.sol T 0 (x,u) a +
      (D.increment T (H.sol T 0 (x,u)) u b - D.increment T (H.sol T 0 (x,u)) u a) := by
  have h := H.formula T a (H.sol T 0 (x,u) a) u b
  rwa [H.changeAnchor] at h

lemma restrictEnd (T : ℝ) (x : X) (u v : Ctrl W 1) (S : Slot)
    (h : 0 < S.d → ∀ᵐ r ∂clockMeasure, u (S.run r) = v r) :
    H.sol T 0 (x,u) (S.atTime 1) =
      H.sol (T*S.d) 0 (H.sol T 0 (x,u) (S.atTime 0), v) 1 := by
  rcases S.len.eq_or_lt with he|hd
  · have e : S.atTime 1 = S.atTime 0 :=
      Subtype.ext (by rw [S.end_eq,S.start_eq,← he,add_zero])
    rw [e,← he,mul_zero,H.zeroTime]
  let y := H.sol T 0 (x,u)
  let z := y.comp ⟨S.atTime,S.cont⟩
  have hz : z = H.sol (T*S.d) 0 (y (S.atTime 0),v) := by
    apply H.single
    apply sub_eq_zero.mpr
    apply ContinuousMap.ext
    intro a
    change y (S.atTime a) = y (S.atTime 0) + (D.increment (T*S.d) z v a -
      D.increment (T*S.d) z v 0)
    rw [D.increment_start,sub_zero]
    exact (H.span T x u _ _).trans (congrArg (fun w => y (S.atTime 0) + w)
      (D.slot_integral T S hd y u v (h hd) a))
  exact congrArg (fun w : C(I,X) => w 1) hz

end WellPosed
end Fields
end PathSpace
end Loops
