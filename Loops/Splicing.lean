import Loops.Parts
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

open MeasureTheory
open scoped ENNReal
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
namespace PathSpace

namespace Fields.WellPosed
variable [CompleteSpace X] {D : Fields X W} (H : D.WellPosed)

lemma initialSlot (T : ℝ) (x : X) (u v : Ctrl W 1) (S : Slot)
    (h0 : S.a = 0) (h : 0 < S.d → ∀ᵐ r ∂clockMeasure, u (S.run r) = v r) :
    H.sol T 0 (x,u) (S.atTime 1) = H.sol (T*S.d) 0 (x,v) 1 := by
  have e : S.atTime 0 = 0 := Subtype.ext (S.start_eq.trans h0)
  rw [H.restrictEnd T x u v S h,e,H.anchor]

lemma samePrefix (t s : ℝ) (x : X) (u v : Ctrl W 1) (a : I) (S : Slot) (h0 : S.a = 0)
    (hd : S.d = (a:ℝ)*(width t s).d) (hT : (t+s)*S.d = t*(a:ℝ)) :
    H.sol (t+s) 0 (x,timed t s a (u,v)) (S.atTime 1) = H.sol t 0 (x,u) a := by
  rcases a.2.1.eq_or_lt with he|ha
  · have h1 : S.atTime 1 = 0 := Subtype.ext (by rw [S.end_eq,h0,hd,← he]; simp)
    rw [h1,H.anchor,show a = 0 from Subtype.ext he.symm,H.anchor]
  obtain ⟨w,hw⟩ := Slot.prefixControl ha a.2.2 u
  have hw' : ∀ᵐ x ∂clockMeasure, u ((a:ℝ)*x) = w x := hw.mono fun _ hx => hx.symm
  let A : Slot := ⟨0,a,le_rfl,ha.le,by simpa using a.2.2⟩
  have a1 : A.atTime 1 = a := Subtype.ext (by rw [A.end_eq]; simp [A])
  have e := H.initialSlot t x u w A rfl (fun _ => by simpa only [Slot.run,A,zero_add] using hw')
  rw [a1] at e
  rw [H.initialSlot (t+s) x (timed t s a (u,v)) w S h0 (fun h => by
    filter_upwards [cutFirst a u v S h0 hd h,hw'] with r hr hr' using hr.trans hr'),hT,e]

theorem timeLaw : H.TimeLaw := by
  intro t ht s hs x a u v
  let k := (width t s).d
  let l := (width s t).d
  have hk : 0 < k := (width t s).pos
  have hl : 0 < l := (width s t).pos
  have total : k+l = 1 := widths ht hs
  have kt : (t+s)*k = t := by
    unfold k
    rw [width_spec ht hs,mul_div_cancel₀ _ (add_pos ht hs).ne']
  have ls : (t+s)*l = s := by
    unfold l
    rw [width_spec hs ht,add_comm s t,mul_div_cancel₀ _ (add_pos ht hs).ne']
  let b := (a:ℝ)*k
  have hb : 0 ≤ b := mul_nonneg a.2.1 hk.le
  have be : b ≤ k := mul_le_of_le_one_left hk.le a.2.2
  have be' : b+l ≤ 1 := (add_le_add_right be l).trans_eq total
  let A : Slot := ⟨0,b,le_rfl,hb,by linarith⟩
  let B : Slot := ⟨b,l,hb,hl.le,be'⟩
  let C : Slot := ⟨b+l,1-(b+l),add_nonneg hb hl.le,sub_nonneg.mpr be',by linarith⟩
  have ac : B.atTime 0 = A.atTime 1 := Subtype.ext (by rw [B.start_eq,A.end_eq]; simp [A,B])
  have bc : C.atTime 0 = B.atTime 1 := Subtype.ext (by rw [C.start_eq,B.end_eq])
  have end1 : C.atTime 1 = 1 := Subtype.ext (by rw [C.end_eq]; simp [C,add_sub_cancel])
  have lenA : (t+s)*A.d = t*(a:ℝ) := by
    change (t+s)*((a:ℝ)*k) = _
    rw [mul_comm (a:ℝ),← mul_assoc,kt]
  have lenB : (t+s)*B.d = s := ls
  have lenC : (t+s)*C.d = (1-(a:ℝ))*t := by
    have eq : C.d = (1-(a:ℝ))*k := by change 1 - ((a:ℝ)*k + l) = _; linarith
    rw [eq,mul_left_comm,kt]
  have f := H.samePrefix t s x u v a A rfl rfl lenA
  have g := H.restrictEnd (t+s) x (timed t s a (u,v)) v B (cutMiddle _ _ _ B rfl rfl)
  have z := H.restrictEnd (t+s) x (timed t s a (u,v)) 0 C (cutTail _ _ _ C rfl)
  rw [ac,f,lenB] at g
  rw [bc,g,lenC,end1] at z
  exact z

variable [CompleteSpace W]

def system := H.evolution H.timeLaw

theorem integralFive [FiniteDimensional ℝ X] (h : H.system.STLC)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    let M := H.system.flow p
    (M.A ↔ M.B) ∧ (M.B ↔ M.C) ∧ (M.C ↔ M.D) ∧ (M.D ↔ M.E) ∧
      (M.E ↔ M.A) ∧ (M.A ↔ M.D) ∧ (M.Joint ↔ M.E) :=
  H.system.five h p

end Fields.WellPosed
end PathSpace
end Loops
