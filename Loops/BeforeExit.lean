import Loops.Cutoff
import Loops.Clock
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

/-- Uniqueness on any prefix, deduced by restricting and rescaling the IVP. -/
lemma prefix_unique (T : ℝ) (x : X) (u : Ctrl W 1) (y : C(I,X)) (a : I)
    (he : ∀ b : I, b ≤ a → y b = x + D.increment T y u b) :
    y a = H.sol T 0 (x,u) a := by
  rcases a.2.1.eq_or_lt with hz|ha
  · have e : a = 0 := Subtype.ext hz.symm
    subst a
    rw [he 0 le_rfl,D.increment_start,add_zero,H.anchor]
  obtain ⟨v,hv⟩ := Slot.prefixControl ha a.2.2 u
  let S : Slot := ⟨0,a,le_rfl,ha.le,by simpa using a.2.2⟩
  have s0 : S.atTime 0 = 0 := Subtype.ext S.start_eq
  have s1 : S.atTime 1 = a := Subtype.ext (by rw [S.end_eq]; simp [S])
  have hh : ∀ᵐ r ∂clockMeasure, u (S.run r) = v r := by
    filter_upwards [hv] with r hr
    simpa only [S,Slot.run,zero_add] using hr.symm
  let z := y.comp ⟨S.atTime,S.cont⟩
  have hz : z = H.sol (T*S.d) 0 (x,v) := by
    apply H.single
    apply sub_eq_zero.mpr
    apply ContinuousMap.ext
    intro b
    change y (S.atTime b) = x + (D.increment (T*S.d) z v b - D.increment (T*S.d) z v 0)
    have sb : S.atTime b ≤ a := by
      change 0 + (a:ℝ)*(b:ℝ) ≤ a
      rw [zero_add]; exact mul_le_of_le_one_right ha.le b.2.2
    have eq := D.slot_integral T S ha y u v hh b
    rw [s0,D.increment_start,sub_zero] at eq
    rw [he _ sb,D.increment_start,sub_zero,eq]
  have h := H.initialSlot T x u v S rfl (fun _ => hh)
  have eq : y (S.atTime 1) = H.sol (T*S.d) 0 (x,v) 1 := congrArg (fun w : C(I,X) => w 1) hz
  rw [s1] at eq h
  exact eq.trans h.symm
end Fields.WellPosed

namespace Local.Extension
variable [CompleteSpace X] {P : Local X W} (E : P.Extension)

def H := E.D.wellPosed E.lip

lemma before {T : ℝ} {x : X} {u : Ctrl W 1} {y : C(I,X)} (hy : P.traj T x u y) (a : I)
    (hs : ∀ b : I, b < a → ‖y b‖ < E.r) :
    y a = E.H.sol T 0 (x,u) a := by
  apply E.H.prefix_unique
  intro b hb
  rw [hy.2 b,E.D.increment_eval]
  apply congrArg (fun z => x + T • z)
  apply integral_congr_ae
  have hn : ∀ᵐ t ∂clockMeasure, t ≠ (a:ℝ) :=
    ae_restrict_of_ae (show ∀ᵐ t : ℝ, t ≠ (a:ℝ) by simp [ae_iff])
  have hi : ∀ᵐ t ∂clockMeasure, t ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  filter_upwards [ae_restrict_of_ae hi,ae_restrict_of_ae hn,ae_restrict_mem measurableSet_Iic]
    with t ht hne hle
  have eq : (sample t : ℝ) = t := congrArg Subtype.val
    (projIcc_of_mem zero_le_one (show t ∈ Icc (0:ℝ) 1 from ⟨ht.1.le,ht.2⟩))
  have lt : sample t < a := by
    change (sample t : ℝ) < (a:ℝ)
    rw [eq]
    exact lt_of_le_of_ne ((show t ≤ (b:ℝ) from hle).trans hb) hne
  rw [E.agrees _ (hs _ lt).le]

lemma same {T : ℝ} {x : X} {u : Ctrl W 1}
    (hs : ‖E.H.sol T 0 (x,u)‖ < E.r) (y : C(I,X)) :
    P.traj T x u y ↔ y = E.H.sol T 0 (x,u) := by
  have small (a : I) := ((E.H.sol T 0 (x,u)).norm_coe_le_norm a).trans_lt hs
  constructor
  · intro hy
    have stay : ∀ a, ‖y a‖ < E.r := by
      intro b
      by_contra! h
      have hc : IsClosed {a : I | E.r ≤ ‖y a‖} := isClosed_le continuous_const y.continuous.norm
      obtain ⟨a,ha,hle⟩ := hc.isCompact.exists_isLeast ⟨b,h⟩
      have he := E.before hy a (fun c hca => lt_of_not_ge fun h' => not_le.mpr hca (hle h'))
      exact not_le.mpr (small a) (he ▸ (show E.r ≤ ‖y a‖ from ha))
    exact ContinuousMap.ext fun a => E.before hy a (fun b _ => stay b)
  · rintro rfl
    have eq : (fun t => P.A (E.H.sol T 0 (x,u) (sample t)) (1,u t)) =
        E.D.rate (E.H.sol T 0 (x,u)) u := by
      funext t
      rw [E.agrees _ (small (sample t)).le]; rfl
    unfold traj
    dsimp only
    rw [eq]
    refine ⟨E.D.rate_int _ _,?_⟩
    intro a
    have he := E.H.formula T 0 x u a
    rw [E.D.increment_start,sub_zero,E.D.increment_eval] at he
    exact he

end Local.Extension
end PathSpace
end Loops
