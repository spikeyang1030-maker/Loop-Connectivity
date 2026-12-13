import Loops.OpenRank
import Loops.System
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

variable {X U V : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace Flow
variable (M : Flow X U V)

variable [FiniteDimensional ℝ X]

lemma rankLeft {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x : X) (u v : U) :
    rk (M.F t x) u ≤ rk (M.F (t+s) x) (M.join t s (u,v)) := by
  apply factorRank (M.F t x) (M.F (t+s) x) (fun w => M.join t s (w,v)) (fun z => M.G s z v)
  · exact (M.join t s).differentiableAt.comp u (differentiableAt_id.prodMk (differentiableAt_const _))
  · exact (M.smoothAt (add_pos ht hs) x).differentiable le_rfl _
  · exact ((M.back s hs).differentiable le_rfl _).comp _
      (differentiableAt_id.prodMk (differentiableAt_const _))
  · exact Eventually.of_forall fun w => by simp [M.compose t ht s hs,M.undo s hs]

lemma rankRight {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x : X) (u v : U) :
    rk (M.F s (M.F t x u)) v ≤ rk (M.F (t+s) x) (M.join t s (u,v)) := by
  apply factorRank (M.F s (M.F t x u)) (M.F (t+s) x) (fun w => M.join t s (u,w)) id
  · exact (M.join t s).differentiableAt.comp v ((differentiableAt_const _).prodMk differentiableAt_id)
  · exact (M.smoothAt (add_pos ht hs) x).differentiable le_rfl _
  · exact differentiableAt_id
  · exact Eventually.of_forall fun w => (M.compose t ht s hs x u w).symm

lemma regLeft {t s : ℝ} (ht : 0 < t) (hs : 0 < s) {x : X} {u : U} (v : U) (hr : M.Reg t x u) :
    M.Reg (t+s) x (M.join t s (u,v)) :=
  (fullRank _ _).mp (((fullRank _ _).mpr hr).trans (M.rankLeft ht hs x u v))

lemma regRight {t s : ℝ} (ht : 0 < t) (hs : 0 < s) {x : X} {u v : U}
    (hr : M.Reg s (M.F t x u) v) : M.Reg (t+s) x (M.join t s (u,v)) :=
  (fullRank _ _).mp (((fullRank _ _).mpr hr).trans (M.rankRight ht hs x u v))

omit [FiniteDimensional ℝ X] in
lemma waitOpen (hc : M.Small) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) {u : U}
    (hu : M.F t 0 u = 0) (S : Set U) (hS : S ∈ 𝓝 (M.join t s (u,0))) :
    M.F (t+s) 0 '' S ∈ 𝓝 (0:X) := by
  have cp : Continuous (fun v => M.join t s (u,v)) :=
    (M.join t s).continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨a,ha,hh⟩ := Metric.eventually_nhds_iff.mp ((cp.tendsto 0).eventually hS)
  filter_upwards [(hc s hs a ha).1] with x hx
  obtain ⟨v,hv,he⟩ := hx
  exact ⟨M.join t s (u,v), hh (by simpa using hv), by rw [M.compose t ht s hs,hu,he]⟩

variable [CompleteSpace U]
/-- Increase rank one step at a time. The first third carries the previous
    loop, the second creates a point of openness, the final third returns. -/
theorem rankReturn (hc : M.Small) (n : ℕ) (hn : n ≤ Module.finrank ℝ X)
    (t : ℝ) (ht : 0 < t) (e : ℝ) (he : 0 < e) :
    ∃ u ∈ M.fibre t e, n ≤ rk (M.F t 0) u := by
  induction n generalizing t e with
  | zero => exact ⟨0,M.zeroMem ht he,Nat.zero_le _⟩
  | succ n ih =>
    let h := t/3
    have hh : 0 < h := by unfold h; positivity
    have he' : 0 < e/3 := by positivity
    obtain ⟨v,⟨hv,hv0⟩,rv⟩ := ih (by omega) h hh (e/3) he'
    let p := M.join h h (v,0)
    let f := M.F (h+h) 0
    have fp : f p = 0 := by unfold f p; rw [M.compose h hh h hh,hv0,M.zero h hh]
    have rp : n ≤ rk f p := rv.trans (M.rankLeft hh hh 0 v 0)
    have np : ‖p‖ < 2*e/3 := by
      have hle : ‖p‖ ≤ ‖v‖ + ‖(0:U)‖ := M.bound h hh h hh v 0
      rw [norm_zero] at hle
      linarith
    have sm : ContDiff ℝ 1 f := M.smoothAt (add_pos hh hh) 0
    have tf : Tendsto f (𝓝 p) (𝓝 0) := fp ▸ sm.continuous.tendsto p
    have ex : ∃ u, ‖u‖ < 2*e/3 ∧ (∃ b, ‖b‖ < e/3 ∧ M.F h (f u) b = 0) ∧ n+1 ≤ rk f u := by
      by_contra bad
      have mx : ∀ᶠ u in 𝓝 p, rk f u ≤ rk f p := by
        filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const np,
          tf.eventually (hc h hh _ he').2] with u h1 h2
        exact le_trans (Nat.le_of_not_gt (fun hh' => bad ⟨u,h1,h2,hh'⟩)) rp
      have full := openRank f sm p fp (M.waitOpen hc hh hh hv0) mx
      exact bad ⟨p,np,by rw [fp]; exact (hc h hh _ he').2.self_of_nhds,
        hn.trans ((fullRank _ _).mpr full)⟩
    obtain ⟨u,hu,⟨b,hb,hb0⟩,ru⟩ := ex
    have sum : t = h+h+h := by unfold h; ring
    rw [sum]
    exact ⟨M.join (h+h) h (u,b), ⟨lt_of_le_of_lt (M.bound _ (add_pos hh hh) h hh u b)
      (by linarith), by rw [M.compose _ (add_pos hh hh) h hh]; exact hb0⟩,
      ru.trans (M.rankLeft (add_pos hh hh) hh 0 u b)⟩

theorem regularReturn (hc : M.Small) (t : ℝ) (ht : 0 < t) (e : ℝ) (he : 0 < e) :
    ∃ u ∈ M.fibre t e, M.Reg t 0 u := by
  obtain ⟨u,hu,ru⟩ := M.rankReturn hc _ le_rfl t ht e he
  exact ⟨u,hu,(fullRank _ _).mp ru⟩

theorem C_D (hc : M.Small) (c : M.C) : M.D := by
  intro t ht e he
  have hp := half_pos ht
  obtain ⟨d,hd,h⟩ := c (t/2) hp e he
  obtain ⟨u,hu,ru⟩ := M.regularReturn hc _ hp d hd
  have hu' := h u hu
  have ru' := M.regLeft hp hp 0 ru
  rw [add_halves] at hu' ru'
  exact ⟨_,hu',ru'⟩

end Flow
end Loops
