import Loops.Timed
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

open MeasureTheory
open scoped ENNReal
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Endpoint data on the single normalised L¹ space. The splice identity
    includes arbitrary endpoints and all waiting times (the case α = 1
    is the usual composition rule). There are no assumed rank, selection,
    connectivity, openness, or approximation properties here. -/
structure Evolution (X W : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] where
  F : ℝ → X → Ctrl W 1 → X
  G : ℝ → X → Ctrl W 1 → X
  trace : ℝ → X → I × Ctrl W 1 → X
  initial : ∀ x u, F 0 x u = x
  zero : ∀ t ≥ 0, F t 0 0 = 0
  undo : ∀ t > 0, ∀ x u, G t (F t x u) u = x
  redo : ∀ t > 0, ∀ z u, F t (G t z u) u = z
  smooth : ∀ t > 0, ContDiff ℝ 1 (Function.uncurry (F t))
  back : ∀ t > 0, ContDiff ℝ 1 (Function.uncurry (G t))
  continuous : ∀ t > 0, Continuous (trace t 0)
  start : ∀ t > 0, ∀ x u, trace t x (0,u) = x
  finish : ∀ t > 0, ∀ x u, trace t x (1,u) = F t x u
  rest : ∀ t > 0, ∀ a, trace t 0 (a,0) = 0
  splice : ∀ t > 0, ∀ s > 0, ∀ x a u v,
    F (t+s) x (timed t s a (u,v)) =
      F ((1-(a:ℝ))*t) (F s (trace t x (a,u)) v) 0

namespace Evolution
variable (N : Evolution X W)

/-- Exact-time two-point small-control STLC, using the essential supremum. -/
def STLC : Prop := ∀ ε > 0, ∃ δ > 0, ∀ x z : X, ‖x‖ < δ → ‖z‖ < δ →
  ∃ u : Ctrl W ∞, ‖u‖ ≤ ε ∧ N.F ε x (inclusion u) = z

lemma full {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (x : X) (u v : Ctrl W 1) :
    N.F (t+s) x (timed t s 1 (u,v)) = N.F s (N.F t x u) v := by
  rw [N.splice t ht s hs,N.finish t ht]
  simp [N.initial]

def both (t : ℝ) (q : X × Ctrl W 1) := (N.F t q.1 q.2,N.G t q.1 q.2)

lemma uniform {t : ℝ} (ht : 0 < t) :
    ∃ r > 0, UniformContinuousOn (N.both t) (ball 0 r) := by
  have cd : ContDiff ℝ 1 (N.both t) := (N.smooth t ht).prodMk (N.back t ht)
  obtain ⟨_,S,hS,h⟩ := (cd.contDiffAt (x := 0)).exists_lipschitzOnWith
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hS
  exact ⟨r,hr,(h.mono hr').uniformContinuousOn⟩

def rad (t : ℝ) : ℝ := if ht : 0 < t then (N.uniform ht).choose else 1

lemma rad_pos (t : ℝ) (ht : 0 < t) : 0 < N.rad t := by
  rw [rad,dif_pos ht]
  exact (N.uniform ht).choose_spec.1

lemma tube (t : ℝ) (ht : 0 < t) (d : ℝ) (hd : 0 < d) :
    ∃ a > 0, ∀ u v : Ctrl W p, ‖u‖ < N.rad t → ‖v‖ < N.rad t →
    N.F t 0 (inclusion u) = 0 → dist (inclusion v) (inclusion u) < a →
    ∀ x : X, ‖x‖ < a → ‖N.F t x (inclusion v)‖ < d ∧ ‖N.G t x (inclusion v)‖ < d := by
  have hu : UniformContinuousOn (N.both t) (ball 0 (N.rad t)) := by
    rw [rad,dif_pos ht]
    exact (N.uniform ht).choose_spec.2
  obtain ⟨a,ha,h⟩ := Metric.uniformContinuousOn_iff.mp hu d hd
  refine ⟨min a (N.rad t),lt_min ha (N.rad_pos t ht),?_⟩
  intro u v hu hv hf hi x hx
  have g0 : N.G t 0 (inclusion u) = 0 := by simpa only [hf] using N.undo t ht 0 (inclusion u)
  have hv' : (x,inclusion v) ∈ ball (0:X × Ctrl W 1) (N.rad t) := by
    rw [mem_ball,dist_zero_right,Prod.norm_def]
    exact max_lt (lt_min_iff.mp hx).2 ((inclusion_le v).trans_lt hv)
  have hu' : ((0:X),inclusion u) ∈ ball (0:X × Ctrl W 1) (N.rad t) := by
    rw [mem_ball,dist_zero_right,Prod.norm_def]
    exact max_lt (by simpa using N.rad_pos t ht) ((inclusion_le u).trans_lt hu)
  have hh := h _ hv' _ hu' (by
    rw [Prod.dist_eq,dist_zero_right]
    exact max_lt (lt_min_iff.mp hx).1 (lt_min_iff.mp hi).1)
  simpa [both,Prod.dist_eq,hf,g0,max_lt_iff] using hh

def flow (p : ℝ≥0∞) [Fact (1 ≤ p)] : Flow X (Ctrl W p) (Ctrl W 1) where
  i := inclusion
  inj := inclusion_inj
  F := fun t x u => N.F t x (inclusion u)
  G := fun t z u => N.G t z (inclusion u)
  zero := fun t ht => by rw [map_zero,N.zero t ht.le]
  undo := fun t ht x u => N.undo t ht x (inclusion u)
  redo := fun t ht x u => N.redo t ht x (inclusion u)
  smooth := fun t ht => (N.smooth t ht).comp
    (contDiff_fst.prodMk ((inclusion (W := W) (p := p)).contDiff.comp contDiff_snd))
  back := fun t ht => (N.back t ht).comp
    (contDiff_fst.prodMk ((inclusion (W := W) (p := p)).contDiff.comp contDiff_snd))
  join := fun t s => timed t s 1
  bound := fun t _ s _ u v => timed_bound t s 1 u v
  compose := fun t ht s hs x u v => by rw [timed_observed,N.full ht hs]
  radius := N.rad
  radius_pos := N.rad_pos
  tube := N.tube

def cuts (p : ℝ≥0∞) [Fact (1 ≤ p)] : (N.flow p).Splice where
  state := fun t => N.trace t 0
  cut := fun t s y => timed t s y.1.1 (y.1.2,y.2)
  state_cont := N.continuous
  cut_cont := fun t _ s _ => timed_continuous t s
  state_zero := N.rest
  state_start := fun t ht u => N.start t ht 0 _
  state_end := fun t ht u => N.finish t ht 0 _
  cut_zero := fun t _ s _ a => map_zero (timed t s a)
  cut_start := fun t _ s _ u => timed_start t s _
  cut_end := by
    intro t ht s hs u
    change timed t s 1 (inclusion u,0) = inclusion (timed t s 1 (u,0))
    rw [timed_observed,map_zero]
  law := by
    intro t ht s hs a u v h
    refine ⟨timed t s a (u,v),timed_observed t s a u v,timed_bound t s a u v,?_⟩
    change N.F s (N.trace t 0 (a,inclusion u)) (inclusion v) = 0 at h
    change N.F (t+s) 0 (inclusion (timed t s a (u,v))) = 0
    rw [timed_observed,N.splice t ht s hs,h,N.zero _ (mul_nonneg (sub_nonneg.mpr a.2.2) ht.le)]

end Evolution
end Loops
