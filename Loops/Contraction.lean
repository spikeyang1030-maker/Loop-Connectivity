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

/-- The operations needed to splice at a moving time. Both continuity
    assertions live in V, even when the budget is an essential supremum.
    The last law says to follow the first fraction a of u, then all of v,
    then wait. Only the return case of the endpoint identity is needed. -/
structure Splice where
  state : ℝ → I × V → X
  cut : ℝ → ℝ → (I × V) × V → V
  state_cont : ∀ t > 0, Continuous (state t)
  cut_cont : ∀ t > 0, ∀ s > 0, Continuous (cut t s)
  state_zero : ∀ t > 0, ∀ a, state t (a,0) = 0
  state_start : ∀ t > 0, ∀ u, state t (0,M.i u) = 0
  state_end : ∀ t > 0, ∀ u, state t (1,M.i u) = M.F t 0 u
  cut_zero : ∀ t > 0, ∀ s > 0, ∀ a, cut t s ((a,0),0) = 0
  cut_start : ∀ t > 0, ∀ s > 0, ∀ u, cut t s ((0,M.i u),0) = 0
  cut_end : ∀ t > 0, ∀ s > 0, ∀ u, cut t s ((1,M.i u),0) = M.i (M.join t s (u,0))
  law : ∀ t > 0, ∀ s > 0, ∀ a u v, M.F s (state t (a,M.i u)) v = 0 →
    ∃ w, M.i w = cut t s ((a,M.i u),M.i v) ∧ ‖w‖ ≤ ‖u‖ + ‖v‖ ∧ M.F (t+s) 0 w = 0

lemma uniformState (Z : M.Splice) {t : ℝ} (ht : 0 < t) {P : X → Prop}
    (hp : ∀ᶠ x in 𝓝 (0:X), P x) : ∀ᶠ u in 𝓝 (0:U), ∀ a, P (Z.state t (a,M.i u)) := by
  obtain ⟨s,hsub,hs,hs0⟩ := _root_.mem_nhds_iff.mp hp
  obtain ⟨A,B,_,hB,hA,h0,hab⟩ := generalized_tube_lemma
    (isCompact_univ (X := I)) (isCompact_singleton (x := (0:V)))
    (hs.preimage (Z.state_cont t ht)) (by
      rintro ⟨a,v⟩ ⟨_,hv⟩
      change v = 0 at hv
      subst v
      exact show Z.state t (a,0) ∈ s by rwa [Z.state_zero t ht])
  have hb : B ∈ 𝓝 (M.i 0) := by rw [map_zero]; exact hB.mem_nhds (h0 rfl)
  filter_upwards [(M.i.continuous.tendsto 0).eventually hb] with u hu a
  exact hsub (hab (show (a,M.i u) ∈ A ×ˢ B from ⟨hA trivial,hu⟩))

theorem A_B (Z : M.Splice) (ha : M.A) : M.B := by
  intro t ht s hs e he
  obtain ⟨f,f0,cf,hf⟩ := ha s hs
  have hn : ∀ᶠ x in 𝓝 (0:X), ‖f x‖ < e/2 :=
    cf.norm.eventually_lt continuousAt_const (by simpa [f0] using half_pos he)
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (M.uniformState Z ht (hf.and hn))
  let H := fun p : I × V => Z.cut t s (p,M.i (f (Z.state t p)))
  let d := min r (e/2)
  have sm {u : U} (hu : u ∈ M.fibre t d) : dist u 0 < r := by
    rw [dist_zero_right]; exact (lt_min_iff.mp hu.1).1
  refine ⟨d,lt_min hr (half_pos he),H,?_,?_,?_⟩
  · apply continuousOn_of_forall_continuousAt
    rintro ⟨a,y⟩ ⟨_,u,hu,eq⟩
    change M.i u = y at eq
    subst y
    have hc := (h (sm hu) a).1.1
    exact (Z.cut_cont t ht s hs).continuousAt.comp
      (continuousAt_id.prodMk (hc.comp (f := Z.state t) (Z.state_cont t ht).continuousAt))
  · intro a
    simp [H,Z.state_zero t ht,f0,Z.cut_zero t ht s hs]
  · intro u hu
    refine ⟨by simp [H,Z.state_start t ht,f0,Z.cut_start t ht s hs],
      by simp [H,Z.state_end t ht,hu.2,f0,Z.cut_end t ht s hs],?_⟩
    intro a
    obtain ⟨⟨_,hx⟩,hb⟩ := h (sm hu) a
    obtain ⟨w,hw,hb',hz⟩ := Z.law t ht s hs a u _ hx
    have hu' : ‖u‖ < e/2 := (lt_min_iff.mp hu.1).2
    exact ⟨w,⟨by linarith,hz⟩,hw⟩

theorem B_C (hb : M.B) : M.C := by
  intro t ht e he
  obtain ⟨d,hd,H,ch,_,h⟩ := hb t ht t ht e he
  refine ⟨d,hd,?_⟩
  intro u hu
  obtain ⟨h0,h1,hi⟩ := h u hu
  let f := fun a => H (a,M.i u)
  have cf : Continuous f := ch.comp_continuous (continuous_id.prodMk continuous_const)
    (fun _ => ⟨trivial,mem_image_of_mem _ hu⟩)
  exact (isPreconnected_range cf).subset_connectedComponentIn
    (show (0:V) ∈ range f from ⟨0,h0⟩) (range_subset_iff.mpr hi) ⟨1,h1⟩

end Flow
end Loops
