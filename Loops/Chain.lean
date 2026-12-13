import Loops.Base
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

variable {X U V : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Connectedness is imposed after observing in V. Interpolation and
    the resulting path use the original, possibly stronger, norm on U. -/
theorem approximate_path (i : U →L[ℝ] V) (F : Set U) {e : ℝ} {a b : U}
    (ha : a ∈ F) (hb : b ∈ F)
    (hc : i b ∈ connectedComponentIn (i '' F) (i a))
    (hconv : ∀ u ∈ F, ∀ v ∈ F, ∀ w ∈ segment ℝ u v, w ∈ ball (0 : U) e)
    {e' : ℝ} (he : 0 < e')
    {S : Set U}
    (hS : ∀ u ∈ F, ∀ v ∈ ball (0 : U) e, dist (i v) (i u) < e' → v ∈ S) :
    JoinedIn S a b := by
  classical
  have join : ∀ u ∈ F, ∀ v ∈ F, dist (i v) (i u) < e' → JoinedIn S u v := by
    intro u hu v hv huv
    apply JoinedIn.of_segment_subset
    have cv := (convex_ball (i u) e').linear_preimage i.toLinearMap
    intro w hw
    exact hS u hu w (hconv u hu v hv w hw)
      (cv.segment_subset (x := u) (y := v) (mem_ball_self he) huv hw)
  let O (P : U → Prop) := {z : V | ∃ u ∈ F, P u ∧ dist z (i u) < e' / 2}
  have ho (P : U → Prop) : IsOpen (O P) := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro z ⟨u, hu, hp, hz⟩
    exact ⟨ball (i u) (e'/2), fun y hy => ⟨u, hu, hp, hy⟩, isOpen_ball, hz⟩
  let P := JoinedIn S a
  have half (u : U) : dist (i u) (i u) < e'/2 := by simpa using half_pos he
  have aa : P a := join a ha a ha (by simpa using he)
  by_contra bad
  have cov : connectedComponentIn (i '' F) (i a) ⊆ O P ∪ O (fun u => ¬ P u) := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := connectedComponentIn_subset _ _ hz
    by_cases h : P u
    · exact .inl ⟨u, hu, h, half u⟩
    · exact .inr ⟨u, hu, h, half u⟩
  obtain ⟨z, _, ⟨u, hu, hpu, hzu⟩, v, hv, hpv, hzv⟩ :=
    isPreconnected_connectedComponentIn _ _ (ho P) (ho _) cov
      ⟨i a, mem_connectedComponentIn (mem_image_of_mem i ha), a, ha, aa, half a⟩
      ⟨i b, hc, b, hb, bad, half b⟩
  apply hpv
  apply JoinedIn.trans hpu
  apply join u hu v hv
  rw [dist_comm] at hzv
  exact lt_of_le_of_lt (dist_triangle _ z _) (by linarith)

end Loops
