import Loops.Correction
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

variable {X U V : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]


variable [CompleteSpace U] [CompleteSpace X]

/-- A single-valued solution of an implicit equation depends smoothly on
    the parameters if its partial linearisation admits a bounded right inverse. -/
theorem solution_smooth (R : U × X → X) (hR : ContDiff ℝ 1 R) (y : U → X)
    (sol : ∀ u, R (u,y u) = 0)
    (unique : ∀ u z, R (u,z) = 0 → z = y u)
    (lin : ∀ u, ∃ L : X →L[ℝ] X, ∀ w, fderiv ℝ R (u,y u) (0,L w) = w) :
    ContDiff ℝ 1 y := by
  rw [contDiff_iff_contDiffAt]
  intro u
  obtain ⟨L,hL⟩ := lin u
  let A := (ContinuousLinearMap.inr ℝ U X).comp L
  obtain ⟨c,cc,hc,_⟩ := correction R hR (u,y u) A hL
  rw [sol] at cc hc
  let g : U → (U × X) × X := fun v => ((v,y u),0)
  have cg : ContDiff ℝ 1 g := (contDiff_id.prodMk contDiff_const).prodMk contDiff_const
  have cb : ContDiffAt ℝ 1 (fun v => y u + L (c (g v))) u :=
    contDiffAt_const.add (L.contDiff.contDiffAt.comp u (cc.comp (f := g) u cg.contDiffAt))
  apply cb.congr_of_eventuallyEq
  filter_upwards [(cg.continuous.tendsto u).eventually hc] with v hv
  change R (v+0,y u + L (c (g v))) = 0 at hv
  rw [add_zero] at hv
  exact (unique _ _ hv).symm

end Loops
