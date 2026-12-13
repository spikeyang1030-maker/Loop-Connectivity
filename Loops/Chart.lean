import Loops.Return
import Loops.Chain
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

/-- A regular loop in the zero component, with its local section. -/
structure Chart (t e : ℝ) where
  v : U
  hv : M.compZero t e v
  d : ℝ
  pos : 0 < d
  sec : X × X → U
  ok : ∀ x z : X, ‖x‖ < d → ‖z‖ < d →
    ContinuousAt sec (x,z) ∧ ‖sec (x,z)‖ < e ∧
    M.F t x (sec (x,z)) = z ∧ M.Reg t x (sec (x,z))
  fixed : ∀ x : X, ‖x‖ < d → sec (x,M.F t x v) = v

variable [FiniteDimensional ℝ X] [CompleteSpace U]

lemma chartOfD (hD : M.D) {t e : ℝ} (ht : 0 < t) (he : 0 < e) :
    Nonempty (M.Chart t e) := by
  obtain ⟨v,hv,rv⟩ := hD t ht e he
  obtain ⟨nv,fv⟩ := M.compMem hv
  obtain ⟨L,hL⟩ := splitSurj _ rv
  let f := Function.uncurry (M.F t)
  let B := ContinuousLinearMap.inr ℝ X U
  let A := B.comp L
  have hf : ContDiff ℝ 1 f := M.smooth t ht
  have de : fderiv ℝ (M.F t 0) v = (fderiv ℝ f (0,v)).comp B :=
    (((hf.differentiable le_rfl (B v)).hasFDerivAt).comp v B.hasFDerivAt).fderiv
  have hA (y : X) : fderiv ℝ f (0,v) (A y) = y := by rw [de] at hL; exact hL y
  obtain ⟨c,hc,hc1,hc0⟩ := correction f hf (0,v) A hA
  have fp : f (0,v) = 0 := fv
  rw [fp] at hc hc1
  let g := fun p : X × X => ((p.1,v),p.2)
  have cg : ContDiff ℝ 1 g := (contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd
  let S := fun p => v + L (c (g p))
  have cs : ContDiffAt ℝ 1 S 0 :=
    contDiffAt_const.add (L.contDiff.contDiffAt.comp _ (hc.comp (f := g) 0 cg.contDiffAt))
  have zc := hc0.self_of_nhds
  rw [fp] at zc
  have s0 : S 0 = v := by change v + L (c ((0,v),0)) = v; simp [zc]
  have hh : ∀ᶠ p in 𝓝 (0 : X × X), M.F t p.1 (S p) = p.2 := by
    filter_upwards [(cg.continuous.tendsto 0).eventually hc1] with p hp
    change M.F t (p.1 + 0) (v + L (c (g p))) = p.2 at hp
    rwa [add_zero] at hp
  have hn : ∀ᶠ p in 𝓝 (0 : X × X), ‖S p‖ < e :=
    cs.continuousAt.norm.eventually_lt continuousAt_const (by rwa [s0])
  have hfix : ∀ᶠ x in 𝓝 (0:X), S (x,M.F t x v) = v := by
    filter_upwards [((continuous_id.prodMk continuous_const).tendsto (0:X)).eventually hc0]
      with x hx
    change v + L (c ((x,v), f (x,v))) = v
    change c ((x,v),f (x,v)) = 0 at hx
    rw [hx]; simp
  have hg : ∀ᶠ p in 𝓝 (0:X × X), ContinuousAt S p ∧ ‖S p‖ < e ∧
      M.F t p.1 (S p) = p.2 ∧ M.Reg t p.1 (S p) := by
    filter_upwards [cs.eventually (by simp),hn,eventually_eventually_nhds.mpr hh] with p h1 h2 h3
    refine ⟨h1.continuousAt,h2,h3.self_of_nhds,?_⟩
    apply sectionSurj (M.F t p.1) (fun z => S (p.1,z)) p.2
      ((M.smoothAt ht p.1).differentiable le_rfl _)
    · exact (h1.differentiableAt le_rfl).comp (f := fun z => (p.1,z)) _ ((differentiableAt_const _).prodMk differentiableAt_id)
    · exact ((continuous_const.prodMk continuous_id).tendsto p.2).eventually h3
  obtain ⟨a,ha,ha'⟩ := Metric.eventually_nhds_iff.mp hg
  obtain ⟨b,hb,hb'⟩ := Metric.eventually_nhds_iff.mp hfix
  refine ⟨v,hv,min a b,lt_min ha hb,S,?_,?_⟩
  · intro x z hx hz
    exact ha' (by rw [dist_zero_right,Prod.norm_def]; exact max_lt (lt_min_iff.mp hx).1 (lt_min_iff.mp hz).1)
  · intro x hx
    exact hb' (by rw [dist_zero_right]; exact (lt_min_iff.mp hx).2)

omit [FiniteDimensional ℝ X] [CompleteSpace U] in
lemma path {t e d : ℝ} (ht : 0 < t) (he : 0 < e) (he' : e ≤ M.radius t)
    (J : M.Chart t e) (hd : 0 < d) :
    ∃ b : ℝ → U, Continuous b ∧ b 0 = 0 ∧ b 1 = J.v ∧ ∃ a > 0,
      ∀ r : ℝ, ‖b r‖ < e ∧ ∀ x : X, ‖x‖ < a →
        ‖M.F t x (b r)‖ < d ∧ ‖M.G t x (b r)‖ < d := by
  obtain ⟨a,ha,h⟩ := M.tube t ht d hd
  let S := {v : U | ‖v‖ < e ∧ ∀ x : X, ‖x‖ < a → ‖M.F t x v‖ < d ∧ ‖M.G t x v‖ < d}
  have hJ := J.hv
  unfold compZero at hJ
  have conn : M.i J.v ∈ connectedComponentIn (M.i '' M.fibre t e) (M.i 0) := by simpa using hJ
  have hj : JoinedIn S 0 J.v := by
    apply approximate_path M.i (M.fibre t e) (e := e) (M.zeroMem ht he) (M.compMem J.hv) conn _ ha
    · intro u hu v hv hw
      have nv : ‖v‖ < e := by simpa using hv
      exact ⟨nv,h u v (hu.1.trans_le he') (nv.trans_le he') hu.2 hw⟩
    · intro u hu v hv
      exact (convex_ball (0:U) e).segment_subset (by simpa using hu.1) (by simpa using hv.1)
  obtain ⟨b,hb⟩ := hj
  exact ⟨b.extend,b.continuous_extend,b.extend_zero,b.extend_one,a,ha,fun r =>
    hb (Set.projIcc 0 1 zero_le_one r)⟩

end Flow
end Loops
