import Loops.Rank
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

variable {X U V : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
open Module Function


variable [CompleteSpace U] [FiniteDimensional ℝ X]

/-- Local maximal rank and openness at a *single* point imply full rank.
    The source can be infinite dimensional. -/
theorem openRank (f : U → X) (hf : ContDiff ℝ 1 f) (p : U) (hp : f p = 0)
    (ho : ∀ s ∈ 𝓝 p, f '' s ∈ 𝓝 (0 : X))
    (hm : ∀ᶠ u in 𝓝 p, rk f u ≤ rk f p) :
    Surjective (fderiv ℝ f p) := by
  let L := fderiv ℝ f p
  let W := LinearMap.range L
  letI : CompleteSpace W := FiniteDimensional.complete ℝ W
  obtain ⟨R₀,hR⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  let R := R₀.toContinuousLinearMap
  have left (w : W) : R w.val = w := DFunLike.congr_fun hR w
  let g := R ∘ f
  have hg : ContDiff ℝ 1 g := R.contDiff.comp hf
  have df := hf.differentiable le_rfl
  have dg (u : U) : fderiv ℝ g u = R.comp (fderiv ℝ f u) :=
    (R.hasFDerivAt.comp u (df u).hasFDerivAt).fderiv
  have surj : Surjective (fderiv ℝ g p) := by
    rw [dg]
    rintro ⟨_,u,rfl⟩
    exact ⟨u,left ⟨L u,u,rfl⟩⟩
  obtain ⟨A,hA⟩ := splitSurj _ surj
  obtain ⟨c,hc,he,hz⟩ := correction g hg p A hA
  have gp : g p = 0 := by simp [g,hp]
  rw [gp] at hc he
  let B := fun q : U × W => q.1 + A (c q)
  let k := fun u : U => B (u,0)
  have kp : k p = p := by
    have h := hz.self_of_nhds
    rw [gp] at h
    simp [k,B,h]
  have cb : ContDiffAt ℝ 1 B (p,0) :=
    contDiffAt_fst.add (A.contDiff.contDiffAt.comp _ hc)
  have ck : ContDiffAt ℝ 1 k p := cb.comp p (contDiffAt_id.prodMk contDiffAt_const)
  have ht : Tendsto (fun u : U => (u,(0:W))) (𝓝 p) (𝓝 (p,0)) :=
    (continuous_id.prodMk continuous_const).tendsto _
  have eq : ∀ᶠ u in 𝓝 p, g (k u) = 0 := ht.eventually he
  have hsu : ∀ᶠ u in 𝓝 p, Surjective (R.comp (fderiv ℝ f (k u))) := by
    filter_upwards [ht.eventually (eventually_eventually_nhds.mpr he),
      ht.eventually (cb.eventually (by simp))] with u hu hdu
    rw [← dg]
    have tt : Tendsto (fun w : W => (u,w)) (𝓝 0) (𝓝 (u,0)) :=
      (continuous_const.prodMk continuous_id).tendsto _
    apply sectionSurj g (fun w => B (u,w)) 0 (hg.differentiable le_rfl _)
    · exact (hdu.differentiableAt le_rfl).comp 0
        (differentiableAt_const _ |>.prodMk differentiableAt_id)
    · exact tt.eventually hu
  have tm : Tendsto k (𝓝 p) (𝓝 p) := by simpa only [kp] using ck.continuousAt.tendsto
  have const : ∀ᶠ u in 𝓝 p, (f ∘ k) u = (f ∘ k) p := by
    apply locally_const
    filter_upwards [hsu,tm.eventually hm,ck.eventually (by simp),
      eventually_eventually_nhds.mpr eq] with u su mu du eu
    have dh := (df (k u)).hasFDerivAt.comp u (du.differentiableAt le_rfl).hasFDerivAt
    refine ⟨dh.differentiableAt, ?_⟩
    have ze : (fun _ : U => (0:W)) =ᶠ[𝓝 u] R ∘ (f ∘ k) := Filter.EventuallyEq.symm eu
    have zd := ((R.hasFDerivAt.comp u dh).congr_of_eventuallyEq ze).unique
      (hasFDerivAt_const (0:W) u)
    rw [dh.fderiv]
    apply ContinuousLinearMap.ext
    intro v
    exact proj_inj _ _ mu su (fderiv ℝ k u v) (DFunLike.congr_fun zd v)
  have fiber : ∀ᶠ x in 𝓝 (0:X), R x = 0 → x = 0 := by
    filter_upwards [ho _ (const.and hz)] with x hx
    obtain ⟨u,⟨hu,zu⟩,rfl⟩ := hx
    intro h
    have gu : g u = 0 := h
    rw [gu] at zu
    have ku : k u = u := by simp [k,B,zu]
    simpa [Function.comp_apply,ku,kp,hp] using hu
  have inj : Injective R := by
    apply (injective_iff_map_eq_zero R).mpr
    intro x hx
    have ht' : Tendsto (fun t : ℝ => t • x) (𝓝 0) (𝓝 (0:X)) := by
      simpa using (continuous_id.smul (continuous_const (y := x))).tendsto (0:ℝ)
    obtain ⟨t,h0,h1⟩ := ((ht'.eventually fiber).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ))) |>.and self_mem_nhdsWithin).exists
    exact (smul_eq_zero.mp (h0 (by simp [hx]))).resolve_left (ne_of_gt h1)
  intro x
  obtain ⟨u,hu⟩ := surj (R x)
  rw [dg] at hu
  exact ⟨u,inj hu⟩

end Loops
