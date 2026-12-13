import Loops.Base
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

variable {X U V : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
open Module Function


theorem splitSurj [FiniteDimensional ℝ X] (L : U →L[ℝ] X) (h : Surjective L) :
    ∃ A : X →L[ℝ] U, ∀ x, L (A x) = x := by
  obtain ⟨A,hA⟩ := L.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr h)
  exact ⟨A.toContinuousLinearMap, fun x => DFunLike.congr_fun hA x⟩

/-- Solve by adding a perturbation in fixed directions A. The solution
    coefficient vanishes on the *entire* nearby graph, not just at p. -/
theorem correction [CompleteSpace U] [CompleteSpace X]
    (f : U → X) (hf : ContDiff ℝ 1 f) (p : U) (A : X →L[ℝ] U)
    (hA : ∀ y, fderiv ℝ f p (A y) = y) :
    ∃ c : U × X → X, ContDiffAt ℝ 1 c (p, f p) ∧
      (∀ᶠ q in 𝓝 (p,f p), f (q.1 + A (c q)) = q.2) ∧
      (∀ᶠ u in 𝓝 p, c (u,f u) = 0) := by
  let M : U × X →L[ℝ] U := ContinuousLinearMap.fst ℝ U X +
    A.comp (ContinuousLinearMap.snd ℝ U X)
  let D := fderiv ℝ f p
  let L := (ContinuousLinearMap.fst ℝ U X).prod (D.comp M)
  have eval (u : U) (x : X) : L (u,x) = (u,D u + x) := by
    change (_, D (u + A x)) = _
    rw [map_add,show D (A x) = x from hA x]
    rfl
  have hi : Injective L := by
    rintro ⟨u,x⟩ ⟨v,y⟩ h
    rw [eval,eval,Prod.mk.injEq] at h
    obtain ⟨rfl,h⟩ := h
    rw [add_left_cancel h]
  have hs : Surjective L := by
    rintro ⟨u,x⟩
    exact ⟨(u,x-D u),by rw [eval,add_sub_cancel]⟩
  let e := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hs)
  let G := fun q : U × X => (q.1, f (M q))
  let a : U × X := (p,0)
  have hM : M a = p := show p + A 0 = p by simp
  have hG : G a = (p, f p) := by simp [G,hM,show a.1 = p from rfl]
  have cg : ContDiff ℝ 1 G := contDiff_fst.prodMk (hf.comp M.contDiff)
  have dg : HasFDerivAt G (e : U × X →L[ℝ] U × X) a := by
    have d : HasFDerivAt f D (M a) := hM.symm ▸ (hf.differentiable le_rfl p).hasFDerivAt
    exact hasFDerivAt_fst.prodMk (d.comp a M.hasFDerivAt)
  let B := cg.contDiffAt.toOpenPartialHomeomorph G dg le_rfl
  let J := cg.contDiffAt.localInverse dg le_rfl
  have ha : a ∈ B.source := cg.contDiffAt.mem_toOpenPartialHomeomorph_source dg le_rfl
  have hj : ContDiffAt ℝ 1 J (G a) := cg.contDiffAt.to_localInverse dg le_rfl
  have hjl : ∀ᶠ q in 𝓝 a, J (G q) = q := B.eventually_left_inverse ha
  have hjr : ∀ᶠ q in 𝓝 (G a), G (J q) = q := B.eventually_right_inverse (B.map_source ha)
  rw [hG] at hj hjr
  refine ⟨fun q => (J q).2, hj.snd, ?_, ?_⟩
  · filter_upwards [hjr] with q hq
    have eq : (J q).1 = q.1 := (show (G (J q)).1 = q.1 from congrArg Prod.fst hq)
    rw [← eq]
    exact (show (G (J q)).2 = q.2 from congrArg Prod.snd hq)
  · have ht : Tendsto (fun u : U => (u,(0:X))) (𝓝 p) (𝓝 a) :=
      (continuous_id.prodMk continuous_const).tendsto _
    filter_upwards [ht.eventually hjl] with u hu
    have eq : G (u,0) = (u,f u) := by change (u,f (u + A 0)) = _; simp
    rw [← eq,hu]

end Loops
