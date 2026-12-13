import Loops.Correction
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

variable {X U V : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
open Module Function


variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
def rk (f : U → X) (u : U) := finrank ℝ (LinearMap.range (fderiv ℝ f u))

lemma rk_le [FiniteDimensional ℝ X] (f : U → X) (p : U) :
    rk f p ≤ finrank ℝ X := Submodule.finrank_le _

lemma fullRank [FiniteDimensional ℝ X] (f : U → X) (p : U) :
    finrank ℝ X ≤ rk f p ↔ Surjective (fderiv ℝ f p) := by
  rw [← LinearMap.range_eq_top]
  constructor
  · exact fun h => Submodule.eq_top_of_finrank_eq (le_antisymm (rk_le f p) h)
  · intro h
    unfold rk
    rw [h]
    simp

lemma factorRank [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (g : V → Y) (f : U → X) (H : V → U) (G : X → Y) (p : V)
    (dH : DifferentiableAt ℝ H p) (df : DifferentiableAt ℝ f (H p))
    (dG : DifferentiableAt ℝ G (f (H p)))
    (he : g =ᶠ[𝓝 p] G ∘ (f ∘ H)) : rk g p ≤ rk f (H p) := by
  have eq := ((dG.hasFDerivAt.comp p (df.hasFDerivAt.comp p dH.hasFDerivAt)).congr_of_eventuallyEq he).fderiv
  unfold rk
  rw [eq]
  let A := (fderiv ℝ G (f (H p))).toLinearMap
  let B := (fderiv ℝ f (H p)).toLinearMap
  let C := (fderiv ℝ H p).toLinearMap
  change finrank ℝ (LinearMap.range (A.comp (B.comp C))) ≤ finrank ℝ (LinearMap.range B)
  rw [LinearMap.range_comp]
  exact (Submodule.finrank_map_le A _).trans
    (Submodule.finrank_mono (LinearMap.range_comp_le_range C B))

lemma sectionSurj (f : U → X) (g : X → U) (z : X)
    (df : DifferentiableAt ℝ f (g z)) (dg : DifferentiableAt ℝ g z)
    (he : ∀ᶠ y in 𝓝 z, f (g y) = y) : Surjective (fderiv ℝ f (g z)) := by
  have hh : id =ᶠ[𝓝 z] f ∘ g := Filter.EventuallyEq.symm he
  have hd := ((df.hasFDerivAt.comp z dg.hasFDerivAt).congr_of_eventuallyEq hh).fderiv
  rw [fderiv_id] at hd
  exact fun x => ⟨fderiv ℝ g z x, DFunLike.congr_fun hd.symm x⟩

/-- A surjective projection on a space of at most the target dimension
    cannot kill any nonzero vector of that space. -/
lemma proj_inj [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (L : U →L[ℝ] X) (R : X →L[ℝ] Y)
    (hr : finrank ℝ (LinearMap.range L) ≤ finrank ℝ Y) (hs : Surjective (R.comp L))
    (v : U) (hv : R (L v) = 0) : L v = 0 := by
  let W := LinearMap.range L
  let B := R.toLinearMap.comp W.subtype
  have sb : Surjective B := by
    intro y
    obtain ⟨u,hu⟩ := hs y
    exact ⟨⟨L u, u,rfl⟩,hu⟩
  have le : finrank ℝ Y ≤ finrank ℝ W := by
    have h := B.finrank_range_le
    rw [LinearMap.range_eq_top.mpr sb] at h
    simpa using h
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm hr le) (f := B)).mpr sb
  have hz : (⟨L v, v, rfl⟩ : W) = 0 := hi (hv.trans (map_zero B).symm)
  exact congrArg Subtype.val hz

lemma locally_const (g : U → X) (p : U)
    (h : ∀ᶠ u in 𝓝 p, DifferentiableAt ℝ g u ∧ fderiv ℝ g u = 0) :
    ∀ᶠ u in 𝓝 p, g u = g p := by
  obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [ball_mem_nhds p hr] with u hu
  apply (convex_ball p r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) _ _ hu (mem_ball_self hr)
  · exact fun x hx => (hh hx).1.differentiableWithinAt
  · exact fun x hx => (fderivWithin_of_isOpen isOpen_ball hx).trans (hh hx).2

end Loops
