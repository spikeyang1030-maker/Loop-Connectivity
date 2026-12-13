import Loops.Global
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

open MeasureTheory
open scoped ENNReal
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
namespace PathSpace

namespace Fields
variable [CompleteSpace X] (D : Fields X W)

def timedResidual (q : (ℝ × X × Ctrl W 1) × C(I,X)) :=
  D.residual q.1.1 0 (q.1.2,q.2)

theorem timedResidual_smooth : ContDiff ℝ 1 D.timedResidual := by
  let g : ((ℝ × X × Ctrl W 1) × C(I,X)) → C(I,X) × Ctrl W 1 := fun q => (q.2,q.1.2.2)
  have cg : ContDiff ℝ 1 g := contDiff_snd.prodMk contDiff_fst.snd.snd
  have h := (D.increment_smooth 1).comp cg
  let Z : X →L[ℝ] C(I,X) := constPath
  have c : ContDiff ℝ 1 (fun q : (ℝ × X × Ctrl W 1) × C(I,X) => q.1.2.1) := contDiff_fst.snd.fst
  have l : ContDiff ℝ 1 (fun q : (ℝ × X × Ctrl W 1) × C(I,X) => q.2) := contDiff_snd
  have T : ContDiff ℝ 1 (fun q : (ℝ × X × Ctrl W 1) × C(I,X) => q.1.1) := contDiff_fst.fst
  have eq : D.timedResidual = fun q => q.2 - (Z q.1.2.1 + q.1.1 • D.increment 1 q.2 q.1.2.2) := by
    funext q
    unfold timedResidual residual
    simp only [D.increment_start,map_zero,sub_zero]
    simp only [increment,one_smul,Z]
  rw [eq]
  exact l.sub ((Z.contDiff.comp c).add (T.smul h))

namespace WellPosed
variable [CompleteSpace W] {D} (H : D.WellPosed)

theorem clockSmooth : ContDiff ℝ 1 (fun q : ℝ × X × Ctrl W 1 => H.sol q.1 0 q.2) := by
  apply solution_smooth D.timedResidual D.timedResidual_smooth _
    (fun q => H.solves q.1 0 q.2) (fun q y h => H.single (T := q.1) (b := 0) (p := q.2) h)
  intro q
  let y := H.sol q.1 0 q.2
  let g := fun w : C(I,X) => (q,w)
  let f := fun w : C(I,X) => (q.2,w)
  have dg : HasFDerivAt g (ContinuousLinearMap.inr ℝ (ℝ × X × Ctrl W 1) C(I,X)) y :=
    (hasFDerivAt_const q y).prodMk (hasFDerivAt_id _)
  have df : HasFDerivAt f (ContinuousLinearMap.inr ℝ (X × Ctrl W 1) C(I,X)) y :=
    (hasFDerivAt_const q.2 y).prodMk (hasFDerivAt_id _)
  have d1 := (D.timedResidual_smooth.differentiable le_rfl (g y)).hasFDerivAt.comp y dg
  have d2 := ((D.residual_smooth q.1 0).differentiable le_rfl (f y)).hasFDerivAt.comp y df
  let R := fderiv ℝ D.timedResidual (q,y)
  let L := R.comp (ContinuousLinearMap.inr ℝ (ℝ × X × Ctrl W 1) C(I,X))
  have bij : Function.Bijective L := by
    rw [show L = _ from d1.unique d2]
    exact H.variational _ _ _ _ (H.solves q.1 0 q.2)
  let E := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr bij.1)
    (LinearMap.range_eq_top.mpr bij.2)
  exact ⟨E.symm.toContinuousLinearMap,fun w => E.apply_symm_apply w⟩

omit [CompleteSpace X] [NormedSpace ℝ X] in
lemma onTimes {Y Z : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    (F : ℝ × X × Y → Z) (hf : Continuous F) (h0 : ∀ t, F (t,0,0) = 0)
    {R r : ℝ} (hr : 0 < r) : ∃ δ > 0,
      ∀ T ∈ Icc 0 R, ∀ x : X, ∀ u : Y, ‖x‖ < δ → ‖u‖ < δ → ‖F (T,x,u)‖ < r := by
  let O := {q : ℝ × X × Y | ‖F q‖ < r}
  have ho : IsOpen O := isOpen_lt hf.norm continuous_const
  have sub : Icc 0 R ×ˢ ({0} : Set (X × Y)) ⊆ O := by
    rintro ⟨t,p⟩ ⟨_,hp⟩
    change p = 0 at hp
    subst p
    change ‖F (t,0,0)‖ < _
    rwa [h0,norm_zero]
  obtain ⟨A,B,_,hB,hA,hz,h⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton ho sub
  have hn : B ∈ 𝓝 (0:X × Y) := hB.mem_nhds (hz rfl)
  obtain ⟨d,hd,he⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨d,hd,?_⟩
  intro t ht x u hx hu
  have hm : (x,u) ∈ ball (0:X × Y) d := by
    rw [mem_ball,dist_zero_right,Prod.norm_def]; exact max_lt hx hu
  exact h (show (t,x,u) ∈ A ×ˢ B from ⟨hA ht,he hm⟩)

lemma smallOn {R r : ℝ} (hr : 0 < r) : ∃ δ > 0,
    ∀ T ∈ Icc 0 R, ∀ x : X, ∀ u : Ctrl W 1, ‖x‖ < δ → ‖u‖ < δ → ‖H.sol T 0 (x,u)‖ < r :=
  onTimes (fun q : ℝ × X × Ctrl W 1 => H.sol q.1 0 q.2) H.clockSmooth.continuous
    (fun t => H.stationary t 0) hr

end WellPosed
end Fields
end PathSpace
end Loops
