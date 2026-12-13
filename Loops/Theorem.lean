import Loops.Transport
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

open MeasureTheory
open scoped ENNReal
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
namespace PathSpace
namespace Local

/-- Standard drift + input notation. The differentiability assumptions
    concern only a neighbourhood of the equilibrium. -/
def affine (f : X → X) (G : X → W →L[ℝ] X) (hf : ContDiffAt ℝ 1 f 0)
    (hG : ContDiffAt ℝ 1 G 0) (hz : f 0 = 0) : Local X W where
  A := fun x => (ContinuousLinearMap.fst ℝ ℝ W).smulRight (f x) +
    (G x).comp (ContinuousLinearMap.snd ℝ ℝ W)
  c1 := (contDiffAt_const.smulRight hf).add (hG.clm_comp contDiffAt_const)
  equilibrium := by
    change (1:ℝ) • f 0 + (G 0) 0 = 0
    simp [hz]

lemma affine_apply (f : X → X) (G : X → W →L[ℝ] X) (hf : ContDiffAt ℝ 1 f 0)
    (hG : ContDiffAt ℝ 1 G 0) (hz : f 0 = 0) (x : X) (v : W) :
    (affine f G hf hG hz).A x (1,v) = f x + G x v := by
  change (1:ℝ) • f x + G x v = _
  rw [one_smul]

variable [FiniteDimensional ℝ X] [CompleteSpace W] (P : Local X W)

/-- In particular the use of a totalised endpoint in the definition of
    regularity cannot create spurious regular returns near the equilibrium. -/
theorem endpoint_near (p : ℝ≥0∞) [Fact (1 ≤ p)] {T : ℝ} (ht : 0 < T) :
    ∃ d > 0, ∀ x : X, ∀ u : Ctrl W p, ‖x‖ < d → ‖u‖ < d →
      (∃! y, P.traj T x (inclusion u) y) ∧
      ContDiffAt ℝ 1 (Function.uncurry (P.endpoint (p := p) T)) (x,u) := by
  letI := FiniteDimensional.complete ℝ X
  obtain ⟨J⟩ := P.cutoff
  obtain ⟨d,hd,h⟩ := J.H.smallOn (R := T) J.pos
  have real (x : X) (u : Ctrl W p) (hx : ‖x‖ < d) (hu : ‖u‖ < d) :=
    J.same (h T ⟨ht.le,le_rfl⟩ x _ hx ((inclusion_le u).trans_lt hu))
  refine ⟨d,hd,?_⟩
  intro x u hx hu
  refine ⟨⟨_,(real x u hx hu _).mpr rfl,fun y hy => (real x u hx hu y).mp hy⟩,?_⟩
  refine ((J.M p).smooth T ht).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.norm.continuousAt.eventually_lt continuousAt_const
    (show ‖(x,u).1‖ < d from hx),
    continuous_snd.norm.continuousAt.eventually_lt continuousAt_const
    (show ‖(x,u).2‖ < d from hu)] with q h1 h2
  have act (z : X) : P.reaches T q.1 q.2 z ↔ (J.M p).F T q.1 q.2 = z := by
    unfold reaches
    simp only [real q.1 q.2 h1 h2,exists_eq_left]; rfl
  have ex : ∃ z, P.reaches T q.1 q.2 z := ⟨_,(act _).mpr rfl⟩
  change P.endpoint T q.1 q.2 = _
  rw [endpoint,dif_pos ex]
  exact ((act _).mp ex.choose_spec).symm

/-- The regular return lemma for the unmodified local coefficients. -/
theorem regularReturn (stlc : P.STLC) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (t : ℝ) (ht : 0 < t) (e : ℝ) (he : 0 < e) :
    ∃ v ∈ P.fibre p t e, P.regular t 0 v := by
  letI := FiniteDimensional.complete ℝ X
  obtain ⟨J⟩ := P.cutoff
  obtain ⟨d,hd,_,inc,reg⟩ := J.compare p ht he
  obtain ⟨v,hv,rv⟩ := (J.M p).regularReturn (J.N.small (J.stlc stlc) p) t ht d hd
  exact ⟨v,inc hv,(reg _ hv.1).mpr rv⟩

/-- No controllability hypothesis is needed to pass from D to joint
    steering with a surjective derivative off the zero pair. -/
theorem D_to_E (p : ℝ≥0∞) [Fact (1 ≤ p)] (hd : P.D p) : P.E p := by
  letI := FiniteDimensional.complete ℝ X
  obtain ⟨J⟩ := P.cutoff
  exact J.lowerE ((J.M p).D_E (J.liftD hd))

/-- All five properties concern the original system. The theorem takes no
    solution operator, rank lemma, implicit section, or cut-off as an input. -/
theorem five (stlc : P.STLC) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (P.A_null p ↔ P.B p) ∧ (P.B p ↔ P.C p) ∧ (P.C p ↔ P.D p) ∧
    (P.D p ↔ P.E p) ∧ (P.E p ↔ P.A_null p) ∧ (P.A_null p ↔ P.D p) ∧ (P.Joint p ↔ P.E p) := by
  letI := FiniteDimensional.complete ℝ X
  obtain ⟨J⟩ := P.cutoff
  have ab : P.A_null p → P.B p := fun h =>
    J.lowerB ((J.M p).A_B (J.N.cuts p) (J.liftA h))
  have bc : P.B p → P.C p := P.B_C
  have cd : P.C p → P.D p := fun h =>
    J.lowerD ((J.M p).C_D (J.N.small (J.stlc stlc) p) (J.liftC h))
  have de := P.D_to_E p
  have ej : P.E p → P.Joint p := P.E_Joint
  have ja : P.Joint p → P.A_null p := P.Joint_A
  have ea := ja ∘ ej
  have ad := cd ∘ bc ∘ ab
  exact ⟨⟨ab,ea ∘ de ∘ cd ∘ bc⟩,⟨bc,ab ∘ ea ∘ de ∘ cd⟩,⟨cd,bc ∘ ab ∘ ea ∘ de⟩,
    ⟨de,ad ∘ ea⟩,⟨ea,de ∘ ad⟩,⟨ad,ea ∘ de⟩,⟨de ∘ ad ∘ ja,ej⟩⟩

theorem infinity (stlc : P.STLC) : P.A_null ∞ ↔ P.D ∞ :=
  (P.five stlc ∞).2.2.2.2.2.1

theorem one (stlc : P.STLC) : P.A_null 1 ↔ P.D 1 :=
  (P.five stlc 1).2.2.2.2.2.1

/-- The C² case requested in the original note, with the drift and input
    matrix supplied separately. -/
theorem affineC2 (f : X → X) (G : X → W →L[ℝ] X)
    (hf : ContDiffAt ℝ 2 f 0) (hG : ContDiffAt ℝ 2 G 0) (hz : f 0 = 0)
    (stlc : (affine f G (hf.of_le (by norm_num)) (hG.of_le (by norm_num)) hz).STLC)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    let Q := affine f G (hf.of_le (by norm_num)) (hG.of_le (by norm_num)) hz
    (Q.A_null p ↔ Q.B p) ∧ (Q.B p ↔ Q.C p) ∧ (Q.C p ↔ Q.D p) ∧
    (Q.D p ↔ Q.E p) ∧ (Q.E p ↔ Q.A_null p) ∧ (Q.A_null p ↔ Q.D p) ∧
    (Q.Joint p ↔ Q.E p) :=
  five _ stlc p

end Local
end PathSpace
end Loops
