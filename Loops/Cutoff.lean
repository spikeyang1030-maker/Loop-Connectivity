import Loops.Global
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

open MeasureTheory
open scoped ENNReal
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
namespace PathSpace

open scoped NNReal

/-- A matrix of vector fields only assumed C¹ near 0. The values of A outside
    that neighbourhood can be arbitrary. -/
structure Local (X W : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] where
  A : X → (ℝ × W) →L[ℝ] X
  c1 : ContDiffAt ℝ 1 A 0
  equilibrium : A 0 (1,0) = 0

namespace Local
variable (P : Local X W)

def traj (T : ℝ) (x : X) (u : Ctrl W 1) (y : C(I,X)) : Prop :=
  let r := fun t => P.A (y (sample t)) (1,u t)
  Integrable r clockMeasure ∧
    ∀ a : I, y a = x + T • ∫ s in Iic (a:ℝ), r s ∂clockMeasure

def STLC : Prop := ∀ ε > 0, ∃ δ > 0, ∀ x z : X, ‖x‖ < δ → ‖z‖ < δ →
  ∃ u : Ctrl W ∞, ‖u‖ ≤ ε ∧ ∃ y, P.traj ε x (inclusion u) y ∧ y 1 = z

structure Extension where
  D : Fields X W
  L : ℝ≥0
  lip : LipschitzWith L D.A
  r : ℝ
  pos : 0 < r
  agrees : ∀ x : X, ‖x‖ ≤ r → P.A x = D.A x

lemma smoothExtension {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ X] (A : X → Y) (hc : ContDiffAt ℝ 1 A 0) :
    ∃ (B : X → Y) (L : ℝ≥0) (r : ℝ), ContDiff ℝ 1 B ∧ LipschitzWith L B ∧
      0 < r ∧ ∀ x, ‖x‖ ≤ r → A x = B x := by
  obtain ⟨R,hR,h⟩ := Metric.eventually_nhds_iff.mp (hc.eventually (by simp))
  let f : ContDiffBump (0:X) := ⟨R/4,R/2,by linarith,by linarith⟩
  let B := fun x => f x • A x
  have local_eq : ∀ x : X, ‖x‖ ≤ R/4 → A x = B x := by
    intro x hx
    have he := f.one_of_mem_closedBall (x := x) (by rwa [mem_closedBall,dist_zero_right])
    simp [B,he]
  have smooth : ContDiff ℝ 1 B := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : dist x 0 < R
    · exact f.contDiffAt.smul (h hx)
    · apply (contDiffAt_const (c := (0 : Y))).congr_of_eventuallyEq
      have hr : f.rOut < dist x 0 := by change R/2 < _; linarith
      filter_upwards [continuousAt_const.eventually_lt
        (continuousAt_id.dist (continuousAt_const (y := (0:X)))) hr] with y hy
      simp [B,f.zero_of_le_dist (x := y) hy.le]
  have comp : HasCompactSupport B := HasCompactSupport.smul_right (f' := A) f.hasCompactSupport
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport comp smooth le_rfl
  exact ⟨B,L,R/4,smooth,hL,by linarith,local_eq⟩

lemma cutoff [FiniteDimensional ℝ X] : Nonempty P.Extension := by
  obtain ⟨B,L,r,smooth,hL,hr,local_eq⟩ := smoothExtension _ P.c1
  have z : B 0 (1,0) = 0 := by rw [← local_eq 0 (by rw [norm_zero]; linarith),P.equilibrium]
  exact ⟨⟨B,smooth,z⟩,L,hL,r,hr,local_eq⟩

end Local
end PathSpace
end Loops
