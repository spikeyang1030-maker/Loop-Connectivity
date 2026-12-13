import Loops.Rank
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops


/-- Endpoint calculus after rescaling each time interval to the unit interval.
U carries the control-size norm. Observation in V induces the loop topology.
The time argument is used only at strictly positive values.
Global maps allow a cut-off outside the state neighbourhood. -/
structure Flow (X U V : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  i : U →L[ℝ] V
  inj : Function.Injective i
  F : ℝ → X → U → X
  G : ℝ → X → U → X
  zero : ∀ t > 0, F t 0 0 = 0
  undo : ∀ t > 0, ∀ x u, G t (F t x u) u = x
  redo : ∀ t > 0, ∀ z u, F t (G t z u) u = z
  smooth : ∀ t > 0, ContDiff ℝ 1 (Function.uncurry (F t))
  back : ∀ t > 0, ContDiff ℝ 1 (Function.uncurry (G t))
  join : ℝ → ℝ → U × U →L[ℝ] U
  bound : ∀ t > 0, ∀ s > 0, ∀ u v, ‖join t s (u,v)‖ ≤ ‖u‖ + ‖v‖
  compose : ∀ t > 0, ∀ s > 0, ∀ x u v, F (t+s) x (join t s (u,v)) = F s (F t x u) v
  /-- Local uniform dependence near the loop fibre in the observed norm. -/
  radius : ℝ → ℝ
  radius_pos : ∀ t > 0, 0 < radius t
  tube : ∀ t > 0, ∀ d > 0, ∃ a > 0, ∀ u v : U, ‖u‖ < radius t → ‖v‖ < radius t →
    F t 0 u = 0 → dist (i v) (i u) < a →
    ∀ x : X, ‖x‖ < a → ‖F t x v‖ < d ∧ ‖G t x v‖ < d

variable {X U V : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Flow
variable (M : Flow X U V)

/-- Consequences of small-control STLC needed for the rank argument. -/
def Small : Prop := ∀ t > 0, ∀ e > 0,
  (∀ᶠ x in 𝓝 (0:X), ∃ u, ‖u‖ < e ∧ M.F t 0 u = x) ∧
  (∀ᶠ x in 𝓝 (0:X), ∃ u, ‖u‖ < e ∧ M.F t x u = 0)

def Reg (t : ℝ) (x : X) (u : U) := Function.Surjective (fderiv ℝ (M.F t x) u)

def fibre (t e : ℝ) : Set U := {u | ‖u‖ < e ∧ M.F t 0 u = 0}

def compZero (t e : ℝ) (v : U) : Prop :=
  M.i v ∈ connectedComponentIn (M.i '' M.fibre t e) 0

/-- A. Observation-continuous null steering and smallness in the original norm. -/
def A : Prop := ∀ t > 0, ∃ f : X → U, f 0 = 0 ∧ ContinuousAt f 0 ∧
  ∀ᶠ x in 𝓝 (0:X), ContinuousAt (M.i ∘ f) x ∧ M.F t x (f x) = 0

/-- B. Strong deformation of the padding map, relative to the zero control.
    Only values on the indicated domain matter. -/
def B : Prop := ∀ t > 0, ∀ s > 0, ∀ e > 0, ∃ d > 0, ∃ H : I × V → V,
  ContinuousOn H (univ ×ˢ (M.i '' M.fibre t d)) ∧
  (∀ a : I, H (a,0) = 0) ∧
  ∀ u ∈ M.fibre t d, H (0,M.i u) = 0 ∧ H (1,M.i u) = M.i (M.join t s (u,0)) ∧
    ∀ a : I, H (a,M.i u) ∈ M.i '' M.fibre (t+s) e

/-- C. Connected components after doubling. -/
def C : Prop := ∀ t > 0, ∀ e > 0, ∃ d > 0,
  ∀ u ∈ M.fibre t d, M.compZero (t+t) e (M.join t t (u,0))

/-- D. Genuine differential regularity in the connected component of zero. -/
def D : Prop := ∀ t > 0, ∀ e > 0, ∃ v, M.compZero t e v ∧ M.Reg t 0 v

/-- E. Joint steering in the size norm, with a regular control off the origin. -/
def E : Prop := ∀ t > 0, ∃ S : X × X → U, S 0 = 0 ∧
  ∀ᶠ p in 𝓝 (0:X × X), ContinuousAt S p ∧ M.F t p.1 (S p) = p.2 ∧
    (p ≠ 0 → M.Reg t p.1 (S p))

lemma smoothAt {t : ℝ} (ht : 0 < t) (x : X) : ContDiff ℝ 1 (M.F t x) :=
  (M.smooth t ht).comp (contDiff_const.prodMk contDiff_id)

lemma backZero {t : ℝ} (ht : 0 < t) : M.G t 0 0 = 0 := by
  simpa only [M.zero t ht] using M.undo t ht 0 0

lemma zeroMem {t e : ℝ} (ht : 0 < t) (he : 0 < e) : (0:U) ∈ M.fibre t e :=
  ⟨by simpa using he, M.zero t ht⟩

lemma compMem {t e : ℝ} {v : U} (h : M.compZero t e v) : v ∈ M.fibre t e := by
  obtain ⟨u,hu,eq⟩ := connectedComponentIn_subset _ _ h
  rwa [← M.inj eq]

end Flow
end Loops
