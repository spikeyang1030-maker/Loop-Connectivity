import Loops.LocalSTLC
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

variable (P : Local X W) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- Actual local return controls, viewed modulo equality almost everywhere. -/
def fibre (t e : ℝ) : Set (Ctrl W p) :=
  {u | ‖u‖ < e ∧ P.reaches t 0 u 0}

def compZero (t e : ℝ) (u : Ctrl W p) : Prop :=
  inclusion u ∈ connectedComponentIn (inclusion '' P.fibre p t e) 0

/-- Continuous null steering. Continuity away from zero is only in L¹.
    At zero the control converges in size norm. -/
def A_null : Prop := ∀ t > 0, ∃ f : X → Ctrl W p, f 0 = 0 ∧ ContinuousAt f 0 ∧
  ∀ᶠ x in 𝓝 (0:X), ContinuousAt (inclusion ∘ f) x ∧ P.reaches t x (f x) 0

/-- Pointed homotopy from zero to the padded loop, in the relative L¹ topology. -/
def B : Prop := ∀ t > 0, ∀ s > 0, ∀ e > 0, ∃ d > 0, ∃ H : I × Ctrl W 1 → Ctrl W 1,
  ContinuousOn H (univ ×ˢ (inclusion '' P.fibre p t d)) ∧
  (∀ a : I, H (a,0) = 0) ∧
  ∀ u ∈ P.fibre p t d, H (0,inclusion u) = 0 ∧
    H (1,inclusion u) = inclusion (timed t s 1 (u,0)) ∧
    ∀ a : I, H (a,inclusion u) ∈ inclusion '' P.fibre p (t+s) e

def C : Prop := ∀ t > 0, ∀ e > 0, ∃ d > 0,
  ∀ u ∈ P.fibre p t d, P.compZero p (t+t) e (timed t t 1 (u,0))

def D : Prop := ∀ t > 0, ∀ e > 0, ∃ v, P.compZero p t e v ∧ P.regular t 0 v

def E : Prop := ∀ t > 0, ∃ S : X × X → Ctrl W p, S 0 = 0 ∧
  ∀ᶠ q in 𝓝 (0:X × X), ContinuousAt S q ∧ P.reaches t q.1 (S q) q.2 ∧
    (q ≠ 0 → P.regular t q.1 (S q))

def Joint : Prop := ∀ t > 0, ∃ S : X × X → Ctrl W p, S 0 = 0 ∧
  ∀ᶠ q in 𝓝 (0:X × X), ContinuousAt S q ∧ P.reaches t q.1 (S q) q.2

variable {p}
theorem B_C (hb : P.B p) : P.C p := by
  intro t ht e he
  obtain ⟨d,hd,H,ch,_,h⟩ := hb t ht t ht e he
  refine ⟨d,hd,?_⟩
  intro u hu
  obtain ⟨h0,h1,hi⟩ := h u hu
  let f := fun a => H (a,inclusion u)
  have cf : Continuous f := ch.comp_continuous (continuous_id.prodMk continuous_const)
    (fun _ => ⟨trivial,mem_image_of_mem _ hu⟩)
  exact (isPreconnected_range cf).subset_connectedComponentIn
    (show (0:Ctrl W 1) ∈ range f from ⟨0,h0⟩) (range_subset_iff.mpr hi) ⟨1,h1⟩

theorem E_Joint (he : P.E p) : P.Joint p := by
  intro t ht
  obtain ⟨S,h0,h⟩ := he t ht
  refine ⟨S,h0,?_⟩
  filter_upwards [h] with q hq using ⟨hq.1,hq.2.1⟩

theorem Joint_A (he : P.Joint p) : P.A_null p := by
  intro t ht
  obtain ⟨S,h0,h⟩ := he t ht
  let g : X → X × X := fun x => (x,0)
  have cg : Continuous g := continuous_id.prodMk continuous_const
  refine ⟨S ∘ g,h0,h.self_of_nhds.1.comp (f := g) cg.continuousAt,?_⟩
  filter_upwards [(cg.tendsto 0).eventually h] with x hx
  exact ⟨(inclusion (W := W) (p := p)).continuous.continuousAt.comp
    (hx.1.comp (f := g) cg.continuousAt),hx.2⟩

end Local
end PathSpace
end Loops
