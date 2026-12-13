import Loops.Statements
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
namespace Extension
variable [CompleteSpace X] [CompleteSpace W] {P : Local X W} (J : P.Extension)
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Both inclusions are deliberately between different radii. This avoids
    any assumption on remote or escaping solutions in the original system. -/
theorem compare (p : ℝ≥0∞) [Fact (1 ≤ p)] {t e : ℝ} (ht : 0 < t) (he : 0 < e) :
    ∃ d > 0,
      P.fibre p t d ⊆ (J.M p).fibre t e ∧ (J.M p).fibre t d ⊆ P.fibre p t e ∧
      (∀ u : Ctrl W p, ‖u‖ < d → (P.regular t 0 u ↔ (J.M p).Reg t 0 u)) := by
  obtain ⟨r,hr,h⟩ := J.germ p ht
  have h0 : ‖(0:X)‖ < r := by simpa using hr
  refine ⟨min r e,lt_min hr he,?_,?_,?_⟩
  · intro u hu
    obtain ⟨hu1,hu2⟩ := lt_min_iff.mp hu.1
    exact ⟨hu2,((h 0 u h0 hu1).1 0).mp hu.2⟩
  · intro u hu
    obtain ⟨hu1,hu2⟩ := lt_min_iff.mp hu.1
    exact ⟨hu2,((h 0 u h0 hu1).1 0).mpr hu.2⟩
  · exact fun u hu => (h 0 u h0 (lt_min_iff.mp hu).1).2

theorem liftA (h : P.A_null p) : (J.M p).A := by
  intro t ht
  obtain ⟨d,hd,g⟩ := J.germ p ht
  obtain ⟨f,f0,cf,hf⟩ := h t ht
  refine ⟨f,f0,cf,?_⟩
  have h1 : ∀ᶠ x : X in 𝓝 0, ‖x‖ < d :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using hd)
  have h2 : ∀ᶠ x : X in 𝓝 0, ‖f x‖ < d :=
    cf.norm.eventually_lt continuousAt_const (by simpa [f0] using hd)
  filter_upwards [h1,h2,hf] with x hx hu hf'
  exact ⟨hf'.1,((g _ _ hx hu).1 0).mp hf'.2⟩

theorem lowerB (h : (J.M p).B) : P.B p := by
  intro t ht s hs e he
  obtain ⟨r,hr,_,hh,_⟩ := J.compare p (add_pos ht hs) he
  obtain ⟨d,hd,H,ch,h0,hh'⟩ := h t ht s hs r hr
  obtain ⟨b,hb,hi,_,_⟩ := J.compare p ht hd
  refine ⟨b,hb,H,ch.mono (Set.prod_mono_right (image_mono hi)),h0,?_⟩
  intro u hu
  obtain ⟨h1,h2,h3⟩ := hh' u (hi hu)
  exact ⟨h1,h2,fun a => image_mono hh (h3 a)⟩

theorem liftC (h : P.C p) : (J.M p).C := by
  intro t ht e he
  obtain ⟨r,hr,hh,_,_⟩ := J.compare p (add_pos ht ht) he
  obtain ⟨d,hd,hd'⟩ := h t ht r hr
  obtain ⟨b,hb,_,hi,_⟩ := J.compare p ht hd
  exact ⟨b,hb,fun u hu => connectedComponentIn_mono 0 (image_mono hh) (hd' u (hi hu))⟩

theorem liftD (h : P.D p) : (J.M p).D := by
  intro t ht e he
  obtain ⟨r,hr,hh,_,reg⟩ := J.compare p ht he
  obtain ⟨v,hv,rv⟩ := h t ht r hr
  obtain ⟨w,hw,eq⟩ := connectedComponentIn_subset _ _ hv
  have vn : ‖v‖ < r := by rw [← inclusion_inj eq]; exact hw.1
  exact ⟨v,connectedComponentIn_mono 0 (image_mono hh) hv,(reg _ vn).mp rv⟩

theorem lowerD (h : (J.M p).D) : P.D p := by
  intro t ht e he
  obtain ⟨r,hr,_,hh,reg⟩ := J.compare p ht he
  obtain ⟨v,hv,rv⟩ := h t ht r hr
  have vn : ‖v‖ < r := ((J.M p).compMem hv).1
  exact ⟨v,connectedComponentIn_mono 0 (image_mono hh) hv,(reg _ vn).mpr rv⟩

theorem lowerE (h : (J.M p).E) : P.E p := by
  intro t ht
  obtain ⟨d,hd,g⟩ := J.germ p ht
  obtain ⟨S,h0,hS⟩ := h t ht
  refine ⟨S,h0,?_⟩
  have h1 : ∀ᶠ q : X × X in 𝓝 0, ‖q.1‖ < d :=
    continuous_fst.norm.continuousAt.eventually_lt continuousAt_const (by simpa using hd)
  have h2 : ∀ᶠ q : X × X in 𝓝 0, ‖S q‖ < d :=
    hS.self_of_nhds.1.norm.eventually_lt continuousAt_const (by simpa [h0] using hd)
  filter_upwards [h1,h2,hS] with q hx hu hs
  obtain ⟨hh,reg⟩ := g _ _ hx hu
  exact ⟨hs.1,(hh _).mpr hs.2.1,fun hn => reg.mpr (hs.2.2 hn)⟩

end Extension
end Local
end PathSpace
end Loops
