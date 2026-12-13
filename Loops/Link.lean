import Loops.Base
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

variable {X U : Type*} [NormedAddCommGroup X] [NormedAddCommGroup U]

/-- A local family of exact sections. All parameter values share the same
    neighbourhood of endpoint pairs. The map outside the strip is irrelevant. -/
def Link (P : X → U → Prop) (f g : X → U) : Prop :=
  ∃ H : ℝ × X → U, ∀ᶠ x in 𝓝 (0 : X),
    H (0,x) = f x ∧ H (1,x) = g x ∧
    ∀ t ∈ Icc (0:ℝ) 1, ContinuousAt H (t,x) ∧ P x (H (t,x))

variable {P : X → U → Prop} {f g h : X → U}

lemma Link.symm (l : Link P f g) : Link P g f := by
  obtain ⟨H,hh⟩ := l
  refine ⟨fun p => H (1-p.1,p.2), ?_⟩
  filter_upwards [hh] with x hx
  refine ⟨by simpa using hx.2.1, by simpa using hx.1, ?_⟩
  rintro t ⟨h0,h1⟩
  have ht := hx.2.2 (1-t) ⟨by linarith, by linarith⟩
  exact ⟨ht.1.comp (f := fun p : ℝ × X => (1-p.1,p.2)) (by fun_prop), ht.2⟩

lemma Link.mono {R : X → U → Prop} (l : Link P f g)
    (hpr : ∀ x u, P x u → R x u) : Link R f g := by
  obtain ⟨H,hh⟩ := l
  refine ⟨H, ?_⟩
  filter_upwards [hh] with x hx
  exact ⟨hx.1, hx.2.1, fun t ht => ⟨(hx.2.2 t ht).1, hpr _ _ (hx.2.2 t ht).2⟩⟩

lemma pasteAt {Z : Type*} [TopologicalSpace Z] {z : Z} {S T : Set Z}
    {F G H : Z → U} (hs : S ∪ T ∈ 𝓝 z) (hf : ContinuousAt F z) (hg : ContinuousAt G z)
    (hl : ∀ᶠ x in 𝓝 z, x ∈ S → H x = F x)
    (hr : ∀ᶠ x in 𝓝 z, x ∈ T → H x = G x)
    (hz : z ∈ S ∩ T) : ContinuousAt H z := by
  have ha : ContinuousWithinAt H S z := by
    refine hf.continuousWithinAt.congr_of_eventuallyEq ?_ (hl.self_of_nhds hz.1)
    filter_upwards [hl.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hx' using hx hx'
  have hb : ContinuousWithinAt H T z := by
    refine hg.continuousWithinAt.congr_of_eventuallyEq ?_ (hr.self_of_nhds hz.2)
    filter_upwards [hr.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hx' using hx hx'
  exact (ha.union hb).continuousAt hs

lemma Link.trans (l : Link P f g) (r : Link P g h) : Link P f h := by
  obtain ⟨F,hF⟩ := l
  obtain ⟨G,hG⟩ := r
  let A := fun p : ℝ × X => F (2*p.1,p.2)
  let B := fun p : ℝ × X => G (2*p.1-1,p.2)
  let H := fun p : ℝ × X => if 2*p.1 ≤ 1 then A p else B p
  refine ⟨H, ?_⟩
  have seam : ∀ᶠ x in 𝓝 (0:X), F (1,x) = G (0,x) := by
    filter_upwards [hF,hG] with x hx hy using hx.2.1.trans hy.1.symm
  filter_upwards [hF,hG,eventually_eventually_nhds.mpr seam] with x hx hy hs
  refine ⟨by simp [H,A,hx.1], by norm_num [H,B,hy.2.1], ?_⟩
  rintro t ⟨ht,ht'⟩
  have ca (ha : 2*t ≤ 1) : ContinuousAt A (t,x) ∧ P x (A (t,x)) := by
    have ha' := hx.2.2 (2*t) ⟨by linarith, ha⟩
    exact ⟨ha'.1.comp (f := fun p : ℝ × X => (2*p.1,p.2)) (by fun_prop), ha'.2⟩
  have cb (hb : 1 ≤ 2*t) : ContinuousAt B (t,x) ∧ P x (B (t,x)) := by
    have hb' := hy.2.2 (2*t-1) ⟨by linarith, by linarith⟩
    exact ⟨hb'.1.comp (f := fun p : ℝ × X => (2*p.1-1,p.2)) (by fun_prop), hb'.2⟩
  have ct : ContinuousAt (fun p : ℝ × X => 2*p.1) (t,x) := by fun_prop
  rcases lt_trichotomy (2*t) 1 with hlt|he|hgt
  · refine ⟨(ca hlt.le).1.congr_of_eventuallyEq ?_, by simpa [H,hlt.le] using (ca hlt.le).2⟩
    filter_upwards [ct.eventually_lt continuousAt_const hlt] with p hp using if_pos hp.le
  · refine ⟨?_, by simpa [H,he] using (ca he.le).2⟩
    apply pasteAt (S := {p : ℝ × X | 2*p.1 ≤ 1}) (T := {p | 1 ≤ 2*p.1})
      _ (ca he.le).1 (cb he.ge).1 _ _ ⟨he.le,he.ge⟩
    · exact Filter.Eventually.of_forall fun p => le_total (2*p.1) 1
    · exact Filter.Eventually.of_forall fun p hp => if_pos hp
    · filter_upwards [(continuous_snd.tendsto (t,x)).eventually hs] with p hp
      intro le
      change 1 ≤ 2*p.1 at le
      by_cases hl : 2*p.1 ≤ 1
      · simp [H,A,B,le_antisymm hl le, hp]
      · exact if_neg hl
  · refine ⟨(cb hgt.le).1.congr_of_eventuallyEq ?_, by simpa [H,not_le.mpr hgt] using (cb hgt.le).2⟩
    filter_upwards [continuousAt_const.eventually_lt ct hgt] with p hp using if_neg (not_le.mpr hp)

end Loops
