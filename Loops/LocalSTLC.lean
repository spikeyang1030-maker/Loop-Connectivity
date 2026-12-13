import Loops.BeforeExit
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

open MeasureTheory
open scoped ENNReal
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
namespace PathSpace

namespace Local.Extension
variable [CompleteSpace X] [CompleteSpace W] {P : Local X W} (E : P.Extension)

def N := E.H.system

lemma short (h : P.STLC) (T : ℝ) (ht : 0 < T) :
    ∃ a > 0, a+a < T ∧ ∃ r > 0, ∀ x z : X, ‖x‖ < r → ‖z‖ < r →
      ∃ u : Ctrl W ∞, ‖u‖ ≤ a ∧ E.N.F a x (inclusion u) = z := by
  obtain ⟨d,hd,hh⟩ := E.H.smallOn (R := T) E.pos
  let a := min d T / 3
  have ha : 0 < a := by unfold a; have := lt_min hd ht; linarith
  have ad : a < d := by unfold a; linarith [min_le_left d T]
  have at' : a+a < T := by unfold a; linarith [min_le_right d T]
  obtain ⟨r,hr,hs⟩ := h a ha
  refine ⟨a,ha,at',min r d,lt_min hr hd,?_⟩
  intro x z hx hz
  obtain ⟨u,hu,y,hy,hf⟩ := hs x z (lt_min_iff.mp hx).1 (lt_min_iff.mp hz).1
  have sm := hh a ⟨ha.le,by linarith⟩ x (inclusion u) (lt_min_iff.mp hx).2
    ((inclusion_le u).trans_lt (hu.trans_lt ad))
  rw [(E.same sm y).mp hy] at hf
  exact ⟨u,hu,hf⟩

/-- Only the short-time STLC data have to stay inside the cut-off.
    For longer times insert a wait between two such short legs. -/
theorem stlc (h : P.STLC) : E.N.STLC := by
  intro T ht
  obtain ⟨a,ha,hT,r,hr,hs⟩ := E.short h T ht
  let b := T-(a+a)
  have hb : 0 < b := sub_pos.mpr hT
  have total : T = a+b+a := by unfold b; ring
  refine ⟨r,hr,?_⟩
  intro x z hx hz
  have h0 : ‖(0:X)‖ < r := by simpa using hr
  obtain ⟨u,hu,e1⟩ := hs x 0 hx h0
  obtain ⟨v,hv,e2⟩ := hs 0 z h0 hz
  let w := timed a b 1 (u,0)
  have nw : ‖w‖ ≤ a := (timed_bound _ _ _ _ _).trans (by simpa using hu)
  refine ⟨timed (a+b) a 1 (w,v),(timed_bound _ _ _ _ _).trans
    ((add_le_add nw hv).trans hT.le),?_⟩
  rw [total,timed_observed,E.N.full (add_pos ha hb) ha]
  unfold w
  rw [timed_observed,E.N.full ha hb,e1,map_zero,E.N.zero b hb.le,e2]

/- The actual local input-to-state relation and its totalised endpoint.
    Values where no trajectory exists never supply a feasible control. -/
end Local.Extension

namespace Local
variable (P : Local X W) {p : ℝ≥0∞} [Fact (1 ≤ p)]

def reaches (t : ℝ) (x : X) (u : Ctrl W p) (z : X) : Prop :=
  ∃ y, P.traj t x (inclusion u) y ∧ y 1 = z

def endpoint (t : ℝ) (x : X) (u : Ctrl W p) : X := by
  classical
  exact if h : ∃ z, P.reaches t x u z then h.choose else 0

def regular (t : ℝ) (x : X) (u : Ctrl W p) :=
  Function.Surjective (fderiv ℝ (P.endpoint (p := p) t x) u)

namespace Extension
variable [CompleteSpace X] [CompleteSpace W] {P} (E : P.Extension)

def M (p : ℝ≥0∞) [Fact (1 ≤ p)] := E.N.flow p

theorem germ (p : ℝ≥0∞) [Fact (1 ≤ p)] {T : ℝ} (ht : 0 < T) :
    ∃ d > 0, ∀ x : X, ∀ u : Ctrl W p, ‖x‖ < d → ‖u‖ < d →
      (∀ z, P.reaches T x u z ↔ (E.M p).F T x u = z) ∧
      (P.regular T x u ↔ (E.M p).Reg T x u) := by
  obtain ⟨d,hd,h⟩ := E.H.smallOn (R := T) E.pos
  have reach (x : X) (u : Ctrl W p) (hx : ‖x‖ < d) (hu : ‖u‖ < d) (z : X) :
      P.reaches T x u z ↔ (E.M p).F T x u = z := by
    have sm := h T ⟨ht.le,le_rfl⟩ x _ hx ((inclusion_le u).trans_lt hu)
    unfold reaches
    simp only [E.same sm,exists_eq_left]
    rfl
  have eq (x : X) (u : Ctrl W p) (hx : ‖x‖ < d) (hu : ‖u‖ < d) :
      P.endpoint T x u = (E.M p).F T x u := by
    have ex : ∃ z, P.reaches T x u z := ⟨_,(reach x u hx hu _).mpr rfl⟩
    rw [endpoint,dif_pos ex]
    exact ((reach x u hx hu _).mp ex.choose_spec).symm
  refine ⟨d,hd,?_⟩
  intro x u hx hu
  have he : P.endpoint (p := p) T x =ᶠ[𝓝 u] (E.M p).F T x := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hu]
      with v hv using eq x v hx hv
  exact ⟨reach x u hx hu,by unfold regular Flow.Reg; rw [he.fderiv_eq]⟩

end Extension
end Local
end PathSpace
end Loops
