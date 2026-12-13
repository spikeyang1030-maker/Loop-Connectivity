import Loops.Chart
import Loops.Link
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

variable {X U V : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace Flow
variable (M : Flow X U V)

variable {t e l : ℝ}

def exactAt (t : ℝ) (p : X × X) (u : U) : Prop := M.F t p.1 u = p.2 ∧ M.Reg t p.1 u
def budget (t e : ℝ) (p : X × X) (u : U) : Prop := M.exactAt (t+t) p u ∧ ‖u‖ < e

def first (J : M.Chart t e) (b : U) (p : X × X) :=
  M.join t t (J.sec (p.1,M.G t p.2 b), b)

def last (K : M.Chart t l) (a : U) (p : X × X) :=
  M.join t t (a,K.sec (M.F t p.1 a,p.2))

omit [NormedSpace ℝ X] in
lemma nearPair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ p : X × X in 𝓝 0, ‖p.1‖ < a ∧ ‖p.2‖ < b :=
  (continuous_fst.norm.continuousAt.eventually_lt continuousAt_const (by simpa using ha)).and
    (continuous_snd.norm.continuousAt.eventually_lt continuousAt_const (by simpa using hb))

variable [FiniteDimensional ℝ X]
lemma linkFirst (ht : 0 < t) (hl : 0 < l) (hl' : l ≤ M.radius t) (J : M.Chart t e) (K : M.Chart t l) :
    Link (M.budget t (e+l)) (M.first J 0) (M.first J K.v) := by
  obtain ⟨b,cb,b0,b1,a,ha,hb⟩ := M.path ht hl hl' K J.pos
  let q := fun y : ℝ × X × X => (y.2.1,M.G t y.2.2 (b y.1))
  have cq : Continuous q :=
    continuous_snd.fst.prodMk ((M.back t ht).continuous.comp
      (continuous_snd.snd.prodMk (cb.comp continuous_fst)))
  refine ⟨fun y => M.first J (b y.1) y.2, ?_⟩
  filter_upwards [nearPair (X := X) J.pos ha] with p hp
  refine ⟨by simp [b0],by simp [b1],?_⟩
  intro r _
  obtain ⟨cs,ns,fs,rs⟩ := J.ok p.1 _ hp.1 ((hb r).2 p.2 hp.2).2
  refine ⟨(M.join t t).continuous.continuousAt.comp
    ((cs.comp (f := q) cq.continuousAt).prodMk (cb.comp continuous_fst).continuousAt),
    ⟨?_, M.regLeft ht ht _ rs⟩, lt_of_le_of_lt (M.bound t ht t ht _ _) (add_lt_add ns (hb r).1)⟩
  unfold first
  rw [M.compose t ht t ht,fs,M.redo t ht]

lemma linkLast (ht : 0 < t) (he : 0 < e) (he' : e ≤ M.radius t) (J : M.Chart t e) (K : M.Chart t l) :
    Link (M.budget t (e+l)) (M.last K 0) (M.last K J.v) := by
  obtain ⟨a,ca,a0,a1,b,hb,ha⟩ := M.path ht he he' J K.pos
  let q := fun y : ℝ × X × X => (M.F t y.2.1 (a y.1),y.2.2)
  have cq : Continuous q :=
    ((M.smooth t ht).continuous.comp
      (continuous_snd.fst.prodMk (ca.comp continuous_fst))).prodMk continuous_snd.snd
  refine ⟨fun y => M.last K (a y.1) y.2, ?_⟩
  filter_upwards [nearPair (X := X) hb K.pos] with p hp
  refine ⟨by simp [a0],by simp [a1],?_⟩
  intro r _
  obtain ⟨cs,ns,fs,rs⟩ := K.ok _ p.2 ((ha r).2 p.1 hp.1).1 hp.2
  refine ⟨(M.join t t).continuous.continuousAt.comp
    ((ca.comp continuous_fst).continuousAt.prodMk (cs.comp (f := q) cq.continuousAt)),
    ⟨?_, M.regRight ht ht rs⟩, lt_of_le_of_lt (M.bound t ht t ht _ _) (add_lt_add (ha r).1 ns)⟩
  unfold last
  rw [M.compose t ht t ht,fs]

lemma middle (ht : 0 < t) (J : M.Chart t e) (K : M.Chart t l) :
    Link (M.budget t (e+l)) (M.first J K.v) (M.last K J.v) := by
  let a := fun p : X × X => M.G t p.2 K.v
  let b := fun p : X × X => M.F t p.1 J.v
  have ca : Continuous a := (M.back t ht).continuous.comp (continuous_snd.prodMk continuous_const)
  have cb : Continuous b := (M.smooth t ht).continuous.comp (continuous_fst.prodMk continuous_const)
  have b0 : b 0 = 0 := (M.compMem J.hv).2
  have a0 : a 0 = 0 := by simpa only [(M.compMem K.hv).2] using M.undo t ht 0 K.v
  let q := fun y : ℝ × X × X => (1-y.1) • a y.2 + y.1 • b y.2
  have cq : Continuous q := by unfold q; fun_prop
  let d := min J.d K.d
  have hd : 0 < d := lt_min J.pos K.pos
  have ea : ∀ᶠ p in 𝓝 (0:X × X), ‖a p‖ < d :=
    ca.norm.continuousAt.eventually_lt continuousAt_const (by simpa [a0] using hd)
  have eb : ∀ᶠ p in 𝓝 (0:X × X), ‖b p‖ < d :=
    cb.norm.continuousAt.eventually_lt continuousAt_const (by simpa [b0] using hd)
  let A := fun y : ℝ × X × X => (y.2.1,q y)
  let B := fun y : ℝ × X × X => (q y,y.2.2)
  have cA : Continuous A := continuous_snd.fst.prodMk cq
  have cB : Continuous B := cq.prodMk continuous_snd.snd
  refine ⟨fun y => M.join t t (J.sec (A y),K.sec (B y)),?_⟩
  filter_upwards [nearPair (X := X) J.pos K.pos,ea,eb] with p hp ha hb
  refine ⟨?_,?_,?_⟩
  · have hk := K.fixed (a p) (lt_min_iff.mp ha).2
    unfold a at hk
    rw [M.redo t ht] at hk
    simp [A,B,q,first,a,hk]
  · have hj := J.fixed p.1 hp.1
    simp [A,B,q,last,b,hj]
  · rintro r ⟨hr,hr'⟩
    have hq : q (r,p) ∈ ball (0:X) d := (convex_ball (0:X) d)
      (x := a p) (by simpa using ha) (y := b p) (by simpa using hb)
      (sub_nonneg.mpr hr') hr (sub_add_cancel _ _)
    rw [mem_ball,dist_zero_right] at hq
    obtain ⟨cj,nj,fj,rj⟩ := J.ok _ _ hp.1 (lt_min_iff.mp hq).1
    obtain ⟨ck,nk,fk,_⟩ := K.ok _ _ (lt_min_iff.mp hq).2 hp.2
    refine ⟨(M.join t t).continuous.continuousAt.comp
      ((cj.comp (f := A) cA.continuousAt).prodMk (ck.comp (f := B) cB.continuousAt)),
      ⟨?_,M.regLeft ht ht _ rj⟩,lt_of_le_of_lt (M.bound t ht t ht _ _) (add_lt_add nj nk)⟩
    unfold A B
    rw [M.compose t ht t ht,fj,fk]

theorem bridge (ht : 0 < t) (he : 0 < e) (he' : e ≤ M.radius t) (hl : 0 < l) (hl' : l ≤ M.radius t)
    (J : M.Chart t e) (K : M.Chart t l) :
    Link (M.budget t (e+l)) (M.first J 0) (M.last K 0) :=
  (M.linkFirst ht hl hl' J K).trans ((M.middle ht J K).trans (M.linkLast ht he he' J K).symm)

end Flow
end Loops
