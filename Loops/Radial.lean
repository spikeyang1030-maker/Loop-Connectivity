import Loops.Link
open Set Filter Topology Metric
open scoped unitInterval
noncomputable section
namespace Loops

variable {X U : Type*} [NormedAddCommGroup X] [NormedAddCommGroup U]

/-- The radii may shrink arbitrarily fast, independently of the norm budgets. -/
lemma shrinking (d : ℕ → ℝ) (hd : ∀ n, 0 < d n) :
    ∃ r : ℕ → ℝ, StrictAnti r ∧ (∀ n, 0 < r n) ∧ (∀ n, r n < d n) ∧
      Tendsto r atTop (𝓝 0) := by
  obtain ⟨b,_,hb,hb'⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let r : ℕ → ℝ := Nat.rec (min (b 0) (d 0/2))
    (fun n y => min (min (b (n+1)) (d (n+1)/2)) (y/2))
  have prop (n : ℕ) : 0 < r n ∧ r n ≤ b n ∧ r n < d n := by
    induction n with
    | zero =>
      exact ⟨lt_min (hb _) (half_pos (hd _)), min_le_left _ _,
        lt_of_le_of_lt (min_le_right _ _) (half_lt_self (hd _))⟩
    | succ n ih =>
      exact ⟨lt_min (lt_min (hb _) (half_pos (hd _))) (half_pos ih.1),
        (min_le_left _ _).trans (min_le_left _ _),
        lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self (hd _))⟩
  exact ⟨r, strictAnti_nat_of_succ_lt (fun n =>
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self (prop n).1)),
    fun n => (prop n).1, fun n => (prop n).2.2,
    squeeze_zero (fun n => (prop n).1.le) (fun n => (prop n).2.1) hb'⟩

lemma shell {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) {a : ℝ}
    (ha : 0 < a) (ha' : a < r 0) : ∃ n, r (n+1) ≤ a ∧ a < r n := by
  have ex : ∃ n, r n ≤ a := (hr.eventually (ge_mem_nhds ha)).exists
  have h := Nat.find_spec ex
  have hm (m : ℕ) := Nat.find_min ex (m := m)
  cases he : Nat.find ex with
  | zero => rw [he] at h; exact False.elim (not_le.mpr ha' h)
  | succ n =>
    rw [he] at h hm
    exact ⟨n,h,lt_of_not_ge (hm n (Nat.lt_succ_self _))⟩

/-- Radial gluing on a sequence of overlapping closed shells, with a
    separate epsilon proof of continuity at the accumulation point. -/
theorem radial {P : X → U → Prop} {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    (f : ℕ → X → U)
    (hl : ∀ n, Link (fun x u => P x u ∧ ‖u‖ < b n) (f n) (f (n+1))) :
    ∃ S : X → U, S 0 = 0 ∧ ∀ᶠ x in 𝓝 (0:X), ContinuousAt S x ∧ (x ≠ 0 → P x (S x)) := by
  classical
  unfold Link at hl
  choose H hH using hl
  simp_rw [Metric.eventually_nhds_iff,dist_zero_right] at hH
  choose d hd hD using hH
  obtain ⟨r,hr,hp,hd',ht⟩ := shrinking d hd
  let a := fun (n : ℕ) (x : X) => (r n - ‖x‖)/(r n - r (n+1))
  let Q := fun n x => H n (a n x,x)
  have step (n : ℕ) : 0 < r n - r (n+1) := sub_pos.mpr (hr (Nat.lt_succ_self n))
  have good (n : ℕ) (x : X) (h : r (n+1) ≤ ‖x‖ ∧ ‖x‖ ≤ r n) :
      ContinuousAt (Q n) x ∧ P x (Q n x) ∧ ‖Q n x‖ < b n := by
    have ha : a n x ∈ Icc (0:ℝ) 1 := by
      exact ⟨div_nonneg (sub_nonneg.mpr h.2) (step n).le,
        (div_le_one (step n)).mpr (sub_le_sub_left h.1 _)⟩
    have hh := (hD n (lt_of_le_of_lt h.2 (hd' n))).2.2 _ ha
    exact ⟨hh.1.comp (f := fun y => (a n y,y)) (by unfold a; fun_prop), hh.2⟩
  have matchQ (n : ℕ) (x : X) (h : ‖x‖ = r (n+1)) : Q n x = Q (n+1) x := by
    have hn := hD n (y := x) (h ▸ (hr (Nat.lt_succ_self n)).trans (hd' n))
    have hs := hD (n+1) (y := x) (h ▸ hd' (n+1))
    simp only [Q,a,h,div_self (step n).ne',sub_self,zero_div,hn.2.1,hs.1]
  let D := fun x : X => 0 < ‖x‖ ∧ ‖x‖ < r 0
  have pick (x : X) (hx : D x) := shell ht hx.1 hx.2
  let S := fun x => if hx : D x then Q (pick x hx).choose x else 0
  have hs0 : S 0 = 0 := by simp [S,D]
  have eqQ (n : ℕ) (x : X) (hx : ‖x‖ < r 0) (h : r (n+1) ≤ ‖x‖ ∧ ‖x‖ ≤ r n) :
      S x = Q n x := by
    have hd0 : D x := ⟨lt_of_lt_of_le (hp _) h.1,hx⟩
    rw [show S x = Q (pick x hd0).choose x from dif_pos hd0]
    let k := (pick x hd0).choose
    have hk : r (k+1) ≤ ‖x‖ ∧ ‖x‖ < r k := (pick x hd0).choose_spec
    have h1 : k < n+1 := hr.lt_iff_gt.mp (lt_of_le_of_lt h.1 hk.2)
    have h2 : n ≤ k+1 := hr.le_iff_ge.mp (hk.1.trans h.2)
    change Q k x = _
    rcases (show n = k ∨ n = k+1 by omega) with e|e
    · rw [e]
    · rw [e] at h ⊢
      exact matchQ _ _ (le_antisymm h.2 hk.1)
  have c0 : ContinuousAt S 0 := by
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hb ε hε
    refine ⟨r N,hp N,?_⟩
    intro x hx
    rw [dist_zero_right] at hx
    rw [hs0,dist_zero_right]
    by_cases h : x = 0
    · simpa [h,hs0] using hε
    have h0 := hx.trans_le (hr.antitone (Nat.zero_le N))
    obtain ⟨k,hk,hk'⟩ := shell ht (norm_pos_iff.mpr h) h0
    have hkn : N < k+1 := hr.lt_iff_gt.mp (lt_of_le_of_lt hk hx)
    have hb' := hN k (by omega)
    rw [dist_zero_right] at hb'
    rw [eqQ k x h0 ⟨hk,hk'.le⟩]
    exact (good k x ⟨hk,hk'.le⟩).2.2.trans ((le_abs_self _).trans_lt hb')
  refine ⟨S,hs0,?_⟩
  have et : ∀ᶠ x : X in 𝓝 0, ‖x‖ < r 0 := continuous_norm.continuousAt.eventually_lt
    continuousAt_const (by simpa using hp 0)
  filter_upwards [et] with x hx
  change ‖x‖ < r 0 at hx
  by_cases h : x = 0
  · subst x; exact ⟨c0, fun hn => (hn rfl).elim⟩
  obtain ⟨n,hn,hn'⟩ := shell ht (norm_pos_iff.mpr h) hx
  have g := good n x ⟨hn,hn'.le⟩
  refine ⟨?_, fun _ => (eqQ n x hx ⟨hn,hn'.le⟩).symm ▸ g.2.1⟩
  have eu := continuous_norm.continuousAt.eventually_lt continuousAt_const hn'
  have eu0 := continuous_norm.continuousAt.eventually_lt continuousAt_const hx
  rcases hn.lt_or_eq with hl|he
  · apply g.1.congr_of_eventuallyEq
    filter_upwards [eu,eu0,continuousAt_const.eventually_lt continuous_norm.continuousAt hl]
      with y hu hu0 hy using eqQ n y hu0 ⟨hy.le,hu.le⟩
  · have hll : r (n+1+1) < ‖x‖ := (hr (Nat.lt_succ_self _)).trans_eq he
    have el := continuousAt_const.eventually_lt continuous_norm.continuousAt hll
    apply pasteAt (S := {y : X | r (n+1) ≤ ‖y‖}) (T := {y | ‖y‖ ≤ r (n+1)})
      _ g.1 (good (n+1) x ⟨hll.le,he.ge⟩).1 _ _ ⟨he.le,he.ge⟩
    · exact Filter.Eventually.of_forall fun y => le_total (r (n+1)) ‖y‖
    · filter_upwards [eu,eu0] with y hu hu0 hy using eqQ n y hu0 ⟨hy,hu.le⟩
    · filter_upwards [el,eu0] with y hl' hu0 hy using eqQ (n+1) y hu0 ⟨hl'.le,hy⟩

end Loops
