import Loops.Bridge
import Loops.Radial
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

/-- Joint steering without imposing regularity. -/
def Joint : Prop := ∀ t > 0, ∃ S : X × X → U, S 0 = 0 ∧
  ∀ᶠ p in 𝓝 (0:X × X), ContinuousAt S p ∧ M.F t p.1 (S p) = p.2

lemma E_Joint (he : M.E) : M.Joint := by
  intro t ht
  obtain ⟨S,h0,h⟩ := he t ht
  refine ⟨S,h0,?_⟩
  filter_upwards [h] with p hp using ⟨hp.1,hp.2.1⟩

lemma Joint_A (he : M.Joint) : M.A := by
  intro t ht
  obtain ⟨S,h0,h⟩ := he t ht
  let g : X → X × X := fun x => (x,0)
  have cg : Continuous g := continuous_id.prodMk continuous_const
  refine ⟨S ∘ g, h0, h.self_of_nhds.1.comp (f := g) cg.continuousAt,?_⟩
  filter_upwards [(cg.tendsto 0).eventually h] with x hx
  exact ⟨M.i.continuous.continuousAt.comp (hx.1.comp (f := g) cg.continuousAt),hx.2⟩

theorem D_E [FiniteDimensional ℝ X] [CompleteSpace U] (hd : M.D) : M.E := by
  intro T hT
  let t := T/2
  have ht : 0 < t := half_pos hT
  obtain ⟨e,_,he,he'⟩ := exists_seq_strictAnti_tendsto' (M.radius_pos t ht)
  let J : ∀ n, M.Chart t (e n) := fun n => (M.chartOfD hd ht (he n).1).some
  let f := fun n => if n % 2 = 0 then M.first (J n) 0 else M.last (J n) 0
  have adj (n : ℕ) :
      Link (M.budget t (e n + e (n+1))) (f n) (f (n+1)) := by
    unfold f
    by_cases h : n % 2 = 0
    · rw [if_pos h, if_neg (show (n+1)%2 ≠ 0 by omega)]
      exact M.bridge ht (he n).1 (he n).2.le (he _).1 (he _).2.le (J n) (J _)
    · rw [if_neg h, if_pos (show (n+1)%2 = 0 by omega), add_comm (e n)]
      exact (M.bridge ht (he _).1 (he _).2.le (he n).1 (he n).2.le (J _) (J n)).symm
  have lim : Tendsto (fun n => e n + e (n+1)) atTop (𝓝 0) := by
    simpa using he'.add (he'.comp (tendsto_add_atTop_nat 1))
  obtain ⟨S,h0,h⟩ := radial (P := M.exactAt (t+t)) lim f adj
  rw [show T = t+t from (add_halves T).symm]
  refine ⟨S,h0,?_⟩
  filter_upwards [h] with p hp
  refine ⟨hp.1,?_,fun hne => (hp.2 hne).2⟩
  by_cases hne : p = 0
  · subst p
    rw [h0]
    exact M.zero _ (add_pos ht ht)
  · exact (hp.2 hne).1

end Flow
end Loops
