import Manin.BigPrefix
import Manin.BigHaarBox

/-! Recover each raw Haar marginal by lifting left multiplication in
the first n places and using the measure of the all-integral box. -/
namespace Manin
open MeasureTheory Set Filter

variable {X : ℕ → Type*} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
    [∀ i, IsTopologicalGroup (X i)] [∀ i, SecondCountableTopology (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {R : ∀ i, Set (X i)} {m : Measure ↥(restrictedSpace R)}

noncomputable def bigInitialMul (R : ∀ i, Set (X i)) (n : ℕ) (g : ∀ i : Fin n, X i)
    (x : ↥(restrictedSpace R)) : ↥(restrictedSpace R) :=
  ⟨fun i => if h : i < n then g ⟨i,h⟩ * x.val i else x.val i, by
    filter_upwards [x.property,eventually_ge_atTop n] with i hi hn
    simpa only [dif_neg (not_lt.mpr hn)] using hi⟩

theorem big_initial_meas (R : ∀ i, Set (X i)) (n : ℕ) (g : ∀ i : Fin n, X i) :
    Measurable (bigInitialMul R n g) := by
  apply Measurable.subtype_mk
  refine measurable_pi_lambda _ fun i => ?_
  by_cases hi : i < n
  · simp only [dif_pos hi]
    exact measurable_const.mul ((measurable_pi_apply i).comp measurable_subtype_coe)
  · simp only [dif_neg hi]
    exact (measurable_pi_apply i).comp measurable_subtype_coe

theorem big_initial_invariant (ho : ∀ i, IsOpen (R i)) (n : ℕ)
    (hi : ∀ g, m.map (bigInitialMul R n g) = m) :
    ((m.restrict (bigStage R n)).map (bigPrefix R n)).IsMulLeftInvariant := by
  constructor
  intro g
  have hc : bigInitialMul R n g ⁻¹' bigStage R n = bigStage R n := by
    ext x
    have he (i) (hi : n ≤ i) : (bigInitialMul R n g x).val i = x.val i :=
      dif_neg (not_lt.mpr hi)
    constructor
    · intro h i hni
      change x.val i ∈ R i
      rw [← he i hni]
      exact h i hni
    · intro h i hni
      change (bigInitialMul R n g x).val i ∈ R i
      rw [he i hni]
      exact h i hni
  have hr := congrArg (fun ν => Measure.restrict ν (bigStage R n)) (hi g)
  dsimp only at hr
  rw [Measure.restrict_map (big_initial_meas R n g)
    (big_stage_meas (fun i => (ho i).measurableSet) n),hc] at hr
  have hcomp : (g * ·) ∘ bigPrefix R n = bigPrefix R n ∘ bigInitialMul R n g := by
    funext x i
    simp only [Function.comp_apply,Pi.mul_apply,bigPrefix,bigInitialMul,dif_pos i.isLt]
  have hg : Measurable (g * ·) := measurable_const.mul measurable_id
  rw [Measure.map_map hg (big_prefix_meas R n),hcomp,
    ← Measure.map_map (big_prefix_meas R n) (big_initial_meas R n g),hr]

theorem big_haar_prefix (dg : ∀ i, Measure (X i)) [∀ i, (dg i).IsMulLeftInvariant]
    (ho : ∀ i, IsOpen (R i)) (hm : ∀ i, dg i (R i) = 1)
    (hi : ∀ n g, m.map (bigInitialMul R n g) = m) (h0 : m (bigStage R 0) = 1) (n : ℕ) :
    (m.restrict (bigStage R n)).map (bigPrefix R n) = Measure.pi (fun i : Fin n => dg i) := by
  letI := big_initial_invariant ho n (hi n)
  apply big_haar_box_pi _ (fun i : Fin n => dg i) (U := fun i => R i)
    (fun i => ho i) (fun i => hm i)
  have hs : MeasurableSet (univ.pi (fun i : Fin n => R i)) :=
    MeasurableSet.univ_pi fun i => (ho i).measurableSet
  rw [Measure.map_apply (big_prefix_meas R n) hs,
    Measure.restrict_apply ((big_prefix_meas R n) hs)]
  have he : bigPrefix R n ⁻¹' univ.pi (fun i : Fin n => R i) ∩ bigStage R n = bigStage R 0 := by
    ext x
    exact ⟨fun h i _ => if hi : i < n then h.1 ⟨i,hi⟩ (mem_univ _) else h.2 i (le_of_not_gt hi),
      fun h => ⟨fun i _ => h i (Nat.zero_le _),fun i _ => h i (Nat.zero_le _)⟩⟩
  rwa [he]

end Manin
