import Manin.BigHaarPrefix
import Manin.RestrictedInput

/-! The raw restricted product has a countable cover by sets of
finite mass. Each stage is covered using the finite-dimensional
product marginal, even though a stage may have infinite mass. -/

namespace Manin
open MeasureTheory Set Filter

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {R : ∀ i, Set (X i)} {m : Measure ↥(restrictedSpace R)}

theorem big_sigmaFinite_of_prefix
    (h : ∀ n, SigmaFinite ((m.restrict (bigStage R n)).map (bigPrefix R n))) :
    SigmaFinite m := by
  letI : ∀ n, SigmaFinite (m.restrict (bigStage R n)) := fun n =>
    SigmaFinite.of_map _ (big_prefix_meas R n).aemeasurable (h n)
  let E := fun a : ℕ × ℕ =>
    spanningSets (m.restrict (bigStage R a.1)) a.2 ∩ bigStage R a.1
  apply Measure.sigmaFinite_of_countable (countable_range E)
  · rintro _ ⟨⟨n,k⟩,rfl⟩
    have hnk := measure_spanningSets_lt_top (m.restrict (bigStage R n)) k
    rw [Measure.restrict_apply (measurableSet_spanningSets _ _)] at hnk
    exact hnk
  · rw [sUnion_range,iUnion_eq_univ_iff]
    intro x
    obtain ⟨n,hn⟩ := eventually_atTop.mp x.property
    obtain ⟨k,hk⟩ := iUnion_eq_univ_iff.mp (iUnion_spanningSets (m.restrict (bigStage R n))) x
    exact ⟨(n,k),hk,hn⟩

theorem big_prefix_height {J W : Type*} [Fintype J] {Z : J → Type*}
    [∀ j, MeasurableSpace (Z j)] [NormedAddCommGroup W] [MeasurableSpace W]
    [BorelSpace W] [MeasurableAdd₂ W] {u : ∀ i, X i → W} {v : ∀ j, Z j → W}
    (hu : ∀ i, Measurable (u i)) (hzero : ∀ i, ∀ x ∈ R i, u i x = 0)
    (hv : ∀ j, Measurable (v j)) :
    Measurable (fun x : ↥(restrictedSpace R) × (∀ j, Z j) =>
      (∑' n, u n (x.1.val n)) + ∑ j, v j (x.2 j)) :=
  ((measurable_restricted_height hu hzero).comp measurable_fst).add
    (Finset.measurable_sum _ fun j _ => (hv j).comp ((measurable_pi_apply j).comp measurable_snd))

variable [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
    [∀ i, IsTopologicalGroup (X i)] [∀ i, SecondCountableTopology (X i)]
    [∀ i, BorelSpace (X i)]
    (dg : ∀ i, Measure (X i)) [∀ i, (dg i).IsMulLeftInvariant] [∀ i, SigmaFinite (dg i)]
    (ho : ∀ i, IsOpen (R i)) (hm : ∀ i, dg i (R i) = 1)
    (hi : ∀ n g, m.map (bigInitialMul R n g) = m) (h0 : m (bigStage R 0) = 1)

include dg ho hm hi h0

theorem big_prefix_sigmaFinite : SigmaFinite m := by
  apply big_sigmaFinite_of_prefix
  intro n
  rw [big_haar_prefix dg ho hm hi h0]
  infer_instance

theorem big_prefix_sFinite : SFinite m := by
  letI := big_prefix_sigmaFinite dg ho hm hi h0
  infer_instance

end Manin
