import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Integration
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Ring

/-! §6.1, Step 3. Separate an arbitrary finite-coordinate test from the
mean squared contraction factors at a disjoint finite set of places. -/

namespace Manin

open MeasureTheory ProbabilityTheory

variable {ι : Type*} {Y : ι → Type*} [∀ v, MeasurableSpace (Y v)]
    (m : ∀ v, Measure (Y v)) [∀ v, IsProbabilityMeasure (m v)]

theorem independent_probability_coordinates :
    iIndepFun (fun v (x : ∀ i, Y i) => x v) (Measure.infinitePi m) := by
  classical
  refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun S sets hs => ?_
  have h := Measure.infinitePi_pi m (s := S) (t := sets) hs
  rw [Set.pi_def] at h
  refine h.trans (Finset.prod_congr rfl fun v hv => ?_)
  have h' := Measure.infinitePi_pi m (s := {v}) (t := sets)
    (fun i hi => hs i ((Finset.mem_singleton.mp hi).symm ▸ hv))
  simpa [Set.pi_def] using h'.symm

/-- Tests on disjoint blocks of coordinates are independent. Only the second
test has to be a product over individual places. -/
theorem integral_disjoint_probability_tests {B S : Finset ι} (hBS : Disjoint B S)
    {f : (∀ v : B, Y v) → ℝ} (hf : Measurable f) {g : ∀ v, Y v → ℝ}
    (hg : ∀ v ∈ S, Measurable (g v)) :
    (∫ x, f (B.restrict x) * (∏ v ∈ S, g v (x v)) ∂Measure.infinitePi m) =
      (∫ x, f (B.restrict x) ∂Measure.infinitePi m) * ∏ v ∈ S, ∫ y, g v y ∂m v := by
  let G : (∀ v : S, Y v) → ℝ := fun x => ∏ v : S, g v (x v)
  have hG : Measurable G :=
    Finset.measurable_prod _ fun v _ => (hg v v.property).comp (measurable_pi_apply v)
  have hi : IndepFun (fun x => f (B.restrict x)) (fun x => G (S.restrict x))
      (Measure.infinitePi m) :=
    ((independent_probability_coordinates m).indepFun_finset B S hBS
      (fun v => measurable_pi_apply v)).comp hf hG
  have hI : (∫ x, G (S.restrict x) ∂Measure.infinitePi m) =
      ∏ v ∈ S, ∫ y, g v y ∂m v := by
    rw [integral_restrict_infinitePi m hG.aestronglyMeasurable, ← Finset.prod_attach S]
    letI : ∀ v : S, MeasureSpace (Y v) := fun v => ⟨m v⟩
    letI : ∀ v : S, SigmaFinite (volume : Measure (Y v)) := fun v =>
      inferInstanceAs (SigmaFinite (m v))
    exact integral_fintype_prod_eq_prod S (E := fun v => Y v) (fun v => g v)
  rw [← hI, ← hi.integral_mul' (hf.comp B.measurable_restrict).aestronglyMeasurable
    (hG.comp S.measurable_restrict).aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
    congrArg (f (B.restrict x) * ·) (Finset.prod_attach S (fun v => g v (x v))).symm)

theorem integral_slice_factor {U : Type*} [MeasurableSpace U]
    (μ : Measure U) [IsProbabilityMeasure μ] {A : Set U} [DecidablePred (· ∈ A)]
    (hA : MeasurableSet A) (ρ : ℝ) :
    (∫ y, (if y ∈ A then ρ ^ 2 else 1) ∂μ) = 1 - (1 - ρ ^ 2) * μ.real A := by
  change (∫ y, A.piecewise (fun _ => ρ ^ 2) (fun _ => 1) y ∂μ) = _
  rw [integral_piecewise hA (integrable_const _).integrableOn (integrable_const _).integrableOn,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, measureReal_compl hA]
  simp
  ring

theorem integral_slice_independent {B S : Finset ι} (hBS : Disjoint B S)
    {f : (∀ v : B, Y v) → ℝ} (hf : Measurable f) {Ω : ∀ v, Set (Y v)}
    [∀ v, DecidablePred (· ∈ Ω v)] (hΩ : ∀ v ∈ S, MeasurableSet (Ω v)) (ρ : ℝ) :
    (∫ x, f (B.restrict x) * (∏ v ∈ S, (if x v ∈ Ω v then ρ ^ 2 else 1))
      ∂Measure.infinitePi m) =
      (∫ x, f (B.restrict x) ∂Measure.infinitePi m) *
        ∏ v ∈ S, (1 - (1 - ρ ^ 2) * (m v).real (Ω v)) := by
  let g : ∀ v, Y v → ℝ := fun v y => if y ∈ Ω v then ρ ^ 2 else 1
  have hg : ∀ v ∈ S, Measurable (g v) :=
    fun v hv => Measurable.ite (hΩ v hv) measurable_const measurable_const
  rw [integral_disjoint_probability_tests m hBS hf hg]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun v hv => integral_slice_factor (m v) (hΩ v hv) ρ)

end Manin
