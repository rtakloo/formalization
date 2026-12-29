import HilbertAxisPeriod
import HilbertPeriodicIntegral
import HilbertKirillovWW

/-! §24. The conjugate additive character preserves integrability
on the translated unipotent axis. Its product formula and triviality
on F also make the integral independent of the choice of domain.
This does not identify its value with a normalized Whittaker scalar. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
variable {F : Type} [Field F] [NumberField F] [Countable F] [IsTotallyReal F]
local notation "U" => AdeleRing (𝓞 F) F
attribute [local instance] adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
  localMeas localBorel localProper hHaar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2000000

variable (v : InfinitePlace F) (E : Finset (FinitePlace F))
    (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (hc : ∀ w, BallConductor (F:=F) w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (hbad : ∀ w ∉ E, localExponent (differentIdeal ℤ (𝓞 F)) w = 0)
    (ψ : AdeleRing (𝓞 F) F → ℂ)
    (hpψ : ∀ b : F, ψ (algebraMap F (AdeleRing (𝓞 F) F) b) = 1)
    (productψ : ∀ y, ψ y = (∏ᶠ w, τ w (y.2 w.maximalIdeal)) *
      ∏ j, charOne (archCoord j (y.1 j)))
    (μ : Measure (AdeleRing (𝓞 F) F)) [μ.IsAddHaarMeasure]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s μ)

include hc hbad hpψ productψ axis

theorem twisted_axis_independent (f : TraceQuotient F → ℂ)
    (t : Set U) (ht : IsAddFundamentalDomain F t μ) :
    (∫ x in s, conj (ψ x) * f (traceAxis E τ L x) ∂μ) =
      ∫ x in t, conj (ψ x) * f (traceAxis E τ L x) ∂μ := by
  refine axis.setIntegral_eq ht ?_
  intro a b
  have hp : ψ (a +ᵥ b) = ψ b := by
    change ψ (algebraMap F U a + b) = _
    rw [conductor_add E τ _ hc hbad ψ productψ,hpψ,one_mul]
  rw [hp,traceAxis_period]

include v in
theorem twisted_axis_integrable [μ.Regular] (vol : (μ.restrict s).real Set.univ = 1)
    (f : TraceQuotient F → ℂ) (hf : Continuous f) :
    Integrable (fun x => conj (ψ x) * f (traceAxis E τ L x)) (μ.restrict s) := by
  letI : T2Space U := by
    unfold AdeleRing InfiniteAdeleRing IsDedekindDomain.FiniteAdeleRing
    infer_instance
  have hτ := fun w => conductor_character w (hc w)
  have hτ0 (w : FinitePlace F) (hw : w ∉ E) (z) (hz : z ∈ w.maximalIdeal.adicCompletionIntegers F) :
      τ w z = 1 := by
    apply (hc w).trivial
    rw [hbad w hw,pow_zero]
    exact (completion_le _ _).mpr hz
  have hm : Measurable ψ := character_meas E ψ τ (fun w => (hτ w).1) hτ0 productψ place_id
  obtain ⟨_,hn⟩ := product_character v E ψ τ (by simpa using hpψ 0)
    (fun w => (hτ w).2) hτ0 productψ
  have h : Continuous (fun x => f (traceAxis E τ L x)) := hf.comp (traceAxis_cont E τ L)
  have hi := periodic_integrable axis vol (fun a x y => (add_assoc (algebraMap F U a) x y).symm)
    h (fun a b => congrArg f (traceAxis_period E τ L a b))
  apply hi.norm.mono' ((Complex.continuous_conj.measurable.comp hm).mul h.measurable).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by simp [norm_mul,hn]

end QuadraticTwists.Hilbert.Hecke
