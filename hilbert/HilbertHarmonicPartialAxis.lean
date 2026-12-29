import HilbertHarmonicWhittakerUniqueness
import HilbertMixedUnitSigma
import HilbertRealUnitsHaar
import HilbertWhittakerAxis
import Mathlib.MeasureTheory.Integral.Pi

/-! §29, v1 lines 6744–6750. Recover the finite Michel–Venkatesh
product from the scaled norm of the whole Whittaker function on the
partial diagonal. No regularity of a chosen factorization is needed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Hilbert.Density
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 300000
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel mixedUnitCountable
variable {F ι : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F

section Restriction
variable (T : Finset (FinitePlace F))

def harmonicPartialAxis (y : (∀ w : T, (fieldAt w.val)ˣ) × (InfinitePlace F → ℝˣ)) : TraceGroup F :=
  (⟨fun w => if hw : w ∈ T then
      shiftAt w (y.1 ⟨w,hw⟩).val (y.1 ⟨w,hw⟩).ne_zero else 1,by
    filter_upwards [T.finite_toSet.compl_mem_cofinite] with w hw
    change (if h : w ∈ T then shiftAt w (y.1 ⟨w,h⟩).val (y.1 ⟨w,h⟩).ne_zero else 1) ∈ unitAt w
    rw [dif_neg (show w ∉ T from hw)]
    exact (integralPGL (fieldAt w)).one_mem⟩,
   fun v => mellinDiag (y.2 v).val (y.2 v).ne_zero)

def harmonicPartialMeasure (ν : ∀ w : P, Measure (fieldAt w)ˣ) :
    Measure ((∀ w : T, (fieldAt w.val)ˣ) × (InfinitePlace F → ℝˣ)) :=
  (Measure.pi fun w : T => ν w.val).prod (Measure.pi fun _ : V => mixedRealUnitsMeasure)

def harmonicOmittedInvariant (A : TraceGroup F → ℂ) : Prop :=
  ∀ (z : TraceGroup F) (u : FinitePGL F), (∀ w ∈ T, u w = 1) →
    (∀ w ∉ T, u w ∈ unitAt w) → A (z * (u,1)) = A z

theorem harmonic_partial_coordinates (y : (∀ w : T, (fieldAt w.val)ˣ) × (InfinitePlace F → ℝˣ)) :
    (∀ w : T, (harmonicPartialAxis T y).1 w.val =
      shiftAt w.val (y.1 w).val (y.1 w).ne_zero) ∧
    (∀ w ∉ T, (harmonicPartialAxis T y).1 w = 1) ∧
    ∀ v, (harmonicPartialAxis T y).2 v = mellinDiag (y.2 v).val (y.2 v).ne_zero :=
  by
    refine ⟨?_,?_,fun _ => rfl⟩
    · intro w
      change (if h : w.val ∈ T then
        shiftAt w.val (y.1 ⟨w.val,h⟩).val (y.1 ⟨w.val,h⟩).ne_zero else 1) = _
      rw [dif_pos w.property]
    intro w hw
    change (if h : w ∈ T then shiftAt w (y.1 ⟨w,h⟩).val (y.1 ⟨w,h⟩).ne_zero else 1) = _
    rw [dif_neg hw]

variable (A : TraceGroup F → ℂ) (W : ∀ w : FinitePlace F, LocalPGL (fieldAt w) → ℂ)
  (Y : InfinitePlace F → RealPGL → ℂ) (a : FinitePlace F → ℂˣ)
  (tab : ∀ w ∉ T, MixedSphericalTable w (W w) (a w))
  (fac : ∀ z : TraceGroup F, A z = (∏ᶠ w, W w (z.1 w)) * ∏ v, Y v (z.2 v))

include tab fac in
theorem harmonic_partial_invariance : harmonicOmittedInvariant T A := by
  intro z u onT offT
  rw [fac,fac]
  change (∏ᶠ w, W w (z.1 w * u w)) * (∏ v, Y v ((z.2 * 1) v)) = _
  rw [mul_one]
  apply congrArg (fun b : ℂ => b * ∏ v, Y v (z.2 v))
  apply finprod_congr
  intro w
  by_cases hw : w ∈ T
  · rw [onT w hw,mul_one]
  exact (tab w hw).1 _ _ (offT w hw)

include tab fac in
theorem harmonic_partial_restrict (y : (∀ w : T, (fieldAt w.val)ˣ) × (InfinitePlace F → ℝˣ)) :
    A (harmonicPartialAxis T y) =
      (∏ w : T, W w.val (shiftAt w.val (y.1 w).val (y.1 w).ne_zero)) *
      ∏ v, Y v (mellinDiag (y.2 v).val (y.2 v).ne_zero) := by
  obtain ⟨onT,offT,arch⟩ := harmonic_partial_coordinates T y
  have units (w : P) (hw : w ∉ T) : (harmonicPartialAxis T y).1 w ∈ unitAt w := by
    rw [offT w hw]
    exact (integralPGL (fieldAt w)).one_mem
  rw [fac,harmonic_finite_whittaker T W a tab _ units,
    ← prod_coe_sort T (fun w => W w ((harmonicPartialAxis T y).1 w))]
  apply congrArg₂ (· * ·)
  · exact prod_congr rfl fun w _ => congrArg (W w.val) (onT w)
  exact prod_congr rfl fun v _ => congrArg (Y v) (arch v)

include tab fac in
theorem harmonic_partial_integral (ν : ∀ w : P, Measure (fieldAt w)ˣ)
    [∀ w, (ν w).IsHaarMeasure] :
    (∫ y, ‖A (harmonicPartialAxis T y)‖^2 ∂harmonicPartialMeasure T ν) =
      (∏ w ∈ T, ∫ x : (fieldAt w)ˣ, ‖W w (shiftAt w x.val x.ne_zero)‖^2 ∂ν w) *
      ∏ v, ∫ x : ℝˣ, ‖Y v (mellinDiag x.val x.ne_zero)‖^2 ∂mixedRealUnitsMeasure := by
  letI := mixed_real_units_haar
  letI : SigmaFinite mixedRealUnitsMeasure := mixed_real_unit_sigma mixedRealUnitsMeasure
  letI : ∀ w : T, SigmaFinite (ν w.val) := fun w => mixed_finite_unit_sigma w.val (ν w.val)
  let f := fun (w : P) (x : (fieldAt w)ˣ) => ‖W w (shiftAt w x.val x.ne_zero)‖^2
  let g := fun v (x : ℝˣ) => ‖Y v (mellinDiag x.val x.ne_zero)‖^2
  have hf : (∫ y : ∀ w : T, (fieldAt w.val)ˣ, ∏ w : T, f w.val (y w)
      ∂Measure.pi (fun w : T => ν w.val)) = ∏ w ∈ T, ∫ x, f w x ∂ν w :=
    (@integral_fintype_prod_eq_prod ℝ _ T _ (fun w => (fieldAt w.val)ˣ)
      (fun w => f w.val) (fun w => ⟨ν w.val⟩) (fun w => mixed_finite_unit_sigma w.val (ν w.val))).trans
        (prod_attach T (fun w => ∫ x, f w x ∂ν w))
  have hg : (∫ y : V → ℝˣ, ∏ v, g v (y v)
      ∂Measure.pi (fun _ : V => mixedRealUnitsMeasure)) =
      ∏ v, ∫ x, g v x ∂mixedRealUnitsMeasure :=
    @integral_fintype_prod_eq_prod ℝ _ V _ (fun _ => ℝˣ) g
      (fun _ => ⟨mixedRealUnitsMeasure⟩) (fun _ => mixed_real_unit_sigma mixedRealUnitsMeasure)
  have point (y : (∀ w : T, (fieldAt w.val)ˣ) × (InfinitePlace F → ℝˣ)) : ‖A (harmonicPartialAxis T y)‖^2 =
      (∏ w : T, f w.val (y.1 w)) * ∏ v, g v (y.2 v) := by
    rw [harmonic_partial_restrict T A W Y a tab fac y]
    simp only [norm_mul,norm_prod,mul_pow,← prod_pow,f,g]
  simp_rw [point]
  rw [harmonicPartialMeasure,integral_prod_mul
    (fun y : ∀ w : T, (fieldAt w.val)ˣ => ∏ w : T, f w.val (y w))
    (fun y : V → ℝˣ => ∏ v, g v (y v)),hf,hg]

end Restriction

/-- No cancellation of denominators, including in the zero cases. -/
theorem harmonic_partial_ratios {I J : Type} [Fintype J]
    (T : Finset I) (M D : ℂ) (f : I → ℝ) (g : J → ℝ) (d : I → ℂ) (b : J → ℂ) :
    M / (D * (∏ v, b v) * (∏ w ∈ T, d w)) *
      (↑((∏ w ∈ T, f w) * ∏ v, g v) : ℂ) =
    M * (∏ v, (g v : ℂ) / b v) * (∏ w ∈ T, (f w : ℂ) / d w) / D := by
  rw [Complex.ofReal_mul,Complex.ofReal_prod,Complex.ofReal_prod,
    prod_div_distrib,prod_div_distrib]
  simp only [div_eq_mul_inv,mul_inv]
  ac_rfl

section Norm
variable [IsTotallyReal F] [Countable F]
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction adelicMeas adelicBorel ttAfMeas ttAfBorel
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst
  axisMeas axisInv trace_product_haar projMeas projBorel localPGLMeas localPGLBorel
  placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
local notation "Γ" => MonoidHom.range (diagonalPGL F)
local notation "ψ" => mixedDomainChar (F:=F) mixedTraceChar
variable (E : Finset (FinitePlace F))
  (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
  (ξ : Measure (AdeleRing (𝓞 F) F)) (s : Set (AdeleRing (𝓞 F) F))
  (H : ℕ → InfinitePlace F → ℕ) (α : ℕ → ι → FinitePlace F → ℂˣ)
  (η₁ : Measure (TraceGroup F)) [η₁.IsHaarMeasure]
  (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
  (k : ℕ) (i : ι) (pol : FinitePlace F → ℂ → ℂ) (R : ℂ → ℂ)
  (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ)
local notation "η₀" => Measure.prod (finitePGLHaar F) (Measure.pi η)

def harmonicPartialScale (T : Finset P) : ℂ :=
  2 * ↑(adjointCompleteTwo F) * harmonicPoleValue R /
    ((↑(Measure.haarScalarFactor η₁ η₀ : ℝ) * (idealClassResidue F : ℂ)^2) *
      (∏ v, (Complex.Gammaℝ 1 / Complex.Gammaℝ 2) *
        (Complex.Gammaℝ 2 * Complex.Gammaℂ (↑(2*H k v : ℕ)))) *
      ∏ w ∈ T, (adjointZetaOne w : ℂ) * harmonicMVFactor E α k i pol w /
        (adjointZetaTwo w : ℂ))

/-- The scaled Kirillov norm input on vectors whose whole Whittaker
function is fixed by the omitted compact subgroups. -/
def harmonicPartialMV : Prop :=
  ∀ T : Finset P, E ⊆ T → ∀ φ : TraceQuotient F → ℂ,
    Continuous φ → (∃ g : Q i, ⇑g.val =ᵐ[traceVolume (finitePGLHaar F) η] φ) →
    harmonicOmittedInvariant T (whittakerAxis ψ ξ s φ) →
      (↑(∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η₀) : ℂ) =
        harmonicPartialScale E η H α η₁ k i pol R T *
          (↑(∫ y, ‖whittakerAxis ψ ξ s φ (harmonicPartialAxis T y)‖^2
            ∂harmonicPartialMeasure T ν) : ℂ)

theorem harmonic_partial_single [∀ w, (ν w).IsHaarMeasure]
    (raw : harmonicPartialMV E η ξ s H α η₁ Q k i pol R ν) :
    harmonicSingleMV E η ξ s H α η₁ Q k i pol R ν := by
  intro φ W Y cont rep _nz tail fac
  let T := E ∪ (Filter.eventually_cofinite.mp tail).toFinset
  have sub : E ⊆ T := subset_union_left
  have tab (w : P) (hw : w ∉ T) : MixedSphericalTable w (W w) (α k i w) :=
    Classical.byContradiction (fun hfail =>
      hw (mem_union_right _ ((Filter.eventually_cofinite.mp tail).mem_toFinset.mpr hfail)))
  let A := whittakerAxis ψ ξ s φ
  have inv := harmonic_partial_invariance T A W Y (α k i) tab fac
  refine (raw T sub φ cont rep inv).trans ?_
  have hsplit := harmonic_partial_integral T A W Y (α k i) tab fac ν
  unfold A at hsplit
  rw [hsplit]
  exact harmonic_partial_ratios T (2 * ↑(adjointCompleteTwo F) * harmonicPoleValue R)
    (↑(Measure.haarScalarFactor η₁ η₀ : ℝ) * (idealClassResidue F : ℂ)^2)
    (fun w => ∫ x : (fieldAt w)ˣ, ‖W w (shiftAt w x.val x.ne_zero)‖^2 ∂ν w)
    (fun v : V => ∫ x : ℝˣ, ‖Y v (mellinDiag x.val x.ne_zero)‖^2 ∂mixedRealUnitsMeasure)
    (fun w => (adjointZetaOne w : ℂ) * harmonicMVFactor E α k i pol w / (adjointZetaTwo w : ℂ))
    (fun v => (Complex.Gammaℝ 1 / Complex.Gammaℝ 2) *
      (Complex.Gammaℝ 2 * Complex.Gammaℂ (↑(2*H k v : ℕ))))

end Norm
end QuadraticTwists.Hilbert.Hecke
