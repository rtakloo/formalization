import HilbertHarmonicSphericalProduct
import HilbertHarmonicUnitFamily

/-! §29, lines 6722–6739. A single finite product in the
Michel–Venkatesh norm identity (2.2)–(2.5), Lemma 2.2.3. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Hilbert.Density
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst
  axisMeas axisInv hHaar trace_product_haar projMeas projBorel


attribute [local instance] localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
local notation "P" => FinitePlace F
local notation "m₀" => finitePGLHaar F



omit [IsTotallyReal F] [Countable F] in
theorem harmonic_class_alpha_norm (w : P) {τ : fieldAt w → ℂ} {d : ℕ}
    (L : TracePlace w τ d) (A : MixedFamily w L) (i : L.D.Ω) :
    ‖(harmonicClassAlpha w L A i : ℂ)‖ = 1 := by
  by_cases h : (A.label i).1 = 0
  · rw [harmonicClassAlpha,dif_pos h]
    exact (harmonic_class_spherical w L A i h).choose_spec.1
  rw [harmonicClassAlpha,dif_neg h,Units.val_one,norm_one]

section Norm
local notation "V" => InfinitePlace F
local notation "Γ" => MonoidHom.range (diagonalPGL F)
local notation "ψ" => mixedDomainChar (F:=F) mixedTraceChar
variable (E : Finset (FinitePlace F))
  (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
  (ξ : Measure (AdeleRing (𝓞 F) F)) (s : Set (AdeleRing (𝓞 F) F))
  (H : ℕ → InfinitePlace F → ℕ) (α : ℕ → ι → FinitePlace F → ℂˣ)
  (η₁ : Measure (TraceGroup F))
  (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
  (m : InfinitePlace F → Measure ℝˣ) (μ : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ)
  (k : ℕ) (i : ι) (pol : FinitePlace F → ℂ → ℂ) (f Z : ℂ → ℂ)


local notation "dF" => localExponent (differentIdeal ℤ (𝓞 F))
local notation "η₀" => Measure.prod (finitePGLHaar F) (Measure.pi η)
local notation "C₀" => idealClassResidue F
variable (R : ℂ → ℂ) (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [η₁.IsHaarMeasure]

def harmonicSingleMV : Prop :=
  ∀ (φ : TraceQuotient F → ℂ) (W : ∀ w : P, LocalPGL (fieldAt w) → ℂ)
    (Y : V → RealPGL → ℂ),
    Continuous φ → (∃ g : Q i, ⇑g.val =ᵐ[traceVolume (finitePGLHaar F) η] φ) →
    (∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η₀) ≠ 0 →
    (tail : ∀ᶠ w in cofinite, MixedSphericalTable w (W w) (α k i w)) →
    (∀ z : TraceGroup F,
      (∫ x in s, conj (ψ x) * φ (leftProjection Γ (axisUnipotent x * z)) ∂ξ) =
        (∏ᶠ w, W w (z.1 w)) * ∏ v, Y v (z.2 v)) →
      let T := E ∪ (Filter.eventually_cofinite.mp tail).toFinset
      (↑(∫ z in leftDomain Γ, ‖φ (leftProjection Γ z)‖^2 ∂η₀) : ℂ) =
        2 * ↑(adjointCompleteTwo F) * harmonicPoleValue R *
        (∏ v, (↑(∫ y : ℝˣ, ‖Y v (mellinDiag y.val y.ne_zero)‖^2 ∂mixedRealUnitsMeasure) : ℂ) /
          ((Complex.Gammaℝ 1 / Complex.Gammaℝ 2) *
          (Complex.Gammaℝ 2 * Complex.Gammaℂ (↑(2*H k v : ℕ))))) *
        (∏ w ∈ T, adjointSelectedRatio w (W w) (harmonicMVFactor E α k i pol w) (ν w)) /
        (↑(Measure.haarScalarFactor η₁ η₀ : ℝ) * (C₀ : ℂ) ^ 2)

end Norm

variable (E : Finset (FinitePlace F)) (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (Y₀ : ∀ w : FinitePlace F, HarmonicKirillovData w)
local notation "L" => (fun w => harmonicKirillovPlace w (Y₀ w))
variable (x : ∀ w, ι → (harmonicKirillovPlace w (Y₀ w)).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (D : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y₀ w)))
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
local notation "α₀" => (fun (_ : ℕ) i w => harmonicClassAlpha w (L w) (D w) (x w i))
variable (ξ : Measure (AdeleRing (𝓞 F) F)) (s : Set (AdeleRing (𝓞 F) F))
    (η₁ : Measure (TraceGroup F)) [η₁.IsHaarMeasure]
    (k : ℕ) (i : ι) (pol : FinitePlace F → ℂ → ℂ) (R : ℂ → ℂ)
    (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (ν w).IsHaarMeasure]
omit [IsTotallyReal F] [Countable F] in
theorem harmonic_exceptional_product
    (hn : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (W : ∀ w : P, LocalPGL (fieldAt w) → ℂ)
    (T U : Finset P) (ht : E ⊆ T) (hu : E ⊆ U)
    (t : ∀ w ∉ T, MixedSphericalTable w (W w) (α₀ k i w))
    (u : ∀ w ∉ U, MixedSphericalTable w (W w) (α₀ k i w)) :
    (∏ w ∈ T, adjointSelectedRatio w (W w) (harmonicMVFactor E α₀ k i pol w) (ν w)) = ∏ w ∈ U, adjointSelectedRatio w (W w) (harmonicMVFactor E α₀ k i pol w) (ν w) := by
  have prod := harmonic_spherical_product E α₀ k i pol ν hn
    (fun w _ => harmonic_class_alpha_norm w (L w) (D w) (x w i)) W
  exact (prod T ht t).unique (prod U hu u)

theorem harmonic_single_norm
    (hn : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1) :
    harmonicSingleMV E η ξ s H α₀ η₁ Q k i pol R ν ↔
    harmonicUnitMV E η ξ s H α₀ η₁ Q k i pol (harmonicCompletedGerm F) R ν := by
  obtain ⟨mz,pz,zeta⟩ := harmonic_completed_germ F
  have hz : harmonicPoleValue (harmonicCompletedGerm F) = (idealClassResidue F : ℂ) :=
    harmonic_zeta_normalization _ mz pz zeta
  have unit (w : P) (_ : w ∉ E) : ‖(α₀ k i w : ℂ)‖ = 1 :=
    harmonic_class_alpha_norm w (L w) (D w) (x w i)
  constructor
  · intro raw
    apply harmonic_finite_unit E η ξ s H α₀ η₁ Q k i pol (harmonicCompletedGerm F) R ν hn unit
    intro φ W Y cont rep nz T sub table fac
    have tail : ∀ᶠ w in cofinite, MixedSphericalTable w (W w) (α₀ k i w) := by
      filter_upwards [T.finite_toSet.compl_mem_cofinite] with w hw
      exact table w hw
    let U := E ∪ (Filter.eventually_cofinite.mp tail).toFinset
    have tab (w) (hw : w ∉ U) : MixedSphericalTable w (W w) (α₀ k i w) := by
      refine Classical.byContradiction (fun hfail => ?_)
      exact hw (mem_union_right _ ((Filter.eventually_cofinite.mp tail).mem_toFinset.mpr hfail))
    have prod := harmonic_exceptional_product E Y₀ x D k i pol ν hn W T U sub subset_union_left table tab
    rw [hz,prod]
    exact raw φ W Y cont rep nz tail fac
  intro raw φ W Y cont rep nz tail fac
  obtain ⟨b,prod,eq⟩ := raw φ W Y cont rep nz tail fac
  let U := E ∪ (Filter.eventually_cofinite.mp tail).toFinset
  have tab (w) (hw : w ∉ U) : MixedSphericalTable w (W w) (α₀ k i w) := by
    refine Classical.byContradiction (fun hfail => ?_)
    exact hw (mem_union_right _ ((Filter.eventually_cofinite.mp tail).mem_toFinset.mpr hfail))
  have hb := prod.unique (harmonic_spherical_product E α₀ k i pol ν hn unit W U subset_union_left tab)
  rw [hb,hz] at eq
  exact eq

end QuadraticTwists.Hilbert.Hecke
