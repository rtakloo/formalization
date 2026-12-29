import HilbertHarmonicShellReference
import HilbertHarmonicGlobalFamily

/-! §29, 6722–6739. One unit-shell norm law on the rational twisted
image supplies both sets of deleted factors for §30. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Hilbert.Density
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
variable {ι : Type}

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 200000

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst
  axisMeas axisInv hHaar trace_product_haar projMeas projBorel


attribute [local instance] localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
local notation "P" => FinitePlace ℚ
local notation "m₀" => finitePGLHaar ℚ
variable (E : Finset (FinitePlace ℚ)) (η : InfinitePlace ℚ → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (Y₀ : ∀ w : FinitePlace ℚ, HarmonicKirillovData w)
local notation "L" => (fun w => harmonicKirillovPlace w (Y₀ w))
variable (x : ∀ w, ι → (harmonicKirillovPlace w (Y₀ w)).D.Ω) (H : ℕ → InfinitePlace ℚ → ℕ)
    (D : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y₀ w)))
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) η)))
local notation "adm" => (fun k i => harmonicArchAdmission η (Q i) (H k))
local notation "n₀" => (fun k j => 2*H k j-1)
local notation "α₀" => (fun (_ : ℕ) i w => harmonicClassAlpha w (L w) (D w) (x w i))
local notation "a₁" => (fun i w => harmonicClassFirst w (L w) (D w) (x w i))
local notation "a₂" => (fun i w => harmonicClassSecond w (L w) (D w) (x w i))
local notation "Z" => harmonicCompletedGerm ℚ
variable (ξ : Measure (AdeleRing (𝓞 ℚ) ℚ)) (s : Set (AdeleRing (𝓞 ℚ) ℚ))
    (η₁ : Measure (TraceGroup ℚ)) [η₁.IsHaarMeasure]
    (m : InfinitePlace ℚ → Measure ℝˣ) [∀ j, (m j).IsHaarMeasure]
    (μ : ∀ w : FinitePlace ℚ, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]
local notation "ν" => (fun w : P => harmonicShellReference w (μ w))

theorem harmonic_rational_endpoints
    (hH : ∀ k v, H k v = k+2)
    (hm : ∀ j, m j (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) =
      differentScale (localExponent (differentIdeal ℤ (𝓞 ℚ))) w)
    (ρ : ℕ → Finset ι) (tw : ι → ι) (G : ι → ℂ → ℂ)
    (pol : ℕ → ι → P → ℂ → ℂ) (f R : ℕ → ι → ℂ → ℂ)
    (rows : ∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw,
      harmonicAdjointPolynomials E (pol k i) ∧
      Differentiable ℂ (f k i) ∧
      (∃ B : ℝ, ∀ t : ℝ, B < t → f k i t =
        (∏' w : {w : P // w ∉ E}, adjointEulerFactor w.val (α₀ k i w.val) t) *
        (∏ w ∈ E, pol k i w (adjointPrimePower w t))⁻¹) ∧
      (∃ mr : MeromorphicAt (R k i) 1, mr.order = ((-1:ℤ) : WithTop ℤ)) ∧
      (∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
        R k i z = harmonicTensorRankin E (n₀ k) (α₀ k i) (pol k i) z))
    (normLaw : ∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw,
      harmonicSingleMV E η ξ s H α₀ η₁ Q k i (pol k i) (R k i) ν) :
    let T := fun k i => harmonicScalarExtension (pol k i)
    let B := fun k i z => Z z * harmonicRankinQuotient (R k i) Z z
    let inc := fun U i => harmonicIncomplete U (a₁ i) (a₂ i) (G i)
    (∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw,
      harmonicIndexedEuler E H α₀ k i (T k i) (B k i) 0) ∧
    (∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw,
      harmonicImageMV E η ξ s L H α₀ x η₁ (fun _ => Q) m μ k i (T k i) (B k i) 0 E (inc E i)) ∧
    (∀ᶠ cut in atTop, ∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw,
      harmonicImageMV E η ξ s L H α₀ x η₁ (fun _ => Q) m μ k i (T k i) (B k i) 0
        (adjointCutoff E cut) (inc (adjointCutoff E cut) i)) := by
  intro T B inc
  obtain ⟨mz,pole,zeta⟩ := harmonic_completed_germ ℚ
  have unit (k i) (w : P) (_ : w ∉ E) : ‖(α₀ k i w : ℂ)‖ = 1 :=
    harmonic_class_alpha_norm w (L w) (D w) (x w i)
  have law : ∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw,
      harmonicGlobalMV η ξ s H α₀ η₁ (fun _ => Q) m μ k i
        (harmonicFullLocal E α₀ k i (pol k i)) (harmonicRankinQuotient (R k i) Z 1) := by
    filter_upwards [rows,normLaw] with k hk hn
    intro i hi
    obtain ⟨bad,hf,ray,⟨mr,pr⟩,tensor⟩ := hk i hi
    obtain ⟨haar,mass,_,_,ref⟩ := harmonic_reference_norm E η Y₀ x H D Q ξ s η₁ k i
      (pol k i) (R k i) μ
    letI : ∀ w, (ν w).IsHaarMeasure := haar
    have raw := harmonic_finite_unit E η ξ s H α₀ η₁ Q k i (pol k i) Z (R k i) ν
      mass (unit k i) (ref.mp (hn i hi))
    have residue := harmonic_unit_residue E η ξ s H α₀ η₁ Q m μ k i (pol k i) Z (R k i) ν
      mass hμ hm mz pole zeta raw
    have hh (v) : 2 ≤ H k v := by rw [hH]; omega
    have expLaw := harmonic_image_norm E η ξ s H α₀ η₁ Q m μ k i (pol k i) (f k i) Z (R k i)
      hh mz pole zeta mr pr tensor (unit k i) bad hf ray residue
    rw [(harmonic_original_quotient E (n₀ k) (α₀ k i) (unit k i) (pol k i) bad (f k i) hf
      ray Z (R k i) mz pole mr pr zeta tensor).1]
    exact harmonic_explicit_mv E η ξ s H α₀ η₁ Q m μ k i (pol k i) (f k i) Z hh mz pole zeta expLaw
  have result := harmonic_global_endpoints E η ξ s L H α₀ x tw ρ η₁ (fun _ => Q) m μ
    Rat.infinitePlace hm hμ Z mz pole zeta pol f R (fun _ _ => 0) (fun U _ => inc U) (by
      filter_upwards [rows] with k hk
      intro i hi
      obtain ⟨bad,hf,ray,mer,tensor⟩ := hk i hi
      refine ⟨unit k i,bad,hf,ray,mer,?_⟩
      filter_upwards [tensor,zeta,self_mem_nhdsWithin] with z hz ez hz'
      rw [hz,ez]
      exact harmonic_tensor_factor E (n₀ k) (α₀ k i) (unit k i) (pol k i) bad
        (f k i) hf ray z hz') law
  simpa only [zero_mul,Complex.exp_zero,one_mul] using result.2.2

end QuadraticTwists.Hilbert.Hecke
