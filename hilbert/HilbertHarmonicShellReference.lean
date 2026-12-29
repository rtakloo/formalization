import HilbertHarmonicSingleNorm
import HilbertHarmonicFixedFamily

/-! §29, lines 6722–6739. Reference measures for the finite
Michel–Venkatesh identity of the fixed family. -/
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



section Local
variable (w : FinitePlace F) (u : Measure (fieldAt w)ˣ) [u.IsHaarMeasure]
local notation "U" => (Units.val ⁻¹' unitShell w : Set (fieldAt w)ˣ)

def harmonicShellReference : Measure (fieldAt w)ˣ := (u U)⁻¹ • u

omit [Countable F] [IsTotallyReal F] in
theorem harmonic_shell_bounds : 0 < u U ∧ u U < ⊤ := by
  have emb := IsOpenUnits.isOpenEmbedding_unitsVal (M := fieldAt w)
  have op : IsOpen U := (tt_unit_open w).preimage emb.continuous
  have compact : IsCompact U := by
    rw [emb.isEmbedding.isCompact_iff]
    have image : Units.val '' U = Metric.sphere (0 : fieldAt w) 1 := by
      ext x
      simp only [Metric.mem_sphere,dist_zero_right]
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact hy
      intro hx
      have h : x ≠ 0 := fun e => by simp [e] at hx
      exact ⟨Units.mk0 x h,hx,rfl⟩
    rw [image]
    exact isCompact_sphere _ _
  exact ⟨op.measure_pos u ⟨1,norm_one⟩,compact.measure_lt_top⟩

omit [Countable F] [IsTotallyReal F] in
theorem harmonic_shell_reference :
    (harmonicShellReference w u).IsHaarMeasure ∧ harmonicShellReference w u U = 1 := by
  obtain ⟨pos,fin⟩ := harmonic_shell_bounds w u
  constructor
  · exact Measure.IsHaarMeasure.smul u (ENNReal.inv_ne_zero.mpr fin.ne)
      (ENNReal.inv_ne_top.mpr pos.ne')
  rw [harmonicShellReference,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel pos.ne' fin.ne]

end Local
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
local notation "ρ" => (fun w : FinitePlace F => harmonicShellReference w (ν w))

theorem harmonic_reference_norm :
    (∀ w, (ρ w).IsHaarMeasure) ∧
    (∀ w, ρ w (Units.val ⁻¹' unitShell w) = 1) ∧
    mixedRealUnitsMeasure.IsHaarMeasure ∧
    mixedRealUnitsMeasure (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2) ∧
    (harmonicSingleMV E η ξ s H α₀ η₁ Q k i pol R ρ ↔
      harmonicFiniteMV E η ξ s H α₀ η₁ Q k i pol (harmonicCompletedGerm F) R ρ) := by
  haveI haar : ∀ w, (ρ w).IsHaarMeasure := fun w => (harmonic_shell_reference w (ν w)).1
  have mass : ∀ w, ρ w (Units.val ⁻¹' unitShell w) = 1 :=
    fun w => (harmonic_shell_reference w (ν w)).2
  refine ⟨haar,mass,mixed_real_units_haar,mixed_real_unit_window_mass,?_⟩
  have unit (w : P) (_ : w ∉ E) : ‖(α₀ k i w : ℂ)‖ = 1 :=
    harmonic_class_alpha_norm w (L w) (D w) (x w i)
  rw [harmonic_single_norm E η Y₀ x H D Q ξ s η₁ k i pol R ρ mass]
  refine ⟨?_,harmonic_finite_unit E η ξ s H α₀ η₁ Q k i pol (harmonicCompletedGerm F) R ρ mass unit⟩
  intro raw φ W Y cont rep nz T sub table fac
  have tail : ∀ᶠ w in cofinite, MixedSphericalTable w (W w) (α₀ k i w) := by
    filter_upwards [T.finite_toSet.compl_mem_cofinite] with w hw
    exact table w hw
  obtain ⟨b,prod,eq⟩ := raw φ W Y cont rep nz tail fac
  have hb := prod.unique (harmonic_spherical_product E α₀ k i pol ρ mass unit W T sub table)
  rw [hb] at eq
  exact eq

end QuadraticTwists.Hilbert.Hecke
