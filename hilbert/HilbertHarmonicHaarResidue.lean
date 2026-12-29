import HilbertHarmonicFixedNorm

/-! §29, lines 6722–6739. Michel–Venkatesh (2.2)–(2.5), Lemma 2.2.3.
Convert a Rankin residue norm with unit-mass finite shells to the
different-scaled local measures and the completed adjoint value. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
section Shell
open NumberField IsDedekindDomain MeasureTheory Finset
open scoped Classical ENNReal
attribute [local instance] localMeas localBorel localProper mixedUnitBorel mixedUnitCountable
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "dF" => localExponent (differentIdeal ℤ (𝓞 F))
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

theorem harmonic_scale_mass :
    HasProd (fun w : P => ((differentScale dF w).toReal : ℂ))
      (↑((Real.sqrt (absDiscWW F))⁻¹) : ℂ) := by
  obtain ⟨E,hE,e⟩ := ideal_places (trace_different_nonzero F)
  have h : HasProd (fun w : P => ((differentScale dF w).toReal : ℂ))
      (↑((Real.sqrt (absDiscWW F))⁻¹) : ℂ) := by
    have hh := hasProd_prod_of_ne_finset_one (s := E)
      (f := fun w : P => ((differentScale dF w).toReal : ℂ))
      (fun w hw => by simp [differentScale,hE w hw])
    rw [← Complex.ofReal_prod,← ENNReal.toReal_prod,different_volume,e,
      different_norm_discriminant,ENNReal.toReal_ofReal (by positivity)] at hh
    exact hh
  exact h

theorem harmonic_scale_prod (a b : P → ℂ) (c : ℂ)
    (ha : HasProd a c) (hb : ∀ w, b w = ((differentScale dF w).toReal : ℂ) * a w) :
    (∏' w, b w) = (↑((Real.sqrt (absDiscWW F))⁻¹) : ℂ) * c := by
  rw [show b = (fun w => ((differentScale dF w).toReal : ℂ)) * a from funext hb]
  exact ((harmonic_scale_mass (F:=F)).mul ha).tprod_eq

theorem harmonic_shell_ratio (w : P) (μ ν : Measure (fieldAt w)ˣ)
    [μ.IsHaarMeasure] [ν.IsHaarMeasure]
    (hn : ν (Units.val ⁻¹' unitShell w) = 1)
    (hm : μ (Units.val ⁻¹' unitShell w) = differentScale dF w)
    (W : LocalPGL (fieldAt w) → ℂ) (a : ℂ) :
    adjointSelectedRatio w W a μ =
      ((differentScale dF w).toReal : ℂ) * adjointSelectedRatio w W a ν := by
  letI : LocallyCompactSpace (fieldAt w)ˣ :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := fieldAt w)).locallyCompactSpace
  have e := Measure.isMulLeftInvariant_eq_smul μ ν
  have hc : (Measure.haarScalarFactor μ ν : ℝ≥0∞) = differentScale dF w := by
    rw [e, Measure.smul_apply, hn] at hm
    change (Measure.haarScalarFactor μ ν : ℝ≥0∞) * 1 = differentScale dF w at hm
    simpa using hm
  have hh : μ = differentScale dF w • ν := by
    rw [← hc]
    exact e
  unfold adjointSelectedRatio
  rw [hh,integral_smul_measure,smul_eq_mul,Complex.ofReal_mul,mul_div_assoc]

theorem harmonic_mass_cancel (x c d r a b t : ℂ)
    (hc : c ≠ 0) (hd : d ≠ 0) (hr : r ≠ 0) :
    c * (2*x/r/c * (r*a/r) * b * t) = 2*x*d*a*b*(d⁻¹*t)/r := by
  field_simp
  ring

end Shell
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
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 200000

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst
  axisMeas axisInv hHaar trace_product_haar projMeas projBorel


attribute [local instance] localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
local notation "P" => FinitePlace F
local notation "m₀" => finitePGLHaar F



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

omit [Countable F] in
theorem harmonic_rankin_mass (R : ℂ → ℂ)
    (unit : ∀ w ∉ E, ‖(α k i w : ℂ)‖ = 1)
    (bad : harmonicAdjointPolynomials E pol) (df : Differentiable ℂ f)
    (ray : harmonicOriginalRay E (α k i) pol f)
    (mz : MeromorphicAt Z 1) (pz : mz.order = ((-1:ℤ) : WithTop ℤ))
    (mr : MeromorphicAt R 1) (pr : mr.order = ((-1:ℤ) : WithTop ℤ))
    (zeta : ∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
      Z z = ttDeletedZeta (F:=F) ∅ z * Complex.Gammaℝ z ^ Fintype.card V)
    (tensor : ∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
      R z = harmonicTensorRankin E (fun v => 2*H k v-1) (α k i) pol z)
    (hh : ∀ v, 2 ≤ H k v) :
    limUnder (𝓝[≠] (1:ℂ)) (fun z => (z-1)*R z) =
      (C₀ : ℂ) * (f 1 * ∏ v, Complex.Gammaℝ 2 * Complex.Gammaℂ (↑(2*H k v : ℕ))) := by
  have val := (harmonic_original_quotient E (fun v => 2*H k v-1) (α k i) unit pol bad f df ray Z R mz pz mr pr zeta tensor).1
  have sh (v : V) : 1 + (↑(2*H k v-1+1:ℕ) : ℂ) - 1 = ↑(2*H k v:ℕ) := by
    rw [show 2*H k v-1+1 = 2*H k v from by have := hh v; omega]
    ring
  simp only [adjointGammaFactor,sh,one_add_one_eq_two] at val
  obtain ⟨hol,_,eq⟩ := harmonic_quotient_regular R Z mr pr mz pz
  obtain ⟨b,_,hb⟩ := adjoint_simple_residue mz pz
  have hz := harmonic_zeta_normalization Z mz pz zeta
  rw [hb.limUnder_eq] at hz
  rw [← hz,← val]
  have hq : Tendsto (harmonicRankinQuotient R Z) (𝓝[≠] (1:ℂ)) (𝓝 (harmonicRankinQuotient R Z 1)) := hol.continuousAt.continuousWithinAt.tendsto
  refine Tendsto.limUnder_eq ((hb.mul hq).congr' ?_)
  filter_upwards [eq] with z he
  exact (mul_right_comm (z-1) (Z z) (harmonicRankinQuotient R Z z)).trans (by rw [mul_assoc,he.2])

variable [∀ v, (m v).IsHaarMeasure]

omit [Countable F] in
theorem harmonic_measured_constant {G : Type} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]
    [SecondCountableTopology G] (ha₀ ha₁ : Measure G) [ha₀.IsHaarMeasure] [ha₁.IsHaarMeasure]
    (arch : ∀ v, m v (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (Y : V → ℝˣ → ℂ) (B : V → ℂ) (A b : ℂ) (s₀ : Set G) (φ : G → ℂ)
    (raw : (↑(∫ z in s₀, ‖φ z‖^2 ∂ha₀) : ℂ) =
      ↑(adjointMVConstant ha₀ ha₁ (adjointCompleteTwo F) C₀) *
      (↑C₀ * A / ↑C₀) *
      (∏ v, (↑(∫ y, ‖Y v y‖^2 ∂mixedRealUnitsMeasure) : ℂ) / B v) * b) :
    (↑(∫ z in s₀, ‖φ z‖^2 ∂ha₁) : ℂ) =
      2 * adjointCompleteZeta F 2 * ↑(Real.sqrt (absDiscWW F)) * A *
      (∏ v, (↑(∫ y, ‖Y v y‖^2 ∂m v) : ℂ) / B v) *
      ((↑((Real.sqrt (absDiscWW F))⁻¹) : ℂ) * b) / ↑C₀ := by
  have realEq (v : V) : m v = mixedRealUnitsMeasure :=
    mixed_real_unit_window_unique _ (arch v)
  have hD : (↑(Real.sqrt (absDiscWW F)) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (zero_lt_one.trans_le (disc_bound F))).ne'
  have hc : (↑(Measure.haarScalarFactor ha₁ ha₀ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Measure.haarScalarFactor_pos_of_isHaarMeasure ha₁ ha₀).ne'
  have hk : (C₀ : ℂ) ≠ 0 := by exact_mod_cast (ideal_class_count_normalized F).2.2.1.ne'
  rw [adjoint_haar_domain ha₀ ha₁ s₀ φ,Complex.ofReal_mul,raw,(adjoint_complete_two F).2]
  simp only [realEq,adjointMVConstant,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_inv,
    Complex.ofReal_ofNat]
  exact harmonic_mass_cancel _ _ _ _ _ _ _ hc hD hk

end Norm
end QuadraticTwists.Hilbert.Hecke
