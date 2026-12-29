import HilbertTTQuarterRegular
import HilbertTTAbsoluteRegular
import HilbertMixedHaarExistence
import HilbertTTPacketRow

/-! §27, v1 lines 6026–6033. The regular orbit estimate with the
manuscript normalizations. The constant is chosen before the Haar
representatives, the extension of the bad tests, the weights and R. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical ENNReal nonZeroDivisors
attribute [local instance] localMeas localBorel localProper mixedUnitBorel mixedUnitCountable
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "N" => Ideal.absNorm

/-- The unit shell fixes the scalar of multiplicative Haar measure. -/
theorem harmonic_quarter_unit_haar (w : P) (μ ν : Measure (fieldAt w)ˣ)
    [μ.IsHaarMeasure] [ν.IsHaarMeasure]
    (hm : μ (Units.val ⁻¹' unitShell w) = 1) (hn : ν (Units.val ⁻¹' unitShell w) = 1) :
    μ = ν := by
  letI : LocallyCompactSpace (fieldAt w)ˣ :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := fieldAt w)).locallyCompactSpace
  have e := Measure.isMulLeftInvariant_eq_smul μ ν
  have hc : Measure.haarScalarFactor μ ν = 1 := by
    apply ENNReal.coe_injective
    rw [e,Measure.smul_apply,hn] at hm
    change (Measure.haarScalarFactor μ ν : ℝ≥0∞) * 1 = 1 at hm
    simpa using hm
  rw [e,hc,one_smul]

variable [IsTotallyReal F] (E : Finset (FinitePlace F))
local notation "S₀" => mixedPrimeSet E

/-- The unrestricted good factors are unchanged by the choice of extension
of the bad tests outside E. This comparison also fixes both Haar families. -/
theorem harmonic_quarter_remainder_eq (f g : LocalTests F)
    (hg : ∀ w : E, g.test w.val = f.test w.val)
    (ρ : Measure ℝˣ) [ρ.IsHaarMeasure]
    (hρ : ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (ν μ : ∀ w : P, Measure (fieldAt w)ˣ)
    [∀ w, (ν w).IsHaarMeasure] [∀ w, (μ w).IsHaarMeasure]
    (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (mass₀ : ∀ w, μ w (Units.val ⁻¹' unitShell w) = 1) (h : V → ℕ) :
    ttRegularRemainder E S₀ ρ g ν (absDiscWW F) (zetaWW E) h =
    ttRegularRemainder E S₀ mixedRealUnitsMeasure f μ (absDiscWW F) (zetaWW E) h := by
  have hn : ν = μ := funext fun w =>
    harmonic_quarter_unit_haar w (ν w) (μ w) (mass w) (mass₀ w)
  have hb : ttOrbitBad E g μ = ttOrbitBad E f μ := by
    funext t
    unfold ttOrbitBad
    refine prod_congr rfl fun w _ => ?_
    rw [hg w]
  rw [mixed_real_unit_window_unique ρ hρ,hn]
  funext m
  simp only [ttRegularRemainder,ttUnrestrictedE,hb]

/-- Arbitrary fixed locally constant compactly supported exceptional tests.
The normalized orbit series is absolutely convergent at every nonzero
ideal away from E. The prefix estimate controls the complex remainder
and its real part with one constant. -/
theorem harmonic_quarter_fixed (f : LocalTests F)
    (hf : ∀ w : E, IsLocallyConstant (f.test w.val)) {ε : ℝ} (he : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧
    ∀ (g : LocalTests F), (∀ w : E, g.test w.val = f.test w.val) →
    ∀ (ν : ∀ w : P, Measure (fieldAt w)ˣ) [∀ w, (ν w).IsHaarMeasure],
    (∀ w, ν w (Units.val ⁻¹' unitShell w) = 1) →
    ∀ (ρ : Measure ℝˣ) [ρ.IsHaarMeasure],
    ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2) →
    ∀ h : V → ℕ, (∀ v, 2 ≤ h v) →
    let K := ∏ v, 2*(h v:ℝ)
    let A := ttRegularRemainder E S₀ ρ g ν (absDiscWW F) (zetaWW E) h
    (∀ m : (Ideal (𝓞 F))⁰, (∀ w ∈ E, ¬ w.maximalIdeal.asIdeal ∣ m.val) →
      Summable (ttAbsoluteOrbit E ρ g ν h m) ∧
      HasSum (ttNormalizedOrbit E ρ g ν h m) (A m.val) ∧
      HasSum (fun t => (ttNormalizedOrbit E ρ g ν h m t).re) (A m.val).re) ∧
    quarterBlocks S₀ K D ε (fun m => (A m).re) ∧
    ∀ R : ℝ, 1 ≤ R → R ≤ K^(2/3:ℝ) →
      (∑ m ∈ awayIdeals S₀ R, |(A m).re| / √(N m:ℝ)) ≤
      (∑ m ∈ awayIdeals S₀ R, ‖A m‖ / √(N m:ℝ)) ∧
      (∑ m ∈ awayIdeals S₀ R, ‖A m‖ / √(N m:ℝ)) ≤ 4*(D*K^(-(1:ℝ)/3+ε))*√R := by
  choose μ hμ mass₀ using fun w : P => mixed_local_haar_exists w
  letI : ∀ w, (μ w).IsHaarMeasure := hμ
  letI := mixed_real_units_haar
  obtain ⟨D,hD,est⟩ := tt_quarter_regular E mixedRealUnitsMeasure f μ mass₀
    mixed_real_unit_window_mass hf he
  refine ⟨D,hD,?_⟩
  intro g hg ν _ mass ρ _ hρ h hh K A
  let B := ttRegularRemainder E S₀ mixedRealUnitsMeasure f μ (absDiscWW F) (zetaWW E) h
  have eq : A = B := harmonic_quarter_remainder_eq E f g hg ρ hρ ν μ mass mass₀ h
  refine ⟨?_,?_,?_⟩
  · intro m cop
    obtain ⟨_,_,conv⟩ := tt_absolute_regular E g he
    obtain ⟨hs,_,hr,_⟩ := conv ρ hρ ν mass h hh m cop
    exact ⟨hs,hr,Complex.reCLM.hasSum hr⟩
  · rw [eq]
    exact tt_quarter_re B (est h hh).1
  intro R hr hu
  refine ⟨sum_le_sum (fun m _ =>
    div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (Real.sqrt_nonneg _)),?_⟩
  rw [eq]
  exact (est h hh).2 R hr hu

/-- Proposition quarter for the original tests in the three trace rows.
The full even weights may vary independently, including weight four. -/
theorem harmonic_quarter_application
    (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (ν : ∀ w : P, Measure (fieldAt w)ˣ) [∀ w, (ν w).IsHaarMeasure],
    (∀ w, ν w (Units.val ⁻¹' unitShell w) = 1) →
    ∀ (ρ : Measure ℝˣ) [ρ.IsHaarMeasure],
    ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2) →
    ∀ k : V → ℕ, (∀ v, 4 ≤ k v ∧ Even (k v)) →
    let K := ∏ v, (k v:ℝ)
    let A := ttRegularRemainder E S₀ ρ (originalTests E mixedTraceChar L) ν
      (absDiscWW F) (zetaWW E) (fun v => k v / 2)
    ∀ R : ℝ, 1 ≤ R → R ≤ K^(2/3:ℝ) →
      (∑ m ∈ awayIdeals S₀ R, ‖A m‖ / √(N m:ℝ)) ≤ C*K^(-(1:ℝ)/3+ε)*√R ∧
      (∑ m ∈ awayIdeals S₀ R, |(A m).re| / √(N m:ℝ)) ≤ C*K^(-(1:ℝ)/3+ε)*√R := by
  let f := originalTests E mixedTraceChar L
  obtain ⟨D,hD,est⟩ := harmonic_quarter_fixed E f (tt_original_smooth E L) he
  refine ⟨4*D,by positivity,?_⟩
  intro ν _ mass ρ _ hρ k hk K A R hr hu
  let h := fun v => k v / 2
  have hh (v) : 2 ≤ h v := by
    have := (hk v).1
    unfold h
    omega
  have eq : (∏ v, 2*(h v:ℝ)) = K := by
    refine prod_congr rfl fun v _ => ?_
    obtain ⟨a,ha⟩ := (hk v).2
    have hv : 2*h v = k v := by unfold h; omega
    exact_mod_cast hv
  have limit := (est f (fun _ => rfl) ν mass ρ hρ h hh).2.2
  rw [eq] at limit
  obtain ⟨cmp,bound⟩ := limit R hr hu
  rw [← mul_assoc (4:ℝ) D] at bound
  exact ⟨bound,cmp.trans bound⟩

end QuadraticTwists.Hilbert.Hecke
