import Manin.UnitaryShell
import Manin.UnitaryMellin
import Manin.UnitaryTopology
import Mathlib.MeasureTheory.Measure.Regular

/-! A09. Specialize global continuation and tensor factorization separately
to the normalized Haar measure and the actual polynomial Gaussian tensor. -/

namespace Manin
open NumberField InfinitePlace IsDedekindDomain MeasureTheory
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}
    {χ : NarrowIdele K →* ℂ}

/-- Finite local-field compactness and the archimedean classification of
continuous unitary characters (Poonen, Tate's thesis, §4). -/
def UnitaryLocalData (K : Type) [Field K] [NumberField K] : Prop :=
  (∀ v : HeightOneSpectrum (𝓞 K), IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K))) ∧
  ∀ χ : NarrowIdele K →* ℂ, Continuous χ → (∀ x, ‖χ x‖ = 1) →
    ∃ d : UnitaryArchData K, UnitaryMatches χ d

/-- A multiplicative Haar box. Both archimedean radii are ordinary,
so the complex normalized absolute value runs from one to exp(2). -/
def unitaryBox (K : Type) [Field K] [NumberField K] : Set (NarrowIdele K) :=
  {x | (∀ v : HeightOneSpectrum (𝓞 K), Valued.v (x.val.2 v) = 1) ∧
    (∀ v, |(InfiniteAdeleRing.ringEquiv_mixedSpace K x.val.1).1 v| ∈ Set.Icc 1 (Real.exp 1)) ∧
    (∀ v, ‖(InfiniteAdeleRing.ringEquiv_mixedSpace K x.val.1).2 v‖ ∈ Set.Icc 1 (Real.exp 1))}

noncomputable local instance unitaryBorel (K : Type) [Field K] [NumberField K] :
    MeasurableSpace (NarrowIdele K) := borel _

/-- Unit volume on every finite unit group, dx/|x| at real places and
2 dx dy / r² at complex places. A single box fixes the global scalar. -/
def UnitaryHaar (μ : Measure (NarrowIdele K)) : Prop :=
  μ.IsHaarMeasure ∧ μ.Regular ∧
  μ (unitaryBox K) = ENNReal.ofReal ((∏ _ : {v : InfinitePlace K // IsReal v}, (2 : ℝ)) *
    (∏ _ : {v : InfinitePlace K // IsComplex v}, 4 * Real.pi))

noncomputable def unitaryIntegrand (q : (Ideal (𝓞 K))⁰) (χ : NarrowIdele K →* ℂ)
    (d : UnitaryArchData K) (s : ℂ) (x : NarrowIdele K) : ℂ :=
  unitaryTest q χ d x.val * χ x * (unitaryNorm x : ℂ) ^ s

/-- Concrete hypotheses for the specialization to this elementary tensor. -/
def UnitaryReady (q : (Ideal (𝓞 K))⁰) (χ : NarrowIdele K →* ℂ) (d : UnitaryArchData K) : Prop :=
  UnitaryCharacter q χ ∧ UnitaryMatches χ d ∧
  Continuous (unitaryClassNorm K) ∧ (∀ y : UnitaryClassGroup K, 0 < unitaryClassNorm K y) ∧
  (∃ ψ : UnitaryClassGroup K →* ℂ, Continuous ψ ∧ ψ ≠ 1 ∧
    (∀ z, ‖ψ z‖ = 1) ∧ ∀ x, ψ (QuotientGroup.mk x) = χ x) ∧
  (∀ v, IsLocallyConstant (unitaryLocalTest q χ v) ∧ HasCompactSupport (unitaryLocalTest q χ v)) ∧
  (∀ v : HeightOneSpectrum (𝓞 K), ¬ v.asIdeal ∣ q.val → ∀ x : v.adicCompletion K,
    unitaryLocalTest q χ v x = if x ∈ v.adicCompletionIntegers K then 1 else 0) ∧
  (∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ q.val → ∀ x : (v.adicCompletion K)ˣ,
    Valued.v x.val = 1 → unitaryLocalTest q χ v x.val * χ (unitaryLocal v x) = 1)

theorem unitary_ready (hl : UnitaryLocalData K) (h : UnitaryCharacter q χ) :
    ∃ d : UnitaryArchData K, UnitaryReady q χ d := by
  obtain ⟨d, hd⟩ := hl.2 χ h.1 h.2.1
  exact ⟨d, h, hd, unitaryClassNorm_continuous K, unitaryClassNorm_pos, unitaryClass_character h,
    fun v => ⟨unitary_test_locally_constant q h.1 h.2.1 v, unitary_test_compact q χ v (hl.1 v)⟩,
    fun _ hv => unitary_test_away χ hv, fun _ hv => unitary_test_unit χ hv⟩

/-- Tate 4.4.1. This assumption specifies the original integral on
Re s > 1 and the exceptional quasi-characters, without Euler products. -/
def UnitaryContinuation (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (q : (Ideal (𝓞 K))⁰) (χ : NarrowIdele K →* ℂ) (d : UnitaryArchData K),
    UnitaryReady q χ d → ∃ (μ : Measure (NarrowIdele K)) (J : ℂ → ℂ), UnitaryHaar μ ∧
    (∀ s : ℂ, (fun x => χ x * (unitaryNorm x : ℂ) ^ s) ≠ (fun _ => 1) →
      (fun x => χ x * (unitaryNorm x : ℂ) ^ s) ≠ (fun x => (unitaryNorm x : ℂ)) →
      DifferentiableAt ℂ J s) ∧
    ∀ s : ℂ, 1 < s.re → Integrable (unitaryIntegrand q χ d s) μ ∧
      J s = ∫ x, unitaryIntegrand q χ d s x ∂μ

/-- Tate 3.3.1 and §§2.5, 4.5 for the indicated measures. Each omitted
unit integral is one. Elsewhere the disjoint shells have unit multiplicative
volume. This input involves no ideal series and no continuation. -/
def UnitaryFactorization (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (q : (Ideal (𝓞 K))⁰) (χ : NarrowIdele K →* ℂ) (d : UnitaryArchData K),
    UnitaryReady q χ d → ∀ μ : Measure (NarrowIdele K), UnitaryHaar μ →
    ∀ s : ℂ, 1 < s.re → Integrable (unitaryIntegrand q χ d s) μ →
      ∃ E : ℂ, HasProd (fun P : PrimeAway q => unitaryShell χ s P) E ∧
        (∫ x, unitaryIntegrand q χ d s x ∂μ) = unitaryArchIntegral d s * E

theorem unitary_global_tate (h : UnitaryCharacter q χ) (hz : UnitaryFullZeta K)
    (hl : UnitaryLocalData K) (hm : UnitaryMellin)
    (hc : UnitaryContinuation K) (hf : UnitaryFactorization K) : UnitaryTate q χ := by
  obtain ⟨d, hd⟩ := unitary_ready hl h
  obtain ⟨μ, J, hμ, hj, he⟩ := hc q χ d hd
  apply unitary_tate_iff_on.mpr
  refine ⟨{s : ℂ | 0 < s.re}, J, unitaryGamma d,
    isOpen_lt continuous_const Complex.continuous_re,
    fun s hs => show 0 < s.re from zero_lt_one.trans_le hs,
    fun s _ => hj s, unitaryGamma_diff d, fun s hs => unitaryGamma_ne d hs, ?_⟩
  intro s hs
  obtain ⟨hi, hJ⟩ := he s hs
  obtain ⟨E, hE, hprod⟩ := hf q χ d hd μ hμ s hs hi
  rw [hJ, hprod, unitary_mellin d hm hs, hE.unique (unitary_shell_product h.2.2.2.2.1 hz h.2.1 hs)]

/-- Lemma 8.1 on q after applying the analytic inputs at any auxiliary
modulus Q with larger prime support. Q = q is allowed. -/
theorem unitary_lemma_8_1_aux {Q : (Ideal (𝓞 K))⁰} (hQ : UnitaryNested q Q)
    (h : UnitaryCharacter q χ) (hz : UnitaryFullZeta K)
    (hl : UnitaryLocalData K) (hm : UnitaryMellin) (hc : UnitaryContinuation K)
    (hf : UnitaryFactorization K) (hk : SimplePoleTauberian) :
    Filter.Tendsto (fun X : ℝ => (∑ I ∈ normWindow q X, narrowIdealWeight χ I) / (X : ℂ))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun X : ℝ => (∑ I ∈ normWindow q X, star (narrowIdealWeight χ I)) / (X : ℂ))
      Filter.atTop (nhds 0) := by
  have h' : UnitaryCharacter Q χ :=
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, unitary_nested_unramified hQ h.2.2.2.2.1, h.2.2.2.2.2⟩
  exact unitary_restored_cancellation hQ h hz (unitary_global_tate h' hz hl hm hc hf) hk

theorem unitary_lemma_8_1 (h : UnitaryCharacter q χ) (hz : UnitaryFullZeta K)
    (hl : UnitaryLocalData K) (hm : UnitaryMellin) (hc : UnitaryContinuation K)
    (hf : UnitaryFactorization K) (hk : SimplePoleTauberian) :
    Filter.Tendsto (fun X : ℝ => (∑ I ∈ normWindow q X, narrowIdealWeight χ I) / (X : ℂ))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun X : ℝ => (∑ I ∈ normWindow q X, star (narrowIdealWeight χ I)) / (X : ℂ))
      Filter.atTop (nhds 0) :=
  unitary_lemma_8_1_aux (Q := q) (fun _ _ hd => hd) h hz hl hm hc hf hk

end Manin
