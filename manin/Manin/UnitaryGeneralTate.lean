import Manin.UnitaryNormalization
import Manin.UnitaryBruhat

/-! Global zeta integrals on an arbitrary elementary Schwartz–Bruhat
tensor. The character line lies on the idèle class group. -/

namespace Manin
open NumberField MeasureTheory IsDedekindDomain
open scoped Classical NNReal nonZeroDivisors
attribute [local instance] unitaryBorel unitaryIdeleBorelSpace unitaryIdele_countable

variable {K : Type} [Field K] [NumberField K]

/-- Place multiplicities one and two at infinity and the negative
valuation exponent in the finite value group. -/
theorem unitary_class_module (x : NarrowIdele K) :
    unitaryClassNorm K (QuotientGroup.mk x) =
      (∏ w, mixedEmbedding.normAtPlace w
        (InfiniteAdeleRing.ringEquiv_mixedSpace K x.val.1) ^ InfinitePlace.mult w) *
      ∏ᶠ v : HeightOneSpectrum (𝓞 K), (Ideal.absNorm v.asIdeal : ℝ) ^
        (WithZero.unzero (show Valued.v (x.val.2 v) ≠ 0 from by
          have h : x.val.2 v * x.inv.2 v = 1 :=
            congrArg (fun a : AdeleRing (𝓞 K) K => a.2 v) x.val_inv
          have e : Valued.v (x.val.2 v) * Valued.v (x.inv.2 v) = 1 := by
            rw [← map_mul, h, map_one]
          exact left_ne_zero_of_mul (e.trans_ne one_ne_zero))).toAdd := rfl

noncomputable def unitaryClassLine (ψ : UnitaryClassGroup K →* ℂ) (s : ℂ) :
    UnitaryClassGroup K →* ℂ where
  toFun y := ψ y * (unitaryClassNorm K y : ℂ) ^ s
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul, map_mul, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (unitaryClassNorm_pos x).le (unitaryClassNorm_pos y).le,
      mul_mul_mul_comm]

theorem unitary_class_line (ψ : UnitaryClassGroup K →* ℂ) (hc : Continuous ψ)
    (hn : ∀ y, ‖ψ y‖ = 1) (s : ℂ) :
    Continuous (unitaryClassLine ψ s) ∧
    ∀ y, ‖unitaryClassLine ψ s y‖ = unitaryClassNorm K y ^ s.re := by
  refine ⟨hc.mul ((Complex.continuous_ofReal.comp (unitaryClassNorm_continuous K)).cpow
    continuous_const (fun y => Complex.ofReal_mem_slitPlane.mpr (unitaryClassNorm_pos y))), ?_⟩
  intro y
  change ‖ψ y * (unitaryClassNorm K y : ℂ) ^ s‖ = _
  rw [norm_mul, hn, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (unitaryClassNorm_pos y)]

noncomputable def unitaryGlobalKernel (f : AdeleRing (𝓞 K) K → ℂ)
    (ξ : UnitaryClassGroup K →* ℂ) (x : NarrowIdele K) : ℂ :=
  f x.val * ξ (QuotientGroup.mk x)

/-- Poonen, Tate's thesis, §5.4 and Theorem 5.16(a,b), restricted to
elementary tensors and a unitary line, for some fixed global Haar measure. -/
def UnitaryGeneralTate (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ ν : Measure (NarrowIdele K), ν.IsHaarMeasure ∧ ν.Regular ∧
  ∀ (f : AdeleRing (𝓞 K) K → ℂ), UnitaryPureTest f →
  ∀ (ψ : UnitaryClassGroup K →* ℂ), Continuous ψ → (∀ y, ‖ψ y‖ = 1) →
  ∀ (ξ : ℂ → UnitaryClassGroup K →* ℂ),
    (∀ s y, ξ s y = ψ y * (unitaryClassNorm K y : ℂ) ^ s) →
    (∀ s, Continuous (ξ s) ∧ ∀ y, ‖ξ s y‖ = unitaryClassNorm K y ^ s.re) →
    ∃ J : ℂ → ℂ, (∀ s, ξ s ≠ 1 →
      (fun y => ξ s y) ≠ (fun y => (unitaryClassNorm K y : ℂ)) →
      DifferentiableAt ℂ J s) ∧
    ∀ s : ℂ, 1 < s.re → Integrable (unitaryGlobalKernel f (ξ s)) ν ∧
      J s = ∫ x, unitaryGlobalKernel f (ξ s) x ∂ν

theorem unitary_specialize_tate
    (hl : ∀ v : HeightOneSpectrum (𝓞 K),
      IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
    (ht : UnitaryGeneralTate K) : UnitarySchwartzContinuation K := by
  obtain ⟨ν, hν, hrν, ht⟩ := ht
  obtain ⟨μ, hm, _⟩ := unitaryHaar_exists_unique hl
  haveI := unitaryIdele_locallyCompact hl
  haveI := hm.1
  haveI := hm.2.1
  let c := Measure.haarScalarFactor μ ν
  have he : μ = c • ν := Measure.isMulLeftInvariant_eq_smul_of_regular μ ν
  intro q χ d h hs
  obtain ⟨ψ, hc, _, hn, hx⟩ := h.2.2.2.2.1
  obtain ⟨J, hd, hi⟩ := ht _ (unitary_pure_test h hs) ψ hc hn
    (unitaryClassLine ψ) (fun _ _ => rfl) (unitary_class_line ψ hc hn)
  have hp (s : ℂ) (x : NarrowIdele K) : unitaryClassLine ψ s (QuotientGroup.mk x) =
      χ x * (unitaryNorm x : ℂ) ^ s := by
    change ψ _ * (unitaryClassNorm K (QuotientGroup.mk x) : ℂ) ^ s = _
    rw [hx, unitaryClassNorm_mk]
  refine ⟨μ, fun s => (c : ℝ) • J s, hm, ?_, ?_⟩
  · intro s h1 h2
    apply DifferentiableAt.const_smul
    apply hd
    · intro e
      apply h1
      funext x
      rw [← hp, e]
      rfl
    · intro e
      apply h2
      funext x
      rw [← hp]
      exact congrFun e (QuotientGroup.mk x)
  · intro s hs'
    have heq : unitaryIntegrand q χ d s =
        unitaryGlobalKernel (unitaryTest q χ d) (unitaryClassLine ψ s) := by
      funext x
      rw [unitaryIntegrand, unitaryGlobalKernel, hp, mul_assoc]
    obtain ⟨hf, hj⟩ := hi s hs'
    rw [heq, he, integral_smul_nnreal_measure, ← hj]
    exact ⟨hf.smul_measure_nnreal, rfl⟩

end Manin
