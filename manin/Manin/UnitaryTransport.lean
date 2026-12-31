import Manin.UnitaryTail
import Manin.UnitaryLayer
import Manin.UnitaryBox
import Manin.UnitaryComplex
import Manin.UnitaryExhaust

/-! Only finite cylinder transport remains external here. No shell
evaluation, Euler product, or limit over the cylinders is assumed. -/

namespace Manin
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Filter Topology
open scoped Classical nonZeroDivisors
attribute [local instance] unitaryBorel

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}
    {χ : NarrowIdele K →* ℂ}

def UnitaryBoxMass (μ : Measure (NarrowIdele K)) : Prop :=
  μ (unitaryBox K) = ENNReal.ofReal
    ((∏ _ : {v : InfinitePlace K // IsReal v},
      ∫ x in {x : ℝ | |x| ∈ Set.Icc 1 (Real.exp 1)}, 1 / |x|) *
     (∏ _ : {v : InfinitePlace K // IsComplex v},
      ∫ z in {z : ℂ | ‖z‖ ∈ Set.Icc 1 (Real.exp 1)}, 2 / ‖z‖ ^ 2))

theorem unitary_box_mass {μ : Measure (NarrowIdele K)} (h : UnitaryHaar μ) :
    UnitaryBoxMass μ := by
  unfold UnitaryBoxMass
  simp only [unitary_real_box, unitary_complex_box]
  exact h.2.2

abbrev UnitaryMeasures (K : Type) [Field K] [NumberField K] :=
  ∀ v : HeightOneSpectrum (𝓞 K), Measure (v.adicCompletion K)ˣ

def UnitaryNormalized (ν : UnitaryMeasures K) : Prop :=
  ∀ v, (ν v).IsHaarMeasure ∧ ν v {x | Valued.v x.val = 1} = 1

noncomputable def unitaryLocalIntegral (ν : UnitaryMeasures K) (q : (Ideal (𝓞 K))⁰)
    (χ : NarrowIdele K →* ℂ) (s : ℂ) (v : HeightOneSpectrum (𝓞 K)) :=
  ∫ x, unitaryLocalIntegrand q χ v s x ∂ν v

def UnitaryLocalL1 (ν : UnitaryMeasures K) (q : (Ideal (𝓞 K))⁰)
    (χ : NarrowIdele K →* ℂ) (d : UnitaryArchData K) (s : ℂ) : Prop :=
  (∀ v, Integrable (unitaryLocalIntegrand q χ v s) (ν v)) ∧
  (∀ v, Integrable (fun x : ℝ => (Real.sign x : ℂ) ^ (d.parity v).toNat *
    unitaryRealGaussian (d.parity v) x * ((|x| : ℝ) : ℂ) ^ (s + Complex.I * d.realShift v) /
    ((|x| : ℝ) : ℂ))) ∧
  (∀ v, Integrable (fun z : ℂ => (z / (‖z‖ : ℂ)) ^ d.angular v *
    unitaryComplexGaussian (d.angular v) z * ((‖z‖ ^ 2 : ℝ) : ℂ) ^ (s + Complex.I * d.complexShift v) *
    2 / ((‖z‖ ^ 2 : ℝ) : ℂ)))

/-- Finite-cylinder specialization of Tate §§3.3, 4.5. This is the
outstanding disintegration of the normalized Haar measure together
with the finite coordinate change on each cylinder. All factors are integrals. -/
def UnitaryCylinderTransport (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ (q : (Ideal (𝓞 K))⁰) (χ : NarrowIdele K →* ℂ) (d : UnitaryArchData K),
    UnitaryReady q χ d → UnitaryTail q χ → ∀ μ : Measure (NarrowIdele K), μ.IsHaarMeasure → μ.Regular →
    UnitaryBoxMass μ → ∀ ν : UnitaryMeasures K, UnitaryNormalized ν →
    ∀ s : ℂ, 1 < s.re → Integrable (unitaryIntegrand q χ d s) μ →
    UnitaryLocalL1 ν q χ d s → ∀ S : Finset (PrimeAway q),
      (∫ x in unitaryCylinder S, unitaryIntegrand q χ d s x ∂μ) =
        unitaryArchIntegral d s *
        (∏ P ∈ unitaryExtra 1 q, unitaryLocalIntegral ν q χ s (narrowPlace P)) *
        ∏ P ∈ S, unitaryLocalIntegral ν q χ s (narrowPlace P)

theorem unitary_local_L1 {ν : UnitaryMeasures K} (hν : UnitaryNormalized ν)
    (h : UnitaryCharacter q χ) (d : UnitaryArchData K) {s : ℂ} (hs : 1 < s.re) :
    UnitaryLocalL1 ν q χ d s := by
  refine ⟨fun v => ?_, fun v => unitary_real_integrable hs _ _, fun v => unitary_complex_integrable hs _ _⟩
  by_cases hv : v.asIdeal ∣ q.val
  · exact (unitary_omitted_integral χ s hv (ν v) (hν v).2).1
  let P : PrimeAway q := ⟨v.asIdeal, v.prime, hv⟩
  letI : (ν v).IsHaarMeasure := (hν v).1
  exact (unitary_away_integral h.2.2.2.2.1 h.2.1 (zero_lt_one.trans hs) P (ν v) (hν v).2).1

theorem unitary_transport_factorization
    (hl : ∀ v : HeightOneSpectrum (𝓞 K),
      IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K)))
    (hz : UnitaryFullZeta K) (ht : UnitaryCylinderTransport K) : UnitaryFactorization K := by
  choose ν hν using fun v => unitary_finite_haar v (hl v)
  have hn : UnitaryNormalized ν := hν
  intro q χ d h μ hμ s hs hi
  have hS := unitary_shell_product h.1.2.2.2.2.1 hz h.1.2.1 hs
  refine ⟨_, hS, ?_⟩
  have hom : (∏ P ∈ unitaryExtra 1 q, unitaryLocalIntegral ν q χ s (narrowPlace P)) = 1 := by
    apply Finset.prod_eq_one
    intro P hp
    have hv : (narrowPlace P).asIdeal ∣ q.val := (unitaryExtra_mem P).mp hp
    exact (unitary_omitted_integral χ s hv _ (hn _).2).2.1
  have haw (P : PrimeAway q) : unitaryLocalIntegral ν q χ s (narrowPlace P) = unitaryShell χ s P := by
    letI := (hn (narrowPlace P)).1
    exact (unitary_away_integral h.1.2.2.2.2.1 h.1.2.1 (zero_lt_one.trans hs) P _ (hn _).2).2.1
  have hc := ht q χ d h (unitary_compact_tail h.1.1 h.1.2.1 h.1.2.2.2.2.1) μ hμ.1 hμ.2.1 (unitary_box_mass hμ) ν hn s hs hi
    (unitary_local_L1 hn h.1 d hs)
  simp only [hom, mul_one, haw] at hc
  have he := unitary_exhaust (q := q) hi
  exact tendsto_nhds_unique he ((tendsto_const_nhds.mul hS).congr (fun S => (hc S).symm))

end Manin
