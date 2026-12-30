import Manin.BorelRegularization
import Manin.RowExpansion

/-! §3, (3.5). Realize the bounded Borel expansion on the restricted
product. The untwisted volume estimate supplies local integrability. -/

namespace Manin
open MeasureTheory Filter Topology IsDedekindDomain Asymptotics
open scoped NumberField BoundedContinuousFunction

variable {I : Type} [Fintype I] [DecidableEq I]
    {X : ℕ → Type} [∀ v, MeasurableSpace (X v)] {μ : ∀ v, Measure (X v)}
    {u : ∀ v, X v → I → ℝ} {χ : ∀ v, X v → ℂ}
    {q : ℕ → ℝ} {r : I → PrimeRow} {ε : ℝ}

/-- Keep the actual list of shifts when constructing the corrected product. -/
theorem goodFactors_of_localEstimate [∀ v, IsFiniteMeasure (μ v)] (hq : ∀ v, 1 < q v)
    (hs : ∀ δ : ℕ → ℝ, δ =O[atTop] (fun v => q v ^ (-(1 + ε))) →
      Summable fun v => δ v + (q v)⁻¹ ^ 2)
    (hr : ∀ j, RowBounds (r j))
    (hu : ∀ v, Measurable (u v)) (hn : ∀ i x, 0 ≤ u i x)
    (hm : ∀ v, Measurable (χ v)) (hi : ∀ v, Integrable (χ v) (μ v))
    (he : LocalEstimate q ε r μ u χ) :
    GoodFactors (fun v => boxOperator (hu v) (hi v))
      (placeCount (fun j => (r j).primes))
      (atPlace (rowShift q r)) (atPlace (fun j => rowWeight q (r j))) := by
  letI := center_countably_generated I
  obtain ⟨δ,hδ,ho⟩ := he
  choose D hD using fun j => (hr j).1
  let B := fun j => (r j).primes
  refine goodFactors_of_contacts (d := atPlace (fun j => (r j).degree))
    (fun v => hasKernel_boxOperator (hu v) (hm v) (hi v))
    (fun v => respectsLowerSets_boxOperator (hu v) (hi v) (Eventually.of_forall (hn v)))
    ?_ (placeCount_le B hD) (fun v => inv_nonneg.mpr (zero_le_one.trans (hq v).le))
    (fun v => inv_lt_one_of_one_lt₀ (hq v)) ?_ ?_ ?_ hδ (hs δ ho)
  · intro v
    apply atPlace_forall (B := B)
    intro j x
    rw [atPlace_apply]
    intro k
    by_cases hk : k = j
    · subst k
      simp only [rowShift,Pi.single_eq_same,Pi.zero_apply,rowLog]
      exact Real.log_nonneg (one_le_pow₀ (hq v).le)
    · simp [rowShift,Pi.single_eq_of_ne hk]
  · intro v
    apply atPlace_forall (B := B)
    intro j x
    rw [atPlace_apply]
    exact (hr j).2.1 v x
  · intro v
    apply atPlace_forall (B := B)
    intro j x
    rw [atPlace_apply,atPlace_apply]
    have hp := zero_le_one.trans (hq v).le
    rw [rowWeight,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hp _),inv_pow,← one_div]
    exact div_le_div_of_nonneg_right ((hr j).2.2 v x) (pow_nonneg hp _)
  · intro v
    dsimp only
    rw [← contactError_rows (X := X) q r v (μ v) (u v) (χ v)]
    exact kernelMeasure_contactError (hu v) (hi v) _ _ _ _

variable {K : Type} [Field K] [NumberField K] {V : ℕ → HeightOneSpectrum (𝓞 K)}
    [∀ v, IsFiniteMeasure (μ v)] {S : ∀ v, Set (X v)}
    {r₀ : I → PrimeRow} {c₀ : I → ℂ} {α : I → Type}
    {L : ∀ j, α j → ℝ} {weight : ∀ j, α j → ℂ}

theorem borelExpansion_of_rows
    (hV : Function.Injective V) (hp : ∀ i, μ i (S i) ≠ 0) (hS : ∀ i, MeasurableSet (S i))
    (hε : 0 < ε)
    (ha : (fun i => (μ i).real (S i) - 1) =O[atTop] (fun i => placeNorm V i ^ (-(1 + ε))))
    (hu : ∀ i, Measurable (u i)) (hn : ∀ i x, 0 ≤ u i x)
    (h0 : ∀ i, ∀ x ∈ S i, u i x = 0)
    (hr₀ : ∀ j, ValidRow (placeNorm V) (r₀ j) (c₀ j))
    (he₀ : LocalEstimate (placeNorm V) ε r₀ μ u (fun _ _ => 1))
    (hm : ∀ i, Measurable (χ i)) (hχ : ∀ i x, ‖χ i x‖ = 1)
    (h1 : ∀ i, ∀ x ∈ S i, χ i x = 1)
    (hr : ∀ j, RowBounds (r j))
    (he : LocalEstimate (placeNorm V) ε r μ u χ)
    (hex : ∀ j, RowExpansion (placeNorm V) (r j) (L j) (weight j)) :
    BorelExpansion (restrictedMeasure hp hS (summable_prime_reference_errors hV hε ha))
      (fun y => ∑' i, u i (y.val i)) (fun y => ∏' i, χ i (y.val i))
      (fun (x : ∀ j, α j) j => L j (x j)) (fun x => ∏ j, weight j (x j))
      (fun v => boxOperator (hu v) (integrable_unit_phase (μ := μ) hm hχ v) *
        localTheta (fun i => atomShift (atPlace (rowShift (placeNorm V) r) v i)
          (atPlace (fun j => rowWeight (placeNorm V) (r j)) v i))
          (placeCount (fun j => (r j).primes) v)) := by
  have hs := summable_prime_reference_errors hV hε ha
  have hm₀ := contactSeries_of_localEstimate (fun i => (one_lt_placeNorm V i).le)
    hr₀ hu (fun _ => integrable_const _) he₀
  obtain ⟨_,_,hl⟩ := finiteVolumeLimit_of_contacts
    (fun i => (rationalPrimeBelow_prime (V i)).two_le)
    (fun i => rationalPrimeBelow_le_absNorm (V i)) (primeFiber_encard_le_finrank hV) hε
    (reference_mass_pos hp) hs hu hn (χ := fun _ _ => 1) (fun _ => measurable_const)
    (fun _ => integrable_const _) hm₀
  have hb := translatedMajorants_of_cylinders (measurable_restricted_height hu h0)
    (untwisted_cylinderFormula hp hS hs hu h0) hl
  have hi := integrable_unit_phase (μ := μ) hm hχ
  have hg := goodFactors_of_localEstimate (one_lt_placeNorm V)
    (fun _ => summable_prime_local_errors hV hε) hr hu hn hm hi he
  have hf := fun j => (hex j).1
  exact borelExpansion_of_cylinders (measurable_restricted_height hu h0)
    (measurable_restricted_phase hm h1) (fun y => (norm_restricted_phase h1 hχ y).le)
    hb (restrictedMeasure_cylinderFormula hp hS hs hu hm hi h0 h1)
    (reference_mass_pos hp) hs hg (eulerIndexing_of_rows hex) (finite_tensor_sublevels hf)
    (fun _ => exists_tensor_ideal_test (fun j => (hex j).2.1) hf)

end Manin
