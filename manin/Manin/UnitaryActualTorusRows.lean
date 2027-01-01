import Manin.UnitaryActualTorusWindows
import Manin.CellVariation

/-! §8, Lemma 8.3 (v1 lines 2611–2660). The local geometric estimate
is stated on measurable sets of the height space, using branch phases
before their identification with the arithmetic prime weights. Its
uniform error controls variation by the finite partition argument.
The untwisted row works at the same omitted set as any twist. -/

namespace Manin

open MeasureTheory NumberField IsDedekindDomain Filter Topology Asymptotics Additive Multiplicative
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F] {I : Type} [Fintype I] [DecidableEq I]
    (K : I → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)] [∀ i, Algebra F (K i)]
    {U : Finset (HeightOneSpectrum (𝓞 F))} {V : ℕ → HeightOneSpectrum (𝓞 F)}
    (hV : Function.Injective V) (hcov : ∀ v, v ∉ U ↔ ∃ n, V n = v)
    {X : ℕ → Type} [∀ n, MeasurableSpace (X n)] {μ : ∀ n, Measure (X n)}
    {u : ∀ n, X n → I → ℝ} {χ : ∀ n, X n → ℂ}

/-- The local prediction has a unit atom at zero and degree-one branch
contributions. The uniform error over measurable sets includes the error
on the full zero fiber. -/
def UnitaryTorusLocalLaw (μ : ∀ n, Measure (X n)) (u : ∀ n, X n → I → ℝ)
    (χ : ∀ n, X n → ℂ) (phase : ∀ i, PrimeAway (primeModulus (K i) U) → ℂ) : Prop :=
  ∃ δ : ℕ → ℝ, (∀ n (s : Set (I → ℝ)), MeasurableSet s →
    ‖(∫ x in (u n) ⁻¹' s, χ n x ∂μ n) -
      (s.indicator (fun _ ↦ (1 : ℂ)) 0 + ∑ i, ∑ P : (fieldRow (K i) hcov).primes n,
        let R := primeAwayOfOver (not_dvd_primeModulus_iff (K i) hcov) ⟨n, P⟩
        if Ideal.absNorm R.val = Ideal.absNorm (V n).asIdeal then
          s.indicator (fun _ ↦ phase i R / (placeNorm V n : ℂ))
            (Pi.single i (Real.log (placeNorm V n))) else 0)‖ ≤ δ n) ∧
    δ =O[atTop] (fun n ↦ placeNorm V n ^ (-(1 + (1 / 2 : ℝ))))

/-- The branch identity transfers the geometric error to the first-contact
measure. The factor four comes from the real and imaginary parts. -/
theorem unitary_torus_local_estimate (hu : ∀ n, Measurable (u n))
    (hi : ∀ n, Integrable (χ n) (μ n))
    {phase : ∀ i, PrimeAway (primeModulus (K i) U) → ℂ} {r : I → PrimeRow}
    (hlaw : UnitaryTorusLocalLaw K hcov μ u χ phase)
    (hp : ∀ n, firstContact (placeNorm V) r n =
      atomMeasure 0 1 + ∑ i, ∑ P : (fieldRow (K i) hcov).primes n,
        let R := primeAwayOfOver (not_dvd_primeModulus_iff (K i) hcov) ⟨n, P⟩
        if Ideal.absNorm R.val = Ideal.absNorm (V n).asIdeal then
          atomMeasure (Pi.single i (Real.log (placeNorm V n)))
            (phase i R / (placeNorm V n : ℂ)) else 0) :
    LocalEstimate (placeNorm V) (1 / 2) r μ u χ := by
  obtain ⟨δ, hδ, ho⟩ := hlaw
  refine ⟨fun n ↦ 4 * δ n, fun n ↦ partitionVariationLE_of_bound fun s hs ↦ ?_,
    ho.const_mul_left _⟩
  rw [VectorMeasure.sub_apply, hp n, VectorMeasure.add_apply, atomMeasure_apply _ _ hs,
    boxMeasure, VectorMeasure.map_apply _ (hu n) hs, withDensityᵥ_apply (hi n) (hu n hs)]
  refine le_trans ?_ (hδ n s hs)
  apply le_of_eq
  apply congrArg norm
  apply congrArg ((∫ x in (u n) ⁻¹' s, χ n x ∂μ n) - ·)
  apply congrArg (s.indicator (fun _ ↦ (1 : ℂ)) 0 + ·)
  rw [complexMeasure_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [complexMeasure_sum_apply]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  dsimp only
  split
  · exact atomMeasure_apply _ _ hs
  · rfl

variable (hz : ∀ i, UnitaryVoight (K i)) (hk : UnitaryKato)

include hV hz hk in
/-- The untwisted estimate and ordinary norm counts use the same omitted
places as the twisted calculation. No further enlargement is required. -/
theorem unitary_torus_trivial_rows (hu : ∀ n, Measurable (u n))
    (hi : ∀ n, Integrable (fun _ ↦ (1 : ℂ)) (μ n))
    (hlaw : UnitaryTorusLocalLaw K hcov μ u (fun _ _ ↦ 1) (fun _ _ ↦ 1)) :
    (∀ i, ValidRow (placeNorm V) (fieldRow (K i) hcov)
      (rayResidue (primeModulus (K i) U) (fullZetaResidue (K i)) : ℂ)) ∧
    LocalEstimate (placeNorm V) (1 / 2) (fun i ↦ fieldRow (K i) hcov) μ u (fun _ _ ↦ 1) := by
  constructor
  · intro i
    rw [rayResidue_primeModulus_complex]
    apply validRow_field_of_count (K i) hV hcov
    apply tendsto_ofReal_iff.mp
    simpa only [unitary_weight, MonoidHom.one_apply, Finset.sum_const, nsmul_eq_mul, mul_one,
      Complex.ofReal_div, Complex.ofReal_natCast, Function.comp_def] using
      (unitary_trivial_windows (primeModulus (K i) U) (unitary_voight_apply (hz i))
        (unitary_kato_apply hk)).1
  · exact unitary_torus_local_estimate K hcov hu hi hlaw
      (unitary_actual_first_contact K hcov (fun _ ↦ .trivial))

variable {G A J : Type*} [CommGroup G] [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    (d : G →* A) (q : (∀ i, NarrowIdele (K i)) →ₜ* A)
    (hq : UnitaryBoundaryDiagonal K ≤ d.range.comap q.toMonoidHom)
    (M : (A ⧸ d.range) →ₜ* Multiplicative (J → ℝ))
    (σ : Multiplicative (J → ℝ) →ₜ* (A ⧸ d.range)) (hσ : ∀ u, M (σ u) = u)
    (harch : ∀ i t,
      let x : A ⧸ d.range := QuotientGroup.mk (q (Pi.mulSingle i (unitaryArch (K i) t)))
      σ (M x) = x)
    (θ : Additive (M.toMonoidHom.ker →ₜ* Circle))

/-- The arithmetic rows and their local estimate, with the two alternatives
for the selected subgroup of Lemma 8.2. -/
def UnitaryTorusRows (μ : ∀ n, Measure (X n)) (u : ∀ n, X n → I → ℝ)
    (χ : ∀ n, X n → ℂ) : Prop :=
    let ψ := unitaryTorusIdele K d q M σ hσ θ
    let r := fun i ↦ arithmeticRow (not_dvd_primeModulus_iff (K i) hcov) (narrowIdealWeight (ψ i))
    let c := fun i ↦ if ψ i = 1 then
      (rayResidue (primeModulus (K i) U) (fullZetaResidue (K i)) : ℂ) else 0
    let B := unitaryTorusSelected M σ hσ (R := UnitaryBoundaryClass K)
      (unitaryBoundaryClassMap K d q hq)
    (∀ i, ValidRow (placeNorm V) (r i) (c i)) ∧
    LocalEstimate (placeNorm V) (1 / 2) r μ u χ ∧
    (θ ∈ B → r = (fun i ↦ fieldRow (K i) hcov) ∧
      ∀ i, c i = (rayResidue (primeModulus (K i) U) (fullZetaResidue (K i)) : ℂ)) ∧
    (θ ∉ B → ∃ i, c i = 0)

include hV hq harch hz hk in
/-- For an arbitrary character the selected case has exactly the ordinary
rows. Outside the selected subgroup at least one coordinate mean vanishes. -/
theorem unitary_torus_rows {R : Finset (HeightOneSpectrum (𝓞 F))}
    {n : ∀ i, HeightOneSpectrum (𝓞 (K i)) → ℕ}
    (hw : ∀ i, UnitaryTorusWindow U (primeModulus (K i) R) (n i)
      (unitaryTorusIdele K d q M σ hσ θ i))
    (a : ∀ i, PrimeAway (primeModulus (K i) U) → A)
    (H : ∀ i, PrimeAway (primeModulus (K i) U) → Subgroup A)
    (hH : ∀ i P, ∀ z ∈ H i P, (unitaryTorusExtend M σ hσ θ).toMul (QuotientGroup.mk z) = 1)
    (hratio : ∀ i (P : PrimeAway (primeModulus (K i) U)),
      Ideal.absNorm P.val = Ideal.absNorm (P.val.under (𝓞 F)) →
      ∀ x, NarrowUniformizer P x → a i P / q (Pi.mulSingle i x) ∈ H i P)
    (hu : ∀ n, Measurable (u n)) (hi : ∀ n, Integrable (χ n) (μ n))
    (hlaw : UnitaryTorusLocalLaw K hcov μ u χ fun i P ↦
      (↑((unitaryTorusExtend M σ hσ θ).toMul (QuotientGroup.mk (a i P))) : ℂ)) :
    UnitaryTorusRows K hcov d q hq M σ hσ θ μ u χ := by
  unfold UnitaryTorusRows
  intro ψ r c B
  have hf := unitary_torus_idele_family K d q hq M σ hσ harch (fun _ : Unit ↦ θ)
  have hb := unitary_torus_idele_selected_iff K d q hq M σ hσ θ
  refine ⟨fun i ↦ unitary_torus_window_row hV hcov (hw i) (hf () i).2.1 (hz i) hk,
    unitary_torus_local_estimate K hcov hu hi hlaw
      (unitary_torus_first_contact hcov K d q M σ hσ θ (fun i ↦ (hw i).2.1) a H hH hratio),
    fun h ↦ ⟨?_, fun i ↦ if_pos (hb.mp h i)⟩, fun h ↦ ?_⟩
  · funext i
    dsimp only [r, ψ]
    rw [hb.mp h i]
    unfold fieldRow
    apply congrArg (arithmeticRow (not_dvd_primeModulus_iff (K i) hcov))
    funext P
    rw [unitary_weight, MonoidHom.one_apply]
  · obtain ⟨i, hi'⟩ := not_forall.mp (mt hb.mpr h)
    exact ⟨i, if_neg hi'⟩

include hq harch hz hk in
/-- Choose the omitted places for one arbitrary character before fixing an
enumeration or the local spaces. The ordinary and twisted estimates can be
used together at every further enlargement. -/
theorem unitary_torus_rows_window
    (hl : ∀ i (v : HeightOneSpectrum (𝓞 (K i))),
      IsCompact (v.adicCompletionIntegers (K i) : Set (v.adicCompletion (K i))))
    (hJ : ∀ i, UnitaryGeneralTate (K i)) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∃ (R T : Finset (HeightOneSpectrum (𝓞 F))) (n : ∀ i, HeightOneSpectrum (𝓞 (K i)) → ℕ),
      S ⊆ R ∧ R ⊆ T ∧ ∀ U, T ⊆ U →
      (∀ i, UnitaryTorusWindow U (primeModulus (K i) R) (n i)
        (unitaryTorusIdele K d q M σ hσ θ i)) ∧
      ∀ (V : ℕ → HeightOneSpectrum (𝓞 F)), Function.Injective V →
      ∀ (hc : ∀ v, v ∉ U ↔ ∃ n, V n = v)
        (a : ∀ i, PrimeAway (primeModulus (K i) U) → A)
        (H : ∀ i, PrimeAway (primeModulus (K i) U) → Subgroup A),
        (∀ i P, ∀ z ∈ H i P, (unitaryTorusExtend M σ hσ θ).toMul (QuotientGroup.mk z) = 1) →
        (∀ i (P : PrimeAway (primeModulus (K i) U)),
          Ideal.absNorm P.val = Ideal.absNorm (P.val.under (𝓞 F)) →
          ∀ x, NarrowUniformizer P x → a i P / q (Pi.mulSingle i x) ∈ H i P) →
        ∀ {X : ℕ → Type} [∀ n, MeasurableSpace (X n)] (μ : ∀ n, Measure (X n))
          (u : ∀ n, X n → I → ℝ) (χ : ∀ n, X n → ℂ),
          (∀ n, Measurable (u n)) → (∀ n, Integrable (χ n) (μ n)) →
          UnitaryTorusLocalLaw K hc μ u χ (fun i P ↦
            (↑((unitaryTorusExtend M σ hσ θ).toMul (QuotientGroup.mk (a i P))) : ℂ)) →
          UnitaryTorusRows K hc d q hq M σ hσ θ μ u χ := by
  obtain ⟨R, T, n, hR, hT, hw⟩ :=
    unitary_torus_idele_window K d q hq M σ hσ harch hz hl hJ hk θ S
  refine ⟨R, T, n, hR, hT, fun U hU ↦ ⟨(hw U hU).1, ?_⟩⟩
  intro V hV hc a H hH hratio X inst μ u χ hu hi hlaw
  exact unitary_torus_rows K hV hc hz hk d q hq M σ hσ harch θ (hw U hU).1
    a H hH hratio hu hi hlaw

end Manin
