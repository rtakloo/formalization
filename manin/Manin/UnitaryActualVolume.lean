import Manin.UnitaryActualInactive
import Manin.FieldLimit

/-! §3, Lemma 3.3, v1 lines 1466–1499 and 1559–1571. The untwisted estimate
uses all labels, even when the active set is empty. The twisted estimate uses
the actual prime rows, with one zero atom for each omitted label.

The geometric inputs are the two local variation estimates on the same
measures and shifts, the reference sets and their mass errors, and the
measurable local phases and exceptional tests. The component and character
identifications, reciprocity, the degree-one phase comparison and verification
of the local estimates are separate application obligations. The arithmetic
inputs are the ordinary narrow counts for all fields and the actual narrow
results for the active characters. The finite-order route uses GRS and
Milne. General unitary characters require their own analytic comparison.
The conclusion concerns the constructed restricted product. Transport to
any other adelic presentation requires its own measure comparison. -/

namespace Manin

open MeasureTheory NumberField IsDedekindDomain Filter Topology Asymptotics
open UniqueFactorizationMonoid
open scoped Classical nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]
    {S : Finset (HeightOneSpectrum (𝓞 F))} {V : ℕ → HeightOneSpectrum (𝓞 F)}
    {I : Type} [Fintype I] [DecidableEq I] (K : I → Type)
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] [∀ i, Algebra F (K i)]
    {J : Finset I}
    {q : ∀ i : J, (Ideal (𝓞 (K i.val)))⁰} {e : ∀ i : J, Ideal (𝓞 (K i.val)) → ℕ}
    (hq : ∀ i, (q i).val = ∏ P ∈ unitaryActualPrimes (K i.val) S, P ^ e i P)
    (he : ∀ i : J, ∀ P ∈ unitaryActualPrimes (K i.val) S, 0 < e i P)
    (hV : Function.Injective V) (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v)
    (χ : ∀ i : J, NarrowIdele (K i.val) →* ℂ)

omit [Fintype I] [DecidableEq I] in
/-- The exact modulus chosen by the narrow count has a positive exponent
at each prime over the exceptional set. Its prime multiplicities include
ramification and the extra copy of the modulus even when the power is zero. -/
theorem unitary_actual_volume_conductor (n : J → ℕ) :
    let Q := fun i : J ↦ (primeModulus (K i.val) S) ^ n i * primeModulus (K i.val) S
    ∃ e : ∀ i : J, Ideal (𝓞 (K i.val)) → ℕ,
      (∀ i, (Q i).val = ∏ P ∈ unitaryActualPrimes (K i.val) S, P ^ e i P) ∧
      ∀ i : J, ∀ P ∈ unitaryActualPrimes (K i.val) S, 0 < e i P := by
  intro Q
  have hs (i : J) : unitaryActualPrimes (K i.val) S = (factors (Q i).val).toFinset := by
    ext P
    rw [unitaryActualPrimes, Finset.mem_biUnion, mem_ideal_prime_factors]
    have hdiv (hp : Prime P) : P ∣ (Q i).val ↔ P ∣ (primeModulus (K i.val) S).val := by
      change P ∣ (primeModulus (K i.val) S).val ^ n i * (primeModulus (K i.val) S).val ↔ _
      rw [hp.dvd_mul]
      exact ⟨fun h ↦ h.elim hp.dvd_of_dvd_pow id, Or.inr⟩
    constructor
    · rintro ⟨v, hv, hP⟩
      have ho : P ∈ v.asIdeal.primesOver (𝓞 (K i.val)) := by
        rw [← coe_primesOverFinset v.ne_bot (𝓞 (K i.val))]
        exact hP
      have hp := Ideal.prime_of_isPrime (relativePrime_ne_bot ho) ho.1
      exact ⟨hp, (hdiv hp).mpr
        ((dvd_primeModulus_iff (K i.val) S P hp).mpr ⟨v, hv, ho.2.over.symm⟩)⟩
    · rintro ⟨hp, hd⟩
      obtain ⟨v, hv, hP⟩ := (dvd_primeModulus_iff (K i.val) S P hp).mp ((hdiv hp).mp hd)
      refine ⟨v, hv, ?_⟩
      rw [← Finset.mem_coe, coe_primesOverFinset v.ne_bot (𝓞 (K i.val))]
      exact ⟨Ideal.isPrime_of_prime hp, ⟨hP.symm⟩⟩
  refine ⟨fun i P ↦ (factors (Q i).val).count P, fun i ↦ ?_, fun i P hP ↦ ?_⟩
  · rw [hs i, ← Finset.prod_multiset_count]
    exact (associated_iff_eq.mp (factors_prod (nonZeroDivisors.coe_ne_zero (Q i)))).symm
  · rw [hs i, Multiset.mem_toFinset] at hP
    exact Multiset.count_pos.mpr hP

include hq he in
omit [Fintype I] [DecidableEq I] in
/-- Every prime above an omitted place contributes once, independently of
the positive conductor powers in the modulus of the active ideal sum. -/
theorem unitary_actual_volume_residue (i : J) (α : ℝ) :
    rayResidue (q i) α = α * ∏ v ∈ S, (extensionZeta (K i.val) v)⁻¹ := by
  have hs (P : Ideal (𝓞 (K i.val))) (hp : Prime P) :
      P ∣ (q i).val ↔ P ∣ (primeModulus (K i.val) S).val := by
    let w : HeightOneSpectrum (𝓞 (K i.val)) := ⟨P, Ideal.isPrime_of_prime hp, hp.ne_zero⟩
    exact (unitary_actual_support (K := fun j : J ↦ K j.val) hq he i w).trans
      (unitaryBelow_dvd F w S).symm
  exact (rayResidue_eq_of_same_prime_divisors hs α).trans
    (rayResidue_primeModulus (K i.val) S α)

include hq he hcov in
/-- In the full trivial case the actual row has exactly the phase of the
ordinary field row. The deleted mean uses the same exceptional factors. -/
theorem unitary_actual_volume_rows (ht : J = Finset.univ ∧ ∀ i, χ i = 1) :
    unitaryInactiveRow (K := fun i : J ↦ K i.val) hq he hcov χ =
      (fun i ↦ fieldRow (K i) hcov) ∧
    unitaryInactiveMean (K := fun i : J ↦ K i.val) χ S =
      (fun i ↦ (fullZetaResidue (K i) : ℂ) * ∏ v : S, (extensionZeta (K i) v.val : ℂ)⁻¹) := by
  have hj (i : I) : i ∈ J := by rw [ht.1]; exact Finset.mem_univ i
  constructor
  · funext i
    simp only [unitaryInactiveRow, unitaryInactiveExtend, dif_pos (hj i),
      unitaryActualEulerRow, ht.2, unitary_weight, MonoidHom.one_apply]
    rfl
  · funext i
    simp only [unitaryInactiveMean, unitaryInactiveExtend, dif_pos (hj i), ht.2, if_true]
    rw [unitaryActualResidueValue, ← rayResidue_primeModulus, rayResidue_primeModulus_complex]

/-- Either an inactive label or a nontrivial active character gives a
specific zero mean on the full height space. -/
theorem unitary_actual_volume_zero (ht : ¬ (J = Finset.univ ∧ ∀ i, χ i = 1)) :
    ∃ i, unitaryInactiveMean (K := fun i : J ↦ K i.val) χ S i = 0 := by
  by_cases hj : ∀ i, i ∈ J
  · have hJ : J = Finset.univ := Finset.ext fun i ↦ iff_of_true (hj i) (Finset.mem_univ i)
    have hχ : ¬ ∀ i, χ i = 1 := fun h ↦ ht ⟨hJ, h⟩
    obtain ⟨i, hi⟩ := not_forall.mp hχ
    exact ⟨i.val, by simp only [unitaryInactiveMean, unitaryInactiveExtend,
      dif_pos i.property, if_neg hi]⟩
  · obtain ⟨i, hi⟩ := not_forall.mp hj
    exact ⟨i, by simp only [unitaryInactiveMean, unitaryInactiveExtend, dif_neg hi]⟩

include hV hcov in
omit [Fintype I] [DecidableEq I] in
/-- Every label needs an ordinary count for the box bound. Degree one
uses the elementary count, including the full residue one. -/
theorem unitary_actual_volume_untwisted (hg : ∀ i, NarrowGRS (primeModulus (K i) S)) (i : I) :
    ValidRow (placeNorm V) (fieldRow (K i) hcov)
      ((fullZetaResidue (K i) : ℂ) * ∏ v : S, (extensionZeta (K i) v.val : ℂ)⁻¹) := by
  apply validRow_field (K i) hV hcov
  by_cases hd : 2 ≤ Module.finrank ℚ (K i)
  · exact narrow_field_input hd (hg i)
  · have hp : 0 < Module.finrank ℚ (K i) := Module.finrank_pos
    have h₁ : Module.finrank ℚ (K i) = 1 := by omega
    exact Or.inl ⟨h₁, narrowOne_residue h₁⟩

variable {T : Type} [Fintype T]
    {X : ℕ → Type} [∀ n, MeasurableSpace (X n)]
    {μ : ∀ n, Measure (X n)} [∀ n, IsFiniteMeasure (μ n)] {R : ∀ n, Set (X n)}
    {ε : ℝ} {u : ∀ n, X n → I → ℝ} {ξ : ∀ n, X n → ℂ}
    {Z : (↥S ⊕ T) → Type*} [∀ s, MeasurableSpace (Z s)]
    {ν : ∀ s, Measure (Z s)} [∀ s, IsFiniteMeasure (ν s)]
    {v : ∀ s, Z s → I → ℝ} {φ η : ∀ s, Z s → ℂ} {C : (↥S ⊕ T) → ℝ}
    (hp : ∀ n, μ n (R n) ≠ 0) (hR : ∀ n, MeasurableSet (R n)) (hε : 0 < ε)
    (ha : (fun n ↦ (μ n).real (R n) - 1) =O[atTop] (fun n ↦ placeNorm V n ^ (-(1 + ε))))
    (hu : ∀ n, Measurable (u n)) (hn : ∀ n x, 0 ≤ u n x)
    (h0 : ∀ n, ∀ x ∈ R n, u n x = 0) (hv : ∀ s, Measurable (v s))
    (hg : ∀ i, NarrowGRS (primeModulus (K i) S))
    (he₀ : LocalEstimate (placeNorm V) ε (fun i ↦ fieldRow (K i) hcov) μ u (fun _ _ ↦ 1))

include hu hn h0 hv hg he₀ in
/-- The bound is on the actual restricted-product measure and is independent
of the active subset, the character and the exceptional test. -/
theorem unitary_actual_volume_bound :
    VolumeBoxBound
      ((restrictedMeasure hp hR (summable_prime_reference_errors hV hε ha)).prod (Measure.pi ν))
      (fun y ↦ (∑' n, u n (y.1.val n)) + ∑ s, v s (y.2 s)) :=
  volumeBoxBound_of_rows hV hp hR hε ha hu hn h0 hv
    (unitary_actual_volume_untwisted K hV hcov hg) he₀

include hu hn h0 hv hg he₀ in
/-- The translated limit on the full height space, with the unordered product
over exceptional finite places, archimedean places and all remaining primes.
The empty height space uses its usual unit mass. -/
theorem unitary_actual_volume
    (hχ : ∀ i x, ‖χ i x‖ = 1)
    (hc : ∀ i, UnitaryActualNarrowResult S V (q i) (χ i))
    (hm : ∀ n, Measurable (ξ n)) (hξ : ∀ n x, ‖ξ n x‖ = 1)
    (h1 : ∀ n, ∀ x ∈ R n, ξ n x = 1)
    (hw : ∀ s, Measurable (fun x ↦ φ s x * η s x))
    (hη : ∀ s x, ‖η s x‖ = 1) (hφ : ∀ s x, ‖φ s x‖ ≤ C s)
    (ht : LocalEstimate (placeNorm V) ε
      (unitaryInactiveRow (K := fun i : J ↦ K i.val) hq he hcov χ) μ u ξ) :
    let g := fun s ↦ ∫ x, φ s x * η s x ∂ν s
    let f := fun n ↦ ∫ x, ξ n x ∂μ n
    let a := normalizedFactor (V := V) K g f
    let trivial := J = Finset.univ ∧ ∀ i, χ i = 1
    VolumeBoxBound
      ((restrictedMeasure hp hR (summable_prime_reference_errors hV hε ha)).prod (Measure.pi ν))
      (fun y ↦ (∑' n, u n (y.1.val n)) + ∑ s, v s (y.2 s)) ∧
    (trivial → HasProd a (∏' s, a s)) ∧
    ∀ ψ : (I → ℝ) → ℂ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun t ↦ ∫ y : ↥(restrictedSpace R) × (∀ s, Z s),
        (∏' n, ξ n (y.1.val n)) * (∏ s, φ s (y.2 s) * η s (y.2 s)) *
          ψ ((∑' n, u n (y.1.val n)) + (∑ s, v s (y.2 s)) - t)
          ∂(restrictedMeasure hp hR (summable_prime_reference_errors hV hε ha)).prod (Measure.pi ν))
        atTop (𝓝 (if trivial then
          (∏ i, (fullZetaResidue (K i) : ℂ)) * (∏' s, a s) * ∫ x, ψ x else 0)) := by
  intro g f a trivial
  refine ⟨unitary_actual_volume_bound K hV hcov hp hR hε ha hu hn h0 hv hg he₀, ?_⟩
  have hr₀ := unitary_actual_volume_untwisted K hV hcov hg
  have hr := fun i ↦ (unitary_actual_inactive_rows (K := fun j : J ↦ K j.val)
    hq he hV hcov χ hχ hc i).1
  obtain ⟨b, hb, hl⟩ := twisted_volume_of_rows (ν := ν) hV hp hR hε ha hu hn h0 hv
    hr₀ he₀ hm hξ h1 hw hη hφ hr ht
  by_cases h : trivial
  · obtain ⟨hr', hc'⟩ := unitary_actual_volume_rows K hq he hcov χ h
    rw [hr'] at ht hb
    rw [hc'] at hl
    have hcontact := contactSeries_of_localEstimate (fun n ↦ (one_lt_placeNorm V n).le)
      hr₀ hu (integrable_unit_phase hm hξ) ht
    have hb' : HasProd (fun n ↦ f n * rowCorrection (placeNorm V)
        (fun i ↦ fieldRow (K i) hcov) n) b := by
      have hm' := hasProd_mass_of_contacts
        (fun n ↦ (rationalPrimeBelow_prime (V n)).two_le)
        (fun n ↦ rationalPrimeBelow_le_absNorm (V n)) (primeFiber_encard_le_finrank hV)
        hε hcontact (b := b) (by simpa only [boxOperator_mass] using hb)
      simpa only [boxOperator_mass] using hm'
    refine ⟨fun _ ↦ (hasProd_normalizedFactor K hcov g f hb').multipliable.hasProd,
      fun ψ hψ hk ↦ ?_⟩
    rw [if_pos h, ← normalized_main_term K hcov g f (fun i ↦ fullZetaResidue (K i)) hb'
      (∫ x, ψ x)]
    exact hl ψ hψ hk
  · refine ⟨fun h' ↦ (h h').elim, fun ψ hψ hk ↦ ?_⟩
    have hz := unitary_actual_volume_zero K χ (S := S) h
    have hl' := hl ψ hψ hk
    rw [zero_residue_factors hz] at hl'
    rw [if_neg h]
    exact hl'

include hu hn h0 hv hg he₀ in
/-- Apply the translated limit at the exact modulus of the narrow count.
The box bound is unconditional on the twisted estimate. The exponents
and deleted residues are given before the local law for those rows.
In the full trivial case the quotient restores the full residue once
per field label, leaving the exceptional local factors in the product. -/
theorem unitary_actual_volume_at_conductor (n : J → ℕ)
    (hχ : ∀ i x, ‖χ i x‖ = 1)
    (hc : ∀ i, UnitaryActualNarrowResult S V
      ((primeModulus (K i.val) S) ^ n i * primeModulus (K i.val) S) (χ i))
    (hm : ∀ k, Measurable (ξ k)) (hξ : ∀ k x, ‖ξ k x‖ = 1)
    (h1 : ∀ k, ∀ x ∈ R k, ξ k x = 1)
    (hw : ∀ s, Measurable (fun x ↦ φ s x * η s x))
    (hη : ∀ s x, ‖η s x‖ = 1) (hφ : ∀ s x, ‖φ s x‖ ≤ C s) :
    let Q := fun i : J ↦ (primeModulus (K i.val) S) ^ n i * primeModulus (K i.val) S
    let g := fun s ↦ ∫ x, φ s x * η s x ∂ν s
    let f := fun k ↦ ∫ x, ξ k x ∂μ k
    let a := normalizedFactor (V := V) K g f
    let trivial := J = Finset.univ ∧ ∀ i, χ i = 1
    VolumeBoxBound
      ((restrictedMeasure hp hR (summable_prime_reference_errors hV hε ha)).prod (Measure.pi ν))
      (fun y ↦ (∑' k, u k (y.1.val k)) + ∑ s, v s (y.2 s)) ∧
    ∃ (e : ∀ i : J, Ideal (𝓞 (K i.val)) → ℕ)
      (hq : ∀ i, (Q i).val = ∏ P ∈ unitaryActualPrimes (K i.val) S, P ^ e i P)
      (he : ∀ i : J, ∀ P ∈ unitaryActualPrimes (K i.val) S, 0 < e i P),
      (∀ i, rayResidue (Q i) (fullZetaResidue (K i.val)) =
        fullZetaResidue (K i.val) * ∏ v ∈ S, (extensionZeta (K i.val) v)⁻¹) ∧
      (LocalEstimate (placeNorm V) ε
        (unitaryInactiveRow (K := fun i : J ↦ K i.val) hq he hcov χ) μ u ξ →
        (trivial → HasProd a (∏' s, a s)) ∧
        ∀ ψ : (I → ℝ) → ℂ, Continuous ψ → HasCompactSupport ψ →
          Tendsto (fun t ↦ ∫ y : ↥(restrictedSpace R) × (∀ s, Z s),
            (∏' k, ξ k (y.1.val k)) * (∏ s, φ s (y.2 s) * η s (y.2 s)) *
              ψ ((∑' k, u k (y.1.val k)) + (∑ s, v s (y.2 s)) - t)
              ∂(restrictedMeasure hp hR
                (summable_prime_reference_errors hV hε ha)).prod (Measure.pi ν))
            atTop (𝓝 (if trivial then
              (∏ i : J, ((rayResidue (Q i) (fullZetaResidue (K i.val)) /
                ∏ v ∈ S, (extensionZeta (K i.val) v)⁻¹ : ℝ) : ℂ)) *
                (∏' s, a s) * ∫ x, ψ x else 0))) := by
  intro Q g f a trivial
  obtain ⟨e, hq, he⟩ := unitary_actual_volume_conductor K (S := S) n
  have hr (i : J) := unitary_actual_volume_residue K hq he i (fullZetaResidue (K i.val))
  refine ⟨unitary_actual_volume_bound K hV hcov hp hR hε ha hu hn h0 hv hg he₀,
    e, hq, he, hr, fun ht ↦ ?_⟩
  obtain ⟨_, hp', hl⟩ := unitary_actual_volume (ν := ν) K hq he hV hcov χ hp hR hε ha
    hu hn h0 hv hg he₀ hχ hc hm hξ h1 hw hη hφ ht
  refine ⟨hp', fun ψ hψ hk ↦ ?_⟩
  by_cases h : trivial
  · have hprod : (∏ i : J, ((rayResidue (Q i) (fullZetaResidue (K i.val)) /
        ∏ v ∈ S, (extensionZeta (K i.val) v)⁻¹ : ℝ) : ℂ)) =
        ∏ i, (fullZetaResidue (K i) : ℂ) := by
      calc
        _ = ∏ i : J, (fullZetaResidue (K i.val) : ℂ) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hpos : 0 < ∏ v ∈ S, (extensionZeta (K i.val) v)⁻¹ :=
            Finset.prod_pos fun v _ ↦ inv_pos.mpr (extensionZeta_pos (K i.val) v)
          rw [hr i, mul_div_cancel_right₀ _ hpos.ne']
        _ = ∏ i ∈ J, (fullZetaResidue (K i) : ℂ) :=
          (Finset.prod_subtype J (fun _ ↦ Iff.rfl) (fun i ↦ (fullZetaResidue (K i) : ℂ))).symm
        _ = _ := by rw [h.1]
    rw [hprod]
    exact hl ψ hψ hk
  · rw [if_neg h]
    have hfalse : ¬ (J = Finset.univ ∧ ∀ i, χ i = 1) := h
    simpa only [if_neg hfalse] using hl ψ hψ hk

end Manin
