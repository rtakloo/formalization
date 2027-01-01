import Manin.UnitaryActualSupport
import Manin.UnitaryActualPrimeIndex

/-! §3, (3.4)–(3.5), v1 lines 1500–1560. The active labels are `I′`.
The finite ideal series uses all primes over the first `n` listed places
outside `S`, including higher residue degrees. Inactive coordinates have
the single unit atom at zero. The finite identity uses only local kernels
and ideal characters, with no estimate for the limiting volume. -/

namespace Manin

open IsDedekindDomain MeasureTheory
open scoped NumberField nonZeroDivisors BoundedContinuousFunction

variable {F : Type} [Field F] [NumberField F]
    {ι : Type} [Fintype ι] [DecidableEq ι] {K : ι → Type}
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] [∀ i, Algebra F (K i)]
    {S : Finset (HeightOneSpectrum (𝓞 F))} {V : ℕ → HeightOneSpectrum (𝓞 F)}
    {q : ∀ i, (Ideal (𝓞 (K i)))⁰} {e : ∀ i, Ideal (𝓞 (K i)) → ℕ}
    (hq : ∀ i, (q i).val = ∏ P ∈ unitaryActualPrimes (K i) S, P ^ e i P)
    (he : ∀ i, ∀ P ∈ unitaryActualPrimes (K i) S, 0 < e i P)
    (hV : Function.Injective V) (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v)
    (χ : ∀ i, PrimeToIdeal (q i) → ℂ)

/-- The auxiliary modulus can change prime powers without changing the local list. -/
noncomputable def unitaryActualEulerRow (i : ι) : PrimeRow :=
  { fieldRow (K i) hcov with
    phase := fun v P ↦ χ i ((unitaryActualEquiv hq he i).symm
      (primeToIdealOfPrime (primeAwayOfOver (not_dvd_primeModulus_iff (K i) hcov) ⟨v, P⟩))) }

/-- Label and place are both retained in the exponent vector. -/
noncomputable def unitaryActualExponent :
    (∀ i, PrimeToIdeal (q i)) ≃
      ((Σ v : ℕ, Fin (placeCount (fun i ↦ (fieldRow (K i) hcov).primes) v)) →₀ ℕ) :=
  let f := fun i ↦ (unitaryActualEquiv hq he i).trans (idealExponentEquiv (primeModulus (K i) S))
  let p := (unitaryActualPrimeIndex K hV hcov).trans
    (placeIndex (fun i ↦ (fieldRow (K i) hcov).primes))
  ((Equiv.piCongrRight f).trans Finsupp.sigmaFinsuppEquivPiFinsupp.symm).trans
    (Finsupp.domCongr p).toEquiv

/-- A finite truncation restricts the prime support, with no bound on exponents. -/
def UnitaryActualSupported {V : ℕ → HeightOneSpectrum (𝓞 F)} (n : ℕ)
    (A : ∀ i, PrimeToIdeal (q i)) : Prop :=
  ∀ i (P : Ideal (𝓞 (K i))), Prime P → P ∣ (A i).val →
    ∃ v < n, P.under (𝓞 F) = (V v).asIdeal

omit [Fintype ι] [DecidableEq ι] in
private theorem actual_ideal_value (i : ι) (A : PrimeToIdeal (q i)) :
    (unitaryActualEquiv hq he i A).val = A.val := by
  cases A
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem actual_ideal_phase (i : ι) (h : IdealMultiplicative (χ i)) :
    IdealMultiplicative (fun T ↦ χ i ((unitaryActualEquiv hq he i).symm T)) := by
  let b := (unitaryActualEquiv hq he i).symm
  have hv (T) : (b T).val = T.val :=
    (actual_ideal_value hq he i (b T)).symm.trans
      (congrArg Subtype.val ((unitaryActualEquiv hq he i).apply_symm_apply T))
  exact ⟨fun T hT ↦ h.1 _ ((hv T).trans hT),
    fun T U D hD ↦ h.2 _ _ _ (by rw [hv, hv, hv, hD])⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem actual_ideal_divisor (i : ι) (A : PrimeToIdeal (q i)) (P : Ideal (𝓞 (K i)))
    (hp : Prime P) :
    P ∣ A.val ↔ ∃ R ∈ (idealExponentEquiv (primeModulus (K i) S)
      (unitaryActualEquiv hq he i A)).support, P = R.val := by
  rw [← actual_ideal_value hq he i A, ← prod_idealExponentEquiv, Finsupp.prod,
    hp.dvd_finset_prod_iff]
  refine exists_congr fun R ↦ and_congr_right fun hR ↦ ?_
  exact ⟨fun hd ↦ (prime_dvd_prime_iff_eq hp R.property.1).mp (hp.dvd_of_dvd_pow hd),
    fun h ↦ by rw [h]; exact dvd_pow_self _ (Finsupp.mem_support_iff.mp hR)⟩

omit [DecidableEq ι] in
/-- The restriction of exponents is precisely the restriction on prime divisors. -/
theorem unitary_actual_exponent_support (n : ℕ) (A : ∀ i, PrimeToIdeal (q i)) :
    UnitaryActualSupported (V := V) n A ↔
      ∀ p ∈ (unitaryActualExponent hq he hV hcov A).support, p.1 < n := by
  let f := fun i ↦ idealExponentEquiv (primeModulus (K i) S) (unitaryActualEquiv hq he i (A i))
  let p := (unitaryActualPrimeIndex K hV hcov).trans
    (placeIndex (fun i ↦ (fieldRow (K i) hcov).primes))
  change _ ↔ ∀ x ∈ ((Finsupp.domCongr p) (Finsupp.sigmaFinsuppEquivPiFinsupp.symm f)).support,
    x.1 < n
  rw [exponent_relabel, Finsupp.support_embDomain, sigma_exponent_support]
  constructor
  · intro h x hx
    obtain ⟨⟨i, P⟩, hp, rfl⟩ := Finset.mem_map.mp hx
    have hd := (actual_ideal_divisor hq he i (A i) P.val P.property.1).mpr
      ⟨P, (Finset.mem_sigma.mp hp).2, rfl⟩
    obtain ⟨v, hv, hu⟩ := h i P.val P.property.1 hd
    change (primeIndexEquiv hV (not_dvd_primeModulus_iff (K i) hcov) P).1 < n
    have hu' := primeIndexEquiv_under hV (not_dvd_primeModulus_iff (K i) hcov) P
    rw [hV (HeightOneSpectrum.ext (hu'.symm.trans hu))]
    exact hv
  · intro h i P hp hd'
    obtain ⟨R, hR, rfl⟩ := (actual_ideal_divisor hq he i (A i) P hp).mp hd'
    exact ⟨(p ⟨i, R⟩).1, h _ (Finset.mem_map.mpr
      ⟨⟨i, R⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hR⟩, rfl⟩),
      primeIndexEquiv_under hV (not_dvd_primeModulus_iff (K i) hcov) R⟩

variable (hm : ∀ i, IdealMultiplicative (χ i)) (hn : ∀ i A, ‖χ i A‖ ≤ 1)

/-- Number of labeled Euler factors at a place. -/
noncomputable def unitaryActualEulerCount (v : ℕ) : ℕ :=
  placeCount (fun i ↦ (fieldRow (K i) hcov).primes) v

/-- Logarithmic translations in the local Euler list. -/
noncomputable def unitaryActualEulerShift : ℕ → ℕ → ι → ℝ :=
  atPlace (rowShift (placeNorm V) (unitaryActualEulerRow hq he hcov χ))

/-- Normalized coefficients in the same local Euler list. -/
noncomputable def unitaryActualEulerWeight : ℕ → ℕ → ℂ :=
  atPlace (fun i ↦ rowWeight (placeNorm V) (unitaryActualEulerRow hq he hcov χ i))

include hm in
/-- The shifts and coefficients are the actual ideal logarithms and normalized phases. -/
theorem unitary_actual_euler_factors (A : ∀ i, PrimeToIdeal (q i)) :
    let f := unitaryActualExponent hq he hV hcov A
    (fun i ↦ Real.log (idealNorm (A i))) =
      f.sum (fun p k ↦ k • unitaryActualEulerShift hq he hcov χ p.1 p.2) ∧
      (∏ i, χ i (A i) / (idealNorm (A i) : ℂ)) =
        f.prod (fun p k ↦ unitaryActualEulerWeight hq he hcov χ p.1 p.2 ^ k) := by
  let B := fun i ↦ unitaryActualEquiv hq he i (A i)
  let ψ := fun (i : ι) (T : PrimeToIdeal (primeModulus (K i) S)) ↦
    χ i ((unitaryActualEquiv hq he i).symm T)
  let f := fun i ↦ idealExponentEquiv (primeModulus (K i) S) (B i)
  let p := (unitaryActualPrimeIndex K hV hcov).trans
    (placeIndex (fun i ↦ (fieldRow (K i) hcov).primes))
  let g := Finsupp.sigmaFinsuppEquivPiFinsupp.symm f
  have hψ (i) : IdealMultiplicative (ψ i) :=
    actual_ideal_phase hq he χ i (hm i)
  have hw (x : Σ i, PrimeAway (primeModulus (K i) S)) :
      unitaryActualEulerShift hq he hcov χ (p x).1 (p x).2 =
        Pi.single x.1 (Real.log (idealNorm (primeToIdealOfPrime x.2))) :=
    (atPlace_index (rowShift (placeNorm V) (unitaryActualEulerRow hq he hcov χ))
      (unitaryActualPrimeIndex K hV hcov x)).trans
      (congrArg (Pi.single x.1) (unitary_actual_prime_data K hV hcov ψ x.1 x.2).2.2.2.1)
  have hz (x : Σ i, PrimeAway (primeModulus (K i) S)) :
      unitaryActualEulerWeight hq he hcov χ (p x).1 (p x).2 =
        ψ x.1 (primeToIdealOfPrime x.2) / (idealNorm (primeToIdealOfPrime x.2) : ℂ) :=
    (atPlace_index (fun i ↦ rowWeight (placeNorm V) (unitaryActualEulerRow hq he hcov χ i))
      (unitaryActualPrimeIndex K hV hcov x)).trans
      (unitary_actual_prime_data K hV hcov ψ x.1 x.2).2.2.2.2
  have hnorm (i) : idealNorm (B i) = idealNorm (A i) :=
    congrArg (fun T : Ideal (𝓞 (K i)) ↦ (Ideal.absNorm T : ℝ))
      (actual_ideal_value hq he i (A i))
  have hg (i) (P : PrimeAway (primeModulus (K i) S)) : g ⟨i, P⟩ = f i P := rfl
  have hs : g.support = Finset.univ.sigma (fun i ↦ (f i).support) := sigma_exponent_support f
  change _ = ((Finsupp.domCongr p) g).sum _ ∧ _ = ((Finsupp.domCongr p) g).prod _
  rw [exponent_relabel, Finsupp.sum_embDomain, Finsupp.prod_embDomain]
  simp only [Equiv.coe_toEmbedding, hw, hz, Finsupp.sum, Finsupp.prod, hs,
    Finset.sum_sigma, Finset.prod_sigma, hg]
  constructor
  · ext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simpa only [hnorm, Finset.sum_apply, Pi.smul_apply, Pi.single_eq_same, Finsupp.sum] using
        log_idealNorm_eq_sum (B i)
    · intro j _ hji
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun P _ ↦ by
        simp only [Pi.smul_apply, Pi.single_eq_of_ne hji.symm, smul_zero]
    · simp
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h := idealWeight_eq_prod (hψ i) (B i)
    rw [hnorm] at h
    simpa only [ψ, B, Equiv.symm_apply_apply, Finsupp.prod] using h

include hn in
omit [DecidableEq ι] in
/-- Strict contraction holds at every index, including the higher degree factors. -/
theorem unitary_actual_euler_strict (v : ℕ) :
    ∀ k < unitaryActualEulerCount (K := K) hcov v,
      ‖unitaryActualEulerWeight hq he hcov χ v k‖ < 1 := by
  apply atPlace_forall (B := fun i ↦ (unitaryActualEulerRow hq he hcov χ i).primes)
  intro i P
  rw [unitaryActualEulerWeight, atPlace_apply
    (fun i ↦ rowWeight (placeNorm V) (unitaryActualEulerRow hq he hcov χ i)) v ⟨i, P⟩,
    rowWeight, norm_div, Complex.norm_real, Real.norm_eq_abs]
  dsimp only
  have hp := one_lt_pow₀ (one_lt_placeNorm V v)
    (relativePrime_inertiaDeg_pos P.property).ne'
  change ‖χ i _‖ / |placeNorm V v ^ (V v).asIdeal.inertiaDeg P.val| < 1
  rw [abs_of_pos (zero_lt_one.trans hp), div_lt_one (zero_lt_one.trans hp)]
  exact (hn i _).trans_lt hp

include hV hm hn in
/-- The geometric inverse is an absolutely convergent operator series on the
actual ideal tuples above the listed places. -/
theorem unitary_actual_euler (n : ℕ) :
    HasSum (fun A : {A : ∀ i, PrimeToIdeal (q i) // UnitaryActualSupported (V := V) n A} ↦
      atomShift (fun i ↦ Real.log (idealNorm (A.val i)))
        (∏ i, χ i (A.val i) / (idealNorm (A.val i) : ℂ)))
      (regularProduct (fun v ↦ localInverse
        (unitaryActualEulerShift hq he hcov χ v) (unitaryActualEulerWeight hq he hcov χ v)
        (unitaryActualEulerCount (K := K) hcov v)) n) := by
  classical
  let m := placeCount (fun i ↦ (fieldRow (K i) hcov).primes)
  let j : (Σ v : Fin n, Fin (m v)) ↪ (Σ v : ℕ, Fin (m v)) :=
    Function.Embedding.sigmaMap Fin.valEmbedding (fun v ↦ Function.Embedding.refl _)
  let E := unitaryActualExponent hq he hV hcov
  have hs (A : ∀ i, PrimeToIdeal (q i)) :
      UnitaryActualSupported (V := V) n A ↔ ↑(E A).support ⊆ Set.range j := by
    rw [unitary_actual_exponent_support hq he hV hcov]
    constructor
    · exact fun h x hx ↦ ⟨⟨⟨x.1, h x hx⟩, x.2⟩, rfl⟩
    · intro h x hx
      obtain ⟨y, rfl⟩ := h hx
      exact y.1.isLt
  let g := (E.subtypeEquiv hs).trans (Finsupp.restrictSupportEquiv (Set.range j) ℕ)
  let b : ((Σ v : Fin n, Fin (m v)) →₀ ℕ) ≃ (Set.range j →₀ ℕ) :=
    (Finsupp.domCongr j.toEquivRange).toEquiv
  let d := ((Equiv.piCurry (fun (v : Fin n) (_ : Fin (m v)) ↦ ℕ)).symm.trans
    Finsupp.equivFunOnFinite.symm).trans b
  let a := d.trans g.symm
  apply a.hasSum_iff.mp
  refine (regularProduct_localInverse_expansion (unitaryActualEulerShift hq he hcov χ)
    (unitary_actual_euler_strict hq he hcov χ hn) n).2.congr_fun fun k ↦ ?_
  letI := Classical.decPred (· ∈ Set.range j)
  have ha : E (a k).val = (b (Finsupp.equivFunOnFinite.symm
      (fun x : Σ v : Fin n, Fin (m v) ↦ k x.1 x.2))).extendDomain := by
    have h := (E.subtypeEquiv hs).apply_symm_apply
      ((Finsupp.restrictSupportEquiv (Set.range j) ℕ).symm (d k))
    exact congrArg Subtype.val h
  obtain ⟨hl, hw⟩ := unitary_actual_euler_factors hq he hV hcov χ hm (a k).val
  change _ = (E (a k).val).sum _ at hl
  change _ = (E (a k).val).prod _ at hw
  rw [Function.comp_apply, hl, hw, ha]
  have hb (f) : b f = f.embDomain j.toEquivRange.toEmbedding := exponent_relabel _ _
  rw [Finsupp.extendDomain_eq_embDomain_subtype, Finsupp.sum_embDomain,
    Finsupp.prod_embDomain, hb,
    Finsupp.sum_embDomain, Finsupp.prod_embDomain, Finsupp.sum_fintype,
    Finsupp.prod_fintype, Fintype.sum_sigma, Fintype.prod_sigma]
  · rfl
  · simp
  · simp

variable {X : ℕ → Type} [∀ v, MeasurableSpace (X v)] {μ : ∀ v, Measure (X v)}
    [∀ v, IsFiniteMeasure (μ v)] {u : ∀ v, X v → ι → ℝ} {ξ : ∀ v, X v → ℂ}
    (hu : ∀ v, Measurable (u v)) (hξ : ∀ v, Measurable (ξ v))
    (hi : ∀ v, Integrable (ξ v) (μ v))

include hV hm hn hu hξ hi in
/-- The local weighted pushforwards and the arithmetic phases are independent
inputs. The corrected product acts on the finite ideal series by convolution. -/
theorem unitary_actual_euler_convolution (n : ℕ) (G : (ι → ℝ) →ᵇ ℂ) (s : ι → ℝ) :
    let A := fun v ↦ boxOperator (hu v) (hi v)
    let R := regularProduct (fun v ↦ A v * localTheta
      (fun k ↦ atomShift (unitaryActualEulerShift hq he hcov χ v k)
        (unitaryActualEulerWeight hq he hcov χ v k)) (unitaryActualEulerCount (K := K) hcov v)) n
    HasSum (fun D : {D : ∀ i, PrimeToIdeal (q i) // UnitaryActualSupported (V := V) n D} ↦
      R (atomShift (fun i ↦ Real.log (idealNorm (D.val i)))
        (∏ i, χ i (D.val i) / (idealNorm (D.val i) : ℂ)) G) s)
      (regularProduct A n G s) := by
  let A := fun v ↦ boxOperator (hu v) (hi v)
  let R := regularProduct (fun v ↦ A v * localTheta
    (fun k ↦ atomShift (unitaryActualEulerShift hq he hcov χ v k)
      (unitaryActualEulerWeight hq he hcov χ v k)) (unitaryActualEulerCount (K := K) hcov v)) n
  have hc := regularProduct_cancel_localInverse (unitaryActualEulerShift hq he hcov χ)
    (fun v ↦ hasKernel_boxOperator (hu v) (hξ v) (hi v))
    (unitary_actual_euler_strict hq he hcov χ hn) n
  let T : (((ι → ℝ) →ᵇ ℂ) →L[ℂ] ((ι → ℝ) →ᵇ ℂ)) →+ ℂ :=
    { toFun := fun B ↦ B G s
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have ht : Continuous T :=
    BoundedContinuousFunction.continuous_eval_const.comp
      (show Continuous (fun B : ((ι → ℝ) →ᵇ ℂ) →L[ℂ] ((ι → ℝ) →ᵇ ℂ) ↦ B G) from
        continuous_id.clm_apply continuous_const)
  have h := (unitary_actual_euler hq he hV hcov χ hm hn n).mul_left R
  rw [show R * regularProduct (fun v ↦ localInverse
        (unitaryActualEulerShift hq he hcov χ v) (unitaryActualEulerWeight hq he hcov χ v)
        (unitaryActualEulerCount (K := K) hcov v)) n =
    regularProduct A n from hc] at h
  exact h.map T ht

end Manin
