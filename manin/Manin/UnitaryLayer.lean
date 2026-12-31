import Manin.UnitaryStrata
import Manin.UnitaryShell
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Finite local zeta integrals for the normalized multiplicative measure. -/

namespace Manin
open NumberField IsDedekindDomain MeasureTheory Set
open scoped nonZeroDivisors Classical Function

private theorem layers {X : Type} [MeasurableSpace X] {μ : Measure X}
    (f : X → ℂ) (S : ℕ → Set X) (hm : ∀ n, MeasurableSet (S n))
    (hd : Pairwise (Disjoint on S)) (hv : ∀ n, μ (S n) = 1)
    (h0 : ∀ x ∉ ⋃ n, S n, f x = 0)
    (z : ℂ) (hz : ‖z‖ < 1) (hf : ∀ n, ∀ x ∈ S n, f x = z ^ n) :
    Integrable f μ ∧ (∫ x, f x ∂μ) = (1 - z)⁻¹ ∧
      (∫ x, ‖f x‖ ∂μ) = (1 - ‖z‖)⁻¹ := by
  have hi (n : ℕ) : IntegrableOn f (S n) μ := by
    rw [integrableOn_congr_fun (show EqOn f (fun _ => z ^ n) (S n) from fun x hx => hf n x hx)
      (hm n)]
    exact integrableOn_const.mpr (Or.inr (by simp [hv]))
  have hfn (n : ℕ) : (∫ x in S n, ‖f x‖ ∂μ) = ‖z‖ ^ n := by
    rw [setIntegral_congr_fun (hm n) (show EqOn (fun x => ‖f x‖) (fun _ => ‖z‖ ^ n) (S n)
      from fun x hx => by simp only [hf n x hx, norm_pow]), setIntegral_const]
    simp [Measure.real, hv]
  have hfc (n : ℕ) : (∫ x in S n, f x ∂μ) = z ^ n := by
    rw [setIntegral_congr_fun (hm n) (show EqOn f (fun _ => z ^ n) (S n)
      from fun x hx => hf n x hx), setIntegral_const]
    simp [Measure.real, hv]
  have hu := integrableOn_iUnion_of_summable_integral_norm hi
    (by simp_rw [hfn]; exact summable_geometric_of_lt_one (norm_nonneg _) hz)
  have hm' := MeasurableSet.iUnion hm
  have he : (⋃ n, S n).indicator f = f := by
    ext x
    by_cases hx : x ∈ ⋃ n, S n
    · simp [hx]
    · simp [hx, h0 x hx]
  have hen : (⋃ n, S n).indicator (fun x => ‖f x‖) = fun x => ‖f x‖ := by
    funext x
    by_cases hx : x ∈ ⋃ n, S n
    · simp [hx]
    · simp [hx, h0 x hx]
  refine ⟨he ▸ (integrable_indicator_iff hm').mpr hu, ?_, ?_⟩
  · rw [← he, integral_indicator hm', integral_iUnion hm hd hu]
    simp_rw [hfc]
    exact tsum_geometric_of_norm_lt_one hz
  · change (∫ x, (fun y => ‖f y‖) x ∂μ) = _
    rw [← hen, integral_indicator hm', integral_iUnion hm hd hu.norm]
    simp_rw [hfn]
    exact tsum_geometric_of_lt_one (norm_nonneg _) hz

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}
    {χ : NarrowIdele K →* ℂ}

noncomputable def unitaryLocalIntegrand (q : (Ideal (𝓞 K))⁰) (χ : NarrowIdele K →* ℂ)
    (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) (x : (v.adicCompletion K)ˣ) : ℂ :=
  unitaryLocalTest q χ v x.val * χ (unitaryLocal v x) *
    (unitaryNorm (unitaryLocal v x) : ℂ) ^ s

private theorem inserted {P : PrimeAway q} {u : ((narrowPlace P).adicCompletion K)ˣ}
    (hu : Valued.v u.val = Multiplicative.ofAdd (-1 : ℤ)) :
    NarrowUniformizer P (unitaryLocal (narrowPlace P) u) :=
  ⟨rfl, by rw [unitaryLocal_same, hu], fun _ h => unitaryLocal_ne _ _ h⟩

theorem unitary_local_norm_one (v : HeightOneSpectrum (𝓞 K)) (x : (v.adicCompletion K)ˣ)
    (hx : Valued.v x.val = 1) : unitaryNorm (unitaryLocal v x) = 1 := by
  let P : PrimeAway (1 : (Ideal (𝓞 K))⁰) :=
    ⟨v.asIdeal, v.prime, fun h => v.prime.not_unit (isUnit_of_dvd_one h)⟩
  obtain ⟨u, hu⟩ := unitary_uniformizer_exists v
  have hux : Valued.v (u * x).val = Multiplicative.ofAdd (-1 : ℤ) := by
    rw [Units.val_mul, map_mul, hu, hx, mul_one]
  have h : unitaryNorm (unitaryLocal v (u * x)) = unitaryNorm (unitaryLocal v u) :=
    (unitaryNorm_uniformizer (inserted (P := P) (u := u * x) hux)).trans
      (unitaryNorm_uniformizer (inserted (P := P) (u := u) hu)).symm
  rw [map_mul, unitaryNorm_mul] at h
  exact mul_left_cancel₀ (unitaryNorm_pos _).ne' (h.trans (mul_one _).symm)

theorem unitary_omitted_integral (χ : NarrowIdele K →* ℂ) (s : ℂ)
    {v : HeightOneSpectrum (𝓞 K)} (hv : v.asIdeal ∣ q.val)
    (μ : Measure (v.adicCompletion K)ˣ) (hm : μ {x | Valued.v x.val = 1} = 1) :
    Integrable (unitaryLocalIntegrand q χ v s) μ ∧
    (∫ x, unitaryLocalIntegrand q χ v s x ∂μ) = 1 ∧
    (∫ x, ‖unitaryLocalIntegrand q χ v s x‖ ∂μ) = 1 := by
  let U := {x : (v.adicCompletion K)ˣ | Valued.v x.val = 1}
  have hU : MeasurableSet U := by
    simpa only [unitaryStratum_zero] using unitaryStratum_measurable v 0
  have he : unitaryLocalIntegrand q χ v s = U.indicator (fun _ => (1 : ℂ)) := by
    funext x
    by_cases hx : Valued.v x.val = 1
    · rw [indicator_of_mem (show x ∈ U from hx), unitaryLocalIntegrand,
        unitary_test_unit χ hv x hx, unitary_local_norm_one v x hx, Complex.ofReal_one,
        Complex.one_cpow, one_mul]
    · rw [indicator_of_not_mem (show x ∉ U from hx), unitaryLocalIntegrand, unitaryLocalTest,
        if_pos hv, dif_neg hx, zero_mul, zero_mul]
  rw [he]
  refine ⟨(integrable_indicator_iff hU).mpr (integrableOn_const.mpr
    (Or.inr (by simp [U, hm]))), ?_, ?_⟩
  · rw [integral_indicator hU, setIntegral_const]
    simp [Measure.real, U, hm]
  · simp only [norm_indicator_eq_indicator_norm, norm_one]
    rw [integral_indicator hU, setIntegral_const]
    simp [Measure.real, U, hm]

private noncomputable def twist (χ : NarrowIdele K →* ℂ) (s : ℂ) : NarrowIdele K →* ℂ where
  toFun x := χ x * (unitaryNorm x : ℂ) ^ s
  map_one' := by
    have h : unitaryNorm (1 : NarrowIdele K) = 1 := by
      simpa only [map_one] using unitaryNorm_principal (1 : Kˣ)
    simp [h]
  map_mul' x y := by
    rw [map_mul, unitaryNorm_mul, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (unitaryNorm_pos x).le (unitaryNorm_pos y).le, mul_mul_mul_comm]

/-- The ratio is the same for every choice of local uniformizer. -/
theorem unitary_local_ratio (hu : NarrowUnramified q χ) (s : ℂ) (P : PrimeAway q)
    {u : ((narrowPlace P).adicCompletion K)ˣ}
    (h : Valued.v u.val = Multiplicative.ofAdd (-1 : ℤ)) :
    χ (unitaryLocal (narrowPlace P) u) *
      (unitaryNorm (unitaryLocal (narrowPlace P) u) : ℂ) ^ s =
      narrowIdealWeight χ (primeToIdealOfPrime P) *
        (idealNorm (primeToIdealOfPrime P) : ℂ) ^ (-s) := by
  have hx := inserted (P := P) (u := u) h
  have hp : 1 < idealNorm (primeToIdealOfPrime P) := one_lt_placeNorm (fun _ => narrowPlace P) 0
  rw [unitary_weight_prime hu hx, unitaryNorm_uniformizer hx, Complex.ofReal_inv, Complex.cpow_neg,
    Complex.inv_cpow _ _ (by
      rw [Complex.arg_ofReal_of_nonneg (zero_le_one.trans hp.le)]
      exact Real.pi_pos.ne)]

theorem unitary_away_integral (hu : NarrowUnramified q χ) (hn : ∀ x, ‖χ x‖ = 1)
    {s : ℂ} (hs : 0 < s.re) (P : PrimeAway q)
    (μ : Measure ((narrowPlace P).adicCompletion K)ˣ) [μ.IsHaarMeasure]
    (hm : μ {x | Valued.v x.val = 1} = 1) :
    Integrable (unitaryLocalIntegrand q χ (narrowPlace P) s) μ ∧
    (∫ x, unitaryLocalIntegrand q χ (narrowPlace P) s x ∂μ) = unitaryShell χ s P ∧
    (∫ x, ‖unitaryLocalIntegrand q χ (narrowPlace P) s x‖ ∂μ) =
      (1 - idealNorm (primeToIdealOfPrime P) ^ (-s.re))⁻¹ := by
  let v := narrowPlace P
  let z := narrowIdealWeight χ (primeToIdealOfPrime P) *
    (idealNorm (primeToIdealOfPrime P) : ℂ) ^ (-s)
  have hp : 1 < idealNorm (primeToIdealOfPrime P) := one_lt_placeNorm (fun _ => narrowPlace P) 0
  have hz : ‖z‖ = idealNorm (primeToIdealOfPrime P) ^ (-s.re) := by
    unfold z; rw [norm_mul, unitary_weight_norm hn, one_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hp), Complex.neg_re]
  obtain ⟨u, h⟩ := unitary_uniformizer_exists v
  have hv : ¬ v.asIdeal ∣ q.val := P.property.2
  rw [unitary_shell_sum hu hn hs, ← hz]
  refine layers _ (unitaryStratum v) (unitaryStratum_measurable v) (unitaryStratum_disjoint v)
    ?_ ?_ z (hz.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg hp (neg_neg_of_pos hs))) ?_
  · intro n
    rw [unitaryStratum_image v h]
    have he : (fun x => u ^ n * x) '' {x | Valued.v x.val = 1} =
        (fun x => (u ^ n)⁻¹ * x) ⁻¹' {x | Valued.v x.val = 1} := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [mem_preimage, inv_mul_cancel_left]
        exact hy
      · exact fun hx => ⟨_, hx, mul_inv_cancel_left _ _⟩
    rw [he, measure_preimage_mul, hm]
  · intro x hx
    rw [unitaryStratum_union] at hx
    change x.val ∉ v.adicCompletionIntegers K at hx
    rw [unitaryLocalIntegrand, unitary_test_away χ hv, if_neg hx, zero_mul, zero_mul]
  · intro n x hx
    have hi : x.val ∈ v.adicCompletionIntegers K := by
      have ha := mem_iUnion_of_mem n hx
      rw [unitaryStratum_union] at ha
      exact ha
    rw [unitaryLocalIntegrand, unitary_test_away χ hv, if_pos hi, one_mul]
    change twist χ s (unitaryLocal v x) = _
    rw [unitaryStratum_image v h] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hy' : χ (unitaryLocal v y) = 1 :=
      hu v hv _ rfl (by rw [unitaryLocal_same]; exact hy) (fun _ hw => unitaryLocal_ne _ _ hw)
    have ht : twist χ s (unitaryLocal v y) = 1 := by
      change χ _ * _ = _
      rw [hy', unitary_local_norm_one v y hy, Complex.ofReal_one, Complex.one_cpow, one_mul]
    have hr : twist χ s (unitaryLocal v u) = z := unitary_local_ratio hu s P (u := u) h
    rw [map_mul, map_pow, map_mul, map_pow, hr, ht, mul_one]

end Manin
