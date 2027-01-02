import Manin.HomQuadricHaarNormalization
import Manin.UnitaryVoight

/-! The Dedekind Euler product for the quadric normalization.

For real s > 1 we prove convergence and equality with the full ideal series
by unique factorization and nonnegative finite sums. Only the final residue
comparison uses the external analytic input `UnitaryVoight`. -/

namespace Manin

open Filter Topology NumberField IsDedekindDomain
open scoped Classical nonZeroDivisors NNReal ENNReal

/-- Finite boxes of prime exponents exhaust the finitely supported vectors.
Each box sum is a product of truncated geometric series. -/
theorem hom_qhn_geometric_expansion {ι : Type*} {r : ι → ℝ} {z : ℝ}
    (h₀ : ∀ i, 0 ≤ r i) (h₁ : ∀ i, r i < 1)
    (hz : HasProd (fun i => (1 - r i)⁻¹) z) :
    HasSum (fun a : ι →₀ ℕ => a.prod (fun i n => r i ^ n)) z := by
  let w (a : ι →₀ ℕ) := a.prod (fun i n => r i ^ n)
  have hw (a) : 0 ≤ w a :=
    Finset.prod_nonneg (fun i _ => pow_nonneg (h₀ i) _)
  let j (s : Finset ι) : s ↪ ι := Function.Embedding.subtype (· ∈ s)
  let e (s : Finset ι) : (s → ℕ) ↪ (ι →₀ ℕ) :=
    ⟨fun a => Finsupp.embDomain (j s) (Finsupp.equivFunOnFinite.symm a),
      (Finsupp.embDomain_injective (j s)).comp Finsupp.equivFunOnFinite.symm.injective⟩
  let B (s : Finset ι) (N : ℕ) :=
    (Fintype.piFinset (fun _ : s => Finset.range N)).map (e s)
  have hb (s : Finset ι) : Tendsto (fun N => ∑ a ∈ B s N, w a)
      atTop (𝓝 (∏ i ∈ s, (1 - r i)⁻¹)) := by
    have ht : Tendsto (fun N => ∏ i : s, ∑ n ∈ Finset.range N, r i ^ n)
        atTop (𝓝 (∏ i : s, (1 - r i)⁻¹)) :=
      tendsto_finset_prod _ fun i _ => (hasSum_geometric_of_lt_one (h₀ i) (h₁ i)).tendsto_sum_nat
    rw [← Finset.prod_attach s]
    refine ht.congr fun N => ?_
    rw [Finset.prod_univ_sum (fun _ : s => Finset.range N) (fun i n => r i ^ n),
      Finset.sum_map]
    refine Finset.sum_congr rfl fun a _ => ?_
    change _ = (Finsupp.embDomain (j s) (Finsupp.equivFunOnFinite.symm a)).prod _
    rw [Finsupp.prod_embDomain, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rfl
  have hex (a : ι →₀ ℕ) (s : Finset ι) (hs : a.support ⊆ s) :
      ∀ᶠ N in atTop, a ∈ B s N := by
    filter_upwards [(eventually_all_finset s).mpr
      (fun i _ => eventually_gt_atTop (a i))] with N hN
    refine Finset.mem_map.mpr ⟨fun i => a i, Fintype.mem_piFinset.mpr
      (fun i => Finset.mem_range.mpr (hN _ i.property)), ?_⟩
    change Finsupp.embDomain (j s) (Finsupp.equivFunOnFinite.symm (fun i => a i)) = a
    ext i
    by_cases hi : i ∈ Set.range (j s)
    · obtain ⟨b, rfl⟩ := hi
      rw [Finsupp.embDomain_apply]
      rfl
    · rw [Finsupp.embDomain_notin_range _ _ _ hi]
      exact (Finsupp.not_mem_support_iff.mp fun h => hi ⟨⟨i, hs h⟩, rfl⟩).symm
  apply hasSum_of_isLUB_of_nonneg z hw
  constructor
  · -- Every finite family lies in all sufficiently large boxes.
    rintro _ ⟨A, rfl⟩
    apply ge_of_tendsto hz
    filter_upwards [(eventually_all_finset A).mpr
      (fun a _ => eventually_ge_atTop a.support)] with s hs
    apply ge_of_tendsto (hb s)
    filter_upwards [(eventually_all_finset A).mpr (fun a h => hex a s (hs a h))] with N hN
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => hN a ha) (fun i _ _ => hw i)
  · -- Conversely, a bound on every finite sum survives both limits.
    intro b h
    exact le_of_tendsto hz (Eventually.of_forall fun s => le_of_tendsto (hb s)
      (Eventually.of_forall fun N => h ⟨B s N, rfl⟩))

section Euler

variable (F : Type*) [Field F] [NumberField F]

/-- The primes away from the unit ideal are precisely the finite places of F.
The equivalence preserves the underlying ideal. -/
def homQhnPrimeEquiv : PrimeAway (1 : (Ideal (𝓞 F))⁰) ≃ HeightOneSpectrum (𝓞 F) where
  toFun P := ⟨P.val, Ideal.isPrime_of_prime P.property.1, P.property.1.ne_zero⟩
  invFun w := ⟨w.asIdeal, w.prime, fun h => w.prime.not_unit (isUnit_of_dvd_one h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem hom_qhn_prime_norm (P : PrimeAway (1 : (Ideal (𝓞 F))⁰)) :
    (homQhnNorm F (homQhnPrimeEquiv F P) : ℝ) = idealNorm (primeToIdealOfPrime P) := by
  rw [homQhnNorm, NNReal.coe_natCast]
  rfl

/-- Convergence of the Euler product in the open half-line of absolute convergence. -/
theorem hom_qhn_multipliable {s : ℝ} (hs : 1 < s) :
    Multipliable (fun w : HeightOneSpectrum (𝓞 F) => (1 - (homQhnNorm F w : ℝ) ^ (-s))⁻¹) := by
  haveI := countable_heightOneSpectrum F
  haveI := infinite_heightOneSpectrum F
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := HeightOneSpectrum (𝓞 F))
  have hsum : Summable (fun w : HeightOneSpectrum (𝓞 F) => (homQhnNorm F w : ℝ) ^ (-s)) := by
    rw [← e.summable_iff]
    simpa only [Function.comp_def, homQhnNorm, NNReal.coe_natCast, add_sub_cancel]
      using summable_prime_absNorm_rpow (K := F) e.injective (sub_pos.mpr hs)
  apply Real.multipliable_of_summable_log
  · intro w
    exact inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast hom_qhn_norm_one_lt F w) (neg_neg_of_pos (zero_lt_one.trans hs))))
  · simpa only [Real.log_inv, sub_eq_add_neg, Pi.neg_apply]
      using (Real.summable_log_one_add_of_summable hsum.neg).neg

/-- The nonzero integral ideals carry the sum of their absolute norm weights.
The limit is the Euler product over height-one places. -/
theorem hom_qhn_hasSum_euler {s : ℝ} (hs : 1 < s) :
    HasSum (fun I : (Ideal (𝓞 F))⁰ => (Ideal.absNorm I.val : ℝ) ^ (-s))
      (∏' w : HeightOneSpectrum (𝓞 F), (1 - (homQhnNorm F w : ℝ) ^ (-s))⁻¹) := by
  let q : (Ideal (𝓞 F))⁰ := 1
  let e : PrimeToIdeal q ≃ (Ideal (𝓞 F))⁰ :=
    { toFun := fun I => ⟨I.val, mem_nonZeroDivisors_iff_ne_zero.mpr I.property.1⟩
      invFun := fun I => ⟨I.val, nonZeroDivisors.ne_zero I.property, isCoprime_one_right⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let c : PrimeToIdeal q → ℝ := fun I => idealNorm I ^ (-s)
  have hc : IdealMultiplicative c := by
    constructor
    · intro I h
      unfold c
      rw [idealNorm_multiplicative.1 I h, Real.one_rpow]
    · intro I J L h
      unfold c
      rw [idealNorm_multiplicative.2 I J L h, Real.mul_rpow
        (zero_le_one.trans (one_le_idealNorm I)) (zero_le_one.trans (one_le_idealNorm J))]
  let r : PrimeAway q → ℝ := fun P => c (primeToIdealOfPrime P)
  have hr (P) : r P = (homQhnNorm F (homQhnPrimeEquiv F P) : ℝ) ^ (-s) := by
    rw [hom_qhn_prime_norm]
  have hp := (homQhnPrimeEquiv F).hasProd_iff.mpr (hom_qhn_multipliable F hs).hasProd
  have h := hom_qhn_geometric_expansion (r := r)
    (fun P => by rw [hr]; exact Real.rpow_nonneg (NNReal.coe_nonneg _) _)
    (fun P => by
      rw [hr]
      exact Real.rpow_lt_one_of_one_lt_of_neg
        (by exact_mod_cast hom_qhn_norm_one_lt F (homQhnPrimeEquiv F P))
        (neg_neg_of_pos (zero_lt_one.trans hs)))
    (hp.congr_fun fun P => by rw [hr]; rfl)
  apply e.hasSum_iff.mp
  refine ((idealExponentEquiv q).hasSum_iff.mpr h).congr_fun fun I => ?_
  exact idealMultiplicative_eq_prod hc I

/-- Exact Euler product identity in real normalization, including convergence. -/
theorem hom_qhn_euler_series {s : ℝ} (hs : 1 < s) :
    HasProd (fun w : HeightOneSpectrum (𝓞 F) => (1 - (homQhnNorm F w : ℝ) ^ (-s))⁻¹)
      (∑' I : (Ideal (𝓞 F))⁰, (Ideal.absNorm I.val : ℝ) ^ (-s)) := by
  rw [(hom_qhn_hasSum_euler F hs).tsum_eq]
  exact (hom_qhn_multipliable F hs).hasProd

/-- At one, each finite Euler factor is the convergence factor in the Haar
normalization. This is a statement about individual places. -/
theorem hom_qhn_euler_factor :
    (∀ v : InfinitePlace F, homQhnFactor F (.inl v) = 1) ∧
    ∀ w : HeightOneSpectrum (𝓞 F),
      (homQhnFactor F (.inr w) : ℝ) = (1 - (homQhnNorm F w : ℝ) ^ (-1 : ℝ))⁻¹ ∧
      (homQhnFactor F (.inr w) : ℝ≥0∞) = (1 - (homQhnNorm F w : ℝ≥0∞) ^ (-1 : ℝ))⁻¹ := by
  refine ⟨fun _ => rfl, fun w => ?_⟩
  have hw := hom_qhn_norm_one_lt F w
  have hu := inv_lt_one_of_one_lt₀ hw
  constructor
  · rw [homQhnFactor, NNReal.coe_inv, NNReal.coe_sub hu.le, NNReal.coe_one, NNReal.coe_inv,
      Real.rpow_neg_one]
  · rw [homQhnFactor, ENNReal.coe_inv (tsub_pos_of_lt hu).ne', ENNReal.coe_sub, ENNReal.coe_one,
      ENNReal.coe_inv (zero_lt_one.trans hw).ne', ENNReal.rpow_neg_one]

/-- Absolute convergence of the full complex ideal series on Re(s) > 1,
including the summability clause in `UnitaryVoight`. -/
theorem hom_qhn_voight_summable {s : ℂ} (hs : 1 < s.re) :
    Summable (fun I : (Ideal (𝓞 F))⁰ => ‖1 / (Ideal.absNorm I.val : ℂ) ^ s‖) := by
  refine (hom_qhn_hasSum_euler F hs).summable.congr fun I => ?_
  rw [one_div, norm_inv, Complex.norm_natCast_cpow_of_re_ne_zero _
    (zero_lt_one.trans hs).ne', Real.rpow_neg (Nat.cast_nonneg _)]

/-- The exact complex series in `UnitaryVoight` on the real axis. -/
theorem hom_qhn_euler_voight_series {s : ℝ} (hs : 1 < s) :
    Summable (fun I : (Ideal (𝓞 F))⁰ => ‖1 / (Ideal.absNorm I.val : ℂ) ^ (s : ℂ)‖) ∧
    ((∏' w : HeightOneSpectrum (𝓞 F), (1 - (homQhnNorm F w : ℝ) ^ (-s))⁻¹ : ℝ) : ℂ) =
      ∑' I : (Ideal (𝓞 F))⁰, 1 / (Ideal.absNorm I.val : ℂ) ^ (s : ℂ) := by
  have he (n : ℕ) : 1 / (n : ℂ) ^ (s : ℂ) = (((n : ℝ) ^ (-s) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_neg, Complex.ofReal_natCast,
      Complex.cpow_neg, one_div]
  refine ⟨hom_qhn_voight_summable F (by simpa using hs), ?_⟩
  rw [(hom_qhn_euler_series F hs).tprod_eq, Complex.ofReal_tsum]
  exact tsum_congr fun I => (he _).symm

/-- The extended nonnegative real factors give the same finite mass. -/
theorem hom_qhn_euler_ennreal {s : ℝ} (hs : 1 < s) :
    ENNReal.ofReal (∏' w : HeightOneSpectrum (𝓞 F), (1 - (homQhnNorm F w : ℝ) ^ (-s))⁻¹) =
      (∑' I : (Ideal (𝓞 F))⁰, (Ideal.absNorm I.val : ℝ≥0∞) ^ (-s)) ∧
    HasProd (fun w : HeightOneSpectrum (𝓞 F) => (1 - (homQhnNorm F w : ℝ≥0∞) ^ (-s))⁻¹)
      (∑' I : (Ideal (𝓞 F))⁰, (Ideal.absNorm I.val : ℝ≥0∞) ^ (-s)) ∧
    (∑' I : (Ideal (𝓞 F))⁰, (Ideal.absNorm I.val : ℝ≥0∞) ^ (-s)) ≠ ∞ := by
  have he : ENNReal.ofReal (∑' I : (Ideal (𝓞 F))⁰, (Ideal.absNorm I.val : ℝ) ^ (-s)) =
      ∑' I : (Ideal (𝓞 F))⁰, (Ideal.absNorm I.val : ℝ≥0∞) ^ (-s) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun I => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (hom_qhn_hasSum_euler F hs).summable]
    refine tsum_congr fun I => ?_
    rw [← ENNReal.ofReal_rpow_of_pos (Nat.cast_pos.mpr
      (Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors I))), ENNReal.ofReal_natCast]
  rw [← he, (hom_qhn_euler_series F hs).tprod_eq]
  refine ⟨rfl, ?_, ENNReal.ofReal_ne_top⟩
  have h (w) : 0 < 1 - (homQhnNorm F w : ℝ) ^ (-s) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hom_qhn_norm_one_lt F w)
      (neg_neg_of_pos (zero_lt_one.trans hs)))
  refine ((ENNReal.continuous_ofReal.tendsto _).comp (hom_qhn_euler_series F hs)).congr
    fun S => ?_
  rw [Function.comp_apply, ENNReal.ofReal_prod_of_nonneg (fun w _ => (inv_pos.mpr (h w)).le)]
  refine Finset.prod_congr rfl fun w _ => ?_
  have hw : 0 < (homQhnNorm F w : ℝ) := by
    exact_mod_cast zero_lt_one.trans (hom_qhn_norm_one_lt F w)
  rw [ENNReal.ofReal_inv_of_pos (h w), ENNReal.ofReal_sub _ (Real.rpow_nonneg hw.le _),
    ENNReal.ofReal_one, ← ENNReal.ofReal_rpow_of_pos hw, ENNReal.ofReal_coe_nnreal]

end Euler

section Residue

variable (F : Type) [Field F] [NumberField F]

/-- The positive value of the regularized ideal series at one is exactly the
scalar in the quadric normalization. The external analytic input is explicit. -/
theorem hom_qhn_residue_voight_value (h : UnitaryVoight F) :
    0 < fullZetaResidue F ∧ HomQhnResidue F (fullZetaResidue F).toNNReal := by
  obtain ⟨R, H, hr, he, hd, hs⟩ := h
  rw [unitary_voight_residue (K := F) he hd (fun s h => (hs s h).2)]
  refine ⟨hr, (Real.toNNReal_pos.mpr hr).ne', ?_⟩
  rw [Real.coe_toNNReal R hr.le]
  have ho : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hc : ContinuousAt H 1 :=
    (hd.differentiableAt (ho.mem_nhds (by simp : (1 : ℂ) ∈ {z : ℂ | 0 < z.re}))).continuousAt
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝 1) :=
    (Complex.continuous_ofReal.tendsto' 1 1 Complex.ofReal_one).mono_left nhdsWithin_le_nhds
  apply tendsto_ofReal_iff.mp
  rw [← he]
  refine (hc.tendsto.comp ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs' : 1 < s)
  rw [Function.comp_apply, (hs s (by simpa using hs')).2, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_one, (hom_qhn_euler_voight_series F hs').2]

theorem hom_qhn_residue_from_voight (h : UnitaryVoight F) :
    ∃ ρ : ℝ≥0, HomQhnResidue F ρ :=
  ⟨_, (hom_qhn_residue_voight_value F h).2⟩

end Residue

end Manin
