import HilbertHarmonicRationalIndex
import Mathlib.Data.Nat.Factorization.Induction

/-! §22, lines 5100–5107. Recover the ramified quadratic character
on the full p-adic field from the global symbol and the other
ramified components, including at two. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset MeasureTheory
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

variable {D : ℤ} {p : ℕ}
local notation "B" => D.natAbs.primeFactors

def harmonicUniformizer (D : ℤ) (p : ℕ) : ℤ :=
  ∏ r ∈ D.natAbs.primeFactors.erase p, rationalUnitChar D r p

theorem harmonic_uniformizer_unit (D : ℤ) (hp : p.Prime) :
    IsUnit (harmonicUniformizer D p) := by
  apply IsUnit.prod_iff.mpr
  intro r hr
  obtain ⟨hne,h⟩ := mem_erase.mp hr
  have prime := Nat.prime_of_mem_primeFactors h
  apply harmonic_character_unit D prime
  rw [Int.cast_natCast,ZMod.isUnit_iff_coprime,rational_modulus_pow]
  exact ((Nat.coprime_primes hp prime).mpr hne.symm).pow_right _

theorem harmonic_uniformizer_sq (D : ℤ) (hp : p.Prime) :
    (harmonicUniformizer D p : ℂ)^2 = 1 := by
  obtain ⟨u,hu⟩ := harmonic_uniformizer_unit D hp
  rw [← hu]
  rcases Int.units_eq_one_or u with h|h <;> rw [h] <;> norm_num

variable [Fact p.Prime]
local notation "K" => ℚ_[p]
local notation "O" => ℤ_[p]

def harmonicAngular (x : K) (hx : x ≠ 0) : Oˣ :=
  PadicInt.mkUnits (u := x * (p : K)^(-x.valuation)) (by
    rw [norm_mul,Padic.norm_eq_zpow_neg_valuation hx,padicNormE.norm_p_zpow,neg_neg,
      zpow_neg,inv_mul_cancel₀ (zpow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))])

theorem harmonic_angular_mul (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    harmonicAngular (x*y) (mul_ne_zero hx hy) = harmonicAngular x hx * harmonicAngular y hy := by
  apply Units.ext
  apply Subtype.ext
  change x*y * (p:K)^(-(x*y).valuation) =
    x * (p:K)^(-x.valuation) * (y * (p:K)^(-y.valuation))
  rw [Padic.valuation_mul hx hy,neg_add,zpow_add₀ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)]
  ring

variable (hD : rationalFundamental D) (hp : p ∈ D.natAbs.primeFactors)

def harmonicPadicChar (hD : rationalFundamental D) (hp : p ∈ B) : K →*₀ ℂ :=
  let χ := (rational_restriction_primitive hD hp).choose
  let δ : ℂ := harmonicUniformizer D p
  have hd : δ ≠ 0 := by unfold δ; exact_mod_cast (harmonic_uniformizer_unit D (Fact.out : p.Prime)).ne_zero
  { toFun := fun x => if hx : x = 0 then 0 else
      δ ^ x.valuation * χ (rationalReduction D p (harmonicAngular x hx))
    map_zero' := by simp
    map_one' := by
      have he : harmonicAngular (1:K) one_ne_zero = 1 := by
        apply Units.ext
        apply Subtype.ext
        change (1:K) * (p:K)^(-Padic.valuation (1:K)) = 1
        simp
      simp [he]
    map_mul' := by
      intro x y
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      rw [dif_neg (mul_ne_zero hx hy),dif_neg hx,dif_neg hy,Padic.valuation_mul hx hy,
        zpow_add₀ hd,harmonic_angular_mul x y hx hy,Units.val_mul,map_mul,map_mul]
      ring }


theorem harmonic_padic_unit (u : Oˣ) :
    (harmonicPadicChar hD hp) (u.val:K) = (rational_restriction_primitive hD hp).choose (rationalReduction D p u) := by
  have hn := PadicInt.coe_ne_zero.mpr u.ne_zero
  have hv : (u.val:K).valuation = 0 := by
    have he : ‖(u.val:K)‖ = 1 := PadicInt.norm_units u
    rw [Padic.norm_eq_zpow_neg_valuation hn] at he
    have h : (p:ℝ) ^ (-(u.val:K).valuation) = (p:ℝ) ^ (0:ℤ) := by simpa using he
    rw [zpow_right_inj₀ (by exact_mod_cast (Fact.out : p.Prime).pos) (by exact_mod_cast (Fact.out : p.Prime).ne_one)] at h
    exact neg_eq_zero.mp h
  have hu : harmonicAngular (u.val:K) hn = u := by
    apply Units.ext
    apply Subtype.ext
    change (u.val:K) * (p:K)^(-(u.val:K).valuation) = (u.val:K)
    rw [hv,neg_zero,zpow_zero,mul_one]
  change (if h : (u.val:K) = 0 then 0 else (harmonicUniformizer D p:ℂ) ^ (u.val:K).valuation *
    (rational_restriction_primitive hD hp).choose (rationalReduction D p (harmonicAngular (u.val:K) h))) = _
  rw [dif_neg hn,hv,zpow_zero,one_mul,hu]

theorem harmonic_padic_uniformizer : (harmonicPadicChar hD hp) (p:K) = (harmonicUniformizer D p:ℂ) := by
  have hn : (p:K) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hu : harmonicAngular (p:K) hn = 1 := by
    apply Units.ext
    apply Subtype.ext
    change (p:K) * (p:K)^(-(p:K).valuation) = 1
    rw [Padic.valuation_p,zpow_neg_one,mul_inv_cancel₀ hn]
  change (if h : (p:K) = 0 then 0 else (harmonicUniformizer D p:ℂ) ^ (p:K).valuation *
    (rational_restriction_primitive hD hp).choose (rationalReduction D p (harmonicAngular (p:K) h))) = _
  rw [dif_neg hn,Padic.valuation_p,zpow_one,hu,Units.val_one,map_one,map_one,mul_one]

theorem harmonic_padic_conductor (n : ℕ) :
    (∀ u : Oˣ, PadicInt.toZModPow n (u:O) = 1 → (harmonicPadicChar hD hp) (u.val:K) = 1) ↔
      rationalExponent D p ≤ n := by
  simp_rw [harmonic_padic_unit hD hp]
  exact rational_padic_conductor D (rational_restriction_primitive hD hp).choose (rational_restriction_primitive hD hp).choose_spec.1 n

theorem harmonic_padic_sq (x : K) (hx : x ≠ 0) : (harmonicPadicChar hD hp) x ^ 2 = 1 := by
  have hu := (harmonicAngular x hx).isUnit.map (rationalReduction D p)
  have hn := (hu.map (rational_restriction_primitive hD hp).choose).ne_zero
  have hs : (rational_restriction_primitive hD hp).choose (rationalReduction D p (harmonicAngular x hx)) ^ 2 = 1 := by
    rcases (rational_restriction_primitive hD hp).choose_spec.2.1
      (rationalReduction D p (harmonicAngular x hx)) with e|e|e
    · exact (hn e).elim
    · rw [e,one_pow]
    rw [e]; norm_num
  change (if h : x = 0 then 0 else (harmonicUniformizer D p:ℂ) ^ x.valuation *
    (rational_restriction_primitive hD hp).choose (rationalReduction D p (harmonicAngular x h))) ^ 2 = _
  rw [dif_neg hx,mul_pow,hs,mul_one,← zpow_natCast _ 2,← zpow_mul,mul_comm x.valuation,
    zpow_mul,zpow_natCast,harmonic_uniformizer_sq D (Fact.out : p.Prime),one_zpow]

theorem harmonic_padic_prime {r : ℕ} (hr : r.Prime) (hne : r ≠ p) :
    (harmonicPadicChar hD hp) (r:K) = (rationalUnitChar D p r:ℂ) := by
  have hu : IsUnit (r:O) := by
    by_contra h
    have hz : (r:O) ∈ IsLocalRing.maximalIdeal O := h
    rw [← PadicInt.ker_toZMod,RingHom.mem_ker,map_natCast,ZMod.natCast_zmod_eq_zero_iff_dvd] at hz
    exact hne ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hr).mp hz).symm
  have e := harmonic_padic_unit hD hp hu.unit
  rw [IsUnit.unit_spec,PadicInt.coe_natCast,map_natCast (rationalReduction D p),
    (rational_restriction_primitive hD hp).choose_spec.2.2.2,
    rational_restriction_eq hD hp] at e
  exact e

theorem harmonic_padic_reduction (y : O) :
    (if IsUnit y then (harmonicPadicChar hD hp) (y:K) else 0) = (rational_restriction_primitive hD hp).choose (rationalReduction D p y) := by
  split_ifs with h
  · exact harmonic_padic_unit hD hp h.unit
  symm
  apply MulChar.map_nonunit
  intro hu
  have hy : y ∈ IsLocalRing.maximalIdeal O := h
  rw [PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at hy
  have ht := isUnit_of_dvd_unit (map_dvd (rationalReduction D p) hy) hu
  rw [map_natCast] at ht
  have hd : p ∣ rationalModulus D p := by
    rw [rational_modulus_pow]
    exact dvd_pow_self _ (by unfold rationalExponent; split_ifs <;> decide)
  have he := ht.map (ZMod.castHom hd (ZMod p))
  rw [map_natCast,ZMod.natCast_self] at he
  exact not_isUnit_zero he


section Shell
variable [NeZero (rationalModulus D p)] [MeasurableSpace ℤ_[p]]
    (μ : Measure ℤ_[p])

/-- The integrand restricts the actual multiplicative character to units.
The unramified parameter contributes only at the uniformizer. -/
def harmonicPadicShell (hD : rationalFundamental D) (hp : p ∈ B)
    (μ : Measure O) (a : ℂ) :=
  (a * harmonicPadicChar hD hp (p:K)) ^ rationalExponent D p *
    (Real.sqrt (rationalModulus D p) : ℂ) *
    ∫ y : O, (if IsUnit y then (harmonicPadicChar hD hp (y:K))⁻¹ else 0) *
      ZMod.stdAddChar (-(rationalReduction D p y)) ∂μ

theorem harmonic_padic_shell (a : ℂ) :
    harmonicPadicShell hD hp μ a =
      harmonicInducedShell D (rational_restriction_primitive hD hp).choose μ (rationalExponent D p) a ((harmonicPadicChar hD hp) (p:K)) := by
  unfold harmonicPadicShell harmonicInducedShell
  congr 1
  apply integral_congr_ae
  filter_upwards with y
  congr 1
  rw [(rational_restriction_primitive hD hp).choose_spec.2.1.inv,
    ← harmonic_padic_reduction hD hp]
  split_ifs with h
  · have he := harmonic_padic_sq hD hp (y:K) (PadicInt.coe_ne_zero.mpr h.ne_zero)
    exact inv_eq_of_mul_eq_one_right (by rwa [← sq])
  rfl

variable [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
theorem harmonic_padic_model (a b : ℂ) (hab : a*b = 1) :
    harmonicInducedEpsilon D p
      (harmonicPadicShell hD hp μ a * harmonicPadicShell hD hp μ b) := by
  refine ⟨(rational_restriction_primitive hD hp).choose,μ,rationalExponent D p,a,b,(harmonicPadicChar hD hp) (p:K),0,
    (rational_restriction_primitive hD hp).choose_spec.2.2.2,
    rational_padic_conductor D (rational_restriction_primitive hD hp).choose (rational_restriction_primitive hD hp).choose_spec.1,
    inferInstance,inferInstance,hab,
    harmonic_padic_sq hD hp _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero),1,?_⟩
  rw [harmonic_padic_shell,harmonic_padic_shell,map_one,mul_one]

end Shell


/-- The product on a diagonal positive prime, restricted to places dividing D. -/
def harmonicRamifiedAt (hD : rationalFundamental D) (r p : ℕ) : ℂ :=
  if hp : p ∈ D.natAbs.primeFactors then
    letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    harmonicPadicChar hD hp (r:ℚ_[p])
  else 1

include hp in
theorem harmonic_ramified_at {r : ℕ} (hr : r.Prime) :
    harmonicRamifiedAt hD r p =
    if r = p then (harmonicUniformizer D p:ℂ) else (rationalUnitChar D p r:ℂ) := by
  rw [harmonicRamifiedAt,dif_pos hp]
  split_ifs with e
  · subst r
    exact harmonic_padic_uniformizer hD hp
  exact harmonic_padic_prime hD hp hr e

theorem harmonic_ramified_diagonal {r : ℕ} (hr : r.Prime) :
    (∏ p ∈ B, harmonicRamifiedAt hD r p) =
      if r ∈ B then 1 else (rationalKronecker D r:ℂ) := by
  have ev (p) (h : p ∈ B) : harmonicRamifiedAt hD r p =
      if r = p then (harmonicUniformizer D p:ℂ) else (rationalUnitChar D p r:ℂ) := by
    letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors h⟩
    exact harmonic_ramified_at hD h hr
  rw [prod_congr rfl ev]
  split_ifs with h
  · rw [← mul_prod_erase _ _ h,if_pos rfl]
    have he : (∏ p ∈ (B).erase r, if r = p then (harmonicUniformizer D p:ℂ)
        else (rationalUnitChar D p r:ℂ)) = (harmonicUniformizer D r:ℂ) := by
      rw [harmonicUniformizer,Int.cast_prod]
      exact prod_congr rfl fun p hp => if_neg (mem_erase.mp hp).1.symm
    rw [he,← sq,harmonic_uniformizer_sq D hr]
  rw [rational_kronecker_product hD hr.pos,Int.cast_prod]
  refine prod_congr rfl fun p hp => ?_
  exact if_neg (fun e : r = p => h (e.symm ▸ hp))

theorem harmonic_padic_open (x y : K) (hx : x ≠ 0)
    (hy : ‖y/x-1‖ < min 1 ((p:ℝ)^(-(rationalExponent D p:ℤ)))) :
    harmonicPadicChar hD hp y = harmonicPadicChar hD hp x := by
  obtain ⟨hs,hr⟩ := lt_min_iff.mp hy
  have he : ‖y/x‖ = 1 := by
    have h₁ := padicNormE.nonarchimedean (y/x-1) 1
    rw [sub_add_cancel,norm_one,max_eq_right hs.le] at h₁
    refine le_antisymm h₁ ?_
    have h₂ := padicNormE.nonarchimedean (-(y/x-1)) (y/x)
    rw [neg_sub,sub_add_cancel,norm_one,← norm_neg (1-y/x),neg_sub] at h₂
    exact (le_max_iff.mp h₂).resolve_left (not_le_of_gt hs)
  let u := PadicInt.mkUnits he
  have hd := (PadicInt.norm_le_pow_iff_mem_span_pow (u.val-1) (rationalExponent D p)).mp hr.le
  rw [← PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,map_one,sub_eq_zero] at hd
  have hu := (harmonic_padic_conductor hD hp _).mpr le_rfl u hd
  change harmonicPadicChar hD hp (y/x) = 1 at hu
  calc
    _ = harmonicPadicChar hD hp (y/x*x) := by rw [div_mul_cancel₀ _ hx]
    _ = _ := by rw [map_mul,hu,one_mul]

theorem harmonic_padic_continuous :
    Continuous fun x : Kˣ => harmonicPadicChar hD hp x.val := by
  rw [continuous_iff_continuousAt]
  intro x
  have hc : Continuous fun y : Kˣ => ‖y.val/x.val-1‖ :=
    ((Units.continuous_val.div_const x.val).sub continuous_const).norm
  have ht : ‖x.val/x.val-1‖ < min 1 ((p:ℝ)^(-(rationalExponent D p:ℤ))) := by
    rw [div_self x.ne_zero,sub_self,norm_zero]
    have hh := (Fact.out : p.Prime).pos
    positivity
  apply continuousAt_const.congr
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds ht)] with y hy
  exact (harmonic_padic_open hD hp _ _ x.ne_zero hy).symm

theorem harmonic_padic_unramified_match (v : FinitePlace ℚ)
    (hd : ¬ (harmonicRatNorm v:ℤ) ∣ D) (x : fieldAt v) (hx : ‖x‖ = (harmonicRatNorm v:ℝ)) :
    (∏ r ∈ B, harmonicRamifiedAt hD (harmonicRatNorm v) r) *
      harmonicRatUnram v (harmonic_rat_unit D hD v hd).unit x = 1 := by
  have h : harmonicRatNorm v ∉ B := by
    intro hh
    exact hd (Int.natAbs_dvd_natAbs.mp (by simpa using Nat.dvd_of_mem_primeFactors hh))
  have hu := harmonic_rat_unit D hD v hd
  rw [harmonic_ramified_diagonal hD (harmonic_rat_prime v),if_neg h,
    (harmonic_rat_unram v hu.unit).2.2 x hx]
  change ((hu.unit:ℤ):ℂ) * ((hu.unit:ℤ):ℂ) = 1
  rcases Int.units_eq_one_or hu.unit with e|e <;> rw [e] <;> norm_num

open IsDedekindDomain.HeightOneSpectrum
theorem harmonic_local_generator (v : FinitePlace ℚ) :
    ‖(harmonicRatNorm v : fieldAt v)‖ = (harmonicRatNorm v:ℝ)⁻¹ := by
  let r := harmonicRatNorm v
  have hp := harmonic_rat_prime v
  have he := (harmonic_rat_place _ hp).1
  rw [harmonic_rat_inverse] at he
  have h := v.maximalIdeal.intValuation_singleton
    (show (r:𝓞 ℚ) ≠ 0 by exact_mod_cast hp.ne_zero) he
  have hv : Valued.v (r : fieldAt v) = ttVal (1:ℤ) := by
    rw [← map_natCast (algebraMap (𝓞 ℚ) (fieldAt v)),valuedAdicCompletion_eq_valuation,
      valuation_eq_intValuationDef]
    exact h
  simpa [harmonicRatNorm,Real.rpow_neg_one] using
    (tt_norm_val v (r:fieldAt v) 1).mpr (by simpa using hv)

theorem harmonic_local_other (v : FinitePlace ℚ) (r : ℕ) (hr : r.Prime)
    (hne : harmonicRatNorm v ≠ r) :
    ‖(r : fieldAt v)‖ = 1 := by
  refine le_antisymm ?_ (le_of_not_gt ?_)
  · rw [completion_le,← map_natCast (algebraMap (𝓞 ℚ) (fieldAt v)),
      valuedAdicCompletion_eq_valuation]
    exact v.maximalIdeal.valuation_le_one _
  change ¬ ‖(r:fieldAt v)‖ < 1
  rw [completion_lt,← map_natCast (algebraMap (𝓞 ℚ) (fieldAt v)),
    valuedAdicCompletion_eq_valuation,valuation_lt_one_iff_dvd,harmonic_rat_dvd]
  exact fun h => hne ((Nat.prime_dvd_prime_iff_eq (harmonic_rat_prime v) hr).mp h)

def harmonicAwayAt (hD : rationalFundamental D) (r : ℕ) (v : FinitePlace ℚ) : ℂ :=
  if hd : ¬ (harmonicRatNorm v:ℤ) ∣ D then
    harmonicRatUnram v (harmonic_rat_unit D hD v hd).unit (r:fieldAt v)
  else 1

theorem harmonic_prime_product {r : ℕ} (hr : r.Prime) :
    HasProd (harmonicAwayAt hD r) (∏ p ∈ B, harmonicRamifiedAt hD r p) := by
  have hs : HasProd (harmonicAwayAt hD r) (harmonicAwayAt hD r (harmonicRatPlace r)) := by
    apply hasProd_single
    intro v hv
    have hn : harmonicRatNorm v ≠ r := by
      rintro rfl
      exact hv (harmonic_rat_inverse v).symm
    unfold harmonicAwayAt
    split_ifs with h
    · rfl
    exact (harmonic_rat_unram v _).2.1 _ (harmonic_local_other v r hr hn)
  have hq := (harmonic_rat_place r hr).2
  have hd : D.natAbs ≠ 0 := by
    rcases hD with h | ⟨d,rfl,_,hd⟩
    · exact h.2.ne_zero
    rw [Int.natAbs_mul]
    exact mul_ne_zero (by decide) hd.ne_zero
  have hm : r ∈ B ↔ (harmonicRatNorm (harmonicRatPlace r):ℤ) ∣ D := by
    rw [hq,Nat.mem_primeFactors,Int.natAbs_dvd_natAbs.symm,Int.natAbs_natCast]
    simp [hr,hd]
  rw [harmonic_ramified_diagonal hD hr]
  by_cases h : ¬ (harmonicRatNorm (harmonicRatPlace r):ℤ) ∣ D
  · rw [if_neg (mt hm.mp h)]
    rw [harmonicAwayAt,dif_pos h] at hs
    have hv := harmonic_local_generator (harmonicRatPlace r)
    rw [hq] at hv
    let u := (harmonic_rat_unit D hD (harmonicRatPlace r) h).unit
    have he := (harmonic_rat_unram (harmonicRatPlace r) u).2.2 (r:fieldAt (harmonicRatPlace r))⁻¹
      (by rw [norm_inv,hv,inv_inv,hq])
    rw [map_inv₀,inv_eq_iff_eq_inv] at he
    have hu : ((u:ℤ):ℂ)⁻¹ = (rationalKronecker D r:ℂ) := by
      have e : (u:ℤ) = rationalKronecker D r := by unfold u; rw [IsUnit.unit_spec,hq]
      rw [← e]
      rcases Int.units_eq_one_or u with hh|hh <;> rw [hh] <;> norm_num
    rw [hu] at he
    rwa [he] at hs
  rw [if_pos (hm.mpr (not_not.mp h))]
  rwa [harmonicAwayAt,dif_neg h] at hs

theorem harmonic_positive_product (n : ℕ) (hn : n ≠ 0) :
    HasProd (harmonicAwayAt hD n) (∏ p ∈ B, harmonicRamifiedAt hD n p) := by
  induction n using Nat.recOnMul with
  | h0 => contradiction
  | h1 =>
    have hu : harmonicAwayAt hD 1 = fun _ => 1 := by ext; simp [harmonicAwayAt]
    rw [hu,prod_eq_one (fun p _ => by simp [harmonicRamifiedAt])]
    exact hasProd_one
  | hp p hp => exact harmonic_prime_product hD hp
  | h a b ha hb =>
    have h₁ : harmonicAwayAt hD (a*b) = fun v => harmonicAwayAt hD a v * harmonicAwayAt hD b v := by
      funext v
      unfold harmonicAwayAt
      split_ifs <;> simp
    have h₂ (p : ℕ) : harmonicRamifiedAt hD (a*b) p =
        harmonicRamifiedAt hD a p * harmonicRamifiedAt hD b p := by
      unfold harmonicRamifiedAt
      split_ifs <;> simp
    simp_rw [h₁,h₂,prod_mul_distrib]
    exact (ha (left_ne_zero_of_mul hn)).mul (hb (right_ne_zero_of_mul hn))

theorem harmonic_diagonal_cancel (n : ℕ) (hn : n ≠ 0) :
    (∏ p ∈ B, harmonicRamifiedAt hD n p) * (∏' v, harmonicAwayAt hD n v) = 1 := by
  rw [(harmonic_positive_product hD n hn).tprod_eq,← sq,← prod_pow]
  refine prod_eq_one fun p hp => ?_
  letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  rw [harmonicRamifiedAt,dif_pos hp]
  exact harmonic_padic_sq hD hp _ (by exact_mod_cast hn)

theorem harmonic_padic_minus_one :
    harmonicPadicChar hD hp (-1:K) = (rationalUnitChar D p (-1):ℂ) := by
  haveI : NeZero (rationalModulus D p) := ⟨by
    rw [rational_modulus_pow]
    exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨χ,_,_,he⟩ := rational_unit_realized D (Fact.out : p.Prime)
  have eq : (rational_restriction_primitive hD hp).choose = χ := by
    ext x
    have hv := (rational_restriction_primitive hD hp).choose_spec.2.2.2 x.val.val
    rw [rational_restriction_eq hD hp,← he,Int.cast_natCast,ZMod.natCast_zmod_val] at hv
    exact hv
  have h := harmonic_padic_reduction hD hp (-1:O)
  rw [eq,if_pos (isUnit_one.neg),PadicInt.coe_neg,PadicInt.coe_one,map_neg (rationalReduction D p),map_one (rationalReduction D p)] at h
  rw [← he,Int.cast_neg,Int.cast_one]
  exact h

theorem harmonic_ramified_sign :
    (∏ p : B, (letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩;
                harmonicPadicChar hD p.property (-1))) = (Int.sign D:ℂ) := by
  rw [← (fundamental_root hD 0).1,Int.cast_prod,← prod_coe_sort B (fun p => (rationalUnitChar D p (-1):ℂ))]
  refine prod_congr rfl fun p _ => ?_
  letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  exact harmonic_padic_minus_one hD p.property

/-- Product of the two ramified factors with the monodromy correction
on the usual quotient, with no restriction on the operator. -/
theorem harmonic_padic_root [NeZero (rationalModulus D p)] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] (μ : Measure O) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    (a b : ℂ) (hab : a*b = 1) (M : Module.End ℂ (Fin 2 → ℂ)) :
    let I := (rationalUnitAction D p (rational_restriction_primitive hD hp).choose
      (Fin 2 → ℂ)).invariants
    let Q := I ⧸ (LinearMap.ker M).comap I.subtype
    ∀ Φ : Module.End ℂ Q,
      harmonicPadicShell hD hp μ a * harmonicPadicShell hD hp μ b * LinearMap.det Φ =
        harmonicPadicChar hD hp (-1:K) := by
  intro I Q Φ
  rw [rational_monodromy_det D (rational_restriction_primitive hD hp).choose
    (rational_restriction_primitive hD hp).choose_spec.2.2.1 M Φ,mul_one,
    harmonic_padic_minus_one hD hp]
  exact harmonic_induced_root D hD hp _ (harmonic_padic_model hD hp μ a b hab)

end QuadraticTwists.Hilbert.Hecke
