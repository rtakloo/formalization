import HilbertHarmonicGaussSmooth
import HilbertHarmonicPrimitiveCRT
import HilbertHarmonicLevelCRT

/-! §22, line 5097. CRT coordinates for the Gauss translations. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter
open scoped Classical
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "m" => finitePGLHaar ℚ
local notation "Ω" => traceVolume (finitePGLHaar ℚ) ν
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) ν)
local notation "R" => traceRight (finitePGLHaar ℚ) ν
local notation "Q" => TraceQuotient ℚ
local notation "Λ" => MonoidHom.range (diagonalPGL ℚ)
local notation "G" => TraceGroup ℚ
open Finset IsDedekindDomain.HeightOneSpectrum
variable {D : ℤ} [NeZero D.natAbs]
local notation "B" => D.natAbs.primeFactors
local notation "M" => rationalModulus D
local notation "C₀" => (fun p => ∏ q ∈ erase B p, M q)
set_option quotPrecheck false
local notation "X" => (∀ p : ↥B, ZMod (M p))

theorem harmonic_gauss_coordinates (hD : rationalFundamental D) :
    ∃ e : X ≃ ZMod D.natAbs, ∀ x : X, ∀ p : ↥B,
      ((e x).val : ZMod (M p)) = (C₀ p : ZMod (M p)) * x p := by
  have hm (p : ↥B) : M p * C₀ p = D.natAbs :=
    (mul_prod_erase B M p.property).trans (fundamental_conductor hD)
  letI : ∀ p : ↥B, NeZero (M p) := fun p =>
    ⟨left_ne_zero_of_mul ((hm p).trans_ne (NeZero.ne D.natAbs))⟩
  let f (x : X) : ZMod D.natAbs := ↑(∑ p : ↥B, C₀ p * (x p).val)
  have hf (x : X) (p : ↥B) :
      ((f x).val : ZMod (M p)) = (C₀ p : ZMod (M p)) * x p := by
    have hd : M p ∣ D.natAbs := ⟨_,(hm p).symm⟩
    rw [(ZMod.natCast_eq_natCast_iff _ (∑ q : ↥B, C₀ q * (x q).val) _).mpr
      (((ZMod.natCast_eq_natCast_iff _ _ D.natAbs).mp (ZMod.natCast_zmod_val (f x))).of_dvd hd),
      Nat.cast_sum,sum_eq_single p]
    · rw [Nat.cast_mul,ZMod.natCast_zmod_val]
    · intro q _ hq
      have h : M p ∣ C₀ q :=
        dvd_prod_of_mem M (mem_erase.mpr ⟨fun he => hq (Subtype.ext he.symm),p.property⟩)
      exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_mul_of_dvd_left h _)
    · simp
  have hb : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro x y h
      funext p
      have hc : (C₀ p).Coprime (M p) := by
        apply Nat.Coprime.symm
        apply Nat.Coprime.prod_right
        intro q hq
        rw [rational_modulus_pow,rational_modulus_pow]
        exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors p.property)
          (Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2) (mem_erase.mp hq).1.symm
      apply ((ZMod.isUnit_iff_coprime _ _).mpr hc).mul_left_cancel
      rw [← hf,← hf,h]
    rw [Fintype.card_pi,ZMod.card]
    simp only [ZMod.card]
    rw [prod_coe_sort B M,fundamental_conductor hD]
  exact ⟨Equiv.ofBijective f hb,hf⟩

local notation "P" => FinitePlace ℚ
def harmonicGaussSlots (x : X) : FinitePGL ℚ :=
  ⟨fun w => if h : harmonicRatNorm w ∈ B then
    localClass (axisUnit (-((x ⟨_,h⟩).val : fieldAt w) / M (harmonicRatNorm w)))
    else 1, by
    apply eventually_cofinite.mpr
    apply ((B).image harmonicRatPlace).finite_toSet.subset
    intro w hw
    by_contra hn
    have h : harmonicRatNorm w ∉ B :=
      fun h => hn (mem_image.mpr ⟨_,h,harmonic_rat_inverse w⟩)
    exact hw (by simp only [dif_neg h]; exact (integralPGL (fieldAt w)).one_mem)⟩

theorem harmonic_gauss_level_shift (w : P) (r : ℕ) (k : ℤ) (c : ℕ)
    (hc : ¬ harmonicRatNorm w ∣ c) :
    localClass (axisUnit ((k:fieldAt w)/c)) ∈ kOneImage w r := by
  have hn : ‖(c:fieldAt w)‖ = 1 := by
    refine le_antisymm (harmonic_crt_nat w c) (le_of_not_gt ?_)
    change ¬ ‖(c:fieldAt w)‖ < 1
    rwa [completion_lt,← map_natCast (algebraMap (𝓞 ℚ) (fieldAt w)),
      valuedAdicCompletion_eq_valuation,valuation_lt_one_iff_dvd,harmonic_rat_dvd]
  have hu : ‖(k:fieldAt w)/c‖ ≤ 1 := by
    rw [norm_div,hn,div_one]
    cases k with
    | ofNat a => simpa using harmonic_crt_nat w a
    | negSucc a => simpa only [Int.cast_negSucc,norm_neg,Nat.cast_add,Nat.cast_one] using harmonic_crt_nat w (a+1)
  rw [kOneImage_eq]
  let a : InvertibleAt w := ⟨(axisUnit ((k:fieldAt w)/c)).val,by simp [axisUnit,Matrix.det_fin_two]⟩
  refine ⟨a,?_,?_⟩
  · change levelRep w r a
    simp [levelRep,a,axisUnit,Matrix.det_fin_two,← norm_div,hu]
  exact congrArg localClass (Units.ext rfl)

theorem harmonic_gauss_slots_level (hD : rationalFundamental D) (N : Ideal (𝓞 ℚ))
    (x : X) (j : ℕ) (hj : ∀ p : ↥B, (j : ZMod (M p)) = (C₀ p : ZMod (M p)) * x p) :
    (harmonicGoodRep ((j:ℚ)/D.natAbs) 1 one_ne_zero).1⁻¹ * harmonicGaussSlots x ∈
      KLLevelSet N := by
  intro w
  let p := harmonicRatNorm w
  let b := (j:ℚ)/D.natAbs
  let a : (LocalMat ℚ)ˣ := Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![1,b;0,1] (by simp [Matrix.det_fin_two])
  have h : a = axisUnit b := Units.ext rfl
  change ((localClass (mapUnits₂ (finiteEmbedding w) a))⁻¹)⁻¹ *
    harmonicGaussSlots x w ∈ kOneImage w (localExponent N w)
  rw [inv_inv,h,axisUnit_map]
  unfold b
  rw [map_div₀,map_natCast,map_natCast]
  by_cases hp : harmonicRatNorm w ∈ B
  · let a : ↥B := ⟨p,hp⟩
    have he : M p * C₀ p = D.natAbs := (mul_prod_erase B M hp).trans (fundamental_conductor hD)
    have hc : ¬ p ∣ C₀ p := by
      have h : p.Coprime (C₀ p) := by
        apply Nat.Coprime.prod_right
        intro q hq
        rw [rational_modulus_pow]
        exact ((Nat.coprime_primes (harmonic_rat_prime w)
          (Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2)).mpr (mem_erase.mp hq).1.symm).pow_right _
      exact (harmonic_rat_prime w).coprime_iff_not_dvd.mp h
    have hn : M p ≠ 0 := left_ne_zero_of_mul (he.trans_ne (NeZero.ne D.natAbs))
    letI : NeZero (M p) := ⟨hn⟩
    obtain ⟨k,hk⟩ : (M p : ℤ) ∣ (j:ℤ) - (C₀ p:ℤ) * (x a).val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast]
      rw [ZMod.natCast_zmod_val,sub_eq_zero]
      exact hj a
    have heq : (j:fieldAt w)/D.natAbs + (-((x a).val : fieldAt w) / M p) =
        (k:fieldAt w)/C₀ p := by
      have nz (r : ℕ) (hr : r ≠ 0) : (r:fieldAt w) ≠ 0 := by
        rw [← map_natCast (finiteEmbedding w)]
        exact (map_ne_zero_iff _ (finiteEmbedding w).injective).mpr (by exact_mod_cast hr)
      have h₁ := nz (M p) hn
      have h₂ := nz (C₀ p) (right_ne_zero_of_mul (he.trans_ne (NeZero.ne D.natAbs)))
      have h₃ := congrArg (fun b : ℤ => (b:fieldAt w)) hk
      simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] at h₃
      rw [congrArg (fun r : ℕ => (r:fieldAt w)) he.symm,Nat.cast_mul]
      have alg (j mm c x k : fieldAt w) (hm : mm ≠ 0) (hc : c ≠ 0)
          (eq : j - c*x = mm*k) : j/(mm*c) + (-x/mm) = k/c := by
        field_simp
        linear_combination mm * c * eq
      exact alg _ _ _ _ _ h₁ h₂ h₃
    have hs : harmonicGaussSlots x w = localClass (axisUnit (-((x a).val : fieldAt w) / M p)) := dif_pos hp
    rw [hs,← map_mul,← axisUnit_add]
    rw [heq]
    exact harmonic_gauss_level_shift w _ k _ hc
  · rw [show harmonicGaussSlots x w = 1 from dif_neg hp,mul_one]
    simpa using harmonic_gauss_level_shift w (localExponent N w) j D.natAbs
      (fun h => hp (Nat.mem_primeFactors.mpr ⟨harmonic_rat_prime w,h,NeZero.ne _⟩))

theorem harmonic_gauss_crt [∀ p : ↥B, NeZero (M p)] (hD : rationalFundamental D)
    (f : ∀ p, DirichletCharacter ℂ (M p)) (χ : DirichletCharacter ℂ D.natAbs)
    (hv : ∀ j : ℕ, χ j = ∏ p ∈ B, f p j)
    (N : Ideal (𝓞 ℚ)) (z : H) (lev : ∀ a ∈ KLLevelSet N, R (a,1) z = z) :
    harmonicGaussLpVector ν χ z =
      (∏ p ∈ B, f p (C₀ p)) •
        ∑ x : X, (∏ p : ↥B, f p (x p)) • R (harmonicGaussSlots x,1) z := by
  obtain ⟨e,he⟩ := harmonic_gauss_coordinates hD
  unfold harmonicGaussLpVector
  rw [← Equiv.sum_comp e,Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hχ : χ (e x) = (∏ p ∈ B, f p (C₀ p)) * ∏ p : ↥B, f p (x p) := by
    calc
      χ (e x) = χ ((e x).val : ℕ) := by rw [ZMod.natCast_zmod_val]
      _ = _ := by
        rw [hv,← prod_coe_sort B (fun p => f p (e x).val),
          ← prod_coe_sort B (fun p => f p (C₀ p)),← prod_mul_distrib]
        refine prod_congr rfl fun p _ => ?_
        rw [he x p,map_mul]
  let g := harmonicGoodRep (((e x).val:ℚ)/D.natAbs) 1 one_ne_zero
  have h := lev _ (harmonic_gauss_slots_level hD N x _ (he x))
  have heq : g * (g.1⁻¹ * harmonicGaussSlots x,1) = (harmonicGaussSlots x,1) :=
    Prod.ext (mul_inv_cancel_left _ _) (one_mul _)
  have hg := congrArg (fun a : G => R a z) heq
  dsimp only at hg
  rw [traceRight_mul,h] at hg
  rw [hχ,mul_smul,← hg]

theorem harmonic_gauss_crt_primitive [∀ p : ↥B, NeZero (M p)]
    (hD : rationalFundamental D) (f : ∀ p, DirichletCharacter ℂ (M p))
    (hp : ∀ p ∈ B, (f p).IsPrimitive) (hq : ∀ p ∈ B, (f p).IsQuadratic) :
    ∃ χ : DirichletCharacter ℂ D.natAbs, χ.IsPrimitive ∧ χ.IsQuadratic ∧
      (∀ j : ℕ, χ j = ∏ p ∈ B, f p j) ∧ IsUnit (∏ p ∈ B, f p (C₀ p)) ∧
      ∀ (N : Ideal (𝓞 ℚ)) (z : H), (∀ a ∈ KLLevelSet N, R (a,1) z = z) →
      harmonicGaussLpVector ν χ z =
        (∏ p ∈ B, f p (C₀ p)) •
          ∑ x : X, (∏ p : ↥B, f p (x p)) • R (harmonicGaussSlots x,1) z := by
  have hc : ∀ p ∈ B, ∀ q ∈ B, p ≠ q → (M p).Coprime (M q) := by
    intro p h q k e
    rw [rational_modulus_pow,rational_modulus_pow]
    exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors h)
      (Nat.prime_of_mem_primeFactors k) e
  obtain ⟨χ,h₁,h₂,h₃⟩ := harmonic_crt_product B M (fundamental_conductor hD) hc f hp hq
  refine ⟨χ,h₁,h₂,h₃,?_,harmonic_gauss_crt ν hD f χ h₃⟩
  rw [isUnit_iff_ne_zero]
  apply Finset.prod_ne_zero_iff.mpr
  intro p h
  have he : (C₀ p).Coprime (M p) := Nat.Coprime.symm (Nat.Coprime.prod_right
    fun q k => hc p h q (mem_erase.mp k).2 (mem_erase.mp k).1.symm)
  exact (((ZMod.isUnit_iff_coprime _ _).mpr he).map (f p)).ne_zero

end QuadraticTwists.Hilbert.Hecke
