import HilbertHarmonicGaussAnalytic

/-! §22, lines 5100–5107 and §30. Recover the function-level T and U
equations from the positive-frequency recurrence. Apply to the finite
Gauss realization without assuming any of the twisted eigenlaws. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Complex Function.Periodic Filter
local notation "I∞" => comap Complex.im atTop
set_option maxHeartbeats 1400000

theorem harmonic_average_series (p : ℕ) (hp : 0 < p) (a : ℕ → ℂ) (f : ℂ → ℂ)
    (hs : ∀ z : ℂ, 0 < z.im → HasSum (fun n => a n * qParam 1 z ^ n) (f z))
    (w : ℂ) (hw : 0 < w.im) :
    HasSum (fun m => a (p*m) * qParam 1 w ^ m)
      ((p:ℂ)⁻¹ * ∑ j ∈ Finset.range p, f ((w+j)/p)) := by
  have hu (j : ℕ) : HasSum
      (fun n : ℕ => (a n * qParam 1 ((j:ℂ)/p)^n) * qParam 1 (w/p)^n)
      (f ((w+j)/p)) := by
    have h : 0 < ((w+j)/p).im := by simp [Complex.div_im]; positivity
    convert hs _ h using 1
    funext n
    have he : qParam 1 ((w+j)/p) = qParam 1 ((j:ℂ)/p)*qParam 1 (w/p) := by
      unfold qParam
      rw [← exp_add]
      congr 1
      ring
    rw [he,mul_pow,mul_assoc]
  let b := fun n => harmonicTranslateAverage p a n * qParam 1 (w/p)^n
  have hb : HasSum b ((p:ℂ)⁻¹ * ∑ j ∈ Finset.range p, f ((w+j)/p)) := by
    convert (hasSum_sum (s:=Finset.range p) (fun j _ => hu j)).mul_left (p:ℂ)⁻¹ using 1
    funext n
    simp only [b,harmonicTranslateAverage,mul_assoc,Finset.sum_mul]
  have hi : Function.Injective (fun n : ℕ => p*n) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hp h
  have hzero : ∀ n ∉ Set.range (fun n : ℕ => p*n), b n = 0 := by
    intro n hn
    have hd : ¬ p ∣ n := fun ⟨m,hm⟩ => hn ⟨m,hm.symm⟩
    simp [b,harmonicTranslateAverage,← Finset.mul_sum,harmonic_translate_off p hp n hd]
  have he : qParam 1 (w/p)^p = qParam 1 w := by
    unfold qParam
    rw [← exp_nat_mul]
    congr 1
    have hn : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp
  convert (hi.hasSum_iff hzero).mpr hb using 1
  funext m
  simp only [Function.comp_apply,b,harmonic_translate_multiple p hp,pow_mul,he]

theorem harmonic_recover_translate (f : ℂ → ℂ)
    (per : Function.Periodic f 1) (hol : DifferentiableOn ℂ f {z | 0 < z.im})
    (hc : ZeroAtFilter I∞ f) (p : ℕ) (hp : 0 < p) (d e : ℂ)
    (recurrence : ∀ m : ℕ, 0 < m →
      harmonicAxisPositive f (p*m) + d*(if p ∣ m then harmonicAxisPositive f (m/p) else 0) =
      e * harmonicAxisPositive f m) :
    harmonicTranslateLaw f p d e := by
  intro w hw
  have hs := harmonic_taylor_expansion f per hol hc
  have h : 0 < ((p:ℂ)*w).im := by simp; positivity
  have ha := harmonic_average_series p hp _ f hs w hw
  have hd := harmonic_dilate_sum p hp _ w _ (hs _ h)
  apply (ha.add (hd.mul_left d)).unique
  convert (hs w hw).mul_left e using 1
  funext m
  simp only [harmonicInsertDegrees,← mul_assoc,← add_mul]
  by_cases hm : m = 0
  · simp [hm,harmonicTaylor,cuspFunction_zero_of_zero_at_inf one_pos hc]
  have pos := Nat.pos_of_ne_zero hm
  rw [harmonic_taylor_positive f (Nat.mul_pos hp pos),harmonic_taylor_positive f pos]
  have hr := recurrence m pos
  by_cases hdiv : p ∣ m
  · rw [if_pos hdiv,harmonic_taylor_positive f (Nat.div_pos (Nat.le_of_dvd pos hdiv) hp)]
    rw [if_pos hdiv] at hr
    rw [hr]
  · rw [if_neg hdiv]
    rw [if_neg hdiv] at hr
    rw [hr]

variable {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d}
  {n : ℕ} {φ : TraceQuotient ℚ → ℂ}
local notation "f₀" => harmonicUpperAxis n φ
local notation "g₀" => harmonicUpperAxis n (harmonicFiniteGauss χ φ)
local notation "τ" => gaussSum χ ZMod.stdAddChar

theorem harmonic_gauss_mixed_laws (hχ : χ.IsPrimitive) (hq : χ.IsQuadratic)
    (per : Function.Periodic f₀ 1) (hol : DifferentiableOn ℂ f₀ {z | 0 < z.im})
    (hc : ZeroAtFilter I∞ f₀) (k : ℕ) (eig : ℕ → ℂ)
    (orig : ∀ p : ℕ, p.Prime → ¬ p ∣ d →
      harmonicClassicalT k p (harmonicAxisPositive f₀) (eig p) ∨
      ∀ m : ℕ, 0 < m → harmonicAxisPositive f₀ (p*m) = eig p * harmonicAxisPositive f₀ m) :
    (∀ p : ℕ, p.Prime → ¬ p ∣ d →
      (harmonicClassicalT k p (harmonicAxisPositive f₀) (eig p) ∧
       harmonicTranslateLaw g₀ p ((p:ℂ)^k) (χ p * eig p)) ∨
      ((∀ m : ℕ, 0 < m → harmonicAxisPositive f₀ (p*m) = eig p * harmonicAxisPositive f₀ m) ∧
       harmonicTranslateLaw g₀ p 0 (χ p * eig p))) ∧
    (∀ p : ℕ, p.Prime → p ∣ d → harmonicTranslateLaw g₀ p 0 0) := by
  obtain ⟨pg,hg,cg⟩ := harmonic_gauss_analytic χ n φ per hol hc
  have e (m : ℕ) (hm : 0 < m) :
      harmonicAxisPositive g₀ m = τ * χ m * harmonicAxisPositive f₀ m := by
    rw [harmonic_gauss_coeff hχ hq per hol hc pg hg cg m hm]
    ring
  refine ⟨?_,harmonic_finite_gauss_U χ n φ hχ per hol hc⟩
  intro p hp hd
  rcases orig p hp hd with h|h
  · refine Or.inl ⟨h,harmonic_recover_translate _ pg hg cg p hp.pos _ _ ?_⟩
    intro m hm
    have ht := harmonic_classical_twist_T hq hp hd h τ m hm
    rw [e _ (Nat.mul_pos hp.pos hm), e m hm]
    by_cases hv : p ∣ m
    · rw [if_pos hv,e _ (Nat.div_pos (Nat.le_of_dvd hm hv) hp.pos)]
      rw [if_pos hv] at ht
      exact ht
    · rw [if_neg hv,mul_zero]
      rw [if_neg hv] at ht
      exact ht
  · refine Or.inr ⟨h,harmonic_recover_translate _ pg hg cg p hp.pos _ _ ?_⟩
    intro m hm
    rw [zero_mul,add_zero,e _ (Nat.mul_pos hp.pos hm),e m hm,h m hm,Nat.cast_mul,map_mul]
    ring

end QuadraticTwists.Hilbert.Hecke
