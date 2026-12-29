import HilbertHarmonicFiniteGauss
import QuadraticTwists.Primitive

/-! §22, lines 5100–5107. Normalize the finite Gauss translate by its
own first positive Fourier coefficient and compare upper components. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Complex Function.Periodic Filter
local notation "I∞" => comap Complex.im atTop
set_option maxHeartbeats 1400000
variable {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d}
  {n : ℕ} {φ : TraceQuotient ℚ → ℂ}
local notation "f" => harmonicUpperAxis n φ
local notation "g" => harmonicUpperAxis n (harmonicFiniteGauss χ φ)
local notation "τ" => gaussSum χ ZMod.stdAddChar

theorem harmonic_gauss_coeff (hp : χ.IsPrimitive) (hq : χ.IsQuadratic)
    (per : Function.Periodic f 1) (hol : DifferentiableOn ℂ f {z | 0 < z.im})
    (hc : ZeroAtFilter I∞ f)
    (pg : Function.Periodic g 1) (hg : DifferentiableOn ℂ g {z | 0 < z.im})
    (cg : ZeroAtFilter I∞ g) (m : ℕ) (hm : 0 < m) :
    harmonicAxisPositive g m = χ m * (τ * harmonicAxisPositive f m) := by
  let b := fun i : ℕ => harmonicTaylor g i - χ i * (τ * harmonicTaylor f i)
  have hb : b = 0 := by
    apply harmonic_translate_unique
    · simp [b,harmonicTaylor,cuspFunction_zero_of_zero_at_inf one_pos hc,
        cuspFunction_zero_of_zero_at_inf one_pos cg]
    intro z hz
    have h := harmonic_finite_gauss_series χ n φ hp per hol hc z hz
    rw [hq.inv] at h
    have ht := (harmonic_taylor_expansion g pg hg cg z hz).sub h
    rw [sub_self] at ht
    simpa only [b,sub_mul] using ht
  have ha := sub_eq_zero.mp (show b m = 0 from congrFun hb m)
  simpa only [harmonic_taylor_positive _ hm] using ha

theorem harmonic_gauss_normalize (hp : χ.IsPrimitive) (hq : χ.IsQuadratic)
    (per : Function.Periodic f 1) (hol : DifferentiableOn ℂ f {z | 0 < z.im})
    (hc : ZeroAtFilter I∞ f)
    (pg : Function.Periodic g 1) (hg : DifferentiableOn ℂ g {z | 0 < z.im})
    (cg : ZeroAtFilter I∞ g) (hf : harmonicAxisPositive f 1 ≠ 0) :
    harmonicAxisPositive g 1 = τ * harmonicAxisPositive f 1 ∧
    harmonicAxisPositive g 1 ≠ 0 ∧
    ∀ m : ℕ, 0 < m → harmonicAxisPositive g m / harmonicAxisPositive g 1 =
      χ m * (harmonicAxisPositive f m / harmonicAxisPositive f 1) := by
  have ht : τ ≠ 0 := by
    intro h
    have ha := QuadraticTwists.Arithmetic.Gauss.absolute χ hp hq.sq_eq_one
    rw [h,norm_zero] at ha
    exact (Real.sqrt_pos.mpr (show 0 < (d:ℝ) by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))).ne' ha.symm
  have e := harmonic_gauss_coeff hp hq per hol hc pg hg cg
  have h1 : harmonicAxisPositive g 1 = τ * harmonicAxisPositive f 1 := by
    simpa using e 1 one_pos
  refine ⟨h1,h1.symm ▸ mul_ne_zero ht hf,?_⟩
  intro m hm
  rw [e m hm,h1]
  field_simp; ring

/-- Compare to an independently specified component by its local laws.
The functional equality is restricted to the open upper half-plane. -/
theorem harmonic_gauss_compare {ψ : TraceQuotient ℚ → ℂ} {k : ℕ} {eig : ℕ → ℂ}
    (hp : χ.IsPrimitive) (hq : χ.IsQuadratic)
    (per : Function.Periodic f 1) (hol : DifferentiableOn ℂ f {z | 0 < z.im})
    (hc : ZeroAtFilter I∞ f)
    (pg : Function.Periodic g 1) (hg : DifferentiableOn ℂ g {z | 0 < z.im})
    (cg : ZeroAtFilter I∞ g) (hf : harmonicAxisPositive f 1 ≠ 0)
    (pa : Function.Periodic (harmonicUpperAxis n ψ) 1)
    (ha : DifferentiableOn ℂ (harmonicUpperAxis n ψ) {z | 0 < z.im})
    (ca : ZeroAtFilter I∞ (harmonicUpperAxis n ψ))
    (hn : harmonicAxisPositive (harmonicUpperAxis n ψ) 1 ≠ 0)
    (good : ∀ p : ℕ, p.Prime → ¬ p ∣ d →
      harmonicClassicalT k p (harmonicAxisPositive f) (eig p) ∧
      harmonicTranslateLaw (harmonicUpperAxis n ψ) p ((p:ℂ)^k) (χ p * eig p))
    (bad : ∀ p : ℕ, p.Prime → p ∣ d → harmonicTranslateLaw (harmonicUpperAxis n ψ) p 0 0)
    (z : ℂ) (hz : 0 < z.im) :
    harmonicUpperAxis n ψ z / harmonicAxisPositive (harmonicUpperAxis n ψ) 1 =
      g z / harmonicAxisPositive g 1 := by
  let a := harmonicUpperAxis n ψ
  let A := harmonicAxisPositive a 1 / harmonicAxisPositive f 1
  have he (m : ℕ) (hm : 0 < m) :
      harmonicAxisPositive a m = A * χ m * harmonicAxisPositive f m := by
    refine harmonic_classical_unique (q:=d) (k:=k) (eig:=fun p => χ p * eig p)
      (b:=fun i => A * χ i * harmonicAxisPositive f i) ?_ ?_ ?_ m hm
    · simp [A,hf]
    · intro p h hg'
      obtain ⟨e,t⟩ := good p h hg'
      exact ⟨harmonic_translate_T a pa ha ca p h.pos k _ t,
        harmonic_classical_twist_T hq h hg' e A⟩
    · intro p h hd i hi
      refine ⟨harmonic_translate_U_zero a pa ha ca p h.pos (bad p h hd) i hi,?_⟩
      have zero : χ p = 0 := χ.map_nonunit
        (fun hu => (ZMod.isUnit_prime_iff_not_dvd h).mp hu hd)
      simp [Nat.cast_mul, map_mul, zero]
  obtain ⟨_,_,en⟩ := harmonic_gauss_normalize hp hq per hol hc pg hg cg hf
  have h (m : ℕ) : harmonicTaylor a m / harmonicAxisPositive a 1 =
      harmonicTaylor g m / harmonicAxisPositive g 1 := by
    by_cases hm : m = 0
    · subst m
      simp [a,harmonicTaylor,cuspFunction_zero_of_zero_at_inf one_pos ca,
        cuspFunction_zero_of_zero_at_inf one_pos cg]
    have hpos := Nat.pos_of_ne_zero hm
    rw [harmonic_taylor_positive _ hpos,harmonic_taylor_positive _ hpos,
      he m hpos,en m hpos]
    have hn' : harmonicAxisPositive a 1 ≠ 0 := hn
    unfold A
    field_simp; ring
  apply ((harmonic_taylor_expansion a pa ha ca z hz).div_const
    (harmonicAxisPositive a 1)).unique
  convert (harmonic_taylor_expansion g pg hg cg z hz).div_const
    (harmonicAxisPositive g 1) using 1
  funext m
  rw [mul_div_right_comm,h,mul_div_right_comm]

end QuadraticTwists.Hilbert.Hecke
