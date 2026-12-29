import HilbertHarmonicLevelFirst
import HilbertHarmonicGaussHecke

/-! §30, lines 7031–7035. Recover proportionality on the adelic quotient
from simultaneous classical translate laws, allowing nonzero U scalars. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Complex Filter Function.Periodic
open scoped Classical
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
local notation "I∞" => Filter.comap Complex.im Filter.atTop
local notation "Q" => TraceQuotient ℚ
local notation "Λ" => MonoidHom.range (diagonalPGL ℚ)
local notation "q" => leftProjection Λ

theorem harmonic_mixed_proportional {f g : ℂ → ℂ}
    (pf : Function.Periodic f 1) (hf : DifferentiableOn ℂ f {z | 0 < z.im})
    (zf : ZeroAtFilter I∞ f)
    (pg : Function.Periodic g 1) (hg : DifferentiableOn ℂ g {z | 0 < z.im})
    (zg : ZeroAtFilter I∞ g)
    (law : ∀ p : ℕ, p.Prime → ∃ d e : ℂ,
      harmonicTranslateLaw f p d e ∧ harmonicTranslateLaw g p d e)
    (c : ℂ) (first : harmonicAxisPositive f 1 = c * harmonicAxisPositive g 1)
    (z : ℂ) (hz : 0 < z.im) : f z = c * g z := by
  have coeff (m : ℕ) (hm : 0 < m) :
      harmonicAxisPositive f m = c * harmonicAxisPositive g m := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_cases he : m = 1
      · exact he.symm ▸ first
      obtain ⟨p,hp,k,rfl⟩ := Nat.exists_prime_and_dvd he
      have hk : 0 < k := Nat.pos_of_mul_pos_left hm
      have lt : k < p*k := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hk
      obtain ⟨d,e,u,v⟩ := law p hp
      have a := harmonic_translate_equation f pf hf zf p hp.pos d e u k hk
      have b := harmonic_translate_equation g pg hg zg p hp.pos d e v k hk
      rw [ih k lt hk] at a
      by_cases hd : p ∣ k
      · rw [if_pos hd,ih _ (lt_of_le_of_lt (Nat.div_le_self k p) lt)
          (Nat.div_pos (Nat.le_of_dvd hk hd) hp.pos)] at a
        rw [if_pos hd] at b
        linear_combination a - c * b
      rw [if_neg hd] at a b
      linear_combination a - c * b
  have ht (m : ℕ) : harmonicTaylor f m = c * harmonicTaylor g m := by
    by_cases hm : m = 0
    · simp [hm,harmonicTaylor,cuspFunction_zero_of_zero_at_inf one_pos zf,
        cuspFunction_zero_of_zero_at_inf one_pos zg]
    have h := Nat.pos_of_ne_zero hm
    rw [harmonic_taylor_positive f h,harmonic_taylor_positive g h,coeff m h]
  apply (harmonic_taylor_expansion f pf hf zf z hz).unique
  convert (harmonic_taylor_expansion g pg hg zg z hz).mul_left c using 1
  funext m
  rw [ht,mul_assoc]

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  finitePGLHaar_isHaar

theorem harmonic_upper_ext (n : ℕ) (N : Ideal (𝓞 ℚ)) (hn : N ≠ 0)
    (φ ψ : Q → ℂ) (hc : Continuous φ) (hc' : Continuous ψ)
    (rot : ∀ j : InfinitePlace ℚ, ∀ y : Q, ∀ θ : ℝ,
      φ (quotientRight Λ (1,Pi.mulSingle j (realClass (klRotation θ))) y) =
        Complex.exp (θ*Complex.I)^(2*n+1+1) * φ y)
    (arch : harmonicArchPoint (fun _ => 2*n+1) ψ)
    (lev : ∀ a ∈ KLLevelSet N, ∀ y, φ (quotientRight Λ (a,1) y) = φ y)
    (lev' : ∀ a ∈ KLLevelSet N, ∀ y, ψ (quotientRight Λ (a,1) y) = ψ y)
    (c : ℂ) (he : ∀ z : ℂ, 0 < z.im → harmonicUpperAxis n φ z = c * harmonicUpperAxis n ψ z)
    (y : Q) : φ y = c * ψ y := by
  change y ∈ {x : Q | φ x = c * ψ x}
  refine closure_minimal ?_ (isClosed_eq hc (continuous_const.mul hc'))
    (harmonic_component_dense N hn y)
  rintro _ ⟨z,hz,j,θ,a,ha,rfl⟩
  have h := he z hz
  unfold harmonicUpperAxis at h
  rw [mul_left_comm c] at h
  have eq := mul_left_cancel₀ (inv_ne_zero (pow_ne_zero _ (ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr hz).ne'))) h
  change φ _ = c * ψ _
  rw [← quotientRight_project,lev a ha,lev' a ha,← quotientRight_project,
    rot j _ θ,(arch j _).1 θ,eq,mul_left_comm c]

variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
variable {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d}
  {n : ℕ} {φ : Q → ℂ}
local notation "f" => harmonicUpperAxis n φ
local notation "g" => harmonicUpperAxis n (harmonicFiniteGauss χ φ)

/-- Transfer the raw U sums of a nonzero level vector to a modified Gauss
translate. Matching classical laws must include every residual level prime.
Only rotation covariance is needed for the modified vector. -/
theorem harmonic_gauss_quotient_U
    (hp : χ.IsPrimitive) (hq : χ.IsQuadratic)
    (per : Function.Periodic f 1) (hol : DifferentiableOn ℂ f {z | 0 < z.im})
    (hz : ZeroAtFilter I∞ f) (first : harmonicAxisPositive f 1 ≠ 0)
    (N : Ideal (𝓞 ℚ)) (hn : N ≠ 0)
    (v : KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) N) (hv : v ≠ 0)
    (ψ : Q → ℂ) (hc : Continuous ψ)
    (rep : ⇑v.val =ᵐ[traceVolume (finitePGLHaar ℚ) ν] ψ)
    (Φ : Q → ℂ) (hΦ : Continuous Φ)
    (rot : ∀ j : InfinitePlace ℚ, ∀ y : Q, ∀ θ : ℝ,
      Φ (quotientRight Λ (1,Pi.mulSingle j (realClass (klRotation θ))) y) =
        Complex.exp (θ*Complex.I)^(2*n+1+1) * Φ y)
    (lev : ∀ a ∈ KLLevelSet N, ∀ y, Φ (quotientRight Λ (a,1) y) = Φ y)
    (lift : ∀ z : ℂ, 0 < z.im → harmonicUpperAxis n Φ z = g z)
    (law : ∀ p : ℕ, p.Prime → ∃ b e : ℂ,
      harmonicTranslateLaw g p b e ∧ harmonicTranslateLaw (harmonicUpperAxis n ψ) p b e) :
    (∃ c : ℂ, c ≠ 0 ∧ ∀ y, Φ y = c * ψ y) ∧
    ∀ p : ℕ, ∀ h : p.Prime, ¬ p ∣ d → ∀ η : ℤˣ,
      (∀ x : Q, (∑ j ∈ Finset.range p, ψ (quotientRight Λ
        (harmonicGoodRep j p (by exact_mod_cast h.ne_zero)) x)) = χ p * (-(η.val:ℂ)) * ψ x) →
      ∀ x : Q, (∑ j ∈ Finset.range p, Φ (quotientRight Λ
        (harmonicGoodRep j p (by exact_mod_cast h.ne_zero)) x)) = χ p * (-(η.val:ℂ)) * Φ x := by
  let w : harmonicFiniteSmooth ν (fun _ => 2*n+1) :=
    ⟨v.val,harmonic_level_incl ν (fun _ => 2*n+1) N hn v.property⟩
  have he : ⇑(harmonicRealization ν (fun _ => 2*n+1) w) = ψ :=
    Measure.eq_of_ae_eq ((harmonic_realization_ae ν (fun _ => 2*n+1) w).symm.trans rep)
      (harmonicRealization ν (fun _ => 2*n+1) w).continuous hc
  have arch := harmonic_realization_point ν (fun _ => 2*n+1) w
  have level := (harmonic_realization_level ν (fun _ => 2*n+1) N w).mp v.property
  have strip := harmonic_upper_strip ν n w
  rw [he] at arch level strip
  have pp := harmonic_axis_period n ψ N level
  have np := harmonic_level_first ν n N hn v hv ψ hc rep (by
    intro p h
    obtain ⟨b,e,_,l⟩ := law p h
    exact ⟨b,e,l⟩)
  obtain ⟨pg,hg,zg⟩ := harmonic_gauss_analytic χ n φ per hol hz
  have ng := (harmonic_gauss_normalize hp hq per hol hz pg hg zg first).2.1
  let c := harmonicAxisPositive g 1 / harmonicAxisPositive (harmonicUpperAxis n ψ) 1
  have eq : ∀ y, Φ y = c * ψ y := by
    refine harmonic_upper_ext n N hn Φ ψ hΦ hc rot arch lev level c ?_
    intro z hs
    rw [lift z hs]
    exact harmonic_mixed_proportional pg hg zg pp (harmonic_upper_hol n ψ arch)
      (harmonic_strip_zero _ pp strip) law c (div_mul_cancel₀ _ np).symm z hs
  refine ⟨⟨c,div_ne_zero ng np,eq⟩,?_⟩
  intro p h _ η eig x
  simp_rw [eq]
  rw [← Finset.mul_sum,eig,mul_left_comm]

end QuadraticTwists.Hilbert.Hecke
