import HilbertHarmonicGaussDegree
import HilbertHarmonicGaussAnalytic
import HilbertHarmonicLevelFirst

/-! §22, line 5097. The determinant multiplier on the upper component.
A positive affine transformation has an affine square root. -/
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
local notation "P" => FinitePlace ℚ
local notation "A" => AdeleRing (𝓞 ℚ) ℚ
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL ℚ))
variable {D : ℤ} {d : ℕ}

theorem harmonic_lift_square (z : ℂ) (hz : 0 < z.im) :
    ∃ g : G, harmonicRealLift (z-Complex.I) = g^2 := by
  let t := Real.sqrt z.im
  let s := (z-Complex.I)/((1+t:ℝ):ℂ)
  have ht : 0 < t := Real.sqrt_pos.mpr hz
  have hp : 0 < 1 + t := by positivity
  have hy : 1+s.im = t := by
    simp only [s,Complex.div_ofReal_im,Complex.sub_im,Complex.I_im]
    field_simp
    nlinarith [show t^2 = z.im from Real.sq_sqrt hz.le]
  have hs : 0 < 1+s.im := hy.symm ▸ ht
  have e : s + ((1+s.im:ℝ):ℂ)*s = z-Complex.I := by
    rw [hy,← one_add_mul]
    simpa only [s,Complex.ofReal_add,Complex.ofReal_one] using
      mul_div_cancel₀ (z-Complex.I) (Complex.ofReal_ne_zero.mpr hp.ne')
  have h := harmonic_affine_product hs hs
  rw [e] at h
  refine ⟨harmonicRealLift s,?_⟩
  rw [pow_two]
  apply Prod.ext
  · exact (one_mul _).symm
  funext j
  change (harmonicAffine (z-Complex.I))⁻¹ = (harmonicAffine s)⁻¹ * (harmonicAffine s)⁻¹
  rw [h,mul_inv_rev]

theorem harmonic_gauss_multiplier (hD : rationalFundamental D) (j : InfinitePlace ℚ) :
    ∃ (Ξ : G →* ℂ) (f : Q → ℂ) (U : H ≃ₗᵢ[ℂ] H),
      Continuous Ξ ∧ (∀ x, Ξ x ^ 2 = 1) ∧
      (∀ y : Aˣ, Ξ (mellinRepresentative y) =
        (harmonicIdeleClass hD j (y : mellinClass ℚ)).val) ∧
      (∀ (w : P) (hd : ¬ (harmonicRatNorm w:ℤ) ∣ D) (b : InvertibleAt w),
        Ξ (harmonicInsert w b) =
          harmonicRatUnram w (harmonic_rat_unit D hD w hd).unit b.val.det) ∧
      Continuous f ∧ (∀ x : G, f (q x) = Ξ x) ∧
      (∀ z : ℂ, 0 < z.im → f (q (harmonicRealLift (z-Complex.I))) = 1) ∧
      Function.Involutive U ∧ (∀ z, ∀ᵐ y ∂Ω, U z y = f y * z y) ∧
      ∀ g z, R g (U z) = Ξ g • U (R g z) := by
  obtain ⟨Ξ,ψ,hc,sq,diag,tor,ins,_,_,he⟩ := harmonic_determinant_character
    (harmonicIdeleClass hD j) (harmonic_idele_class_sq hD j)
    (D.natAbs.primeFactors.image harmonicRatPlace) (harmonicRay D)
    harmonic_ray_support (harmonic_idele_ray hD j)
  obtain ⟨f,U,hf,hl,hU,hm,tr,_⟩ := harmonic_automorphic_twist Λ
    ((finitePGLHaar ℚ).prod (Measure.pi ν)) Ξ hc sq diag
  refine ⟨Ξ,f,U,hc,sq,tor,?_,hf,hl,?_,hU,hm,tr⟩
  · intro w hd b
    let a := Units.mk0 b.val.det b.property
    obtain ⟨y,hy,ha,ho⟩ := adjoint_local_idele w a
    have h := he w y (by simp [hy]) ho
    rw [harmonic_class_unramified hD j y w hd (by simp [hy]) ho,ha] at h
    rw [ins]
    exact h
  intro z hz
  obtain ⟨g,hg⟩ := harmonic_lift_square z hz
  rw [hl,hg,map_pow,sq]

variable [NeZero d] (χ : DirichletCharacter ℂ d)
theorem harmonic_gauss_component (f : Q → ℂ) (U : H ≃ₗᵢ[ℂ] H)
    (hf : Continuous f)
    (hl : ∀ z : ℂ, 0 < z.im → f (q (harmonicRealLift (z-Complex.I))) = 1)
    (hm : ∀ z, ∀ᵐ y ∂Ω, U z y = f y * z y)
    (n : ℕ) (M : Ideal (𝓞 ℚ)) (hM : M ≠ 0)
    (v : KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) M) (hv : v ≠ 0)
    (hp : χ.IsPrimitive) (hq : χ.IsQuadratic) :
    let u : harmonicFiniteSmooth ν (fun _ => 2*n+1) :=
      ⟨v.val,harmonic_level_incl ν (fun _ => 2*n+1) M hM v.property⟩
    let φ := harmonicRealization ν (fun _ => 2*n+1) u
    let g := fun x => f x * harmonicFiniteGauss χ φ x
    let z := U (harmonicGaussLpVector ν χ v.val)
    (∀ p : ℕ, p.Prime → ∃ a b : ℂ, harmonicTranslateLaw (harmonicUpperAxis n φ) p a b) →
      Continuous g ∧ ⇑z =ᵐ[Ω] g ∧
      harmonicUpperAxis n g = harmonicUpperAxis n (harmonicFiniteGauss χ φ) ∧
      harmonicAxisPositive (harmonicUpperAxis n g) 1 ≠ 0 ∧ z ≠ 0 := by
  intro u φ g z law
  have hc : Continuous g := by
    apply hf.mul
    unfold harmonicFiniteGauss
    apply continuous_finset_sum
    intro i _
    exact continuous_const.mul (φ.continuous.comp
      ((quotientRight_joint Λ).comp (continuous_const.prodMk continuous_id)))
  have rep : ⇑v.val =ᵐ[Ω] ⇑φ := harmonic_realization_ae ν (fun _ => 2*n+1) u
  have ha : ⇑z =ᵐ[Ω] g := by
    filter_upwards [hm (harmonicGaussLpVector ν χ v.val),
      harmonic_gauss_vector_ae ν χ v.val φ rep] with x hx hx'
    exact hx.trans (congrArg (f x * ·) hx')
  have he : harmonicUpperAxis n g = harmonicUpperAxis n (harmonicFiniteGauss χ φ) := by
    funext w
    by_cases h : 0 < w.im
    · simp only [harmonicUpperAxis,g,hl w h,one_mul]
    simp [harmonicUpperAxis,Real.sqrt_eq_zero_of_nonpos (le_of_not_gt h)]
  have h1 := harmonic_level_first ν n M hM v hv φ φ.continuous rep law
  have hn : harmonicAxisPositive (harmonicUpperAxis n g) 1 ≠ 0 := by
    rw [he]
    exact (harmonic_gauss_level_normalize χ n ν u M v.property hp hq h1).2.1
  refine ⟨hc,ha,he,hn,?_⟩
  intro hz
  rw [hz] at ha
  have hg : g = fun _ => 0 := Measure.eq_of_ae_eq
    (ha.symm.trans (Lp.coeFn_zero ℂ 2 Ω)) hc continuous_const
  apply hn
  have hz' : harmonicUpperAxis n g = fun _ => 0 := by
    funext w
    simp [harmonicUpperAxis,hg]
  rw [hz']
  have hz₀ : Function.Periodic.cuspFunction 1 (fun _ => (0:ℂ)) = fun _ => 0 := by
    funext x
    by_cases h : x = 0
    · subst x
      exact Function.Periodic.cuspFunction_zero_of_zero_at_inf one_pos
        (show ZeroAtFilter (comap Complex.im atTop) (fun _ => (0:ℂ)) from tendsto_const_nhds)
    exact Function.Periodic.cuspFunction_eq_of_nonzero _ _ h
  simp [harmonicAxisPositive,harmonicQCoefficient,hz₀]


theorem harmonic_gauss_component_degree (hD : rationalFundamental D) (hd : d = D.natAbs)
    (Ξ : G →* ℂ) (U : H ≃ₗᵢ[ℂ] H)
    (tr : ∀ g z, R g (U z) = Ξ g • U (R g z))
    (v : P) (hv : ¬ (harmonicRatNorm v:ℤ) ∣ D)
    (ins : ∀ b : InvertibleAt v, Ξ (harmonicInsert v b) =
      harmonicRatUnram v (harmonic_rat_unit D hD v hv).unit b.val.det)
    (z : H) (fix : z ∈ harmonicUnitSpace v ν)
    (b : ℂ) (eig : harmonicDegreeOne v ν z = b • z) :
    harmonicDegreeOne v ν (U (harmonicGaussLpVector ν χ z)) =
      ((rationalKronecker D (harmonicRatNorm v):ℂ)*b) • U (harmonicGaussLpVector ν χ z) := by
  let u := (harmonic_rat_unit D hD v hv).unit
  let r := harmonicRatNorm v
  have hn : ‖(r:fieldAt v)‖ = (r:ℝ)⁻¹ := harmonic_local_generator v
  obtain ⟨sq,un,ev⟩ := harmonic_rat_unram v u
  have e := ev (r:fieldAt v)⁻¹ (by rw [norm_inv,hn,inv_inv])
  rw [map_inv₀,inv_eq_iff_eq_inv] at e
  have hu : ((u:ℤ):ℂ)⁻¹ = (rationalKronecker D r:ℂ) := by
    rw [← show (u:ℤ) = rationalKronecker D r from IsUnit.unit_spec _]
    rcases Int.units_eq_one_or u with hh|hh <;> rw [hh] <;> norm_num
  have he : ¬ harmonicRatNorm v ∣ d := by
    rw [hd]
    intro h
    exact hv (Int.natAbs_dvd_natAbs.mp (by simpa using h))
  have h := harmonic_good_det_degree ν v (harmonicRatUnram v u) sq un U
    (fun a x => by simpa only [ins,u] using tr (harmonicInsert v a) x) (harmonicGaussLpVector ν χ z)
  rw [h,e,hu,harmonic_gauss_remote ν v χ he z fix b eig,map_smul,smul_smul]

end QuadraticTwists.Hilbert.Hecke
