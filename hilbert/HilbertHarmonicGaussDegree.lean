import HilbertHarmonicGoodTwist
import HilbertHarmonicIdeleCharacter
import HilbertHarmonicFiniteGauss

/-! §22, line 5097. Distinguish the finite Gauss translation from
its modification by the automorphic determinant character. -/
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
variable (w : P)
local notation "K" => fieldAt w
local notation "p" => harmonicRatNorm w
local notation "J" => (fun g => ((ttFiniteInsert w g,1) : TraceGroup ℚ))
open IsDedekindDomain.HeightOneSpectrum
variable {D : ℤ} {d : ℕ}

theorem harmonic_gauss_kronecker (hD : rationalFundamental D) (j : InfinitePlace ℚ) :
    ∃ (f : Q → ℂ) (U : H ≃ₗᵢ[ℂ] H), Continuous f ∧ Function.Involutive U ∧
      (∀ z, ∀ᵐ y ∂Ω, U z y = f y * z y) ∧
      (∀ y : Aˣ, f (leftProjection Λ (mellinRepresentative y)) =
        (harmonicIdeleClass hD j (y : mellinClass ℚ)).val) ∧
      ∀ v : P, ¬ (harmonicRatNorm v:ℤ) ∣ D → ∀ z,
        harmonicDegreeOne v ν (U z) =
        (rationalKronecker D (harmonicRatNorm v):ℂ) • U (harmonicDegreeOne v ν z) := by
  obtain ⟨f,U,ψ,hc,hU,hm,ht,he,tw⟩ := harmonic_good_global ν (harmonicIdeleClass hD j)
    (harmonic_idele_class_sq hD j) (D.natAbs.primeFactors.image harmonicRatPlace)
    (harmonicRay D) harmonic_ray_support (harmonic_idele_ray hD j)
  refine ⟨f,U,hc,hU,hm,ht,?_⟩
  intro v hd z
  have hv : v ∉ D.natAbs.primeFactors.image harmonicRatPlace := by
    rintro h
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
    rw [(harmonic_rat_place r (Nat.prime_of_mem_primeFactors hr)).2] at hd
    exact hd (Int.natAbs_dvd_natAbs.mp (by simpa using Nat.dvd_of_mem_primeFactors hr))
  let r := harmonicRatNorm v
  have hn : ‖(r:fieldAt v)‖ = (r:ℝ)⁻¹ := harmonic_local_generator v
  let a : (fieldAt v)ˣ := Units.mk0 (r:fieldAt v) (norm_ne_zero_iff.mp
    (hn.trans_ne (inv_ne_zero (by exact_mod_cast (harmonic_rat_prime v).ne_zero))))
  obtain ⟨y,hy,ha,ho⟩ := adjoint_local_idele v a
  have h := he v y (by simp [hy]) ho
  rw [harmonic_class_unramified hD j y v hd (by simp [hy]) ho,ha] at h
  let u := (harmonic_rat_unit D hD v hd).unit
  have e := (harmonic_rat_unram v u).2.2 (r:fieldAt v)⁻¹
    (by rw [norm_inv,hn,inv_inv])
  rw [map_inv₀,inv_eq_iff_eq_inv] at e
  have hu : ((u:ℤ):ℂ)⁻¹ = (rationalKronecker D r:ℂ) := by
    rw [← show (u:ℤ) = rationalKronecker D r from IsUnit.unit_spec _]
    rcases Int.units_eq_one_or u with hh|hh <;> rw [hh] <;> norm_num
  rw [tw v hv]
  exact congrArg (fun c : ℂ => c • U (harmonicDegreeOne v ν z)) (h.trans (e.trans hu))

theorem harmonic_gauss_unit (hd : ¬ p ∣ d) (i : ℕ) :
    (harmonicGoodRep ((i:ℚ)/d) 1 one_ne_zero).1 w ∈ unitAt w := by
  have h : ‖(d:K)‖ = 1 := by
    refine le_antisymm ?_ (le_of_not_gt ?_)
    · rw [completion_le,← map_natCast (algebraMap (𝓞 ℚ) K),valuedAdicCompletion_eq_valuation]
      exact w.maximalIdeal.valuation_le_one _
    change ¬ ‖(d:K)‖ < 1
    rwa [completion_lt,← map_natCast (algebraMap (𝓞 ℚ) K),valuedAdicCompletion_eq_valuation,
      valuation_lt_one_iff_dvd,harmonic_rat_dvd]
  have hi : ‖(i:K)‖ ≤ 1 := by
    rw [completion_le,← map_natCast (algebraMap (𝓞 ℚ) K),valuedAdicCompletion_eq_valuation]
    exact w.maximalIdeal.valuation_le_one _
  let a : (LocalMat ℚ)ˣ := Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![1,(i:ℚ)/d;0,1] (by simp [Matrix.det_fin_two])
  change (localClass (mapUnits₂ (finiteEmbedding w) a))⁻¹ ∈ unitAt w
  have e : mapUnits₂ (finiteEmbedding w) a = axisUnit ((i:K)/d) := by
    apply Units.ext
    rw [mapUnits₂_val]
    change (finiteEmbedding w).mapMatrix !![1,(i:ℚ)/d;0,1] = !![1,(i:K)/d;0,1]
    ext b c
    fin_cases b <;> fin_cases c <;> simp [RingHom.mapMatrix_apply]
  rw [e]
  exact (integralPGL K).inv_mem (tt_spherical_unip w _ (by simpa [norm_div,h] using hi))

variable [NeZero d] (χ : DirichletCharacter ℂ d)
local notation "a₀" => (fun i : ZMod d => harmonicGoodRep ((ZMod.val i:ℚ)/d) 1 one_ne_zero)

def harmonicGaussLpVector (z : H) : H := ∑ i : ZMod d, χ i • R (a₀ i) z

theorem harmonic_gauss_vector_ae (z : H) (φ : Q → ℂ) (ha : ⇑z =ᵐ[Ω] φ) :
    ⇑(harmonicGaussLpVector ν χ z) =ᵐ[Ω] harmonicFiniteGauss χ φ := by
  have trans (g : G) : ⇑(R g z) =ᵐ[Ω] fun y => φ (quotientRight Λ g y) := by
    have hp : MeasurePreserving (quotientRight Λ g) Ω Ω :=
      quotientRight_preserving Λ ((finitePGLHaar ℚ).prod (Measure.pi ν)) g
    filter_upwards [traceRight_ae m ν g z,hp.quasiMeasurePreserving.ae ha] with y h h₁
    exact h.trans h₁
  have eq (s : Finset (ZMod d)) :
      ⇑(∑ i ∈ s, χ i • R (a₀ i) z) =ᵐ[Ω]
        fun y => ∑ i ∈ s, χ i * φ (quotientRight Λ (a₀ i) y) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 Ω
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (Lp.coeFn_add _ _).trans
        (((Lp.coeFn_smul (χ i) (R (a₀ i) z)).trans ((trans (a₀ i)).const_smul (χ i))).add ih)
  exact eq Finset.univ

theorem harmonic_gauss_remote (hd : ¬ p ∣ d) (z : H)
    (fix : z ∈ harmonicUnitSpace w ν) (b : ℂ) (eig : harmonicDegreeOne w ν z = b • z) :
    harmonicDegreeOne w ν (harmonicGaussLpVector ν χ z) = b • harmonicGaussLpVector ν χ z := by
  let a := fun i : ZMod d => a₀ i * (J ((a₀ i).1 w))⁻¹
  have away (i : ZMod d) (_ : i ∈ Finset.univ) : (a i).1 w = 1 := by
    change (a₀ i).1 w * (ttFiniteInsert w ((a₀ i).1 w) w)⁻¹ = 1
    rw [tt_finsert_same,mul_inv_cancel]
  have h (i : ZMod d) : R (a i) z = R (a₀ i) z := by
    have hfix : R (J ((a₀ i).1 w)) z = z := fix _ (harmonic_gauss_unit w hd i.val)
    have hx : a i * J ((a₀ i).1 w) = a₀ i := inv_mul_cancel_right _ _
    have e := congrArg (fun g : G => R g z) hx
    dsimp only at e
    rw [traceRight_mul,hfix] at e
    exact e
  have eq : harmonicGaussLpVector ν χ z = ∑ i : ZMod d, χ i • R (a i) z := by
    simp only [harmonicGaussLpVector,h]
  rw [eq]
  exact harmonic_good_remote ν w Finset.univ a away _ _ _ eig

/-- A single twisting multiplier for all unramified primes. The
finite additive modification alone preserves the original eigenvalue. -/
theorem harmonic_gauss_degree (hD : rationalFundamental D) (j : InfinitePlace ℚ)
    (hd : d = D.natAbs) :
    ∃ (f : Q → ℂ) (U : H ≃ₗᵢ[ℂ] H), Continuous f ∧ Function.Involutive U ∧
      (∀ y : Aˣ, f (leftProjection Λ (mellinRepresentative y)) =
        (harmonicIdeleClass hD j (y : mellinClass ℚ)).val) ∧
      (∀ z : H, ∀ φ : Q → ℂ, ⇑z =ᵐ[Ω] φ →
        ⇑(U (harmonicGaussLpVector ν χ z)) =ᵐ[Ω] fun x => f x * harmonicFiniteGauss χ φ x) ∧
      ∀ v : P, ¬ (harmonicRatNorm v:ℤ) ∣ D → ∀ z ∈ harmonicUnitSpace v ν,
        ∀ b : ℂ, harmonicDegreeOne v ν z = b • z →
        harmonicDegreeOne v ν (U (harmonicGaussLpVector ν χ z)) =
          ((rationalKronecker D (harmonicRatNorm v):ℂ)*b) • U (harmonicGaussLpVector ν χ z) := by
  obtain ⟨f,U,hc,hU,hm,ht,tw⟩ := harmonic_gauss_kronecker ν hD j
  refine ⟨f,U,hc,hU,ht,?_,?_⟩
  · intro z φ ha
    filter_upwards [hm (harmonicGaussLpVector ν χ z), harmonic_gauss_vector_ae ν χ z φ ha]
      with x hx hx'
    exact hx.trans (congrArg (f x * ·) hx')
  intro v hv z fix b eig
  have he : ¬ harmonicRatNorm v ∣ d := by
    rw [hd]
    intro e
    exact hv (Int.natAbs_dvd_natAbs.mp (by simpa using e))
  rw [tw v hv,harmonic_gauss_remote ν v χ he z fix b eig,map_smul,smul_smul]

end QuadraticTwists.Hilbert.Hecke
