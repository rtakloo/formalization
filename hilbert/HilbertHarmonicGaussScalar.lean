import HilbertHarmonicPrimitiveCRT
import HilbertHarmonicGoodPointwise
import HilbertHarmonicGaussComponent
import HilbertHarmonicAuxiliaryMatch

/-! §30, lines 7031–7035. Transfer the good Hecke eigenvalue from the
modified Gauss vector to the entire spherical space of its summand. -/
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
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL ℚ))
variable {D : ℤ} {d : ℕ}
variable [NeZero d] (χ : DirichletCharacter ℂ d)
variable (w : P)
local notation "J" => (fun g => ((ttFiniteInsert w g,1) : TraceGroup ℚ))

theorem harmonic_gauss_unit_fixed (hd : ¬ harmonicRatNorm w ∣ d)
    (z : H) (fix : z ∈ harmonicUnitSpace w ν) :
    harmonicGaussLpVector ν χ z ∈ harmonicUnitSpace w ν := by
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  let a := harmonicGoodRep ((i.val:ℚ)/d) 1 one_ne_zero
  let b := a * (J (a.1 w))⁻¹
  have away : b.1 w = 1 := by
    change a.1 w * (ttFiniteInsert w (a.1 w) w)⁻¹ = 1
    rw [tt_finsert_same,mul_inv_cancel]
  have hfix : R (J (a.1 w)) z = z := fix _ (harmonic_gauss_unit w hd i.val)
  have he : R b z = R a z := by
    have e := congrArg (fun g : G => R g z) (show b * J (a.1 w) = a from inv_mul_cancel_right _ _)
    dsimp only at e
    rw [traceRight_mul,hfix] at e
    exact e
  change R a z ∈ harmonicUnitSpace w ν
  rw [← he]
  intro k hk
  change R (J k) (R b z) = _
  rw [← traceRight_mul,← harmonic_level_external w b away k,traceRight_mul,fix k hk]

theorem harmonic_gauss_summand (Ξ : G →* ℂ) (U : H ≃ₗᵢ[ℂ] H)
    (tr : ∀ g z, R g (U z) = Ξ g • U (R g z))
    (T : Submodule ℂ H) (red : harmonicReducing ν T)
    (z : H) (hz : U z ∈ T) : U (harmonicGaussLpVector ν χ z) ∈ T := by
  unfold harmonicGaussLpVector
  rw [map_sum]
  apply T.sum_mem
  intro i _
  rw [map_smul]
  apply T.smul_mem
  let a := harmonicGoodRep ((i.val:ℚ)/d) 1 one_ne_zero
  have h := T.smul_mem (Ξ a⁻¹) (red.2 a _ hz)
  rw [tr,smul_smul,← map_mul,inv_mul_cancel,map_one,one_smul] at h
  exact h

theorem harmonic_gauss_twisted_fixed (hD : rationalFundamental D) (hd : d = D.natAbs)
    (Ξ : G →* ℂ) (U : H ≃ₗᵢ[ℂ] H)
    (tr : ∀ g z, R g (U z) = Ξ g • U (R g z))
    (hw : ¬ (harmonicRatNorm w:ℤ) ∣ D)
    (ins : ∀ b : InvertibleAt w, Ξ (harmonicInsert w b) =
      harmonicRatUnram w (harmonic_rat_unit D hD w hw).unit b.val.det)
    (z : H) (fix : z ∈ harmonicUnitSpace w ν) :
    U (harmonicGaussLpVector ν χ z) ∈ harmonicUnitSpace w ν := by
  have h : ¬ harmonicRatNorm w ∣ d := by
    rw [hd]
    intro e
    exact hw (Int.natAbs_dvd_natAbs.mp (by simpa using e))
  have hg := harmonic_gauss_unit_fixed ν χ w h z fix
  intro k hk
  rw [← kOneImage_zero,kOneImage_eq] at hk
  obtain ⟨b,hb,rfl⟩ := hk
  change levelRep w 0 b at hb
  have hu : pglAtHomeo w (projAt w b) ∈ unitAt w := by
    rw [← kOneImage_zero,kOneImage_eq]
    exact ⟨b,hb,rfl⟩
  change R (harmonicInsert w b) (U _) = _
  rw [tr,ins,(harmonic_rat_unram w _).2.1 _ hb.1,one_smul]
  exact congrArg U (hg _ hu)

theorem harmonic_gauss_level_fixed (n : ℕ) (A : Ideal (𝓞 ℚ))
    (u : KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) A)
    (away : localExponent A w = 0) : u.val ∈ harmonicUnitSpace w ν := by
  intro k hk
  apply u.property.2
  intro j
  by_cases h : j = w
  · subst j
    rwa [tt_finsert_same,away,kOneImage_zero]
  rw [tt_finsert_other _ _ h]
  exact harmonic_kl_one A j

local notation "L₀" => TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 ℚ)) w)

/-- The auxiliary level and its tempered bound are needed only in the
twisted summand. Its test vector need not be the Gauss vector. -/
theorem harmonic_gauss_scalar (hD : rationalFundamental D) (hd : d = D.natAbs)
    (hp : χ.IsPrimitive) (hq : χ.IsQuadratic)
    (Ξ : G →* ℂ) (f : Q → ℂ) (U : H ≃ₗᵢ[ℂ] H)
    (hf : Continuous f)
    (hl : ∀ z : ℂ, 0 < z.im → f (q (harmonicRealLift (z-Complex.I))) = 1)
    (hm : ∀ z, ∀ᵐ y ∂Ω, U z y = f y * z y)
    (tr : ∀ g z, R g (U z) = Ξ g • U (R g z))
    (hw : ¬ (harmonicRatNorm w:ℤ) ∣ D)
    (ins : ∀ b : InvertibleAt w, Ξ (harmonicInsert w b) =
      harmonicRatUnram w (harmonic_rat_unit D hD w hw).unit b.val.det)
    (n : ℕ) (A : Ideal (𝓞 ℚ)) (hA : A ≠ 0)
    (u : KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) A) (hu : u ≠ 0)
    (law : let y : harmonicFiniteSmooth ν (fun _ => 2*n+1) :=
      ⟨u.val,harmonic_level_incl ν (fun _ => 2*n+1) A hA u.property⟩
      ∀ p : ℕ, p.Prime → ∃ a b : ℂ, harmonicTranslateLaw
        (harmonicUpperAxis n (harmonicRealization ν (fun _ => 2*n+1) y)) p a b)
    (away : localExponent A w = 0)
    (p : ℕ) (hwp : harmonicRatNorm w = p) (l : ℂ)
    (eig : harmonicDegreeOne w ν u.val = ((Real.sqrt p:ℂ)*l) • u.val)
    (T : Submodule ℂ H) (red : harmonicReducing ν T)
    (irr : ∀ Y, Y ≤ T → Y ≠ ⊥ → harmonicReducing ν Y → Y = T)
    (base : U u.val ∈ T)
    (N : Ideal (𝓞 ℚ)) [FiniteDimensional ℂ (KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) N)]
    (v : KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) N)
    (hv : v ≠ 0) (mem : v.val ∈ T)
    (L : L₀) (M : MixedFamily w L) (coverage : harmonicCircleCoverage w L M)
    (bound : harmonicLevelBound w ν (fun _ => 2*n+1) N T) :
    (∀ t ∈ T, t ∈ harmonicUnitSpace w ν → harmonicDegreeOne w ν t =
      ((Real.sqrt p:ℂ)*((rationalKronecker D p:ℂ)*l)) • t) ∧
    (localExponent N w = 0 → harmonicDegreeOne w ν v.val =
      ((Real.sqrt p:ℂ)*((rationalKronecker D p:ℂ)*l)) • v.val) := by
  let z := U (harmonicGaussLpVector ν χ u.val)
  have nz : z ≠ 0 :=
    (harmonic_gauss_component ν χ f U hf hl hm n A hA u hu hp hq law).2.2.2.2
  have hz : z ∈ T := harmonic_gauss_summand ν χ Ξ U tr T red u.val base
  have fix := harmonic_gauss_level_fixed ν w n A u away
  have sph : z ∈ harmonicUnitSpace w ν :=
    harmonic_gauss_twisted_fixed ν χ w hD hd Ξ U tr hw ins u.val fix
  have he := harmonic_gauss_component_degree ν χ hD hd Ξ U tr w hw ins u.val fix _ eig
  rw [hwp,mul_left_comm] at he
  obtain ⟨_,_,_,_,_,all,unique⟩ := harmonic_auxiliary_scalar w ν (fun _ => 2*n+1) N
    T red irr v.val v.property mem (fun e => hv (Subtype.ext e)) L M coverage bound
    ⟨z,hz,sph,nz⟩
  have eq := (unique _ z hz sph nz he).1
  rw [eq]
  exact ⟨all,fun h => all _ mem (harmonic_gauss_level_fixed ν w n N v h)⟩

local notation "W" => harmonicRatPlace

/-- One multiplier works simultaneously for the good primes. The original
Hecke equations suffice for the nonvanishing needed to compare scalars. -/
theorem harmonic_gauss_good [NeZero D.natAbs] (hD : rationalFundamental D)
    (j : InfinitePlace ℚ) (Nlev n : ℕ)
    (A : Ideal (𝓞 ℚ)) (hA : A ≠ 0)
    (u : KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) A) (hu : u ≠ 0)
    (φ : Q → ℂ) (cont : Continuous φ) (rep : ⇑u.val =ᵐ[Ω] φ)
    (l : ℕ → ℂ)
    (orig : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev → localExponent A (W p) = 0 ∧
      harmonicDegreeOne (W p) ν u.val = ((Real.sqrt p:ℂ)*l p) • u.val)
    (η : ℕ → ℤˣ)
    (origU : ∀ p : ℕ, ∀ hp : p.Prime, p ∣ Nlev → ∀ x : Q,
      (∑ i ∈ Finset.range p, φ (quotientRight Λ
        (harmonicGoodRep i p (by exact_mod_cast hp.ne_zero)) x)) = -((η p:ℤ):ℂ) * φ x)
    (N : Ideal (𝓞 ℚ)) [FiniteDimensional ℂ (KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) N)]
    (away : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev → ¬ p ∣ D.natAbs → localExponent N (W p) = 0)
    (L : ∀ v : P, TracePlace v (mixedTraceChar v) (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (M : ∀ v, MixedFamily v (L v))
    (coverage : ∀ v, harmonicCircleCoverage v (L v) (M v)) :
    ∃ (Ξ : G →* ℂ) (U : H ≃ₗᵢ[ℂ] H), Continuous Ξ ∧ (∀ x, Ξ x ^ 2 = 1) ∧
      (∀ y : (AdeleRing (𝓞 ℚ) ℚ)ˣ, Ξ (mellinRepresentative y) =
        (harmonicIdeleClass hD j (y : mellinClass ℚ)).val) ∧
      (∀ g z, R g (U z) = Ξ g • U (R g z)) ∧
      ∀ T : Submodule ℂ H, harmonicReducing ν T →
      (∀ Y, Y ≤ T → Y ≠ ⊥ → harmonicReducing ν Y → Y = T) → U u.val ∈ T →
      (∀ p : ℕ, p.Prime → ¬ p ∣ Nlev → ¬ p ∣ D.natAbs →
        harmonicLevelBound (W p) ν (fun _ => 2*n+1) N T) →
      ∀ v : KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) N, v ≠ 0 → v.val ∈ T →
      ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev →
      localExponent A (W p) = 0 ∧
      harmonicDegreeOne (W p) ν u.val = ((Real.sqrt p:ℂ)*l p) • u.val ∧
      (¬ p ∣ D.natAbs → localExponent N (W p) = 0 ∧
        harmonicDegreeOne (W p) ν v.val =
          ((Real.sqrt p:ℂ)*((rationalKronecker D p:ℂ)*l p)) • v.val) := by
  obtain ⟨Ξ,f,U,hc,sq,tor,ins,hf,_,hl,_,hm,tr⟩ := harmonic_gauss_multiplier ν hD j
  refine ⟨Ξ,U,hc,sq,tor,tr,?_⟩
  intro T red irr base bound v hv mem p pr hp
  obtain ⟨lev,e⟩ := orig p pr hp
  refine ⟨lev,e,fun hd => ⟨away p pr hp hd,?_⟩⟩
  obtain ⟨ξ,hξ,hq,_,_⟩ := harmonic_primitive_kronecker hD
  have hw : ¬ (harmonicRatNorm (W p):ℤ) ∣ D := by
    rw [(harmonic_rat_place p pr).2]
    exact fun h => hd (by simpa using Int.natAbs_dvd_natAbs.mpr h)
  refine (harmonic_gauss_scalar ν ξ (W p) hD rfl hξ hq Ξ f U hf hl hm tr hw
    (ins _ hw) n A hA u hu ?_ lev p (harmonic_rat_place p pr).2 (l p) e T red irr base
    N v hv mem (L _) (M _) (coverage _) (bound p pr hp hd)).2 (away p pr hp hd)
  intro y
  have he : ⇑(harmonicRealization ν (fun _ => 2*n+1) y) = φ :=
    Measure.eq_of_ae_eq ((harmonic_realization_ae ν (fun _ => 2*n+1) y).symm.trans rep)
      (harmonicRealization ν (fun _ => 2*n+1) y).continuous cont
  rw [he]
  intro r hr
  by_cases h : r ∣ Nlev
  · have hn : (Real.sqrt r:ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hr.pos)).ne'
    exact ⟨_,_,harmonic_level_U_translate n r hr.pos φ (-((η r:ℤ):ℂ) / (Real.sqrt r:ℂ))
      (by intro x; rw [origU r hr h,mul_div_cancel₀ _ hn])⟩
  obtain ⟨h₁,h₂⟩ := orig r hr h
  exact ⟨_,_,harmonic_good_pointwise ν (W r) A n u φ cont rep h₁ r hr
    (harmonic_rat_place r hr).2 _ h₂⟩

end QuadraticTwists.Hilbert.Hecke
