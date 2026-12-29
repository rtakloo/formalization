import HilbertHarmonicGaussPattern
import HilbertHarmonicUpperExt
import HilbertHarmonicGoodPointwise
import HilbertHarmonicSteinbergSlot

/-! §30 lines 7036–7039. Match the two upper components from the
spherical integral equations and the raw sums at the bad primes. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Finset
open scoped Classical
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  finitePGLHaar_isHaar
local notation "P" => FinitePlace ℚ
local notation "G" => TraceGroup ℚ
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL ℚ))

variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "Q" => TraceQuotient ℚ

variable {τ : ∀ v : P, fieldAt v → ℂ} {d : P → ℕ}
    (M : ∀ v, TracePlace v (τ v) (d v)) (J : ∀ v, MixedFamily v (M v))
    (σ : ∀ v, (M v).D.Ω) (E : Finset P)
local notation "u₀" => (fun v : E => harmonicAxisNew M J σ v)
variable (Φ : TraceQuotient ℚ → MultilinearMap ℂ (fun v : E => (M v).D.X (σ v)) ℂ)

variable (Nlev : ℕ) (D : ℤ) (hN : Squarefree Nlev) (hD : rationalFundamental D)
local notation "S" => patternPrimes Nlev D
local notation "B₀" => D.natAbs.primeFactors
local notation "W" => harmonicRatPlace

variable (η : ℕ → ℤˣ)
    (ram : ∀ p (hp : p ∈ D.natAbs.primeFactors),
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      harmonicAxisW M J σ (W p) =
        harmonicPadicChar hD hp (-1) • harmonicAxisNew M J σ (W p))
    (stein : ∀ p ∈ patternPrimes Nlev D, ∃ a : (M (W p)).D.Ω,
      ((J (W p)).label a).1 = Nat.factorization Nlev (harmonicRatNorm (W p)) ∧
      (labelSign ((J (W p)).label a).2 : ℂ) = ((η p:ℤ):ℂ) ∧
      ∃ (u : ℤˣ), (u:ℤ) = rationalKronecker D p ∧
      ∃ U : (M (W p)).D.X a ≃ₗᵢ[ℂ] (M (W p)).D.X (σ (W p)),
        ∀ m y, (M (W p)).D.ρ (σ (W p)) ((M (W p)).H.e (projAt (W p) m)) (U y) =
          harmonicRatUnram (W p) u m.val.det •
            U ((M (W p)).D.ρ a ((M (W p)).H.e (projAt (W p) m)) y))

include hN ram stein in
theorem harmonic_gauss_raw_pattern [NeZero D.natAbs]
    (outside : ∀ g : G, ∀ y ∈ omittedUnits E, Φ (q (g*(y,1))) u₀ = Φ (q g) u₀)
    (act : ∀ (g : G) (v : E) (m : InvertibleAt v.val),
      Φ (q (g * harmonicInsert v.val m)) u₀ =
      Φ (q g) (Function.update (β := fun v : E => (M v).D.X (σ v)) u₀ v
        ((M v).D.ρ (σ v) ((M v).H.e (projAt v.val m))
        (harmonicAxisNew M J σ v))))
    (n : ℕ)
    (unram : ∀ v ∉ E, ((J v).label (σ v)).1 = 0)
    (N : Ideal (𝓞 ℚ)) (hn : N ≠ 0)
    (v : KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) N)
    (hc : Continuous (fun y => Φ y u₀))
    (rep : ⇑v.val =ᵐ[traceVolume (finitePGLHaar ℚ) ν] fun y => Φ y u₀)
    (A : Ideal (𝓞 ℚ)) (hA : A ≠ 0)
    (u : KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) A) (hu : u ≠ 0)
    (φ : Q → ℂ) (cont : Continuous φ)
    (repr₀ : ⇑u.val =ᵐ[traceVolume (finitePGLHaar ℚ) ν] φ)
    (hv : v ≠ 0) (l : ℕ → ℂ)
    (good : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev →
      localExponent A (W p) = 0 ∧
      harmonicDegreeOne (W p) ν u.val = ((Real.sqrt p:ℂ)*l p) • u.val ∧
      (¬ p ∣ D.natAbs → localExponent N (W p) = 0 ∧
        harmonicDegreeOne (W p) ν v.val =
          ((Real.sqrt p:ℂ)*((rationalKronecker D p:ℂ)*l p)) • v.val))
    (origU : ∀ p : ℕ, ∀ hp : p.Prime, p ∣ Nlev → ∀ x : Q,
      (∑ j ∈ Finset.range p, φ (quotientRight (diagonalPGL ℚ).range
        (harmonicGoodRep j p (by exact_mod_cast hp.ne_zero)) x)) = -((η p:ℤ):ℂ) * φ x)
    (zeroU : ∀ p : ℕ, ∀ hp : p.Prime, p ∣ D.natAbs → ∀ x : Q,
      (∑ j ∈ Finset.range p, Φ (quotientRight (diagonalPGL ℚ).range
        (harmonicGoodRep j p (by exact_mod_cast hp.ne_zero)) x) u₀) = 0)
    (resid : ∀ p ∈ S, W p ∈ E)
    (sub : (B₀).image W ⊆ E)
    (away : ∀ v ∉ harmonicRatSupport Nlev D, ((fun w => (J w).label (σ w)) v).1 = 0)
    (ε : ℤˣ) (he : (ε:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p))
    (neg : patternRoot ε n * (∏ p : S, η p.val) = -1) :
    let a := harmonicAxisPositive (harmonicUpperAxis n φ)
    let term := fun (s : ℂ) (i : ℕ) =>
      (rationalKronecker D (i+1):ℂ) * (a (i+1) / a 1) / (↑((i:ℝ)+1):ℂ)^s
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ s : ℂ, (n:ℝ)+3 < s.re →
        Summable (fun i => ‖term s i‖) ∧ HasSum (term s) (L s)) ∧
      L (n+1:ℕ) = 0 ∧
      ∀ L' : ℂ → ℂ, Differentiable ℂ L' → ∀ B : ℝ,
        (∀ x : ℝ, B < x → HasSum (term x) (L' x)) → L' = L := by

  let k := 2*(n+1)-1
  let eig := fun p : ℕ => if p ∣ Nlev then (p:ℂ)^n * (-((η p:ℤ):ℂ))
    else (p:ℂ)^n * (Real.sqrt p:ℂ) * l p
  let χ := (harmonic_primitive_kronecker hD).choose
  obtain ⟨hp,hq,kr,_⟩ := (harmonic_primitive_kronecker hD).choose_spec
  let f := harmonicUpperAxis n φ
  let ψ := fun y => Φ y u₀
  let g := harmonicUpperAxis n (harmonicFiniteGauss χ φ)
  let t := harmonicUpperAxis n ψ
  have U (p : ℕ) (pr : p.Prime) (r : Q → ℂ) (a : ℂ)
      (hs : ∀ x : Q, (∑ j ∈ Finset.range p, r (quotientRight (diagonalPGL ℚ).range
        (harmonicGoodRep j p (by exact_mod_cast pr.ne_zero)) x)) = a * r x) :
      harmonicTranslateLaw (harmonicUpperAxis n r) p 0 ((p:ℂ)^n * a) := by
    have hne : (Real.sqrt p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (by exact_mod_cast pr.pos)).ne'
    have e := harmonic_level_U_translate n p pr.pos r (a / (Real.sqrt p:ℂ))
      (by intro x; rw [hs,mul_div_cancel₀ _ hne])
    rwa [mul_assoc,mul_div_cancel₀ _ hne] at e
  have hk : k = 2*n+1 := by unfold k; omega
  have orig (p : ℕ) (pr : p.Prime) :
      harmonicTranslateLaw f p ((p:ℂ)^k) (eig p) ∨ harmonicTranslateLaw f p 0 (eig p) := by
    unfold eig
    split_ifs with h
    · exact Or.inr (U p pr φ _ (origU p pr h))
    obtain ⟨lev,e,_⟩ := good p pr h
    rw [hk]
    exact Or.inl (harmonic_good_pointwise ν (W p) A n u φ cont repr₀ lev p pr
      (harmonic_rat_place p pr).2 _ e)
  refine harmonic_gauss_pattern ν M J σ E Φ Nlev D hN hD η ram stein outside act n unram N hn
    v hc rep A hA u hu φ cont repr₀ eig orig ?_ sub away ε he neg
  have hf : harmonicAxisPositive f 1 ≠ 0 := by
    apply harmonic_level_first ν n A hA u hu φ cont repr₀
    intro p h
    rcases orig p h with e|e <;> exact ⟨_,_,e⟩
  let w : harmonicFiniteSmooth ν (fun _ => 2*n+1) :=
    ⟨u.val,harmonic_level_incl ν (fun _ => 2*n+1) A hA u.property⟩
  have heq : ⇑(harmonicRealization ν (fun _ => 2*n+1) w) = φ :=
    Measure.eq_of_ae_eq ((harmonic_realization_ae ν (fun _ => 2*n+1) w).symm.trans repr₀)
      (harmonicRealization ν (fun _ => 2*n+1) w).continuous cont
  have per := harmonic_axis_period n _ A
    ((harmonic_realization_level ν (fun _ => 2*n+1) A w).mp u.property)
  have hol := harmonic_upper_hol n _ (harmonic_realization_point ν (fun _ => 2*n+1) w)
  have hz := harmonic_strip_zero _ per (harmonic_upper_strip ν n w)
  rw [heq] at per hol hz

  have recs (p : ℕ) (pr : p.Prime) (_ : ¬ p ∣ D.natAbs) :
      harmonicClassicalT k p (harmonicAxisPositive f) (eig p) ∨
      ∀ m : ℕ, 0 < m → harmonicAxisPositive f (p*m) = eig p * harmonicAxisPositive f m := by
    rcases orig p pr with h|h
    · exact Or.inl (harmonic_translate_T f per hol hz p pr.pos k _ h)
    right
    intro m hm
    simpa only [zero_mul,add_zero] using harmonic_translate_equation f per hol hz p pr.pos _ _ h m hm
  obtain ⟨pair,zero⟩ := harmonic_gauss_mixed_laws hp hq per hol hz k eig recs
  have law (p : ℕ) (pr : p.Prime) : ∃ b e : ℂ,
      harmonicTranslateLaw t p b e ∧ harmonicTranslateLaw g p b e := by
    by_cases hd : p ∣ D.natAbs
    · have h := U p pr ψ 0 (by intro x; rw [zero_mul]; exact zeroU p pr hd x)
      rw [mul_zero] at h
      exact ⟨_,_,h,zero p pr hd⟩
    have clash (ht : harmonicClassicalT k p (harmonicAxisPositive f) (eig p))
        (hu' : ∀ m : ℕ, 0 < m → harmonicAxisPositive f (p*m) = eig p * harmonicAxisPositive f m) :
        False := by
      have e := ht p pr.pos
      rw [hu' p pr.pos,if_pos (dvd_refl p),Nat.div_self pr.pos] at e
      exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast pr.ne_zero)) hf
        (add_left_cancel (e.trans (add_zero _).symm))
    have hw := (harmonic_rat_place p pr).2
    by_cases h : p ∣ Nlev
    · have hS : p ∈ S := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,h,hN.ne_zero⟩,
        fun e => hd (by simpa using Int.natAbs_dvd_natAbs.mpr e)⟩
      have orig' := U p pr φ _ (origU p pr h)
      have r (m : ℕ) (hm : 0 < m) :
          harmonicAxisPositive f (p*m) = eig p * harmonicAxisPositive f m := by
        simpa only [zero_mul,add_zero,eig,if_pos h] using
          harmonic_translate_equation f per hol hz p pr.pos _ _ orig' m hm
      rcases pair p pr hd with ⟨ht,_⟩|⟨_,hg⟩
      · exact (clash ht r).elim
      refine ⟨_,_,?_,hg⟩
      obtain ⟨a,lev,sign,u',eu,B,inter⟩ := stein p hS
      obtain ⟨sq,unit,norm⟩ := harmonic_rat_unram (W p) u'
      have val : harmonicRatUnram (W p) u' (J (W p)).family.a = χ p := by
        unfold χ
        rw [kr p pr.pos,← eu]
        apply norm
        rw [← (J (W p)).family.common a]
        exact ((J (W p)).family.fricke a).norm
      have hs := harmonic_steinberg_slot_twisted_U ν M J σ E Φ act n N hn v hc rep
        ⟨W p,resid p hS⟩ p pr hw a (lev.trans (harmonic_rat_level Nlev D hN p hS))
        _ sq unit B inter
      change harmonicTranslateLaw t p 0 (χ p * eig p)
      rw [show χ p * eig p = (p:ℂ)^n * (χ p * (-((η p:ℤ):ℂ))) by simp only [eig,if_pos h];ring]
      apply U p pr ψ
      intro x
      rw [← val,← sign]
      exact hs x
    obtain ⟨lev,e,away'⟩ := good p pr h
    obtain ⟨lev',e'⟩ := away' hd
    have hT : harmonicTranslateLaw f p ((p:ℂ)^k) (eig p) := by
      simp only [eig,if_neg h,hk]
      exact harmonic_good_pointwise ν (W p) A n u φ cont repr₀ lev p pr hw _ e
    rcases pair p pr hd with ⟨_,hg⟩|⟨r,_⟩
    · refine ⟨_,_,?_,hg⟩
      change harmonicTranslateLaw t p ((p:ℂ)^k) (χ p * eig p)
      rw [hk,show χ p * eig p = (p:ℂ)^n * (Real.sqrt p:ℂ) *
        ((rationalKronecker D p:ℂ) * l p) by unfold χ; rw [kr p pr.pos];simp only [eig,if_neg h];ring]
      exact harmonic_good_pointwise ν (W p) N n v ψ hc rep lev' p pr hw _ e'
    exact (clash (harmonic_translate_T f per hol hz p pr.pos k _ hT) r).elim
  have nt := harmonic_level_first ν n N hn v hv ψ hc rep (by
    intro p pr
    obtain ⟨b,e,lt',_⟩ := law p pr
    exact ⟨b,e,lt'⟩)
  obtain ⟨pg,hg,zg⟩ := harmonic_gauss_analytic χ n φ per hol hz
  have ng := (harmonic_gauss_normalize hp hq per hol hz pg hg zg hf).2.1
  let w' : harmonicFiniteSmooth ν (fun _ => 2*n+1) :=
    ⟨v.val,harmonic_level_incl ν (fun _ => 2*n+1) N hn v.property⟩
  have he' : ⇑(harmonicRealization ν (fun _ => 2*n+1) w') = ψ :=
    Measure.eq_of_ae_eq ((harmonic_realization_ae ν (fun _ => 2*n+1) w').symm.trans rep)
      (harmonicRealization ν (fun _ => 2*n+1) w').continuous hc
  have pp := harmonic_axis_period n _ N
    ((harmonic_realization_level ν (fun _ => 2*n+1) N w').mp v.property)
  have ht := harmonic_upper_hol n _ (harmonic_realization_point ν (fun _ => 2*n+1) w')
  have zt := harmonic_strip_zero _ pp (harmonic_upper_strip ν n w')
  rw [he'] at pp ht zt
  exact ⟨_,div_ne_zero nt ng,harmonic_mixed_proportional pp ht zt pg hg zg law _
    (div_mul_cancel₀ _ ng).symm⟩

end QuadraticTwists.Hilbert.Hecke
