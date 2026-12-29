import HilbertHarmonicGaussRawPattern
import HilbertHarmonicHighU
import HilbertHarmonicRamifiedAction

/-! §30, lines 7036–7039. Determine both bad-prime sums from the two
tensor realizations and obtain the ramified sign from the untwisted model. -/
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

variable (σ₀ : ∀ v, (M v).D.Ω) (E₀ : Finset P)
local notation "u₁" => (fun v : E₀ => harmonicAxisNew M J σ₀ v)
variable (Ψ : TraceQuotient ℚ → MultilinearMap ℂ (fun v : E₀ => (M v).D.X (σ₀ v)) ℂ)

include hN in
theorem harmonic_local_pattern [NeZero D.natAbs]
    (model : ∀ p (hp : p ∈ D.natAbs.primeFactors),
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      letI : NeZero (rationalModulus D p) :=
        ⟨by rw [rational_modulus_pow]; exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero⟩
      let T := harmonicRamifiedAction (M (W p)) (σ (W p)) hD hp
      harmonicHilbertIrred (M (W p)).D (σ (W p)) ∧
      ∃ z : (M (W p)).D.X (σ (W p)), harmonicIwahoriFixed (p:=p) T z ∧
        ∃ ℓ : (M (W p)).D.X (σ (W p)) →ₗ[ℂ] ℂ,
          ∀ x : ℤ_[p], ℓ (T (harmonicShear D p x) z) = ZMod.stdAddChar (rationalReduction D p x))
    (orig : ∀ p : ℕ, p.Prime → p ∣ Nlev → W p ∈ E₀ ∧
      ((J (W p)).label (σ₀ (W p))).1 = 1 ∧
      (labelSign ((J (W p)).label (σ₀ (W p))).2 : ℂ) = ((η p:ℤ):ℂ))
    (inter : ∀ p ∈ patternPrimes Nlev D,
      ∃ (u : ℤˣ), (u:ℤ) = rationalKronecker D p ∧
      ∃ U : (M (W p)).D.X (σ₀ (W p)) ≃ₗᵢ[ℂ] (M (W p)).D.X (σ (W p)),
        ∀ m y, (M (W p)).D.ρ (σ (W p)) ((M (W p)).H.e (projAt (W p) m)) (U y) =
          harmonicRatUnram (W p) u m.val.det •
            U ((M (W p)).D.ρ (σ₀ (W p)) ((M (W p)).H.e (projAt (W p) m)) y))
    (act₀ : ∀ (g : G) (v : E₀) (m : InvertibleAt v.val),
      Ψ (q (g * harmonicInsert v.val m)) u₁ =
      Ψ (q g) (Function.update (β := fun v : E₀ => (M v).D.X (σ₀ v)) u₁ v
        ((M v).D.ρ (σ₀ v) ((M v).H.e (projAt v.val m))
        (harmonicAxisNew M J σ₀ v))))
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
    (cont : Continuous (fun y => Ψ y u₁))
    (repr₀ : ⇑u.val =ᵐ[traceVolume (finitePGLHaar ℚ) ν] (fun y => Ψ y u₁))
    (hv : v ≠ 0) (l : ℕ → ℂ)
    (good : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev →
      localExponent A (W p) = 0 ∧
      harmonicDegreeOne (W p) ν u.val = ((Real.sqrt p:ℂ)*l p) • u.val ∧
      (¬ p ∣ D.natAbs → localExponent N (W p) = 0 ∧
        harmonicDegreeOne (W p) ν v.val =
          ((Real.sqrt p:ℂ)*((rationalKronecker D p:ℂ)*l p)) • v.val))
    (resid : ∀ p ∈ S, W p ∈ E)
    (sub : (B₀).image W ⊆ E)
    (away : ∀ v ∉ harmonicRatSupport Nlev D, ((fun w => (J w).label (σ w)) v).1 = 0)
    (ε : ℤˣ) (he : (ε:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p))
    (neg : patternRoot ε n * (∏ p : S, η p.val) = -1) :
    let a := harmonicAxisPositive (harmonicUpperAxis n (fun y => Ψ y u₁))
    let term := fun (s : ℂ) (i : ℕ) =>
      (rationalKronecker D (i+1):ℂ) * (a (i+1) / a 1) / (↑((i:ℝ)+1):ℂ)^s
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ s : ℂ, (n:ℝ)+3 < s.re →
        Summable (fun i => ‖term s i‖) ∧ HasSum (term s) (L s)) ∧
      L (n+1:ℕ) = 0 ∧
      ∀ L' : ℂ → ℂ, Differentiable ℂ L' → ∀ B : ℝ,
        (∀ x : ℝ, B < x → HasSum (term x) (L' x)) → L' = L := by
  have localData (p : ℕ) (hp : p ∈ B₀) :
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      2 ≤ ((J (W p)).label (σ (W p))).1 ∧
        harmonicAxisW M J σ (W p) =
          harmonicPadicChar hD hp (-1) • harmonicAxisNew M J σ (W p) := by
    letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    letI : NeZero (rationalModulus D p) :=
      ⟨by rw [rational_modulus_pow]; exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero⟩
    obtain ⟨irr,z,hf,ℓ,hℓ⟩ := model p hp
    obtain ⟨hcnd,sgn⟩ := harmonic_ramified_sign_of_model M J σ hD hp irr z hf ℓ hℓ
    refine ⟨?_,sgn⟩
    rw [hcnd]
    have h : 0 < rationalExponent D p := by unfold rationalExponent; split_ifs <;> decide
    omega
  let w : harmonicFiniteSmooth ν (fun _ => 2*n+1) :=
    ⟨v.val,harmonic_level_incl ν (fun _ => 2*n+1) N hn v.property⟩
  have heq : ⇑(harmonicRealization ν (fun _ => 2*n+1) w) = (fun y => Φ y u₀) :=
    Measure.eq_of_ae_eq ((harmonic_realization_ae ν (fun _ => 2*n+1) w).symm.trans rep)
      (harmonicRealization ν (fun _ => 2*n+1) w).continuous hc
  have level := (harmonic_realization_level ν (fun _ => 2*n+1) N w).mp v.property
  rw [heq] at level
  refine harmonic_gauss_raw_pattern ν M J σ E Φ Nlev D hN hD η
    (fun p hp => (localData p hp).2) ?_ outside act n unram N hn v hc rep A hA u hu
    (fun y => Ψ y u₁) cont repr₀ hv l good ?_ ?_ resid sub away ε he neg
  · intro p hp
    have prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    obtain ⟨_,lvl,sg⟩ := orig p prime (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1)
    exact ⟨σ₀ (W p),lvl.trans (harmonic_rat_level Nlev D hN p hp).symm,sg,inter p hp⟩
  · intro p hp hd x
    obtain ⟨hi,lev,sg⟩ := orig p hp hd
    rw [← sg]
    exact harmonic_steinberg_slot_U ν M J σ₀ E₀ Ψ act₀ n A hA u cont repr₀
      ⟨W p,hi⟩ p hp (harmonic_rat_place p hp).2 lev x
  · intro p hp hd
    have hm : p ∈ B₀ := Nat.mem_primeFactors.mpr ⟨hp,hd,NeZero.ne _⟩
    exact (harmonic_high_slot M J σ E Φ act N level ⟨W p,sub (mem_image_of_mem W hm)⟩
      p hp (harmonic_rat_place p hp).2 (localData p hm).1).1

end QuadraticTwists.Hilbert.Hecke
