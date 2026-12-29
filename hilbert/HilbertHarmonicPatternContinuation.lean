import HilbertHarmonicNegativePattern
import HilbertHarmonicLevelFirst

/-! §30, lines 7036–7039. Construct the classical continuation from the
nonzero fixed vector, including uniqueness on any right real ray. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Finset
open scoped Classical
set_option maxHeartbeats 3000000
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
theorem harmonic_pattern_continuation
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
    (hv : v ≠ 0)
    {d' : ℕ} {χ : DirichletCharacter ℂ d'} {c eig : ℕ → ℂ}
    (hχ : χ.IsQuadratic) (h1 : c 1 = 1)
    (good : ∀ p : ℕ, p.Prime → ¬ p ∣ d' →
      (harmonicClassicalT (2*(n+1)-1) p c (eig p) ∧
      harmonicTranslateLaw (harmonicUpperAxis n (fun y => Φ y u₀)) p
        ((p:ℂ)^(2*(n+1)-1)) (χ p * eig p)) ∨
      ((∀ m : ℕ, 0 < m → c (p*m) = eig p * c m) ∧
       harmonicTranslateLaw (harmonicUpperAxis n (fun y => Φ y u₀)) p 0 (χ p * eig p)))
    (bad : ∀ p : ℕ, p.Prime → p ∣ d' →
      harmonicTranslateLaw (harmonicUpperAxis n (fun y => Φ y u₀)) p 0 0)
    (sub : (B₀).image W ⊆ E)
    (away : ∀ v ∉ harmonicRatSupport Nlev D, ((fun w => (J w).label (σ w)) v).1 = 0)
    (ε : ℤˣ) (he : (ε:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p))
    (neg : patternRoot ε n * (∏ p : S, η p.val) = -1) :
    let term := fun (s : ℂ) (i : ℕ) =>
      χ (↑(i+1:ℕ)) * c (i+1) / (↑((i:ℝ)+1):ℂ)^s
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ s : ℂ, (n:ℝ)+3 < s.re →
        Summable (fun i => ‖term s i‖) ∧ HasSum (term s) (L s)) ∧
      L (n+1:ℕ) = 0 ∧
      ∀ L' : ℂ → ℂ, Differentiable ℂ L' → ∀ B : ℝ,
        (∀ x : ℝ, B < x → HasSum (term x) (L' x)) → L' = L := by
  intro term
  let w : harmonicFiniteSmooth ν (fun _ => 2*n+1) :=
    ⟨v.val,harmonic_level_incl ν (fun _ => 2*n+1) N hn v.property⟩
  have hrep : ⇑(harmonicRealization ν (fun _ => 2*n+1) w) = (fun y => Φ y u₀) :=
    Measure.eq_of_ae_eq ((harmonic_realization_ae ν (fun _ => 2*n+1) w).symm.trans rep)
      (harmonicRealization ν (fun _ => 2*n+1) w).continuous hc
  have per := harmonic_axis_period n _ N
    ((harmonic_realization_level ν (fun _ => 2*n+1) N w).mp v.property)
  have hol := harmonic_upper_hol n _ (harmonic_realization_point ν (fun _ => 2*n+1) w)
  have hz := harmonic_strip_zero _ per (harmonic_upper_strip ν n w)
  rw [hrep] at per hol hz
  let f := harmonicUpperAxis n (fun y => Φ y u₀)
  let a := harmonicQCoefficient f 0
  have ha : a ≠ 0 := by
    apply harmonic_level_first ν n N hn v hv _ hc rep
    intro p hp
    by_cases hd : p ∣ d'
    · exact ⟨_,_,bad p hp hd⟩
    rcases good p hp hd with ⟨_,h⟩ | ⟨_,h⟩ <;> exact ⟨_,_,h⟩
  have coeff := harmonic_pattern_coeff per hol hz hχ h1 good bad
  have h := harmonic_axis_half_plane ν M J σ E Φ outside act n unram N hn v hc rep
  let H := harmonicAxisContinuation (fun t => harmonicAxisEval M σ E Φ n t u₀) (n+1)
  let shift := (↑(n+1:ℕ):ℂ)-1/2
  let L := fun s : ℂ => a⁻¹ * H (s-shift)
  have dh : Differentiable ℂ H := h.1.2.2.2.1
  have dl : Differentiable ℂ L := (dh.comp (differentiable_id.sub_const shift)).const_mul _
  have series (s : ℂ) (hs : (n:ℝ)+3 < s.re) : HasSum (term s) (L s) := by
    have hshift : 5/2 < (s-shift).re := by
      simp [shift]
      linarith
    have sum := (h.2.2 (s-shift) hshift).2.mul_left a⁻¹
    convert sum using 1
    funext i
    have hi := coeff (i+1) (Nat.succ_pos i)
    simp only [harmonicAxisPositive,Nat.add_sub_cancel] at hi
    change harmonicQCoefficient f i = a * χ (↑(i+1:ℕ)) * c (i+1) at hi
    change term s i = a⁻¹ * (harmonicQCoefficient f i / (↑((i:ℝ)+1):ℂ)^(s-shift+shift))
    rw [sub_add_cancel,hi,← mul_div_assoc,← mul_assoc,← mul_assoc,inv_mul_cancel₀ ha,one_mul]
  refine ⟨L,dl,fun s hs => ⟨(series s hs).summable.norm,series s hs⟩,?_,?_⟩
  · have ev := harmonic_level_raw_eval ν n N hn v hv _ hc rep
    exact harmonic_negative_pattern ν M J σ E Φ Nlev D hN hD η ram stein outside act n
      unram N hn v hc rep ev hχ h1 good bad dl ((n:ℝ)+3) (fun x hx => series x hx)
      sub away ε he neg
  intro L' dl' B ray
  funext z
  refine (dl'.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_frequently_eq
    (dl.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (Set.mem_univ _)
    (mixed_real_ray_freq (max ((n:ℝ)+3) B) ?_) (Set.mem_univ z)
  intro x hx
  obtain ⟨hs,hr⟩ := max_lt_iff.mp hx
  exact (ray x hr).unique (series x hs)

end QuadraticTwists.Hilbert.Hecke
