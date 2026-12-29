import HilbertHarmonicPatternContinuation
import HilbertHarmonicGaussHecke
import HilbertHarmonicPrimitiveCRT

/-! §30, lines 7036–7039. Start from the original upper component.
Only its own translate laws and scalar comparison of the twisted
component with the finite Gauss sum are needed for the coefficients. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Finset
open scoped Classical
set_option maxHeartbeats 5000000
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
theorem harmonic_gauss_pattern [NeZero D.natAbs]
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
    (eig : ℕ → ℂ)
    (orig : ∀ p : ℕ, p.Prime →
      harmonicTranslateLaw (harmonicUpperAxis n φ) p ((p:ℂ)^(2*(n+1)-1)) (eig p) ∨
      harmonicTranslateLaw (harmonicUpperAxis n φ) p 0 (eig p))
    (compare : ∃ C : ℂ, C ≠ 0 ∧ ∀ z : ℂ, 0 < z.im →
      harmonicUpperAxis n (fun y => Φ y u₀) z =
        C * harmonicUpperAxis n (harmonicFiniteGauss
          (harmonic_primitive_kronecker hD).choose φ) z)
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

  intro a term
  let χ := (harmonic_primitive_kronecker hD).choose
  obtain ⟨hp,hq,kr,_⟩ := (harmonic_primitive_kronecker hD).choose_spec
  let f := harmonicUpperAxis n φ
  let g := harmonicUpperAxis n (harmonicFiniteGauss χ φ)
  let t := harmonicUpperAxis n (fun y => Φ y u₀)
  obtain ⟨C,hC,eq⟩ := compare
  have cmp (z : ℂ) (hz : 0 < z.im) : t z = C * g z := eq z hz
  have hf : a 1 ≠ 0 := by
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
  have hv : v ≠ 0 := by
    intro h
    rw [h] at rep
    have zero : (fun y => Φ y u₀) = (fun _ => (0:ℂ)) :=
      Measure.eq_of_ae_eq (rep.symm.trans (Lp.coeFn_zero ℂ 2 _)) hc continuous_const
    obtain ⟨pg,hg,cg⟩ := harmonic_gauss_analytic χ n φ per hol hz
    have hg1 := (harmonic_gauss_normalize hp hq per hol hz pg hg cg hf).2.1
    have van : harmonicTaylor g = 0 := by
      apply harmonic_translate_unique
      · simp [g,harmonicTaylor,Function.Periodic.cuspFunction_zero_of_zero_at_inf one_pos cg]
      intro z hpos
      have e := cmp z hpos
      unfold t at e
      rw [zero] at e
      have gz := (mul_eq_zero.mp (show C * g z = 0 by simpa [harmonicUpperAxis] using e.symm)).resolve_left hC
      exact gz ▸ harmonic_taylor_expansion g pg hg cg z hpos
    exact hg1 ((harmonic_taylor_positive g one_pos).symm.trans (congrFun van 1))
  let k := 2*(n+1)-1
  have recs (p : ℕ) (pr : p.Prime) (_ : ¬ p ∣ D.natAbs) :
      harmonicClassicalT k p a (eig p) ∨ ∀ m : ℕ, 0 < m → a (p*m) = eig p * a m := by
    rcases orig p pr with h|h
    · exact Or.inl (harmonic_translate_T f per hol hz p pr.pos k _ h)
    right
    intro m hm
    simpa only [zero_mul,add_zero] using harmonic_translate_equation f per hol hz p pr.pos _ _ h m hm
  obtain ⟨good,bad⟩ := harmonic_gauss_mixed_laws hp hq per hol hz k eig recs
  have transport (p : ℕ) (pr : p.Prime) (x y : ℂ)
      (law : harmonicTranslateLaw g p x y) : harmonicTranslateLaw t p x y := by
    intro z h
    have e (j : ℕ) : 0 < ((z+j)/p).im := by
      have := pr.pos
      simp [Complex.div_im]
      positivity
    have ep : 0 < ((p:ℂ)*z).im := by
      have := pr.pos
      simp; positivity
    simp only [cmp z h,cmp _ ep,fun j => cmp _ (e j),← Finset.mul_sum]
    linear_combination C * law z h
  let c := fun m => a m / a 1
  have h1 : c 1 = 1 := div_self hf
  have same : term = (fun (s : ℂ) (i : ℕ) =>
      χ (↑(i+1:ℕ)) * c (i+1) / (↑((i:ℝ)+1):ℂ)^s) := by
    funext s i
    unfold χ
    rw [kr _ (Nat.succ_pos i)]
  rw [same]
  refine harmonic_pattern_continuation ν M J σ E Φ Nlev D hN hD η ram stein outside act n
    unram N hn v hc rep hv (eig:=eig) hq h1 ?_ ?_ sub away ε he neg
  · intro p pr hd
    rcases good p pr hd with ⟨r,e⟩|⟨r,e⟩
    · refine Or.inl ⟨?_,transport p pr _ _ e⟩
      intro m hm
      have h := congrArg (fun z => z / a 1) (r m hm)
      by_cases hdiv : p ∣ m
      · simpa only [if_pos hdiv,add_div,mul_div_assoc,c,a,k] using h
      · simpa only [if_neg hdiv,add_zero,mul_div_assoc,c,a] using h
    refine Or.inr ⟨?_,transport p pr _ _ e⟩
    intro m hm
    exact (congrArg (fun z => z / a 1) (r m hm)).trans (mul_div_assoc _ _ _)
  exact fun p pr hd => transport p pr _ _ (bad p pr hd)

end QuadraticTwists.Hilbert.Hecke
