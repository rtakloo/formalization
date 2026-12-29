import HilbertHarmonicAxisPattern
import HilbertHarmonicRamifiedCharacter

/-! §30, lines 7036–7039. Pointwise negative-pattern vanishing on the
chosen tensor, with neither an involution on a family nor a global
root-number premise. -/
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
theorem harmonic_point_root
    (away : ∀ v ∉ harmonicRatSupport Nlev D, ((fun w => (J w).label (σ w)) v).1 = 0)
    (nz : ∀ p ∈ B₀, harmonicAxisNew M J σ (W p) ≠ 0)
    (n : ℕ) :
    harmonicStandardRoot (fun _ : Unit => 2*(n+1)) (fun w => (J w).label (σ w)) =
      Complex.I ^ (2*(n+1)) *
        (((Int.sign D * rationalKronecker D (∏ p ∈ S, p):ℤ):ℂ) *
          ∏ p ∈ S, ((η p:ℤ):ℂ)) := by
  have one (v) (hv : v ∉ harmonicRatSupport Nlev D) :
      (labelSign ((fun w => (J w).label (σ w)) v).2:ℂ) = 1 := by
    have ha : admissibleLabel ((fun w => (J w).label (σ w)) v) :=
      family_admissible v (M v).D (M v).ψ (M v).P (M v).h (M v).H
        (J v).label (J v).x (J v).family (σ v)
    have ht : ((fun w => (J w).label (σ w)) v).2 = true := ha (away v hv)
    simp only [ht,labelSign,if_true,Complex.ofReal_one]
  let f := fun p : ℕ => (labelSign ((fun w => (J w).label (σ w)) (W p)).2:ℂ)
  have ramprod : ∏ p ∈ B₀, f p = (Int.sign D:ℂ) := by
    rw [← harmonic_ramified_sign hD,← prod_coe_sort B₀ f]
    apply prod_congr rfl
    intro p _
    apply smul_left_injective ℂ (nz p.val p.property)
    exact ((J (W p.val)).family.fricke (σ (W p.val))).eigen.symm.trans (ram _ p.property)
  have good (p) (hp : p ∈ S) : f p = (rationalKronecker D p:ℂ) * ((η p:ℤ):ℂ) := by
    obtain ⟨a,lev,atkin,u,hu,U,act⟩ := stein p hp
    obtain ⟨sq,unit,norm⟩ := harmonic_rat_unram (W p) u
    rw [← atkin,← hu]
    refine harmonic_steinberg_root (W p) (M (W p)) (J (W p)) a (σ (W p)) _
      (lev.trans (harmonic_rat_level Nlev D hN p hp)) _ sq unit ?_ U act
    apply norm
    rw [← (J (W p)).family.common a]
    exact ((J (W p)).family.fricke a).norm
  have dis : Disjoint B₀ S := by
    apply Finset.disjoint_left.mpr
    intro p hp h
    exact (mem_filter.mp h).2 (Int.natAbs_dvd_natAbs.mp
      (by simpa using Nat.dvd_of_mem_primeFactors hp))
  unfold harmonicStandardRoot
  rw [Fintype.prod_unique,tprod_eq_prod one,harmonic_rat_support Nlev D hN hD,
    prod_image (harmonic_rat_support_inj Nlev D),prod_union dis]
  change _ * ((∏ p ∈ B₀, f p) * ∏ p ∈ S, f p) = _
  rw [ramprod,prod_congr rfl good,prod_mul_distrib,← Int.cast_prod,
    harmonic_pattern_kronecker Nlev D hD,Int.cast_mul,mul_assoc (Int.sign D:ℂ)]

include hN ram stein in
theorem harmonic_negative_pattern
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
    (ev : ∃ z : ℂ, 0 < z.im ∧ Φ (q (harmonicRealLift (z-Complex.I))) u₀ ≠ 0)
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
    {L : ℂ → ℂ} (hL : Differentiable ℂ L) (B : ℝ)
    (ray : ∀ x : ℝ, B < x → HasSum
      (fun i : ℕ => χ (↑(i+1:ℕ)) * c (i+1) / (↑((i:ℝ)+1):ℂ)^(x:ℂ)) (L x))
    (sub : (B₀).image W ⊆ E)
    (away : ∀ v ∉ harmonicRatSupport Nlev D, ((fun w => (J w).label (σ w)) v).1 = 0)
    (ε : ℤˣ) (he : (ε:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p))
    (neg : patternRoot ε n * (∏ p : S, η p.val) = -1) :
    L (n+1:ℕ) = 0 := by
  apply (harmonic_axis_pattern ν M J σ E Φ outside act n unram N hn v hc rep ev
    hχ h1 good bad hL B ray).2
  have nz (p) (hp : p ∈ B₀) : harmonicAxisNew M J σ (W p) ≠ 0 := by
    obtain ⟨z,_,hz⟩ := ev
    intro h
    apply hz
    exact (Φ _).map_coord_zero ⟨W p,sub (mem_image_of_mem W hp)⟩ h
  rw [harmonic_point_root M J σ Nlev D hN hD η ram stein away nz n,← he]
  exact harmonic_pattern_phase Nlev D n ε η neg

end QuadraticTwists.Hilbert.Hecke
