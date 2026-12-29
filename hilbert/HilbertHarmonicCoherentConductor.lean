import HilbertHarmonicExactCharacter
import HilbertHarmonicSquarefreeConductor

/-! §29, lines 6879–6891. Use the same local data in the conductor
and the full Rankin determinant, including the extra primes of D. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Filter Topology QuadraticTwists.Hilbert.Density
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 500000
local notation "P" => FinitePlace ℚ
local notation "R₀" => InfinitePlace ℚ
local notation "Cχ" => mellinClass ℚ →* ℂˣ
variable (N : ℕ) (D : ℤ) (Y₀ : ∀ w : P, HarmonicKirillovData w)
variable (H : ℕ → R₀ → ℕ)


local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

def harmonicConductorModels (Q : ℝ) (R : P → ℂ → ℂ) : Prop :=
  ∃ e : P → ℕ, Q = ∏ w ∈ harmonicRatSupport N D, (harmonicRatNorm w:ℝ)^e w ∧
    ∀ w ∈ harmonicRatSupport N D, ∃ (I : Type) (ρ : I → Mat) (U : Mat) (g : Matˣ)
      (hi : ∀ i, ∃ j, (↑g⁻¹ : Mat) * ρ i * (g : Mat) = ρ j)
      (back : (↑g⁻¹ : Mat) * U * (g : Mat) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ) • U),
      (∀ i, ρ i = 1) ∧ IsNilpotent U ∧ (U ≠ 0 ↔ harmonicRatNorm w ∈ N.primeFactors) ∧
      e w = Module.finrank ℂ (adjointInertialTraceFree ρ 0) -
        Module.finrank ℂ (adjointInertialTraceFree ρ U) ∧
      (U = 0 → ∃ (S : Matˣ) (d : Fin 2 → ℂ),
        (S : Mat) * (g : Mat) * (↑S⁻¹ : Mat) = Matrix.diagonal d ∧ ∀ i, ‖d i‖ = 1) ∧
      ∀ z : ℂ, R w z = LinearMap.det (LinearMap.id - z •
        adjointFrobeniusOn g _ (adjoint_frobenius_kernel ρ U g hi ⟨_,back⟩))

theorem harmonic_conductor_models (hN : Squarefree N) (hD : rationalFundamental D)
    (Q : ℝ) (R : P → ℂ → ℂ) (models : harmonicConductorModels N D Q R) :
    harmonicSquarefreeFinite N Q ∧
      adjointDetModels (harmonicRatSupport N D) (fun v z => R v (adjointPrimePower v z)) := by
  obtain ⟨e,hQ,localData⟩ := models
  constructor
  · have hd : D.natAbs ≠ 0 := by
      rcases hD with h | ⟨d,rfl,_,hd⟩
      · exact h.2.ne_zero
      rw [Int.natAbs_mul]
      exact mul_ne_zero (by decide) hd.ne_zero
    refine ⟨(harmonicRatSupport N D).image harmonicRatNorm,fun p => e (harmonicRatPlace p),?_,?_,?_⟩
    · intro p hp
      refine mem_image.mpr ⟨harmonicRatPlace p,?_,(harmonic_rat_place p
        (Nat.prime_of_mem_primeFactors hp)).2⟩
      unfold harmonicRatSupport
      rw [Nat.primeFactors_mul hN.ne_zero hd]
      exact mem_image_of_mem _ (mem_union_left _ hp)
    · rw [hQ,prod_image (Function.LeftInverse.injective harmonic_rat_inverse).injOn]
      exact prod_congr rfl fun w _ => by simp only [harmonic_rat_inverse]
    intro p hp
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
    obtain ⟨I,ρ,U,_,_,_,triv,nil,nz,exp,_⟩ := localData w hw
    exact ⟨I,ρ,U,triv,nil,nz,by simp only [harmonic_rat_inverse]; exact exp⟩
  intro w hw
  obtain ⟨I,ρ,U,g,hi,back,_,nil,_,_,diag,pol⟩ := localData w hw
  exact ⟨I,ρ,U,g,hi,back,nil,diag,fun z => pol (adjointPrimePower w z)⟩

theorem harmonic_coherent_conductor {ι Λ : Type} (hN : Squarefree N) (hD : rationalFundamental D)
    (H_eq : ∀ n j, H n j = n+2)
    (A : ∀ v, MixedFamily v (harmonicKirillovPlace v (Y₀ v))) (t : ∀ v, (harmonicKirillovPlace v (Y₀ v)).D.Ω → (harmonicKirillovPlace v (Y₀ v)).D.Ω)
    (r : P → ℕ) (data : ∀ v, harmonicRelativeInput v (harmonicKirillovPlace v (Y₀ v)) (A v) (t v) (r v))
    (x : ∀ v, ι → (harmonicKirillovPlace v (Y₀ v)).D.Ω) (s : ℕ → Finset ι)
    (level : ∀ n, ∀ i ∈ s n, ∀ v, ((A v).label (x v i)).1 = N.factorization (harmonicRatNorm v))
    (mult : ∀ n, ∀ i ∈ s n, ∀ k ∈ s n, (∀ v, x v i = x v k) → i = k)
    (ω : ℕ → ι → Cχ) (same : ∀ n, ∀ i ∈ s n, ∀ k ∈ s n, ω n i = ω n k)
    (classify : ∀ χ : Cχ, Continuous χ → χ ≠ 1 → (∀ z, χ z ^ 2 = 1) →
      ∃ d : ℤ, ∃ hd : rationalFundamental d, d ≠ 1 ∧ χ = harmonicIdeleClass hd Rat.infinitePlace)
    (lift : ℕ → ι → Λ) (cusp : Λ → Prop)
    (self : ∀ n, ∀ i ∈ s n, ¬ cusp (lift n i) →
      ∃ χ : Cχ, Continuous χ ∧ χ ≠ 1 ∧ (∀ z, ω n i z = χ (z ^ 2) * ω n i z) ∧
        harmonicLiftWitness (fun w => harmonicKirillovPlace w (Y₀ w)) (fun v => x v i) (fun v => x v i) χ)
    (ram : ∀ n, ∀ i ∈ s n, ∀ k ∈ s n, cusp (lift n i) → cusp (lift n k) → lift n i = lift n k →
      ∃ χ : Cχ, Continuous χ ∧ (∀ z, ω n k z = χ (z ^ 2) * ω n i z) ∧
        harmonicLiftWitness (fun w => harmonicKirillovPlace w (Y₀ w)) (fun v => x v i) (fun v => x v k) χ)
    (central : Λ → ℝ → ℂ) (cond : Λ → ℝ) (full : Λ → ℂ → ℂ)
    (family : ℝ → Finset Λ)
    (law : ∀ Q u, u ∈ family Q ↔ cusp u ∧ (∀ y : ℝ, 0 < y → central u y = 1) ∧ cond u ≤ Q)
    (series : ∀ Q, ∀ u ∈ family Q, Differentiable ℂ (full u) ∧
      ∃ f : ℕ → ℂ, f 1 = 1 ∧ ∀ z : ℂ, 1 < z.re → LSeriesHasSum f z (full u z))
    (c : ℝ) (hc : 0 ≤ c)
    (completed : ∀ᶠ k in atTop,
      let a := fun i v => harmonicClassAlpha v (harmonicKirillovPlace v (Y₀ v)) (A v) (x v i)
      ∀ i ∈ s k, cusp (lift k i) →
        (∀ y : ℝ, 0 < y → central (lift k i) y = 1) ∧
        ∃ (R : P → ℂ → ℂ) (Q : ℝ) (param : R₀ → Fin 3 → ℝ), let f := full (lift k i)
        harmonicConductorModels N D Q R ∧
        (∀ v, param v = ![1,((2 * H k v:ℕ):ℝ)-1,((2 * H k v:ℕ):ℝ)]) ∧
        cond (lift k i) = Q * (∏ v, ∏ j, (c + |param v j|)) ∧
        adjointDetRay (harmonicRatSupport N D) (a i) R f ∧
        ∃ (ε : ℂ) (H₁ b : ℝ), ‖ε‖ = 1 ∧ 0 ≤ b ∧
        (∀ z : ℂ, -1 < z.re → z.re < 2 → ‖f z‖ ≤ H₁ * Real.exp (b * ‖z‖^2)) ∧
        ∀ z : ℂ, z.re = -1 → z ≠ -1 →
          (Q:ℂ)^(z/2) * adjointGammaFactor (fun v : R₀ => 2 * H k v) z * f z =
            ε * ((Q:ℂ)^((1-z)/2) * adjointGammaFactor (fun v : R₀ => 2 * H k v) (1-z) * f (1-z)))
    (C₂ : ℝ) (pos : 0 ≤ C₂)
    (tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        C₂ * (Q*T^(Module.finrank ℚ ℚ))^(adjointTZPower * (1-σ))) :
    harmonicExactFamily N D Y₀ A x (fun n => ∏ j : R₀, 2*(H n j:ℝ)) s Λ := by

  refine harmonic_exact_character N D Y₀ H hN H_eq A t r data x s level mult ω same classify
    lift cusp self ram central cond full family law series
    ((N:ℝ)^2 * ((c+1)^3)^Fintype.card R₀) ((N:ℝ)^2) ?_ C₂ pos tz
  filter_upwards [completed] with k hk
  intro a i hi hu
  obtain ⟨cent,R,Q,param,models,shifts,ac,ray,ε,H₁,b,unit,hb,ord,fe⟩ := hk i hi hu
  obtain ⟨finite,det⟩ := harmonic_conductor_models N D hN hD Q R models
  obtain ⟨one,eq,cap⟩ := harmonic_squarefree_arch hN finite c hc (fun v => 2 * H k v)
    (by intro v; simp only [H_eq]; omega) param shifts
  push_cast at cap
  exact ⟨cent,ac.le.trans cap,R,det,ray,ε,Q,H₁,b,unit,one,eq.le,hb,ord,fe⟩

end QuadraticTwists.Hilbert.Hecke
