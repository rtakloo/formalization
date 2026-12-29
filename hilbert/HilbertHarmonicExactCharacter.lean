import HilbertHarmonicExactPatterns
import HilbertHarmonicLiftCharacter
import HilbertHarmonicCompletedEdges

/-! §29, 6840–6919. The rational squarefree lift family for §30 at
classical weight twice the archimedean parameter. -/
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

theorem harmonic_exact_character {ι Λ : Type} (hN : Squarefree N)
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
    (C B : ℝ)
    (completed : ∀ᶠ k in atTop,
      let a := fun i v => harmonicClassAlpha v (harmonicKirillovPlace v (Y₀ v)) (A v) (x v i)
      ∀ i ∈ s k, cusp (lift k i) →
        (∀ y : ℝ, 0 < y → central (lift k i) y = 1) ∧ cond (lift k i) ≤ C * ((fun n => ∏ j : R₀, 2*(H n j:ℝ)) k)^2 ∧
        ∃ R : P → ℂ → ℂ, let f := full (lift k i)
        adjointDetModels (harmonicRatSupport N D) (fun v z => R v (adjointPrimePower v z)) ∧
        adjointDetRay (harmonicRatSupport N D) (a i) R f ∧
        ∃ (ε : ℂ) (N H₁ b : ℝ), ‖ε‖ = 1 ∧ 1 ≤ N ∧ N ≤ B ∧ 0 ≤ b ∧
        (∀ z : ℂ, -1 < z.re → z.re < 2 → ‖f z‖ ≤ H₁ * Real.exp (b * ‖z‖^2)) ∧
        ∀ z : ℂ, z.re = -1 → z ≠ -1 →
          (N:ℂ)^(z/2) * adjointGammaFactor (fun v : R₀ => 2 * H k v) z * f z =
            ε * ((N:ℂ)^((1-z)/2) * adjointGammaFactor (fun v : R₀ => 2 * H k v) (1-z) * f (1-z)))
    (C₂ : ℝ) (pos : 0 ≤ C₂)
    (tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        C₂ * (Q*T^(Module.finrank ℚ ℚ))^(adjointTZPower * (1-σ))) :
    harmonicExactFamily N D Y₀ A x (fun n => ∏ j : R₀, 2*(H n j:ℝ)) s Λ := by
  have grow : Tendsto (fun n => ∏ j : R₀, 2*(H n j:ℝ)) atTop atTop := by
    letI : Unique R₀ := ⟨⟨Rat.infinitePlace⟩,fun _ => Subsingleton.elim _ _⟩
    simp only [Fintype.prod_unique,H_eq,Nat.cast_add,Nat.cast_ofNat]
    refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have normed (u) (hu : cusp u) (hc : ∀ y : ℝ, 0 < y → central u y = 1) :=
    series (cond u) u ((law _ _).mpr ⟨hu,hc,le_rfl⟩)
  have edges := harmonic_squarefree_edges (harmonicRatSupport N D) (fun w => harmonicKirillovPlace w (Y₀ w)) A x s (fun n => ∏ j : R₀, 2*(H n j:ℝ)) grow (fun k (v : R₀) => 2 * H k v)
    (by intro k; simp) (by intro k v; simp only [H_eq]; omega)
    lift cusp central cond full (fun u h q => (normed u h q).1) C B completed
  choose χ₀ sq₀ sep cont exh fell irr bls maps using data
  have rel (n : ℕ) := harmonic_lift_character (fun w => harmonicKirillovPlace w (Y₀ w)) N hN A irr sep x (s n) (level n) (mult n)
    (ω n) (same n) Rat.infinitePlace classify (lift n) cusp (self n) (ram n)
  exact ⟨lift,cusp,central,cond,family,C,6,5*Fintype.card R₀,full,C₂,
    fun n => (rel n).1,fun n => (rel n).2.1,law,edges,by norm_num,pos,normed,tz⟩

end QuadraticTwists.Hilbert.Hecke
