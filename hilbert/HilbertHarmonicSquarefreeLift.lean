import HilbertHarmonicClassLift

/-! §29, lines 6870–6919. Ramakrishnan (Theorem 4.1.2), trivial
central character and classification enter through the distinct-fiber
twist implication. The self-twist criterion is stated separately.
One Thorner–Zaman bound covers all residual patterns. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 400000
local notation "P" => FinitePlace ℚ
local notation "W" => harmonicRatPlace
variable (N : ℕ) (D : ℤ) (hN : Squarefree N) (hD : rationalFundamental D)
local notation "S" => patternPrimes N D
local notation "B" => D.natAbs.primeFactors
local notation "E" => harmonicRatSupport N D
local notation "w" => (fun p : ↥S => W (Subtype.val p))
local notation "l" => (fun v : P => N.factorization (harmonicRatNorm v))
open Asymptotics Filter Topology QuadraticTwists.Hilbert.Density
variable {ι Λ : Type}


/-- The argument applies to the ramified determinant relation of WW-F869.
Its squarefree exclusion is the only local consequence needed here. -/
theorem harmonic_squarefree_injective
    (M : ∀ v : P, TracePlace v (mixedTraceChar v) (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (A : ∀ v, MixedFamily v (M v))
    (x : ∀ v, ι → (M v).D.Ω) (s : Finset ι)
    (level : ∀ i ∈ s, ∀ v, ((A v).label (x v i)).1 = l v)
    (twist : (∀ v, (M v).D.Ω) → (∀ v, (M v).D.Ω) → Prop)
    (exclude : ∀ a b, (∀ v, ((A v).label (a v)).1 = l v) →
      (∀ v, ((A v).label (b v)).1 = l v) → ¬ twist a b)
    (lift : ι → Λ) (cusp : Λ → Prop)
    (dihedral : ∀ i ∈ s, ¬ cusp (lift i) → twist (fun v => x v i) (fun v => x v i))
    (ram : ∀ i ∈ s, ∀ j ∈ s, cusp (lift i) → cusp (lift j) → lift i = lift j →
      i ≠ j → twist (fun v => x v i) (fun v => x v j)) :
    (∀ i ∈ s, cusp (lift i)) ∧ Set.InjOn lift (s : Set ι) := by
  have good (i) (hi : i ∈ s) : cusp (lift i) := by
    by_contra hn
    exact exclude _ _ (level i hi) (level i hi) (dihedral i hi hn)
  refine ⟨good,?_⟩
  intro i hi j hj eq
  by_contra ne
  exact exclude _ _ (level i hi) (level j hj) (ram i hi j hj (good i hi) (good j hj) eq ne)

include hN in
theorem harmonic_squarefree_lifts
    (M : ∀ v : P, TracePlace v (mixedTraceChar v) (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (A : ∀ v, MixedFamily v (M v)) (t : ∀ v, (M v).D.Ω → (M v).D.Ω)
    (V : ∀ v i, (M v).D.X i ≃ₗᵢ[ℂ] (M v).D.X (t v i))
    (un : ∀ v (hd : ¬ (harmonicRatNorm v:ℤ) ∣ D) i m z,
      (M v).D.ρ (t v i) ((M v).H.e (projAt v m)) (V v i z) =
      harmonicRatUnram v (harmonic_rat_unit D hD v hd).unit m.val.det •
        V v i ((M v).D.ρ i ((M v).H.e (projAt v m)) z))
    (x : ∀ v, ι → (M v).D.Ω) (adm : ℕ → ι → Prop) (s : ℕ → Finset ι)
    (base : ∀ k i, i ∈ s k ↔ adm k i ∧ ∀ v, ((A v).label (x v i)).1 = l v)
    (tw : ι → ι) (inv : Function.Involutive tw)
    (classes : ∀ k i, adm k i → ∀ v, x v (tw i) = t v (x v i))
    (twist : (∀ v, (M v).D.Ω) → (∀ v, (M v).D.Ω) → Prop)
    (exclude : ∀ a b, (∀ v, ((A v).label (a v)).1 = l v) →
      (∀ v, ((A v).label (b v)).1 = l v) → ¬ twist a b)
    (K : ℕ → ℝ) (grow : Tendsto K atTop atTop)
    (lift : ℕ → ι → Λ) (cusp : Λ → Prop)
    (dihedral : ∀ k, ∀ i ∈ s k, ¬ cusp (lift k i) → twist (fun v => x v i) (fun v => x v i))
    (ram : ∀ k, ∀ i ∈ s k, ∀ j ∈ s k, cusp (lift k i) → cusp (lift k j) →
      lift k i = lift k j → i ≠ j → twist (fun v => x v i) (fun v => x v j))
    (central : Λ → ℝ → ℂ) (cond : Λ → ℝ) (family : ℝ → Finset Λ)
    (univLaw : ∀ Q u, u ∈ family Q ↔ cusp u ∧ (∀ y : ℝ, 0 < y → central u y = 1) ∧ cond u ≤ Q)
    (C : ℝ) (G : ℝ) (d : ℕ) (full : Λ → ℂ → ℂ)
    (analytic : ∀ᶠ k in atTop,
      let a := fun i v => harmonicClassAlpha v (M v) (A v) (x v i)
      ∀ i ∈ s k, cusp (lift k i) →
        (∀ y : ℝ, 0 < y → central (lift k i) y = 1) ∧ cond (lift k i) ≤ C * (K k)^2 ∧
        ∃ R : P → ℂ → ℂ, let f := full (lift k i)
        adjointDetModels E (fun v z => R v (adjointPrimePower v z)) ∧
        adjointDetRay E (a i) (R) f ∧
        (∃ c < Real.pi/3, ∃ B₁, f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓
          𝓟 (Complex.re ⁻¹' Set.Ioo (-1) 2)] fun z => Real.exp (B₁ * Real.exp (c * |z.im|))) ∧
        (∀ z : ℂ, z.re = 2 → ‖f z‖ ≤ (K k)^G) ∧
        (∀ z : ℂ, z.re = -1 → ‖f z‖ ≤ (K k)^G * (2+|z.im|)^d))
    (gpos : 0 ≤ G) (B₀ : ℝ) (bpos : 0 ≤ B₀)
    (series : ∀ u, cusp u → (∀ y : ℝ, 0 < y → central u y = 1) → Differentiable ℂ (full u) ∧
      ∃ f : ℕ → ℂ, f 1 = 1 ∧ ∀ z : ℂ, 1 < z.re → LSeriesHasSum f z (full u z))
    (tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        B₀ * (Q*T^(Module.finrank ℚ ℚ))^(adjointTZPower * (1-σ))) :
    let a := fun i v => harmonicClassAlpha v (M v) (A v) (x v i)
    let lab := fun (_ : ℕ) i p => squarefreeUnit ((A (w p)).label (x (w p) i)).2
    (∀ᶠ k in atTop, adjointImageLift (Χ:=Unit) E G d 0 1 0 family full (K k) (s k) tw a ∧
      ∀ e, adjointImageLift (Χ:=Unit) E G d 0 1 0 family full (K k) (patternRow s lab e k) tw a) ∧
    ∀ e : ↥S → ℤˣ,
      ∃ (G : ℝ) (d : ℕ) (HD HX HU : ℝ) (family : ℝ → Finset Λ)
        (full : Λ → ℂ → ℂ) (B₀ : ℝ), 0 ≤ G ∧ 0 ≤ B₀ ∧
      (∀ Q u, u ∈ family Q → Differentiable ℂ (full u) ∧
        ∃ f : ℕ → ℂ, f 1 = 1 ∧ ∀ z : ℂ, 1 < z.re → LSeriesHasSum f z (full u z)) ∧
      (∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
        (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
          B₀ * (Q*T^(Module.finrank ℚ ℚ))^(adjointTZPower * (1-σ))) ∧
      ∀ᶠ k in atTop, adjointImageLift (Χ:=Unit) E G d HD HX HU family full (K k)
        (patternRow s lab e k) tw a := by
  intro a lab
  suffices rows : ∀ᶠ k in atTop,
      adjointImageLift (Χ:=Unit) E G d 0 1 0 family full (K k) (s k) tw a ∧
      ∀ e, adjointImageLift (Χ:=Unit) E G d 0 1 0 family full (K k) (patternRow s lab e k) tw a by
    refine ⟨rows,fun e => ⟨G,d,0,1,0,family,full,B₀,gpos,bpos,?_,tz,
      rows.mono fun _ hk => hk.2 e⟩⟩
    intro Q u hu
    obtain ⟨hc,hz,_⟩ := (univLaw Q u).mp hu
    exact series u hc hz
  apply harmonic_class_lift N D hN hD M A t V un x adm s base tw inv classes G d 0 1 family full K
  filter_upwards [analytic,grow.eventually (eventually_ge_atTop C)] with k hk hK
  obtain ⟨good,inj⟩ := harmonic_squarefree_injective N M A x (s k)
    (fun i hi => ((base k i).mp hi).2) twist exclude (lift k) cusp (dihedral k) (ram k)
  choose R spec using fun i (hi : i ∈ s k) => (hk i hi (good i hi)).2.2
  let r := fun i => if hi : i ∈ s k then R i hi else fun _ _ => (0:ℂ)
  refine ⟨∅,univ,lift k,fun _ => id,r,by simp,by simp,?_,?_,?_⟩
  · intro i hi
    have h := (mem_sdiff.mp hi).1
    obtain ⟨cent,hc,_⟩ := hk i h (good i h)
    refine (univLaw _ _).mpr ⟨good i h,cent,hc.trans ?_⟩
    rw [show (2+1:ℝ) = (↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast,
      pow_succ (K k) 2,mul_comm C]
    exact mul_le_mul_of_nonneg_left hK (sq_nonneg _)
  · intro i hi j hj eq
    exact ⟨(),mem_univ _,inj (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1 eq⟩
  intro i hi
  have h := (mem_sdiff.mp hi).1
  dsimp only [r]
  simp only [dif_pos h]
  exact spec i h

end QuadraticTwists.Hilbert.Hecke
