import HilbertHarmonicFixedCost
import HilbertHarmonicLiftEntire

/-! §29, 6845–6878. One choice of the adjoint function supplies both
the fixed-cost lift classification and the determinant rays on the image. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Hilbert.Density
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
open Asymptotics
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 200000

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst
  axisMeas axisInv hHaar trace_product_haar projMeas projBorel


attribute [local instance] localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
local notation "P" => FinitePlace F
local notation "m₀" => finitePGLHaar F
variable (E : Finset (FinitePlace F)) (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (Y₀ : ∀ w : FinitePlace F, HarmonicKirillovData w)
local notation "L" => (fun w => harmonicKirillovPlace w (Y₀ w))
variable (x : ∀ w, ι → (harmonicKirillovPlace w (Y₀ w)).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (D : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y₀ w)))
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
local notation "adm" => (fun k i => harmonicArchAdmission η (Q i) (H k))
local notation "n₀" => (fun k j => 2*H k j-1)
local notation "α₀" => (fun (_ : ℕ) i w => harmonicClassAlpha w (L w) (D w) (x w i))
local notation "Y" => AdeleRing (𝓞 F) F
local notation "Xχ" => (mellinClass F →* ℂˣ)
local notation "I₀" => (AdeleRing (𝓞 F) F)ˣ

local notation "k₀" => (fun k j => 2 * H k j)

theorem harmonic_lift_classification
    (K₀ : Xχ → Type) [∀ e, Field (K₀ e)] [∀ e, NumberField (K₀ e)]
    [∀ a, Algebra F (K₀ a)]
    (t : ∀ w, (L w).D.Ω → (L w).D.Ω)
    (r : P → ℕ) (hr : ∀ w ∉ E, r w = 0)
    (χ : mellinClass F →* ℂˣ) (hs : ∀ u, χ u ^ 2 = 1)
    (fc : ∀ y : Yˣ, adjointRayIdele r y → χ (y : mellinClass F) = 1)
    (V : ∀ v i, (L v).D.X i ≃ₗᵢ[ℂ] (L v).D.X (t v i))
    (inter : ∀ v a (m : InvertibleAt v) (y : Yˣ),
      (∀ j, 0 < (mellinRealUnit j y).val) → (mellinFiniteUnit v y).val = m.val.det →
      (∀ j : P, j ≠ v → mellinFiniteUnit j y = 1) →
      ∀ z, (L v).D.ρ (t v a) ((L v).H.e (projAt v m)) (V v a z) =
        (χ (y : mellinClass F)).val • V v a ((L v).D.ρ a ((L v).H.e (projAt v m)) z))
    (sep : ∀ v i b, ∀ T : (L v).D.X i ≃ₗᵢ[ℂ] (L v).D.X b,
      (∀ g z, (L v).D.ρ b g (T z) = T ((L v).D.ρ i g z)) → i = b)
    (exh : ∀ w, harmonicExhaustiveTemperedDual w (L w))
    (fell : ∀ w i, harmonicFell (L w).D i)
    (irr : ∀ w i, harmonicHilbertIrred (L w).D i)
    (bls : ∀ w i, ((D w).label (t w i)).1 ≤ max ((D w).label i).1 (2*r w))
    (N : Ideal (𝓞 F)) (hN : N ≠ 0) (support : ∀ w : P, w.maximalIdeal.asIdeal ∣ N → w ∈ E)
    (γ : P → Bool) (e : P → Option Bool) (d : P → Option ℕ)
    (ρ : ℕ → Finset ι)
    (row : ∀ k i, i ∈ ρ k ↔ harmonicOriginal E (localExponent N) γ e d adm
        (fun w i => (D w).label (x w i)) (fun w i => (D w).label (t w (x w i))) k i)
    (tw : ι → ι) (ht : Function.Involutive tw)
    (classes : ∀ k i, adm k i → ∀ w, x w (tw i) = t w (x w i))
    (mult : ∀ k, ∀ i ∈ ρ k, ∀ j ∈ ρ k, (∀ v, x v i = x v j) → i = j) :
    ∃ (T : ∀ a, Finset (FinitePlace (K₀ a))) (m : ∀ a, FinitePlace (K₀ a) → ℕ),
      (∀ a, ∀ u ∉ T a, m a u = 0) ∧
      (∀ a u, u ∈ T a ↔ ∃ v ∈ E,
        u.maximalIdeal.asIdeal ∣ v.maximalIdeal.asIdeal.map (algebraMap (𝓞 F) (𝓞 (K₀ a)))) ∧
      (∀ a u, m a u = 2 * localExponent N (harmonicBelow F (K₀ a) u)) ∧

    ∀ (X : Finset Xχ) (Λ : Type) (cusp : Λ → Prop) (central : Λ → ℝ → ℂ)
      (cond : Λ → ℝ) (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ),
    (∀ B u, u ∈ family B ↔ cusp u ∧ (∀ y : ℝ, 0 < y → central u y = 1) ∧ cond u ≤ B) →
    (∀ B u, u ∈ family B → Differentiable ℂ (full u)) →
    ∀ (pol : ℕ → ι → P → ℂ → ℂ) (other : ℕ → ι → ℂ → ℂ)
      (places : ℕ → ι → Finset P) (cost : ℕ → ι → P → ℝ) (lifts : ℕ → ι → Λ),
    let c := localExponent N
    ∃ f : ℕ → ι → ℂ → ℂ,
    (∀ᶠ j in atTop, let lift := lifts j
    (∃ (ω : ι → Xχ) (agree : ι → ι → P → Prop)
      (induces : ∀ a, (mellinClass (K₀ a) →* ℂˣ) → ι → Prop)
      (arch : ∀ a, (InfinitePlace F → Bool) → InfiniteAdeleRing (K₀ a) → ℂˣ),
      (∀ i ∈ ρ j, ∀ h ∈ ρ j, ω i = ω h) ∧
      (∀ i ∈ ρ j, ∀ h ∈ ρ j, cusp (lift i) → cusp (lift h) → lift i = lift h →
        ∀ᶠ w in cofinite, agree i h w) ∧
      (∀ i ∈ ρ j, ∀ h ∈ ρ j, cusp (lift i) → cusp (lift h) → (∀ᶠ w in cofinite, agree i h w) →
        ∃ ψ, harmonicContinuousWitness Y₀ x ω ψ i h) ∧
      (∀ a θ i h, i ∈ ρ j → h ∈ ρ j → ¬ cusp (lift i) → ¬ cusp (lift h) →
        induces a θ i → induces a θ h → i = h) ∧
    (∀ i ∈ ρ j, ¬ cusp (lift i) → ∃ a : Xχ, a ≠ 1 ∧ harmonicContinuousWitness Y₀ x ω a i i ∧
      ∃ (sign : InfinitePlace F → Bool) (θ : mellinClass (K₀ a) →* ℂˣ)
        (ν : ∀ w : FinitePlace (K₀ a), (fieldAt w)ˣ →* ℂˣ),
      induces a θ i ∧
      (∀ y : (AdeleRing (𝓞 (K₀ a)) (K₀ a))ˣ,
        θ (y : mellinClass (K₀ a)) = arch a sign y.val.1 * ∏ᶠ w, ν w (mellinFiniteUnit w y)) ∧
      (∀ w, ∀ᶠ z in 𝓝 (1 : (fieldAt w)ˣ), ν w z = 1) ∧
      ∀ w, harmonicInducingFormula (harmonicBelow F (K₀ a) w) w (ν w)
        ((D (harmonicBelow F (K₀ a) w)).label (x (harmonicBelow F (K₀ a) w) i)).1))) →
    (∀ᶠ k in atTop, ∀ i ∈ ρ k,
      E ⊆ places k i ∧
      (∀ w ∈ places k i, harmonicPairedParameter w (cost k i w)
        (if w ∈ E then (c w : ℝ) else 0) (pol k i w) (pol k (tw i) w) (w ∈ E)) ∧
      (¬ cusp (lifts k i) → Differentiable ℂ (other k i) ∧
        adjointDetRay E (α₀ k i) (harmonicScalarExtension (pol k i)) (other k i))) →
    (∀ᶠ j in atTop, ∀ i ∈ ρ j, let u := lifts j i
      cusp u → (∀ y : ℝ, 0 < y → central u y = 1) ∧
        adjointDetRay E (α₀ j i) (harmonicScalarExtension (pol j i)) (full u) ∧
        ∃ (param : InfinitePlace F → Fin 3 → ℝ) (ε : ℂ) (bound b : ℝ),
        let k := k₀ j
        let N := ((Int.natAbs (NumberField.discr F):ℝ)^3) * adjointFiniteCost (places j i) (cost j i)
        (∀ v, param v = ![1,(k v:ℝ)-1,(k v:ℝ)]) ∧
        cond u = N * (∏ v, ∏ j, (3 + |param v j|)) ∧ ‖ε‖ = 1 ∧ 0 ≤ b ∧
        (∀ z : ℂ, -1 < z.re → z.re < 2 → ‖full u z‖ ≤ bound * Real.exp (b * ‖z‖^2)) ∧
        ∀ z : ℂ, z.re = -1 → z ≠ -1 →
          (N:ℂ)^(z/2) * adjointGammaFactor k z * full u z =
            ε * ((N:ℂ)^((1-z)/2) * adjointGammaFactor k (1-z) * full u (1-z))) →
    (∀ᶠ k in atTop, ∀ i ∈ ρ k,
      E ⊆ places k i ∧
      (∀ w ∈ places k i, harmonicPairedParameter w (cost k i w)
        (if w ∈ E then (c w : ℝ) else 0) (pol k i w) (pol k (tw i) w) (w ∈ E)) ∧
      adjointDetRay E (α₀ k i) (harmonicScalarExtension (pol k i)) (f k i) ∧
      adjointDetRay E (α₀ k (tw i)) (harmonicScalarExtension (pol k (tw i))) (f k (tw i)) ∧
      Differentiable ℂ (f k (tw i)))
    ∧ (∀ᶠ j in atTop, let lift := lifts j
      let bad := (ρ j).filter fun i => ¬ cusp (lift i)
      harmonicRayRow E K₀ m X (ρ j) bad lift ∧
      let k := k₀ j
      (∀ i ∈ ρ j, i ∈ bad → Differentiable ℂ (f j i)) ∧
      (∀ i ∈ ρ j \ bad, let u := lift i
        cusp u ∧ (∀ y : ℝ, 0 < y → central u y = 1) ∧
        f j i = full u ∧
        ∃ (param : InfinitePlace F → Fin 3 → ℝ) (ε : ℂ) (bound b : ℝ),
        let N := ((Int.natAbs (NumberField.discr F):ℝ)^3) * adjointFiniteCost (places j i) (cost j i)
        (∀ v, param v = ![1,(k v:ℝ)-1,(k v:ℝ)]) ∧
        cond u = N * (∏ v, ∏ j, (3 + |param v j|)) ∧ ‖ε‖ = 1 ∧ 0 ≤ b ∧
        (∀ z : ℂ, -1 < z.re → z.re < 2 → ‖full u z‖ ≤ bound * Real.exp (b * ‖z‖^2)) ∧
        ∀ z : ℂ, z.re = -1 → z ≠ -1 →
          (N:ℂ)^(z/2) * adjointGammaFactor k z * full u z =
            ε * ((N:ℂ)^((1-z)/2) * adjointGammaFactor k (1-z) * full u (1-z)))) ∧
    (∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw, Differentiable ℂ (f k i) ∧
      adjointDetRay E (α₀ k i) (harmonicScalarExtension (pol k i)) (f k i)) ∧
    (∀ᶠ k in atTop, ∀ i ∈ ρ k,
      (cusp (lifts k i) → f k i = full (lifts k i)) ∧
      (¬ cusp (lifts k i) → f k i = other k i) ∧
      harmonicFullLocal E α₀ k i (pol k i) = harmonicFullLocal E α₀ k (tw i) (pol k (tw i)) ∧
      f k i = f k (tw i)) := by
  obtain ⟨T,m,supp,mem,depth,build⟩ := harmonic_fixed_cost E η Y₀ x H D Q K₀
    t r hr χ hs fc V inter sep exh fell irr bls N hN support γ e d ρ row mult
  refine ⟨T,m,supp,mem,depth,?_⟩
  intro X Λ cusp central cond family full criterion entire pol other places cost lifts c
  obtain ⟨f,chooseF⟩ := harmonic_lift_entire E η Y₀ x H D Q
    t r hr χ hs fc V inter N hN support γ e d ρ tw row classes ht
    cusp central cond family full criterion entire lifts other pol
  refine ⟨f,?_⟩
  intro witness parameters analytic
  suffices common : ∀ᶠ k in atTop,
      (∀ i ∈ ρ k,
        (cusp (lifts k i) → f k i = full (lifts k i)) ∧
        (¬ cusp (lifts k i) → f k i = other k i) ∧
        Differentiable ℂ (f k i) ∧ Differentiable ℂ (f k (tw i)) ∧
        adjointDetRay E (α₀ k i) (harmonicScalarExtension (pol k i)) (f k i) ∧
        adjointDetRay E (α₀ k (tw i)) (harmonicScalarExtension (pol k (tw i))) (f k (tw i)) ∧
        harmonicFullLocal E α₀ k i (pol k i) = harmonicFullLocal E α₀ k (tw i) (pol k (tw i)) ∧
        f k i = f k (tw i)) by
    refine ⟨?_,?_,?_,?_⟩
    · filter_upwards [common,parameters] with k hk hp
      intro i hi
      obtain ⟨_,_,_,df,ray,image,_⟩ := hk i hi
      exact ⟨(hp i hi).1,(hp i hi).2.1,ray,image,df⟩
    · filter_upwards [common,parameters,witness,analytic] with k hk hp hw ha
      obtain ⟨ray,_,classify⟩ := build X Λ cusp k (lifts k) hw
      have paired (i) (hi : i ∈ ρ k) :=
        (hk i hi).2.2
      obtain ⟨_,exceptional,regular⟩ := classify central cond family full (pol k) (f k)
        (places k) (cost k) tw criterion entire
        (fun i hi => ⟨(hp i hi).1,(hp i hi).2.1,(paired i hi).1,(paired i hi).2.2.1⟩) ha
      exact ⟨ray,exceptional,regular⟩
    · filter_upwards [common] with k hk
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      obtain ⟨_,_,_,df,_,ray,_⟩ := hk i hi
      exact ⟨df,ray⟩
    filter_upwards [common] with k hk
    intro i hi
    obtain ⟨cus,bad,_,_,_,_,loc,eq⟩ := hk i hi
    exact ⟨cus,bad,loc,eq⟩
  filter_upwards [parameters,analytic] with k hp ha
  intro i hi
  obtain ⟨sub,wd,_⟩ := hp i hi
  obtain ⟨cus,bad,df,dg,ray,image,_,_,_,_,_,_,_,_,_,_,_,loc,eq,_⟩ :=
    chooseF k (fun j hj => ⟨fun h => ⟨(ha j hj h).1,(ha j hj h).2.1⟩,(hp j hj).2.2⟩)
      i hi (places k i) (cost k i) sub wd
  exact ⟨cus,bad,df,dg,ray,image,loc,eq⟩

end QuadraticTwists.Hilbert.Hecke
