import HilbertHarmonicFixedRay
import HilbertHarmonicTwistedNorm

/-! §29, lines 6845–6878. Keep the paired parameter costs on the
original row when passing from ray data to the lift classification. -/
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

theorem harmonic_fixed_cost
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
    (mult : ∀ k, ∀ i ∈ ρ k, ∀ j ∈ ρ k, (∀ v, x v i = x v j) → i = j) :
    ∃ (T : ∀ a, Finset (FinitePlace (K₀ a))) (m : ∀ a, FinitePlace (K₀ a) → ℕ),
      (∀ a, ∀ u ∉ T a, m a u = 0) ∧
      (∀ a u, u ∈ T a ↔ ∃ v ∈ E,
        u.maximalIdeal.asIdeal ∣ v.maximalIdeal.asIdeal.map (algebraMap (𝓞 F) (𝓞 (K₀ a)))) ∧
      (∀ a u, m a u = 2 * localExponent N (harmonicBelow F (K₀ a) u)) ∧

    ∀ (X : Finset Xχ) (Λ : Type) (cusp : Λ → Prop) (j : ℕ) (lift : ι → Λ),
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
        ((D (harmonicBelow F (K₀ a) w)).label (x (harmonicBelow F (K₀ a) w) i)).1)) →
    let bad := (ρ j).filter fun i => ¬ cusp (lift i)
    harmonicRayRow E K₀ m X (ρ j) bad lift ∧
    (∀ i, i ∈ ρ j \ bad ↔ i ∈ ρ j ∧ cusp (lift i)) ∧
    ∀ (central : Λ → ℝ → ℂ) (cond : Λ → ℝ)
      (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ)
      (pol : ι → P → ℂ → ℂ) (f : ι → ℂ → ℂ)
      (places : ι → Finset P) (cost : ι → P → ℝ) (tw : ι → ι),
    (∀ B u, u ∈ family B ↔ cusp u ∧ (∀ y : ℝ, 0 < y → central u y = 1) ∧ cond u ≤ B) →
    (∀ B u, u ∈ family B → Differentiable ℂ (full u)) →
    (∀ i ∈ ρ j, E ⊆ places i ∧
      (∀ w ∈ places i, harmonicPairedParameter w (cost i w)
        (if w ∈ E then (localExponent N w : ℝ) else 0) (pol i w) (pol (tw i) w) (w ∈ E)) ∧
      Differentiable ℂ (f i) ∧ adjointDetRay E (α₀ j i) (harmonicScalarExtension (pol i)) (f i)) →
    (let k := k₀ j
      let a := α₀ j
      ∀ i ∈ ρ j, let u := lift i
        cusp u → (∀ y : ℝ, 0 < y → central u y = 1) ∧
        adjointDetRay E (a i) (harmonicScalarExtension (pol i)) (full u) ∧
        ∃ (param : InfinitePlace F → Fin 3 → ℝ) (ε : ℂ) (bound b : ℝ),
        let N := ((Int.natAbs (NumberField.discr F):ℝ)^3) * adjointFiniteCost (places i) (cost i)
        (∀ v, param v = ![1,(k v:ℝ)-1,(k v:ℝ)]) ∧
        cond u = N * (∏ v, ∏ j, (3 + |param v j|)) ∧ ‖ε‖ = 1 ∧ 0 ≤ b ∧
        (∀ z : ℂ, -1 < z.re → z.re < 2 → ‖full u z‖ ≤ bound * Real.exp (b * ‖z‖^2)) ∧
        ∀ z : ℂ, z.re = -1 → z ≠ -1 →
          (N:ℂ)^(z/2) * adjointGammaFactor k z * full u z =
            ε * ((N:ℂ)^((1-z)/2) * adjointGammaFactor k (1-z) * full u (1-z))) →
    (∀ i ∈ ρ j, adjointFiniteCost (places i) (cost i) ≤
      adjointFiniteCost E (fun w => 4 * (localExponent N w : ℝ)) ∧
      harmonicAdjointPolynomials E (pol i) ∧
      harmonicOriginalRay E (α₀ j i) (pol i) (f i)) ∧
      let k := k₀ j
      (∀ i ∈ ρ j, i ∈ bad → Differentiable ℂ (f i)) ∧
      (∀ i ∈ ρ j \ bad, let u := lift i
        cusp u ∧ (∀ y : ℝ, 0 < y → central u y = 1) ∧
        f i = full u ∧
        ∃ (param : InfinitePlace F → Fin 3 → ℝ) (ε : ℂ) (bound b : ℝ),
        let N := ((Int.natAbs (NumberField.discr F):ℝ)^3) * adjointFiniteCost (places i) (cost i)
        (∀ v, param v = ![1,(k v:ℝ)-1,(k v:ℝ)]) ∧
        cond u = N * (∏ v, ∏ j, (3 + |param v j|)) ∧ ‖ε‖ = 1 ∧ 0 ≤ b ∧
        (∀ z : ℂ, -1 < z.re → z.re < 2 → ‖full u z‖ ≤ bound * Real.exp (b * ‖z‖^2)) ∧
        ∀ z : ℂ, z.re = -1 → z ≠ -1 →
          (N:ℂ)^(z/2) * adjointGammaFactor k z * full u z =
            ε * ((N:ℂ)^((1-z)/2) * adjointGammaFactor k (1-z) * full u (1-z))) := by

  obtain ⟨T,m,supp,mem,depth,build⟩ := harmonic_fixed_ray E η Y₀ x H D Q K₀
    t r hr χ hs fc V inter sep exh fell irr bls N hN support γ e d ρ row mult
  refine ⟨T,m,supp,mem,depth,?_⟩
  intro X Λ cusp j lift arithmetic
  obtain ⟨ray,good,identify⟩ := build X Λ cusp j lift arithmetic
  refine ⟨ray,good,?_⟩
  intro central cond family full pol f places cost tw criterion entire paired analytic
  let level := fun w => (localExponent N w : ℝ)
  have shared (i) (hi : i ∈ ρ j) (w) (hw : w ∈ places i) :=
    (harmonic_paired_parameter w _ _ _ _ _ ((paired i hi).2.1 w hw)).1
  have localData (i) (hi : i ∈ ρ j) :=
    harmonic_shared_adjoint E (places i) (paired i hi).1 (cost i) level (pol i) (shared i hi)
  have orig (i) (hi : i ∈ ρ j) : Differentiable ℂ (f i) ∧
      harmonicOriginalRay E (α₀ j i) (pol i) (f i) :=
    ⟨(paired i hi).2.2.1,harmonic_tracefree_ray E _ _ _ (paired i hi).2.2.2⟩
  obtain ⟨models,dihedral,regular⟩ :=
    identify level central cond family full pol f criterion entire orig
      (fun i hi => (localData i (mem_filter.mp hi).1).1) (by
        intro k a i hi u hu
        obtain ⟨cen,det,param,ε,B,b,rest⟩ := analytic i hi hu
        exact ⟨cen,det,places i,cost i,param,ε,B,b,(paired i hi).1,shared i hi,rest⟩)
  refine ⟨fun i hi => ⟨(localData i hi).2.2.2,models i hi⟩,dihedral,?_⟩
  intro i hi
  obtain ⟨hu,cen,eq,_⟩ := regular i hi
  exact ⟨hu,cen,eq,(analytic i (mem_sdiff.mp hi).1 hu).2.2⟩

end QuadraticTwists.Hilbert.Hecke
