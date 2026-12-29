import HilbertHarmonicExtensionRows
import HilbertHarmonicOriginalAdjoint

/-! §29, lines 6845–6878. Fix the lift and the original local polynomials
throughout ray classification. Identify the full adjoint by continuation
from the common right ray on the cuspidal complement. -/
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

omit [IsTotallyReal F] [Countable F] in
theorem harmonic_fixed_ray_eq (a : P → ℂˣ) (pol : P → ℂ → ℂ)
    (model : harmonicAdjointPolynomials E pol) (f g : ℂ → ℂ)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (ray : harmonicOriginalRay E a pol f)
    (full : adjointDetRay E a (harmonicScalarExtension pol) g) : f = g := by
  obtain ⟨B,hB⟩ := (harmonic_original_lift_ray E a pol f model ray).2
  obtain ⟨C,hC⟩ := full
  funext z
  refine (hf.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_frequently_eq
    (hg.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (Set.mem_univ _)
    (mixed_real_ray_freq (max B C) ?_) (Set.mem_univ z)
  intro t ht
  exact (hB t (max_lt_iff.mp ht).1).trans (hC t (max_lt_iff.mp ht).2).symm

theorem harmonic_fixed_ray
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
    ∀ (level : P → ℝ) (central : Λ → ℝ → ℂ) (cond : Λ → ℝ)
      (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ)
      (pol : ι → P → ℂ → ℂ) (f : ι → ℂ → ℂ),
    (∀ B u, u ∈ family B ↔ cusp u ∧ (∀ y : ℝ, 0 < y → central u y = 1) ∧ cond u ≤ B) →
    (∀ B u, u ∈ family B → Differentiable ℂ (full u)) →
    (∀ i ∈ ρ j, Differentiable ℂ (f i) ∧ harmonicOriginalRay E (α₀ j i) (pol i) (f i)) →
    (∀ i ∈ bad, harmonicAdjointPolynomials E (pol i)) →
    (let k := k₀ j
      let a := α₀ j
      ∀ i ∈ ρ j, let u := lift i
        cusp u → (∀ y : ℝ, 0 < y → central u y = 1) ∧
        adjointDetRay E (a i) (harmonicScalarExtension (pol i)) (full u) ∧
        ∃ (T : Finset P) (A : P → ℝ) (param : InfinitePlace F → Fin 3 → ℝ) (ε : ℂ) (bound b : ℝ),
        let N := ((Int.natAbs (NumberField.discr F):ℝ)^3) * adjointFiniteCost T A
        E ⊆ T ∧ (∀ w ∈ T, harmonicSharedParameter w (A w) (if w ∈ E then level w else 0) (pol i w) (w ∈ E)) ∧
        (∀ v, param v = ![1,(k v:ℝ)-1,(k v:ℝ)]) ∧
        cond u = N * (∏ v, ∏ j, (3 + |param v j|)) ∧ ‖ε‖ = 1 ∧ 0 ≤ b ∧
        (∀ z : ℂ, -1 < z.re → z.re < 2 → ‖full u z‖ ≤ bound * Real.exp (b * ‖z‖^2)) ∧
        ∀ z : ℂ, z.re = -1 → z ≠ -1 →
          (N:ℂ)^(z/2) * adjointGammaFactor k z * full u z =
            ε * ((N:ℂ)^((1-z)/2) * adjointGammaFactor k (1-z) * full u (1-z))) →
    (∀ i ∈ ρ j, harmonicAdjointPolynomials E (pol i) ∧
      harmonicOriginalRay E (α₀ j i) (pol i) (f i)) ∧
      let k := k₀ j
      (∀ i ∈ ρ j, i ∈ bad → Differentiable ℂ (f i)) ∧
      (∀ i ∈ ρ j \ bad, let u := lift i
        cusp u ∧ (∀ y : ℝ, 0 < y → central u y = 1) ∧
        f i = full u ∧
        ∃ (T : Finset P) (A : P → ℝ) (param : InfinitePlace F → Fin 3 → ℝ) (ε : ℂ) (bound b : ℝ),
        let N := ((Int.natAbs (NumberField.discr F):ℝ)^3) * adjointFiniteCost T A
        E ⊆ T ∧ (∀ w ∈ T, adjointWDRealization (A w) (if w ∈ E then level w else 0)) ∧
        (∀ v, param v = ![1,(k v:ℝ)-1,(k v:ℝ)]) ∧
        cond u = N * (∏ v, ∏ j, (3 + |param v j|)) ∧ ‖ε‖ = 1 ∧ 0 ≤ b ∧
        (∀ z : ℂ, -1 < z.re → z.re < 2 → ‖full u z‖ ≤ bound * Real.exp (b * ‖z‖^2)) ∧
        ∀ z : ℂ, z.re = -1 → z ≠ -1 →
          (N:ℂ)^(z/2) * adjointGammaFactor k z * full u z =
            ε * ((N:ℂ)^((1-z)/2) * adjointGammaFactor k (1-z) * full u (1-z))) := by
  obtain ⟨T,m,supp,mem,depth,build⟩ := harmonic_ideal_ray_row E η Y₀ x H D Q K₀
    (fun a => harmonicBelow F (K₀ a)) (fun a p _ => harmonic_below_finite F (K₀ a) p)
    t r hr χ hs fc V inter sep exh fell irr bls N hN support γ e d ρ row mult
  refine ⟨T,m,supp,?_,depth,?_⟩
  · intro a u
    rw [mem]
    constructor
    · exact fun h => ⟨_,h,(harmonic_below_dvd F (K₀ a) u _).mp rfl⟩
    rintro ⟨v,hv,dvd⟩
    exact ((harmonic_below_dvd F (K₀ a) u v).mpr dvd).symm ▸ hv
  intro X Λ cusp j lift input
  obtain ⟨ω,agree,induces,arch,same,eq,ram,unique,dihedral⟩ := input
  let bad := (ρ j).filter fun i => ¬ cusp (lift i)
  have good (i) (hi : i ∈ ρ j \ bad) : cusp (lift i) := by
    by_contra h
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
  have ray : harmonicRayRow E K₀ m X (ρ j) bad lift := by
    let rel := fun a θ i => i ∈ bad ∧ induces a θ i
    refine build X Λ j bad lift (filter_subset _ _) ω agree same
      (fun i hi h hh => eq i (mem_sdiff.mp hi).1 h (mem_sdiff.mp hh).1 (good i hi) (good h hh))
      (fun i hi h hh => ram i (mem_sdiff.mp hi).1 h (mem_sdiff.mp hh).1 (good i hi) (good h hh))
      rel arch ?_ ?_
    · intro a θ i h hi hh
      obtain ⟨i₀,i₁⟩ := mem_filter.mp hi.1
      obtain ⟨h₀,h₁⟩ := mem_filter.mp hh.1
      exact unique a θ i h i₀ h₀ i₁ h₁ hi.2 hh.2
    intro i hi
    obtain ⟨i₀,i₁⟩ := mem_filter.mp hi
    obtain ⟨a,ne,wit,sign,θ,ν,ind,factor,smooth,form⟩ := dihedral i i₀ i₁
    exact ⟨a,ne,wit,sign,θ,ν,⟨hi,ind⟩,factor,smooth,form⟩
  refine ⟨ray,?_,?_⟩
  · intro i
    simp [bad]
    exact Or.inl
  intro level central cond family full pol f criterion entire orig exceptional analytic
  have model (i) (hi : i ∈ ρ j) : harmonicAdjointPolynomials E (pol i) := by
    by_cases h : i ∈ bad
    · exact exceptional i h
    have hu := good i (mem_sdiff.mpr ⟨hi,h⟩)
    obtain ⟨_,_,S,B,_,_,_,_,sub,wd,_⟩ := analytic i hi hu
    exact (harmonic_shared_adjoint E S sub B level (pol i) wd).1
  refine ⟨fun i hi => ⟨model i hi,(orig i hi).2⟩,fun i hi _ => (orig i hi).1,?_⟩
  intro i hi
  have hm := (mem_sdiff.mp hi).1
  obtain ⟨cent,det,S,B,param,ε,bound,b,sub,wd,shifts,ac,unit,hb,ord,fe⟩ :=
    analytic i hm (good i hi)
  have hg := entire (cond (lift i)) (lift i) ((criterion _ _).mpr ⟨good i hi,cent,le_rfl⟩)
  have ident := harmonic_fixed_ray_eq E (α₀ j i) (pol i) (model i hm) (f i) (full (lift i))
    (orig i hm).1 hg (orig i hm).2 det
  have realize := (harmonic_shared_adjoint E S sub B level (pol i) wd).2.2.1
  exact ⟨good i hi,cent,ident,S,B,param,ε,bound,b,sub,realize,
    shifts,ac,unit,hb,ord,fe⟩

end QuadraticTwists.Hilbert.Hecke
