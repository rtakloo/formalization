import HilbertHarmonicOriginalRay
import HilbertHarmonicOpenRay

/-! §29, lines 6845–6855 and 6869–6878. Ray data for the original
ideal-level rows from individual equal-lift and induction witnesses. -/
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

/-- The central character and finite-place laws of a continuous twist. -/
def harmonicContinuousWitness (ω : ι → Xχ) (χ : Xχ) (i j : ι) : Prop :=
    Continuous χ ∧ (∀ z, ω j z = χ (z^2) * ω i z) ∧
      ∀ v, ∃ U : (L v).D.X (x v i) ≃ₗᵢ[ℂ] (L v).D.X (x v j),
        ∀ (g : InvertibleAt v) (y : I₀), (∀ l, 0 < (mellinRealUnit l y).val) →
          (mellinFiniteUnit v y).val = g.val.det → (∀ l ≠ v, mellinFiniteUnit l y = 1) →
          ∀ z, (L v).D.ρ (x v j) ((L v).H.e (projAt v g)) (U z) =
            (χ (y:mellinClass F)).val • U ((L v).D.ρ (x v i) ((L v).H.e (projAt v g)) z)

omit [Countable F] in
theorem harmonic_continuous_witness_ray (ω : ι → Xχ) (χ : Xχ) (i j : ι)
    (same : ω i = ω j) (witness : harmonicContinuousWitness Y₀ x ω χ i j) :
    (∀ z, χ z ^ 2 = 1) ∧
    ∃ (U : Finset P) (n : P → ℕ), (∀ w ∉ U, n w = 0) ∧
      ∀ y : I₀, adjointRayIdele n y → χ (y : mellinClass F) = 1 := by
  have sq (z) : χ z ^ 2 = 1 := by
    have h := witness.2.1 z
    rw [← same,map_pow] at h
    exact mul_right_cancel (h.symm.trans (one_mul _).symm)
  exact ⟨sq,harmonic_open_ray χ witness.1 sq⟩

/-- The induction map need only assign a unique representation to a
given inducing character. There is no global choice of inducing data. -/
theorem harmonic_ideal_ray_row
    (K₀ : Xχ → Type) [∀ e, Field (K₀ e)] [∀ e, NumberField (K₀ e)]
    (below : ∀ e, FinitePlace (K₀ e) → P)
    (finite : ∀ e, ∀ p ∈ E, {u | below e u = p}.Finite)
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
      (∀ a u, u ∈ T a ↔ below a u ∈ E) ∧
      (∀ a u, m a u = 2 * localExponent N (below a u)) ∧
    ∀ (X : Finset Xχ) (Λ : Type) (k : ℕ) (bad : Finset ι) (lift : ι → Λ), bad ⊆ ρ k →
    ∀ (ω : ι → Xχ) (agree : ι → ι → P → Prop),
    (∀ i ∈ ρ k, ∀ j ∈ ρ k, ω i = ω j) →
    (∀ i ∈ ρ k \ bad, ∀ j ∈ ρ k \ bad, lift i = lift j → ∀ᶠ w in cofinite, agree i j w) →
    (∀ i ∈ ρ k \ bad, ∀ j ∈ ρ k \ bad, (∀ᶠ w in cofinite, agree i j w) →
      ∃ ψ, harmonicContinuousWitness Y₀ x ω ψ i j) →
    ∀ (induces : ∀ a, (mellinClass (K₀ a) →* ℂˣ) → ι → Prop)
      (arch : ∀ a, (InfinitePlace F → Bool) → InfiniteAdeleRing (K₀ a) → ℂˣ),
    (∀ a θ i j, induces a θ i → induces a θ j → i = j) →
    (∀ i ∈ bad, ∃ a : Xχ, a ≠ 1 ∧ harmonicContinuousWitness Y₀ x ω a i i ∧
      ∃ (sign : InfinitePlace F → Bool) (θ : mellinClass (K₀ a) →* ℂˣ)
        (ν : ∀ w : FinitePlace (K₀ a), (fieldAt w)ˣ →* ℂˣ),
      induces a θ i ∧
      (∀ y : (AdeleRing (𝓞 (K₀ a)) (K₀ a))ˣ,
        θ (y : mellinClass (K₀ a)) = arch a sign y.val.1 * ∏ᶠ w, ν w (mellinFiniteUnit w y)) ∧
      (∀ w, ∀ᶠ z in 𝓝 (1 : (fieldAt w)ˣ), ν w z = 1) ∧
      ∀ w, harmonicInducingFormula (below a w) w (ν w)
        ((D (below a w)).label (x (below a w) i)).1) →
    harmonicRayRow E K₀ m X (ρ k) bad lift := by
  have data := harmonic_character_relative E Y₀ D t r hr χ hs fc V inter sep exh fell irr bls
  have out (w : P) (hw : w ∉ E) : localExponent N w = 0 := by
    by_contra h
    exact hw (support w ((Associates.count_ne_zero_iff_dvd hN w.maximalIdeal.irreducible).mp h))
  obtain ⟨T,m,supp,mem,depth,build⟩ := harmonic_original_ray E η Y₀ x H D Q K₀ below finite
    t r data (localExponent N) γ e d out ρ row mult
  refine ⟨T,m,supp,mem,depth,?_⟩
  intro X Λ k bad lift sub ω agree same equal ram induces arch unique dihedral
  choose! ext ne self sign θ ν ind factor smooth formula using dihedral
  have law (ψ i j) (hi : i ∈ ρ k) (hj : j ∈ ρ k)
      (h : harmonicContinuousWitness Y₀ x ω ψ i j) :=
    harmonic_continuous_witness_ray Y₀ x ω ψ i j (same i hi j hj) h
  refine (build Λ X k bad lift sub ω (harmonicContinuousWitness Y₀ x ω) agree same equal ram
    (fun ψ i j hi hj h => ⟨h.2.1,(law ψ i j hi hj h).2,h.2.2⟩)
    ext (fun i hi => ⟨ne i hi,self i hi⟩) sign ?_).2
  intro a _ _ s _
  have pick (i) (hi : i ∈ s) :
      ∃ (b : mellinClass (K₀ a) →* ℂˣ)
        (p : ∀ w : FinitePlace (K₀ a), (fieldAt w)ˣ →* ℂˣ),
      induces a b i ∧
      (∀ y : (AdeleRing (𝓞 (K₀ a)) (K₀ a))ˣ,
        b (y : mellinClass (K₀ a)) = arch a (sign i) y.val.1 * ∏ᶠ w, p w (mellinFiniteUnit w y)) ∧
      (∀ w, ∀ᶠ z in 𝓝 (1 : (fieldAt w)ˣ), p w z = 1) ∧
      ∀ w, harmonicInducingFormula (below a w) w (p w)
        ((D (below a w)).label (x (below a w) i)).1 := by
    obtain ⟨hb,eq⟩ := mem_filter.mp hi
    subst a
    exact ⟨θ i,ν i,ind i hb,factor i hb,smooth i hb,formula i hb⟩
  choose! b p gives globalLaw localLaw localFormula using pick
  refine ⟨b,arch a,p,?_,globalLaw,localLaw,localFormula⟩
  intro i hi j hj eq
  exact unique a _ i j (gives i hi) (eq.symm ▸ gives j hj)

end QuadraticTwists.Hilbert.Hecke
