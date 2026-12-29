import HilbertHarmonicRootAssembly
import HilbertHarmonicBlockIdentification
import HilbertHarmonicFixedConductor

/-! §24, lines 5516–5519. One cuspidal spectrum for arbitrary finite
enlargements, with admission by a holomorphic vector in the block. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] trace_product_haar trace_product_right
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
variable (E : Finset (FinitePlace F))
  (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    {ι : Type}

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
local notation "S₀" => mixedPrimeSet E
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst axisMeas axisInv hHaar
local notation "m" => finitePGLHaar F
local notation "Ω" => traceVolume m η
local notation "C" => continuousClasses Ω
local notation "H₀" => Lp ℂ 2 Ω
attribute [local instance] projMeas projBorel


variable (Y : ∀ w : FinitePlace F, HarmonicKirillovData w)
    (x : ∀ w, ι → (harmonicKirillovPlace w (Y w)).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (D₀ : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y w)))
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (v : InfinitePlace F) (hh : ∀ k j, 2 ≤ H k j)
variable (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (ha : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
attribute [local instance] localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar

local notation "M₀" => (fun w => harmonicKirillovPlace w (Y w))
local notation "α" => (fun (_ : ℕ) i w => harmonicClassAlpha w (M₀ w) (D₀ w) (x w i))
local notation "a₁" => (fun i w => harmonicClassFirst w (M₀ w) (D₀ w) (x w i))
local notation "a₂" => (fun i w => harmonicClassSecond w (M₀ w) (D₀ w) (x w i))


local notation "n₀" => (fun k j => 2*H k j-1)
local notation "adm" => (fun k i => ∃ y ∈ Q i, y ∈ harmonicArchSpace η (n₀ k) ∧ y ≠ 0)
local notation "W₀" => (fun k => harmonicLevelSum η (n₀ k))

/-- Finite tensor realizations without level bounds or a spectral exhaustion assumption. -/
def harmonicFiniteRealization (B : ∀ w ∈ E, SpectralTest (M₀ w).D (M₀ w).h)
    (k : ℕ) : Prop :=
      let T := fun w hw => { harmonicKirillovPlace w (Y w) with B := B w hw }
      let component := fun w (_ : w ∈ E) => x w
      let K := ∏ j, 2 * (H k j:ℝ)
      let n := fun j => 2*H k j-1
      let sat := fun i (q : Places (mixedPrimeSet E) K) => 2 * (α k i (goodPlace q) : ℂ).re
      ∀ p : Finset ι, (∀ i ∈ p, adm k i ∧ ∀ w ∉ E, ((D₀ w).label (x w i)).1 = 0) →
      ∃ M : PacketModel E mixedTraceChar T component p (fun _ => 0) sat η n H₀,
      M.ρ = traceRight m η ∧ (∀ i u, M.vector i u ∈ Q i.val) ∧
      (∀ (i : p) (j : Places (mixedPrimeSet E) K), let w := goodPlace j
        ∃ U : (M.good i j).X →ₗᵢ[ℂ] (harmonicKirillovPlace w (Y w)).D.X (x w i.val),
          ∀ g z, U ((M.good i j).ρ g z) = (harmonicKirillovPlace w (Y w)).D.ρ (x w i.val) g (U z)) ∧
      (∀ (i : p) (j : V), let D := M.arch i j
        ∃ (Z : Type) (_ : AddCommGroup Z) (_ : Module ℂ Z) (_ : UniformSpace Z)
          (_ : IsUniformAddGroup Z) (_ : ContinuousSMul ℂ Z) (_ : BaireSpace Z)
          (_ : FirstCountableTopology Z) (σ : RealPGL →* Module.End ℂ Z) (e : Z) (T₀ : Z →ₗ[ℂ] D.X),
          Continuous T₀ ∧ T₀ e = D.v ∧ (∀ g z, T₀ (σ g z) = D.ρ g (T₀ z)) ∧
          (∀ z, ∃ f : RealPGL → ℂ, Continuous f ∧ Integrable f (η j) ∧
            T₀ z = ∫ g, f g • D.ρ g D.v ∂η j) ∧
          (∀ z, M.pure i (fun w => (T w.val w.property).h (component w.val w.property i.val))
            (fun k => (M.good i k).v) (Function.update (fun k => (M.arch i k).v) j (T₀ z)) ∈ C) ∧
          ∀ d f : Z →L[ℂ] ℂ,
            (∀ b : ℝ, ∀ z, d (σ (realClass (axisUnit b)) z) = charOne b * d z) →
            (∀ b : ℝ, ∀ z, f (σ (realClass (axisUnit b)) z) = charOne b * f z) →
            ∀ z w, d z * f w = d w * f z)

include axis ha v hh in
theorem harmonic_uniform_shell (Z : ι → ℂ → ℂ)
    (spec : HarmonicSpectrum (traceRight m η) (harmonicCuspSpace m η ξ s) Q)
    (slice : ∀ k i, adm k i → ∀ w, harmonicHasSlice w (M₀ w) m η (Q i) (x w i))
    (analytic : ∀ k i, adm k i →
      Differentiable ℂ (Z i) ∧ ∃ c d, harmonicFullRay c d (Z i) ∧
        ∀ w, harmonicNewRoots w (M₀ w) (D₀ w) (x w i) (c w) (d w))
    (principal : ∀ w ∉ E, ∀ β : ℂˣ,
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ) →
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ)⁻¹ →
      ∀ W : Submodule ℂ (LocalPGL (fieldAt w) → ℂ), W ≠ ⊥ →
      (∀ f ∈ W, harmonicSmoothInduced w β f) →
      (∀ g : LocalPGL (fieldAt w), ∀ f ∈ W, (fun x => f (x*g)) ∈ W) →
      ∀ f, harmonicSmoothInduced w β f → f ∈ W)
    (ind : ∀ w ∉ E, harmonicUnitaryInductionCriterion w (harmonicKirillovPlace w (Y w)))
    (exh : ∀ w ∉ E, harmonicExhaustiveTemperedDual w (harmonicKirillovPlace w (Y w)))
    (simple : ∀ w, ∀ σ, harmonicHilbertIrred (harmonicKirillovPlace w (Y w)).D σ)
    (bern : ∀ w : P, harmonicBernsteinBound w)

    (dim : ∀ k, ∀ J : Ideal (𝓞 F), J ≠ 0 → FiniteDimensional ℂ
      (KLFixed η (harmonicArchSpace η (n₀ k)) J))
    (model : ∀ k j, harmonicDiskModel (η j) (n₀ k j))
    (bound : ∀ k, ∀ w ∉ E, ∀ N : Ideal (𝓞 F), harmonicLevelBound w η (n₀ k) N ⊤)
    (realize : ∀ T : Finset P, E ⊆ T → ∀ B, ∀ᶠ k in atTop,
      harmonicFiniteRealization T η Y x H D₀ Q B k) :
    let L := fun T (_ : ℕ) i => harmonicIncomplete T (a₁ i) (a₂ i) (Z i)
    let raw := fun T => ∀ B, ∀ᶠ k in atTop, harmonicBaseRaw T η ξ M₀ x H α W₀
      (fun _ => Q) D₀ hh adm (L T) B k
    (∀ (_ : ℕ) i j, j ≠ i → ∀ y ∈ Q i, ∀ z ∈ Q j, ⟪y,z⟫_ℂ = 0) ∧
    (∀ T : Finset P, E ⊆ T → raw T) ∧
    raw E ∧ (∀ᶠ R in atTop, raw (adjointCutoff E R)) := by
  intro L raw
  have domain : (ξ.restrict s).real Set.univ = 1 := by
    simp [measureReal_def,trace_domain_mass_one ξ ha axis]
  have red (i) : harmonicReducing η (Q i) := ⟨spec.closed i,spec.inv i⟩
  have irr (i) : ∀ Y, Y ≤ Q i → Y ≠ ⊥ → harmonicReducing η Y → Y = Q i :=
    fun Y sub ne h => spec.irr i Y sub ne h.1 h.2
  have all (T : Finset P) (sub : E ⊆ T) : raw T := by
    intro B
    filter_upwards [realize T sub B] with k hk
    have hj : 1 < n₀ k v + 1 := by
      have := hh k v
      change 1 < 2*H k v - 1 + 1
      omega
    have detect (R : ↥T → ℕ) (_ : ∀ w, 2 ≤ R w) (X : Submodule ℂ H₀)
        (hr : harmonicReducing η X)
        (hi : ∀ Y, Y ≤ X → Y ≠ ⊥ → harmonicReducing η Y → Y = X)
        (hit : ∃ y ∈ KLFixed η (harmonicArchSpace η (n₀ k)) (wwLevelIdeal T R),
          y ∈ X ∧ y ≠ 0) :
        ∃ i, X = Q i ∧ (adm k i ∧ ∀ w ∉ T, ((D₀ w).label (x w i)).1 = 0) ∧
          ∀ w : T, ((D₀ w.val).label (x w.val i)).1 ≤ R w := by
      obtain ⟨i,rfl,_⟩ := harmonic_level_block η (n₀ k) ξ axis domain v hj Q spec _ X hr hi hit
      obtain ⟨z,hz,hq,hn⟩ := hit
      have ha' : adm k i := ⟨z,hq,hz.1,hn⟩
      obtain ⟨outside,inside⟩ := harmonic_fixed_bounds T M₀ D₀ R η (fun w => x w i)
        (Q i) (harmonicArchSpace η (n₀ k)) (red i) (irr i) (slice k i ha') ⟨z,hq,hz,hn⟩
      exact ⟨i,rfl,⟨ha',outside⟩,inside⟩
    have away : ∀ w ∉ T, w ∉ E := fun _ hw he => hw (sub he)
    obtain ⟨trace,packet⟩ := harmonic_root_assembly T η Y x H (fun _ => Q) D₀ adm Z B k
      (fun i hi _ => analytic k i hi) (model k) (dim k)
      (fun _ _ w hw => bound k w (away w hw) _) detect hk
    exact harmonic_root_shell T η v ξ s axis ha Y x H α (fun _ => Q) D₀ hh adm (L T) B k
      (fun w hw => principal w (away w hw)) (fun w hw => ind w (away w hw))
      (fun w hw => exh w (away w hw)) (fun w _ => simple w) (fun w _ => bern w)
      (dim k) (model k) (fun i _ => red i) (fun i _ => irr i)
      (fun i hi w _ => slice k i hi w) trace packet
  exact ⟨fun _ i j h => spec.orth i j (Ne.symm h),all,all E (Finset.Subset.refl _),
    Eventually.of_forall fun R => all (adjointCutoff E R) Finset.subset_union_left⟩

end QuadraticTwists.Hilbert.Hecke
