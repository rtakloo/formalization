import HilbertHarmonicUniformShell
import HilbertHarmonicDiskContinuity
import HilbertHarmonicSpectralBound

/-! §24, lines 5516–5519. Fixed lowest tensors and smooth real slots
give the same spectral family for every choice of local test. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open scoped ContDiff Classical ComplexConjugate nonZeroDivisors InnerProductSpace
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


/-- Tensor data on finite subsets before choosing any local test. -/
def harmonicDiskTensors (k : ℕ) : Prop :=
      let T := fun w (_ : w ∈ E) => harmonicKirillovPlace w (Y w)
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
      (∀ i : p, ∃ φ : TraceQuotient F → ℂ, Continuous φ ∧
        ⇑(M.vector i (fun w => (T w.val w.property).h (component w.val w.property i.val))) =ᵐ[Ω] φ ∧
        ∃ b : ℝ, ∀ y, ‖φ y‖ ≤ b) ∧
      (∀ (i : p) (j : V), let D := M.arch i j
        ∃ basis : HilbertBasis (Bool × ℕ) ℂ D.X,
        (∀ b q θ, ttDiskOrbit D.ρ (basis (b,q)) θ =
          Complex.exp (θ*ttDiskRate (n j) b q) • basis (b,q)) ∧
        (∀ (b : Bool) (g : RealMatˣ), 0 < g.val.det → ∀ (c : Bool) (q : ℕ),
          ⟪D.ρ (realClass (if b then realFlip*g else g)) D.v,basis (c,q)⟫_ℂ =
            if b = c then ⟪D.ρ (realClass g) D.v,D.v⟫_ℂ *
              (ttDiskFactor (n j) q * (realDen (realFlip*g).val / realDen g.val)^q) else 0) ∧
        ∃ (Z : Type) (_ : AddCommGroup Z) (_ : Module ℂ Z) (_ : UniformSpace Z)
          (_ : IsUniformAddGroup Z) (_ : ContinuousSMul ℂ Z) (_ : BaireSpace Z)
          (_ : FirstCountableTopology Z) (σ : RealPGL →* Module.End ℂ Z) (e : Z) (T₀ : Z →ₗ[ℂ] D.X),
          Continuous T₀ ∧ T₀ e = D.v ∧ (∀ g z, T₀ (σ g z) = D.ρ g (T₀ z)) ∧
          (∀ z, ContDiff ℝ ∞ (fun θ => T₀ (σ (realClass (klRotation θ)) z))) ∧
          ∀ d f : Z →L[ℂ] ℂ,
            (∀ b : ℝ, ∀ z, d (σ (realClass (axisUnit b)) z) = charOne b * d z) →
            (∀ b : ℝ, ∀ z, f (σ (realClass (axisUnit b)) z) = charOne b * f z) →
            ∀ z w, d z * f w = d w * f z)

theorem harmonic_disk_realization (k : ℕ) (tensor : harmonicDiskTensors E η Y x H D₀ Q k)
    (B : ∀ w ∈ E, SpectralTest (M₀ w).D (M₀ w).h) :
    harmonicFiniteRealization E η Y x H D₀ Q B k := by
  unfold harmonicFiniteRealization
  intro T component K n sat p hp
  obtain ⟨M,reg,inc,good,low,arch⟩ := tensor p hp
  let A : PacketModel E mixedTraceChar T component p (fun _ => 0) sat η n H₀ :=
    ⟨M.ρ,M.rep,M.cont,M.good,M.arch,M.pure,M.pair,M.orth,M.action,M.omitted⟩
  refine ⟨A,reg,inc,good,?_⟩
  intro i j
  obtain ⟨basis,rot,mono,Z,grp,modZ,unif,addZ,smulZ,baire,first,σ,e,T₀,
    cont,unit,inter,smooth,unique⟩ := arch i j
  have synthesis (z : Z) : ∃ f : RealPGL → ℂ, Continuous f ∧ Integrable f (η j) ∧
      T₀ z = ∫ g, f g • (M.arch i j).ρ g (M.arch i j).v ∂η j := by
    have orbit := smooth z
    simp only [inter] at orbit
    exact tt_smooth_synthesis basis rot mono (M.arch i j).data (T₀ z) orbit
  refine ⟨Z,grp,modZ,unif,addZ,smulZ,baire,first,σ,e,T₀,cont,unit,inter,synthesis,?_,unique⟩
  intro z
  obtain ⟨f,hf,hi,eq⟩ := synthesis z
  change M.pure i (fun w => (T w.val w.property).h (component w.val w.property i.val))
    (fun k => (M.good i k).v) (Function.update (fun k => (M.arch i k).v) j (T₀ z)) ∈ C
  rw [eq]
  exact harmonic_arch_convolution E η M reg i _ (low i) j f hf hi

include axis ha v hh in
theorem harmonic_disk_shell (Z : ι → ℂ → ℂ)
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
    (realize : ∀ T : Finset P, E ⊆ T → ∀ᶠ k in atTop,
      harmonicDiskTensors T η Y x H D₀ Q k) :
    let L := fun T (_ : ℕ) i => harmonicIncomplete T (a₁ i) (a₂ i) (Z i)
    let raw := fun T => ∀ B, ∀ᶠ k in atTop, harmonicBaseRaw T η ξ M₀ x H α W₀
      (fun _ => Q) D₀ hh adm (L T) B k
    (∀ (_ : ℕ) i j, j ≠ i → ∀ y ∈ Q i, ∀ z ∈ Q j, ⟪y,z⟫_ℂ = 0) ∧
    (∀ T : Finset P, E ⊆ T → raw T) ∧
    raw E ∧ (∀ᶠ R in atTop, raw (adjointCutoff E R)) := by
  have domain : (ξ.restrict s).real Set.univ = 1 := by
    simp [measureReal_def,trace_domain_mass_one ξ ha axis]
  refine harmonic_uniform_shell E η Y x H D₀ Q v hh ξ s axis ha Z spec slice analytic
    principal ind exh simple bern dim model ?_ ?_
  · intro k w _ N
    have hj : 1 < n₀ k v + 1 := by
      have := hh k v
      change 1 < 2*H k v - 1 + 1
      omega
    exact harmonic_spectral_bound w η (n₀ k) N ξ axis domain v hj Q spec (M₀ w) (D₀ w)
      (fun i hi => ⟨x w i,slice k i hi w⟩)
  intro T sub B
  filter_upwards [realize T sub] with k hk
  exact harmonic_disk_realization T η Y x H D₀ Q k hk B

end QuadraticTwists.Hilbert.Hecke
