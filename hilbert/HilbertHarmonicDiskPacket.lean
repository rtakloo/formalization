import HilbertHarmonicRootPacket
import HilbertTTRealSmoothDisk

/-! §24, lines 5436–5438. Disk monomials and smooth rotation orbits
on the packet's own archimedean factors. -/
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
  (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (v : InfinitePlace F)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
    {ι : Type}

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
local notation "S₀" => mixedPrimeSet E
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst axisMeas axisInv hHaar
variable (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (ha : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
local notation "m" => finitePGLHaar F
local notation "Ω" => traceVolume m η
local notation "C" => continuousClasses Ω
local notation "H₀" => Lp ℂ 2 Ω
attribute [local instance] projMeas projBorel


variable (Y : ∀ w : FinitePlace F, HarmonicKirillovData w)
    (x : ∀ w, ι → (harmonicKirillovPlace w (Y w)).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (α₀ : ℕ → ι → FinitePlace F → ℂˣ)

    (block : ℕ → ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (D₀ : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y w))) (hh₀ : ∀ k j, 2 ≤ H k j)
    (adm₀ : ℕ → ι → Prop) (L₀ : ℕ → ι → ℂ → ℂ)


attribute [local instance] localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
local notation "W₁" => fun k => harmonicLevelSum η (fun j => 2*H k j-1)

def harmonicDiskPacket (B : ∀ w ∈ E, SpectralTest (harmonicKirillovPlace w (Y w)).D (harmonicKirillovPlace w (Y w)).h) (k : ℕ) : Prop :=
  let T := fun w hw => { harmonicKirillovPlace w (Y w) with B := B w hw }
  let h := H k
  let α := α₀ k
  let Lfin := L₀ k
  let component := fun w (_ : w ∈ E) => x w
  let adm := fun i => adm₀ k i ∧ ∀ w ∉ E, ((D₀ w).label (x w i)).1 = 0
  ∃ (p : Finset ι) (A : TraceLevels E mixedTraceChar T component p),
  A.wwLevel.FullSupport ∧
  (∀ i, i ∈ p ↔ adm i ∧ ∀ w : E, Nontrivial (A.localFixed i w)) ∧
  let K := ∏ j, 2 * (h j:ℝ)
  let n := fun j => 2*h j-1
  let sat := fun i (q : Places (mixedPrimeSet E) K) => 2 * (α i (goodPlace q) : ℂ).re
  ∃ M : PacketModel E mixedTraceChar T component p (fun _ => 0) sat η n H₀,
  (∀ (i : p) (j : Places (mixedPrimeSet E) K), let w := goodPlace j
    ∃ U : (M.good i j).X →ₗᵢ[ℂ] (harmonicKirillovPlace w (Y w)).D.X (x w i.val),
      ∀ g z, U ((M.good i j).ρ g z) = (harmonicKirillovPlace w (Y w)).D.ρ (x w i.val) g (U z)) ∧
  M.ρ = traceRight m η ∧
  (∀ Q : Submodule ℂ H₀, harmonicReducing η Q →
    (∀ Y, Y ≤ Q → Y ≠ ⊥ → harmonicReducing η Y → Y = Q) →
    (∃ y ∈ KLFixed η (harmonicArchSpace η n) (wwLevelIdeal E A.R), y ∈ Q ∧ y ≠ 0) →
    ∃ i : p, ∃ u, M.vector i u ∈ Q ∧ M.vector i u ≠ 0) ∧
  (∀ w ∉ E, harmonicLevelBound w η n (wwLevelIdeal E A.R) ⊤) ∧
  (∀ i ∈ p, Differentiable ℂ (Lfin i) ∧ MixedEulerRay E (α i) (Lfin i)) ∧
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
      (∀ z, M.pure i (fun w => (T w.val w.property).h (component w.val w.property i.val))
        (fun k => (M.good i k).v) (Function.update (fun k => (M.arch i k).v) j (T₀ z)) ∈ C) ∧
      ∀ d f : Z →L[ℂ] ℂ,
        (∀ b : ℝ, ∀ z, d (σ (realClass (axisUnit b)) z) = charOne b * d z) →
        (∀ b : ℝ, ∀ z, f (σ (realClass (axisUnit b)) z) = charOne b * f z) →
        ∀ z w, d z * f w = d w * f z) ∧
  (∀ (j : p) (u : ∀ w, A.localFixed j.val w), M.fixedVector A j u ∈ block k j.val)



/-- The same packet and all finite data work after real convolution synthesis.
No Haar scaling is needed since the monomial identities concern M.arch itself. -/
theorem harmonic_disk_packet
    (B : ∀ w ∈ E, SpectralTest (harmonicKirillovPlace w (Y w)).D
      (harmonicKirillovPlace w (Y w)).h) (k : ℕ)
    (packet : harmonicDiskPacket E η Y x H α₀ block D₀ adm₀ L₀ B k) :
    harmonicRootPacket E η Y x H α₀ block D₀ adm₀ L₀ B k := by
  obtain ⟨p,A,support,mem,M,good,regular,occurs,bound,ray,arch,incl⟩ := packet
  refine ⟨p,A,support,mem,M,good,regular,occurs,bound,ray,?_,incl⟩
  intro i j
  obtain ⟨basis,rot,mono,Z,grp,modZ,unif,addZ,smulZ,baire,first,σ,e,T₀,
    cont,unit,inter,smooth,rep,unique⟩ := arch i j
  refine ⟨Z,grp,modZ,unif,addZ,smulZ,baire,first,σ,e,T₀,cont,unit,inter,?_,rep,unique⟩
  intro z
  apply tt_smooth_synthesis basis rot mono (M.arch i j).data
  have orbit := smooth z
  simp only [inter] at orbit
  exact orbit

end QuadraticTwists.Hilbert.Hecke
