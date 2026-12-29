import HilbertHarmonicRootPacket
import HilbertHarmonicClassEuler
import HilbertHarmonicFullSupport
import HilbertHarmonicBoundedIndex

/-! §24, lines 5516–5519. Assemble the bounded packet from tensor
realizations at a finite set of places and class Euler data. -/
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
    (block : ℕ → ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (D₀ : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y w)))
    (adm₀ : ℕ → ι → Prop)


attribute [local instance] localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar

local notation "M₀" => (fun w => harmonicKirillovPlace w (Y w))
local notation "α" => (fun (_ : ℕ) i w => harmonicClassAlpha w (M₀ w) (D₀ w) (x w i))
local notation "a₁" => (fun i w => harmonicClassFirst w (M₀ w) (D₀ w) (x w i))
local notation "a₂" => (fun i w => harmonicClassSecond w (M₀ w) (D₀ w) (x w i))

/-- The tensor realization is required only on finite eligible subfamilies.
The Euler parameters are fixed before choosing the test or its supporting level. -/
theorem harmonic_root_assembly
    (Z : ι → ℂ → ℂ)
    (B : ∀ w ∈ E, SpectralTest (M₀ w).D (M₀ w).h) (k : ℕ)
    (analytic : ∀ i, adm₀ k i → (∀ w ∉ E, ((D₀ w).label (x w i)).1 = 0) →
      Differentiable ℂ (Z i) ∧ ∃ c d, harmonicFullRay c d (Z i) ∧
        ∀ w, harmonicNewRoots w (M₀ w) (D₀ w) (x w i) (c w) (d w))
    (model : ∀ j, harmonicDiskModel (η j) (2*H k j-1))
    (dim : ∀ J : Ideal (𝓞 F), J ≠ 0 → FiniteDimensional ℂ
      (KLFixed η (harmonicArchSpace η (fun j => 2*H k j-1)) J))
    (bound : ∀ R : ↥E → ℕ, (∀ w, 2 ≤ R w) → ∀ w ∉ E,
      harmonicLevelBound w η (fun j => 2*H k j-1) (wwLevelIdeal E R) ⊤)
    (detect : ∀ R : ↥E → ℕ, (∀ w, 2 ≤ R w) →
      ∀ Q : Submodule ℂ H₀, harmonicReducing η Q →
      (∀ Y, Y ≤ Q → Y ≠ ⊥ → harmonicReducing η Y → Y = Q) →
      (∃ y ∈ KLFixed η (harmonicArchSpace η (fun j => 2*H k j-1)) (wwLevelIdeal E R),
        y ∈ Q ∧ y ≠ 0) →
      ∃ i, Q = block k i ∧ (adm₀ k i ∧ ∀ w ∉ E, ((D₀ w).label (x w i)).1 = 0) ∧
        ∀ w : E, ((D₀ w.val).label (x w.val i)).1 ≤ R w)
    (realize :
      let T := fun w hw => { harmonicKirillovPlace w (Y w) with B := B w hw }
      let component := fun w (_ : w ∈ E) => x w
      let K := ∏ j, 2 * (H k j:ℝ)
      let n := fun j => 2*H k j-1
      let sat := fun i (q : Places (mixedPrimeSet E) K) => 2 * (α k i (goodPlace q) : ℂ).re
      ∀ p : Finset ι, (∀ i ∈ p, adm₀ k i ∧ ∀ w ∉ E, ((D₀ w).label (x w i)).1 = 0) →
      ∃ M : PacketModel E mixedTraceChar T component p (fun _ => 0) sat η n H₀,
      M.ρ = traceRight m η ∧ (∀ i u, M.vector i u ∈ block k i.val) ∧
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
            ∀ z w, d z * f w = d w * f z)) :
    (∀ i, adm₀ k i → ∀ w ∉ E, ((D₀ w).label (x w i)).1 = 0 →
      (harmonicEigen w (M₀ w) (D₀ w) (x w i):ℂ) =
        (α k i w:ℂ)+(α k i w:ℂ)⁻¹) ∧
    harmonicRootPacket E η Y x H α block D₀ adm₀
      (fun _ i => harmonicIncomplete E (a₁ i) (a₂ i) (Z i)) B k := by
  constructor
  · intro i _ w _ hs
    exact (harmonic_class_coordinate w (M₀ w) (D₀ w) (x w i)
      (harmonic_class_roots w (M₀ w) (D₀ w) (x w i)) hs).2.2.2.symm
  unfold harmonicRootPacket
  intro T h β Lfin component adm
  let K := ∏ j, 2 * (h j:ℝ)
  let n := fun j => 2*h j-1
  let sat := fun i (q : Places (mixedPrimeSet E) K) => 2 * (β i (goodPlace q) : ℂ).re
  choose R large support _ using fun w : ↥E =>
    harmonic_spectral_support w.val (M₀ w.val) (D₀ w.val) (B w.val w.property)
  let D : ∀ w hw, MixedFamily w (T w hw) := fun w _ =>
    ⟨(D₀ w).label,(D₀ w).x,(D₀ w).family,(D₀ w).unram⟩
  have bad (w) (hw : w ∈ E) : w.maximalIdeal.asIdeal ∈ mixedPrimeSet E := ⟨w,hw,rfl⟩
  obtain ⟨p,_,_,_,_,_,_,hp,_⟩ := harmonic_bounded_index E T component D R large η n
    bad sat adm (block k) (dim _ (wwLevelIdeal_ne E R)) model (by
      intro p hp
      obtain ⟨M,he,inc,_⟩ := realize p (fun i hi => (hp i hi).1)
      exact ⟨M,he,inc⟩)
  let A : TraceLevels E mixedTraceChar T component p :=
    ⟨fun w => (D₀ w.val).label,fun w => (D₀ w.val).x,
     fun w => (D₀ w.val).family,R,large,fun i hi => ((hp i).mp hi).2⟩
  have crit (i) (w : E) : Nontrivial (A.localFixed i w) ↔
      ((D₀ w.val).label (x w.val i)).1 ≤ R w := by
    letI : FiniteDimensional ℂ (A.localFixed i w) :=
      (A.family w).finite (A.R w) (x w.val i)
    have hd : Module.finrank ℂ (A.localFixed i w) = R w + 1 - ((D₀ w.val).label (x w.val i)).1 :=
      (A.family w).dim (A.R w) (x w.val i)
    rw [← Module.finrank_pos_iff (R := ℂ),hd]
    omega
  obtain ⟨M,he,inc,good,arch⟩ := realize p (fun i hi => ((hp i).mp hi).1)
  refine ⟨p,A,support,fun i => (hp i).trans (and_congr_right fun _ =>
    forall_congr' fun w => (crit i w).symm),M,good,he,?_,bound R large,?_,arch,fun i u => inc i _⟩
  · intro Q red irr hit
    obtain ⟨i,rfl,hi,level⟩ := detect R large Q red irr hit
    let j : ↥p := ⟨i,(hp i).mpr ⟨hi,level⟩⟩
    have loc (w : E) : ∃ z : A.localFixed j.val w, z ≠ 0 := by
      letI := (crit i w).mpr (level w)
      exact exists_ne 0
    choose u hu using loc
    refine ⟨j,fun w => (u w).val,inc j _,?_⟩
    change M.fixedVector A j u ≠ 0
    have hn : ⟪M.fixedVector A j u,M.fixedVector A j u⟫_ℂ ≠ 0 := by
      rw [M.fixedVector_pair]
      exact Finset.prod_ne_zero_iff.mpr fun w _ => inner_self_ne_zero.mpr (hu w)
    exact inner_self_ne_zero.mp hn
  intro i hi
  obtain ⟨h₁,h₂⟩ := ((hp i).mp hi).1
  obtain ⟨hz,c,d,ray,roots⟩ := analytic i h₁ h₂
  obtain ⟨_,_,_,entire,incomplete,_⟩ := harmonic_class_data M₀ D₀ (fun w => x w i)
    E h₂ (Z i) hz (harmonic_class_ray M₀ D₀ (fun w => x w i) roots ray)
  exact ⟨entire,incomplete⟩

end QuadraticTwists.Hilbert.Hecke
