import HilbertHarmonicDetectedShell
import HilbertHarmonicInducedGram
import HilbertHarmonicSliceMoment
import HilbertHarmonicKirillovPowers

/-! §24, lines 5439–5444 and 5487–5493. Use the same tempered Euler
roots for the good packet powers and the spherical moment on its block. -/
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


theorem harmonic_root_coordinate (a d : ℂ) (α : ℂˣ)
    (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1) (prod : a*d = 1)
    (tr : a + d = (α:ℂ)+(α:ℂ)⁻¹) :
    ‖(α:ℂ)‖ = 1 ∧ a + d = ((2*(α:ℂ).re:ℝ):ℂ) := by
  have norm : ‖a‖ = 1 := le_antisymm ha (by
    calc
      1 = ‖a*d‖ := by rw [prod,norm_one]
      _ ≤ ‖a‖ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hd)
  let b := Units.mkOfMulEqOne a d prod
  have unit : ‖(α:ℂ)‖ = 1 := by
    have h : (b:ℂ)+(b:ℂ)⁻¹ = (α:ℂ)+(α:ℂ)⁻¹ := by
      rw [← Units.val_inv_eq_inv_val]
      exact tr
    rcases harmonic_reciprocal_trace b α h with rfl | rfl
    · exact norm
    rw [Units.val_inv_eq_inv_val,norm_inv,show ‖(b:ℂ)‖ = 1 from norm,inv_one]
  exact ⟨unit,tr.trans (ww_unitary_trace α unit)⟩

variable (Y : ∀ w : FinitePlace F, HarmonicKirillovData w)
    (x : ∀ w, ι → (harmonicKirillovPlace w (Y w)).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (α₀ : ℕ → ι → FinitePlace F → ℂˣ)

    (block : ℕ → ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (D₀ : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y w))) (hh₀ : ∀ k j, 2 ≤ H k j)
    (adm₀ : ℕ → ι → Prop) (L₀ : ℕ → ι → ℂ → ℂ)


attribute [local instance] localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
local notation "W₁" => fun k => harmonicLevelSum η (fun j => 2*H k j-1)

def harmonicRootPacket (B : ∀ w ∈ E, SpectralTest (harmonicKirillovPlace w (Y w)).D (harmonicKirillovPlace w (Y w)).h) (k : ℕ) : Prop :=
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
        ∀ z w, d z * f w = d w * f z) ∧
  (∀ (j : p) (u : ∀ w, A.localFixed j.val w), M.fixedVector A j u ∈ block k j.val)


include v axis ha in
theorem harmonic_root_shell (B : ∀ w ∈ E, SpectralTest (harmonicKirillovPlace w (Y w)).D (harmonicKirillovPlace w (Y w)).h) (k : ℕ)
    (principal : ∀ w ∉ E, ∀ β : ℂˣ,
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ) →
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ)⁻¹ →
      ∀ W : Submodule ℂ (LocalPGL (fieldAt w) → ℂ), W ≠ ⊥ →
      (∀ f ∈ W, harmonicSmoothInduced w β f) →
      (∀ g : LocalPGL (fieldAt w), ∀ f ∈ W, (fun x => f (x*g)) ∈ W) →
      ∀ f, harmonicSmoothInduced w β f → f ∈ W)
    (ind : ∀ w ∉ E, harmonicUnitaryInductionCriterion w (harmonicKirillovPlace w (Y w)))
    (exh : ∀ w ∉ E, harmonicExhaustiveTemperedDual w (harmonicKirillovPlace w (Y w)))
    (simple : ∀ w ∈ E, ∀ σ, harmonicHilbertIrred (harmonicKirillovPlace w (Y w)).D σ)
    (bern : ∀ w ∈ E, harmonicBernsteinBound w)
    (dim : ∀ J : Ideal (𝓞 F), J ≠ 0 → FiniteDimensional ℂ
      (KLFixed η (harmonicArchSpace η (fun j => 2*H k j-1)) J))
    (model : ∀ j, harmonicDiskModel (η j) (2*H k j-1))
    (red : ∀ i, adm₀ k i → harmonicReducing η (block k i))
    (irr : ∀ i, adm₀ k i → ∀ Y, Y ≤ block k i → Y ≠ ⊥ → harmonicReducing η Y → Y = block k i)
    (slice : ∀ i, adm₀ k i → ∀ w ∉ E, harmonicHasSlice w (harmonicKirillovPlace w (Y w)) m η (block k i) (x w i))
    (trace : ∀ i, adm₀ k i → ∀ w ∉ E, ((D₀ w).label (x w i)).1 = 0 →
      (harmonicEigen w (harmonicKirillovPlace w (Y w)) (D₀ w) (x w i):ℂ) =
        (α₀ k i w:ℂ)+(α₀ k i w:ℂ)⁻¹)
    (data : harmonicRootPacket E η Y x H α₀ block D₀ adm₀ L₀ B k) :
    harmonicBaseRaw E η ξ (fun w => harmonicKirillovPlace w (Y w)) x H α₀ W₁ block D₀ hh₀ adm₀ L₀ B k := by
  have roots : ∀ i, adm₀ k i → ∀ w ∉ E, ((D₀ w).label (x w i)).1 = 0 →
      ∃ a d : ℂ, ‖a‖ ≤ 1 ∧ ‖d‖ ≤ 1 ∧ a*d = 1 ∧
        a+d = (Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ) *
          oldFirst ((D₀ w).family.table (x w i)).table ∧
        a+d = (α₀ k i w:ℂ)+(α₀ k i w:ℂ)⁻¹ := by
    intro i hi w hw hs
    obtain ⟨a,d,ha',prod,hb,he⟩ := (harmonic_satake_coordinate w
      (harmonicKirillovPlace w (Y w)) (D₀ w) (x w i) hs).2
    have hd := congrArg norm prod
    rw [norm_mul,ha',one_mul,norm_one] at hd
    refine ⟨a,d,ha'.le,hd.le,prod,?_,he.symm.trans (trace i hi w hw hs)⟩
    have hq : 0 < (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) := by
      exact_mod_cast zero_lt_one.trans
        (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
    have hn := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'
    rw [oldFirst,if_pos (show ((D₀ w).label (x w i)).1 ≤ 1 by omega),hb]
    field_simp
  refine harmonic_detected_shell E η v ξ s axis ha (fun w => harmonicKirillovPlace w (Y w)) x H α₀ block D₀ hh₀ adm₀ L₀ B k
    (harmonic_induced_gram E (fun w => harmonicKirillovPlace w (Y w)) D₀ principal ind exh) dim model red irr ?_ ?_
  · intro i hi w hw sph
    have hs := harmonic_slice_unramified w η (harmonicKirillovPlace w (Y w)) (D₀ w) (x w i) (block k i)
      (red i hi) (irr i hi) (slice i hi w hw) sph
    obtain ⟨a,d,h₁,h₂,prod,first,tr⟩ := roots i hi w hw hs
    exact harmonic_slice_moment w η (harmonicKirillovPlace w (Y w)) (D₀ w) (x w i) (block k i)
      (red i hi) (irr i hi) (slice i hi w hw) _ (fun _ => (harmonic_root_coordinate
        a d _ h₁ h₂ prod tr).1) a d first (fun _ => tr) sph
  obtain ⟨p,A,support,mem,M,good,regular,occurs,bound,ray,arch,incl⟩ := data
  refine ⟨p,A,?_,support,mem,fun i _ w => simple w.val w.property _,
    fun i _ w => harmonic_bernstein_transport w.val (harmonicKirillovPlace w.val (Y w.val))
      (bern w.val w.property) _ (simple w.val w.property _),M,?_,regular,occurs,bound,?_,
    fun i _ w _ g => harmonic_kirillov_raw w (Y w) (D₀ w) (x w i) g,arch,incl⟩
  · intro w
    have eq : ((A.family w).levels 0 : Set (harmonicKirillovPlace w.val (Y w.val)).D.G) = unitAt w.val := by
      rw [← original_level w.val (harmonicKirillovPlace w.val (Y w.val)) (A.family w)]
      ext g
      rw [Set.mem_preimage,harmonic_kirillov_original]
    rw [eq]
    exact localPGLHaar_unit w.val
  · apply harmonic_packet_kirillov_powers
    intro i j
    let w := goodPlace j
    have hw : w ∉ E := fun h => Finset.disjoint_left.mp
      (good_disjoint E (fun t => (mixed_prime_mem E t).mpr) _) h
        (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    obtain ⟨hi,out⟩ := ((mem i.val).mp i.property).1
    have hs := out w hw
    obtain ⟨U,hU⟩ := good i j
    refine ⟨Y w,D₀ w,x w i.val,U,hs,?_,hU⟩
    obtain ⟨a,d,h₁,h₂,prod,first,tr⟩ := roots i.val hi w hw hs
    have ht := (harmonic_root_coordinate a d _ h₁ h₂ prod tr).2
    have hq : 0 < (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) := by
      exact_mod_cast zero_lt_one.trans
        (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
    have hn := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'
    rw [oldFirst,if_pos (show ((D₀ w).label (x w i.val)).1 ≤ 1 by omega)] at first
    change _ = ((2*(α₀ k i.val w:ℂ).re:ℝ):ℂ) * (Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ)⁻¹
    rw [← ht,first]
    field_simp
  intro i hi
  refine ⟨?_,ray i hi⟩
  intro w hw
  obtain ⟨had,out⟩ := ((mem i).mp hi).1
  obtain ⟨a,d,h₁,h₂,prod,_,tr⟩ := roots i had w hw (out w hw)
  exact (harmonic_root_coordinate a d _ h₁ h₂ prod tr).1

end QuadraticTwists.Hilbert.Hecke
