import HilbertHarmonicBaseShell
import HilbertHarmonicPacketDetector
import HilbertHarmonicSmoothIrreducible

/-! §24, lines 5503–5519. Recover the spectral decomposition and
all large-prime shell laws from one spherical moment per indexed
block and place. The packet may vary with the test. -/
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

variable (N : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
    (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (x : ∀ w, ι → (N w).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (α₀ : ℕ → ι → FinitePlace F → ℂˣ)

    (block : ℕ → ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (D₀ : ∀ w, MixedFamily w (N w)) (hh₀ : ∀ k j, 2 ≤ H k j)
    (adm₀ : ℕ → ι → Prop) (L₀ : ℕ → ι → ℂ → ℂ)


attribute [local instance] localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
local notation "W₁" => fun k => harmonicLevelSum η (fun j => 2*H k j-1)

def harmonicDetectedData (B : ∀ w ∈ E, SpectralTest (N w).D (N w).h) (k : ℕ) : Prop :=
  let T := fun w hw => { N w with B := B w hw }
  let h := H k
  let α := α₀ k
  let Lfin := L₀ k
  let component := fun w (_ : w ∈ E) => x w
  let adm := fun i => adm₀ k i ∧ ∀ w ∉ E, ((D₀ w).label (x w i)).1 = 0
  ∃ (p : Finset ι) (A : TraceLevels E mixedTraceChar T component p),
  (∀ w : E, (T w.val w.property).D.μ ((A.family w).levels 0) = 1) ∧
  A.wwLevel.FullSupport ∧
  (∀ i, i ∈ p ↔ adm i ∧ ∀ w : E, Nontrivial (A.localFixed i w)) ∧
  (∀ i ∈ p, ∀ w : E,
    harmonicHilbertIrred (T w.val w.property).D (component w.val w.property i)) ∧
  (∀ i ∈ p, ∀ w : E,
    harmonicAdmissible (T w.val w.property).D (component w.val w.property i)) ∧
  let K := ∏ j, 2 * (h j:ℝ)
  let n := fun j => 2*h j-1
  let sat := fun i (q : Places (mixedPrimeSet E) K) => 2 * (α i (goodPlace q) : ℂ).re
  ∃ M : PacketModel E mixedTraceChar T component p (fun _ => 0) sat η n H₀,
  M.AllPowers ∧
  M.ρ = traceRight m η ∧
  (∀ Q : Submodule ℂ H₀, harmonicReducing η Q →
    (∀ Y, Y ≤ Q → Y ≠ ⊥ → harmonicReducing η Y → Y = Q) →
    (∃ y ∈ KLFixed η (harmonicArchSpace η n) (wwLevelIdeal E A.R), y ∈ Q ∧ y ≠ 0) →
    ∃ i : p, ∃ u, M.vector i u ∈ Q ∧ M.vector i u ≠ 0) ∧
  (∀ w ∉ E, harmonicLevelBound w η n (wwLevelIdeal E A.R) ⊤) ∧
  (∀ i ∈ p, (∀ w ∉ E, ‖(α i w:ℂ)‖ = 1) ∧
    Differentiable ℂ (Lfin i) ∧ MixedEulerRay E (α i) (Lfin i)) ∧
  (∀ i ∈ p, ∀ w (hw : w ∈ E), let D := T w hw
    let σ := component w hw i
    ∀ g : D.D.G, IsLocallyConstant (fun y : (fieldAt w)ˣ =>
      D.P.W σ (D.D.ρ σ g (D.h σ)) y.val)) ∧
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
theorem harmonic_detected_shell (B : ∀ w ∈ E, SpectralTest (N w).D (N w).h) (k : ℕ)
    (gram : ∀ w ∉ E,
      ∃ (T : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
        (_ : MixedFamily w T),
      (∀ β : ℂˣ, ‖(β:ℂ)‖ = 1 → 0 ≤ (β:ℂ).im →
        ∀ M : Submodule ℂ (ttPrincipalSpace w β), M ≠ ⊥ →
          (∀ g : LocalPGL (fieldAt w), ∀ f ∈ M, ttPrincipalAction w β g f ∈ M) → M = ⊤) ∧
      (∀ β : ℂˣ, ‖(β:ℂ)‖ = 1 → 0 ≤ (β:ℂ).im →
        ∃ (b : T.D.Ω) (z : T.D.X b) (ℓ : ttPrincipalSpace w β →ₗ[ℂ] ℂ),
          z ≠ 0 ∧ ∀ g : LocalPGL (fieldAt w), ⟪z,T.D.ρ b (originalEquiv w T g) z⟫_ℂ =
            ℓ (ttPrincipalAction w β g (ttPrincipalVector w β))))
    (dim : ∀ J : Ideal (𝓞 F), J ≠ 0 → FiniteDimensional ℂ
      (KLFixed η (harmonicArchSpace η (fun j => 2*H k j-1)) J))
    (model : ∀ j, harmonicDiskModel (η j) (2*H k j-1))
    (red : ∀ i, adm₀ k i → harmonicReducing η (block k i))
    (irr : ∀ i, adm₀ k i → ∀ Y, Y ≤ block k i → Y ≠ ⊥ → harmonicReducing η Y → Y = block k i)
    (moment : ∀ i, adm₀ k i → ∀ w ∉ E, (∃ y ∈ block k i, y ∈ harmonicUnitSpace w η ∧ y ≠ 0) →
      ∃ z ∈ block k i, z ∈ harmonicUnitSpace w η ∧ z ≠ 0 ∧
        ⟪z,harmonicDegreeOne w η z⟫_ℂ =
          ((Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ) *
            ((2*(α₀ k i w:ℂ).re:ℝ):ℂ)) * ⟪z,z⟫_ℂ)
    (data : harmonicDetectedData E η N x H α₀ block D₀ adm₀ L₀ B k) :
    harmonicBaseRaw E η ξ N x H α₀ W₁ block D₀ hh₀ adm₀ L₀ B k := by
  obtain ⟨p,A,vol,support,mem,localIrr,localAdm,M,powers,regular,occurs,bound,
    ray,lc,arch,incl⟩ := data
  let n := fun j => 2*H k j-1
  have ev : ∀ j, Even (n j+1) := fun j => (tt_row_weight (hh₀ k j)).2
  have hj : 1 < n v+1 := by
    have := hh₀ k v
    unfold n
    omega
  have domain : (ξ.restrict s).real Set.univ = 1 := by
    simp [measureReal_def,trace_domain_mass_one ξ ha axis]
  have bad := fun w => (mixed_prime_mem E w).mpr
  obtain ⟨J,Q,hc,hr,hmin,hcusp,total,law,fix,low,_⟩ :=
    harmonic_packet_detector η n M A regular bad occurs gram bound dim ξ axis domain ev v hj model
  refine ⟨p,A,vol,support,mem,harmonic_cap_smooth_irred A localIrr localAdm,
    J,Q,hc,hr,hmin,hcusp,total,M,powers,regular,law,low,fix.le,ray,?_,lc,arch,incl⟩
  intro i hi w hw _
  let U := harmonicLevelSum η n
  let f := (M.shellIn (W:=U) (ν:=η) A regular bad low i).val
  have inside : f ∈ block k i := by
    unfold f
    rw [M.shellIn_val (W:=U) (ν:=η) A regular bad low i hi]
    exact incl ⟨i,hi⟩ (fun t => ⟨_,A.shell_mem i hi t⟩)
  let L := wwLevelIdeal E A.R
  have hv : f ∈ KLFixed η (harmonicArchSpace η n) L :=
    (harmonic_level_sum_eq η n _ (wwLevelIdeal_ne E A.R)).le
      (M.shellIn (W:=U) (ν:=η) A regular bad low i).property
  have nz : f ≠ 0 := by
    intro h
    have hu := packetShell_unit M A regular bad low i hi
    unfold f at h
    rw [h,inner_zero_left] at hu
    exact zero_ne_one hu
  have sph : f ∈ harmonicUnitSpace w η := by
    intro g hg
    apply hv.2
    intro t
    by_cases e : t = w
    · subst t
      unfold L
      rwa [tt_finsert_same,wwLevelIdeal_exponent,dif_neg hw,kOneImage_zero]
    rw [tt_finsert_other _ _ e]
    exact harmonic_kl_one L t
  have had := ((mem i).mp hi).1.1
  obtain ⟨z,hz,sz,nz',eq⟩ := moment i had w hw ⟨f,inside,sph,nz⟩
  obtain ⟨T,D,ir,coef⟩ := gram w hw
  letI := dim L (wwLevelIdeal_ne E A.R)
  obtain ⟨_,_,_,_,_,all,_⟩ := harmonic_auxiliary_scalar w η n L (block k i) (red i had)
    (irr i had) f hv inside nz T D (harmonic_gram_coverage w T D ir coef)
    (fun y hy _ => bound w hw y hy trivial) ⟨f,inside,sph,nz⟩
  rw [all z hz sz,inner_smul_right] at eq
  have scalar := mul_right_cancel₀ (mt inner_self_eq_zero.mp nz') eq
  have eig := all f inside sph
  rw [scalar] at eig
  exact eig

end QuadraticTwists.Hilbert.Hecke
