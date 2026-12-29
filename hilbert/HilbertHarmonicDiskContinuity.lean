import HilbertHarmonicDiskPacket

/-! §24, lines 5436–5438. Continuity for a single changed real factor
from a bounded continuous representative of the lowest tensor. -/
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
set_option maxHeartbeats 850000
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



set_option maxHeartbeats 700000 in
theorem harmonic_continuous_integral {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (ν : Measure X) [SigmaFinite ν]
    (μ : Measure RealPGL) [μ.IsHaarMeasure]
    (R : RealPGL → Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 ν)
    (hr : ∀ z, Continuous (fun g => R g z))
    (f : RealPGL → ℂ) (hf : Continuous f) (hi : Integrable f μ)
    (z : Lp ℂ 2 ν) (p : RealPGL → X → ℂ) (hc : Continuous (Function.uncurry p))
    (he : ∀ g, ⇑(R g z) =ᵐ[ν] p g)
    (b : ℝ) (hb : ∀ g y, ‖p g y‖ ≤ b) :
    (∫ g, f g • R g z ∂μ) ∈ continuousClasses ν := by
  let k := fun g y => f g * p g y
  have cont : Continuous (Function.uncurry k) := (hf.comp continuous_fst).mul hc
  have bound (g y) : ‖k g y‖ ≤ ‖f g‖ * b := by
    unfold k
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb g y) (norm_nonneg _)
  have joint (t : Set X) (ht : ν t < ⊤) :
      Integrable (Function.uncurry k) (μ.prod (ν.restrict t)) := by
    letI : IsFiniteMeasure (ν.restrict t) := ⟨by simpa using ht⟩
    refine (hi.norm.mul_prod (integrable_const b)).mono' cont.aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => bound x.1 x.2
  refine ⟨fun y => ∫ g, k g y ∂μ,?_,?_⟩
  · exact continuous_of_dominated (F:=fun y g => k g y)
      (fun y => (cont.comp (continuous_id.prodMk (continuous_const (y:=y)))).aestronglyMeasurable)
      (fun y => Eventually.of_forall fun g => bound g y) (hi.norm.mul_const b)
      (Eventually.of_forall fun g => cont.comp ((continuous_const (y:=g)).prodMk continuous_id))
  change ⇑(isometricIntegral R hr hf hi z) =ᵐ[ν] (fun y => ∫ g, k g y ∂μ)
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun t _ ht => integrableOn_Lp_of_measure_ne_top _ (by norm_num) ht.ne)
    (fun t _ ht => (joint t ht).integral_prod_right) ?_
  intro t ht hνt
  rw [← L2.inner_indicatorConstLp_one ht hνt.ne]
  erw [isometricIntegral_pair]
  rw [← integral_integral_swap (f:=k) (joint t hνt)]
  apply integral_congr_ae
  refine Eventually.of_forall fun g => ?_
  dsimp only
  rw [L2.inner_indicatorConstLp_one,← integral_const_mul]
  apply integral_congr_ae
  apply ae_restrict_of_ae

  filter_upwards [he g] with y h
  exact congrArg (f g * ·) h

set_option maxHeartbeats 900000 in
theorem harmonic_bounded_convolution (j : V) (a : RealPGL → TraceGroup F)
    (ha : Continuous a) (f : RealPGL → ℂ) (hf : Continuous f) (hi : Integrable f (η j))
    (z : H₀) (φ : TraceQuotient F → ℂ) (hc : Continuous φ) (he : ⇑z =ᵐ[Ω] φ)
    (b : ℝ) (hb : ∀ y, ‖φ y‖ ≤ b) :
    (∫ g, f g • traceRight m η (a g) z ∂η j) ∈ C := by
  let Γ := MonoidHom.range (diagonalPGL F)
  letI := leftProjection_borel Γ

  refine harmonic_continuous_integral (Ω) (η j) (fun g => traceRight m η (a g))
    (fun w => (traceRight_continuous m η w).comp ha) f hf hi z
    (fun g y => φ (quotientRight Γ (a g) y))
    (hc.comp ((quotientRight_joint Γ).comp ((ha.comp continuous_fst).prodMk continuous_snd)))
    ?_ b (fun _ _ => hb _)
  intro g
  have hp : MeasurePreserving (quotientRight Γ (a g)) (Ω) (Ω) :=
    quotientRight_preserving Γ ((finitePGLHaar F).prod (Measure.pi η)) (a g)
  filter_upwards [traceRight_ae m η (a g) z,hp.quasiMeasurePreserving.ae he] with y h h'
  exact h.trans h'


theorem harmonic_arch_convolution
    {S : Set (Ideal (𝓞 F))} {K : ℝ}
    {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {r : Places S K → ℕ} {x : ι → Places S K → ℝ}
    {n : InfinitePlace F → ℕ}
    (M : PacketModel E τ L component l r x η n H₀) (reg : M.ρ = traceRight m η)
    (i : l) (u : BadVectors E τ L component i.val)
    (low : ∃ φ : TraceQuotient F → ℂ, Continuous φ ∧ ⇑(M.vector i u) =ᵐ[Ω] φ ∧
      ∃ b : ℝ, ∀ y, ‖φ y‖ ≤ b)
    (j : V) (f : RealPGL → ℂ) (hf : Continuous f) (hi : Integrable f (η j)) :
    M.pure i u (fun k => (M.good i k).v) (Function.update (fun k => (M.arch i k).v) j
      (∫ g, f g • (M.arch i j).ρ g (M.arch i j).v ∂η j)) ∈ C := by
  obtain ⟨φ,hc,he,b,hb⟩ := low
  let y := fun k => (M.good i k).v
  let z := fun k => (M.arch i k).v
  let P₁ := M.pure i u y
  have pair := fun c d => M.pair i u y c u y d
  let T := fun w => P₁ (Function.update z j w)
  have hp := archInsertion_pair P₁ pair z j
  let A : (M.arch i j).X →L[ℂ] H₀ :=
    ⟨pairedInsertionMap LinearMap.id T hp,
      pairedInsertionMap_cont LinearMap.id T hp continuous_id⟩
  have inter (g : RealPGL) :
      A ((M.arch i j).ρ g (M.arch i j).v) = traceRight m η (harmonicArch j g) (M.vector i u) := by
    change M.pure i u y (Function.update z j _) = _
    rw [← reg,M.vector_action _ _ _ (finiteCylinder _).one_mem]
    congr 1
    · funext w
      let D := L w.val w.property
      let σ := component w.val w.property i.val
      change u w = D.D.ρ σ (originalEquiv w.val D 1) (u w)
      rw [map_one]
      apply (D.D.ρ σ 1).injective
      rw [← D.D.rep,one_mul]
    · funext k
      exact ((M.good i k).fixed 1 (integralPGL _).one_mem).symm
    funext k
    change Function.update z j _ k = (M.arch i k).ρ ((Pi.mulSingle j g : InfinitePlace F → RealPGL) k) (M.arch i k).v
    by_cases h : k = j
    · subst k
      rw [Function.update_self,Pi.mulSingle_eq_same]
    rw [Function.update_of_ne h,Pi.mulSingle_eq_of_ne h,(M.arch i k).one_action]
  have ca : Continuous (harmonicArch (F:=F) j) := by
    change Continuous (fun g : RealPGL => ((1,Pi.mulSingle j g) : TraceGroup F))
    refine continuous_const.prodMk (continuous_pi fun k => ?_)
    by_cases h : k = j
    · subst k
      simp only [Pi.mulSingle_eq_same]
      exact continuous_id
    simp only [Pi.mulSingle_eq_of_ne h]
    exact continuous_const
  have hI : Integrable (fun g => f g • (M.arch i j).ρ g (M.arch i j).v) (η j) := by
    refine hi.norm.mono' (hf.smul ((M.arch i j).data.cont _)).aestronglyMeasurable ?_
    refine Eventually.of_forall fun g => ?_
    change ‖f g • (M.arch i j).ρ g (M.arch i j).v‖ ≤ ‖f g‖
    rw [norm_smul,LinearIsometryEquiv.norm_map,(M.arch i j).data.unit,mul_one]
  change A (∫ g, f g • (M.arch i j).ρ g (M.arch i j).v ∂η j) ∈ C
  rw [← A.integral_comp_comm hI]
  simp only [map_smul,inter]
  exact harmonic_bounded_convolution η j _ ca f hf hi _ φ hc he b hb

def harmonicBoundedPacket (B : ∀ w ∈ E, SpectralTest (harmonicKirillovPlace w (Y w)).D (harmonicKirillovPlace w (Y w)).h) (k : ℕ) : Prop :=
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
        ∀ z w, d z * f w = d w * f z) ∧
  (∀ (j : p) (u : ∀ w, A.localFixed j.val w), M.fixedVector A j u ∈ block k j.val)




theorem harmonic_bounded_packet
    (B : ∀ w ∈ E, SpectralTest (harmonicKirillovPlace w (Y w)).D
      (harmonicKirillovPlace w (Y w)).h) (k : ℕ)
    (packet : harmonicBoundedPacket E η Y x H α₀ block D₀ adm₀ L₀ B k) :
    harmonicDiskPacket E η Y x H α₀ block D₀ adm₀ L₀ B k := by
  obtain ⟨p,A,support,mem,M,good,regular,occurs,bound,ray,low,arch,incl⟩ := packet
  refine ⟨p,A,support,mem,M,good,regular,occurs,bound,ray,?_,incl⟩
  intro i j
  obtain ⟨basis,rot,mono,Z,grp,modZ,unif,addZ,smulZ,baire,first,σ,e,T₀,
    cont,unit,inter,smooth,unique⟩ := arch i j
  refine ⟨basis,rot,mono,Z,grp,modZ,unif,addZ,smulZ,baire,first,σ,e,T₀,
    cont,unit,inter,smooth,?_,unique⟩
  intro z
  have orbit := smooth z
  simp only [inter] at orbit
  obtain ⟨f,hf,hi,eq⟩ := tt_smooth_synthesis basis rot mono (M.arch i j).data (T₀ z) orbit
  rw [eq]
  exact harmonic_arch_convolution E η M regular i _ (low i) j f hf hi

end QuadraticTwists.Hilbert.Hecke
