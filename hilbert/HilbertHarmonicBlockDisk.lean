import HilbertHarmonicGoodKirillov
import HilbertHarmonicDiskShell

/-! §24, lines 5516–5519. Assemble finite packets from one pure product
in each block. Real convolution and boundedness refer to the same tensor. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset
open scoped ContDiff
attribute [local instance] localMeas localBorel localProper hHaar
  projMeas projBorel localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] trace_product_haar trace_product_right
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
variable (E : Finset (FinitePlace F))
  (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    {ι : Type}
local notation "S₀" => mixedPrimeSet E
local notation "m" => finitePGLHaar F
local notation "Ω" => traceVolume m η
local notation "C" => continuousClasses Ω
local notation "H₀" => Lp ℂ 2 Ω
variable (Y : ∀ w : FinitePlace F, HarmonicKirillovData w)
    (x : ∀ w, ι → (harmonicKirillovPlace w (Y w)).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (D₀ : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y w)))
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
local notation "M₀" => (fun w => harmonicKirillovPlace w (Y w))
local notation "α" => (fun (_ : ℕ) i w => harmonicClassAlpha w (M₀ w) (D₀ w) (x w i))
local notation "n₀" => (fun k j => 2*H k j-1)
local notation "adm" => (fun k i => ∃ y ∈ Q i, y ∈ harmonicArchSpace η (n₀ k) ∧ y ≠ 0)
local notation "R" => traceRight m η

set_option quotPrecheck false
local notation "X₀" => (fun i w => (M₀ w).D.X (x w i))
local notation "d₀" => (fun i w => (M₀ w).D.ρ (x w i))
local notation "u₀" => (fun i w => harmonicGoodUnit w (Y w) (D₀ w) (x w i))


/-- In addition to the finite equivariance and tail maps, only the original
lowest tensor needs a bounded representative. -/
def harmonicBlockDisk (k : ℕ) (i : ι) : Prop :=
  let K := ∏ j, 2 * (H k j:ℝ)
  let J := Places (mixedPrimeSet E) K
  let W := packetPlaces E (mixedPrimeSet E) K
  ∃ (arch : ∀ j, RealVector (η j) (n₀ k j))
    (t : (∀ w : ↥E, X₀ i w.val) → (∀ j : J, X₀ i (goodPlace j)) →
      (∀ j, (arch j).X) → H₀),
    (∀ u b c, t u b c ∈ Q i) ∧
    (∀ u b c v d e, ⟪t u b c,t v d e⟫_ℂ =
      ((∏ w, ⟪u w,v w⟫_ℂ) * ∏ j, ⟪b j,d j⟫_ℂ) * ∏ j, ⟪c j,e j⟫_ℂ) ∧
    (∀ u b c (g : TraceGroup F), R (finiteTruncate W g.1,g.2) (t u b c) =
      t (fun w => d₀ i w.val (g.1 w.val) (u w))
        (fun j => d₀ i (goodPlace j) (g.1 (goodPlace j)) (b j))
        (fun j => (arch j).ρ (g.2 j) (c j))) ∧
    (∀ u b c, ∀ w ∉ W, ∃ f : X₀ i w →L[ℂ] H₀, f (u₀ i w) = t u b c ∧
      ∀ g y, f (d₀ i w g y) = R (ttFiniteInsert w g,1) (f y)) ∧

    (∃ φ : TraceQuotient F → ℂ, Continuous φ ∧
      ⇑(t (fun w => (M₀ w.val).h (x w.val i)) (fun j => u₀ i (goodPlace j))
        (fun j => (arch j).v)) =ᵐ[Ω] φ ∧ ∃ b : ℝ, ∀ y, ‖φ y‖ ≤ b) ∧
    (∀ j : V, let D := arch j
        ∃ basis : HilbertBasis (Bool × ℕ) ℂ D.X,
        (∀ b q θ, ttDiskOrbit D.ρ (basis (b,q)) θ =
          Complex.exp (θ*ttDiskRate (n₀ k j) b q) • basis (b,q)) ∧
        (∀ (b : Bool) (g : RealMatˣ), 0 < g.val.det → ∀ (c : Bool) (q : ℕ),
          ⟪D.ρ (realClass (if b then realFlip*g else g)) D.v,basis (c,q)⟫_ℂ =
            if b = c then ⟪D.ρ (realClass g) D.v,D.v⟫_ℂ *
              (ttDiskFactor (n₀ k j) q * (realDen (realFlip*g).val / realDen g.val)^q) else 0) ∧
        ∃ (Z : Type) (_ : AddCommGroup Z) (_ : Module ℂ Z) (_ : UniformSpace Z)
          (_ : IsUniformAddGroup Z) (_ : ContinuousSMul ℂ Z) (_ : BaireSpace Z)
          (_ : FirstCountableTopology Z) (σ : RealPGL →* Module.End ℂ Z) (e : Z) (T₀ : Z →ₗ[ℂ] D.X),
          Continuous T₀ ∧ T₀ e = D.v ∧ (∀ g z, T₀ (σ g z) = D.ρ g (T₀ z)) ∧
          (∀ z, ContDiff ℝ ∞ (fun θ => T₀ (σ (realClass (klRotation θ)) z))) ∧
          ∀ d f : Z →L[ℂ] ℂ,
            (∀ b : ℝ, ∀ z, d (σ (realClass (axisUnit b)) z) = charOne b * d z) →
            (∀ b : ℝ, ∀ z, f (σ (realClass (axisUnit b)) z) = charOne b * f z) →
            ∀ z w, d z * f w = d w * f z)

theorem harmonic_block_disk_packet (k : ℕ)
    (orth : ∀ i j, i ≠ j → ∀ z ∈ Q i, ∀ y ∈ Q j, ⟪z,y⟫_ℂ = 0)
    (p : Finset ι)
    (away₀ : ∀ i ∈ p, ∀ w ∉ E, ((D₀ w).label (x w i)).1 = 0)
    (tensor : ∀ i ∈ p, harmonicBlockDisk E η Y x H D₀ Q k i) :
      let T := fun w (_ : w ∈ E) => harmonicKirillovPlace w (Y w)
      let component := fun w (_ : w ∈ E) => x w
      let K := ∏ j, 2 * (H k j:ℝ)
      let n := fun j => 2*H k j-1
      let sat := fun i (q : Places (mixedPrimeSet E) K) => 2 * (α k i (goodPlace q) : ℂ).re
      ∃ M : PacketModel E mixedTraceChar T component p (fun _ => 0) sat η n H₀,
      M.ρ = traceRight m η ∧ M.AllPowers ∧ (∀ i u, M.vector i u ∈ Q i.val) ∧
      (∀ (i : p) (j : Places (mixedPrimeSet E) K), let w := goodPlace j
        ∃ U : (M.good i j).X →ₗᵢ[ℂ] (harmonicKirillovPlace w (Y w)).D.X (x w i.val),
          ∀ g z, U ((M.good i j).ρ g z) = (harmonicKirillovPlace w (Y w)).D.ρ (x w i.val) g (U z)) ∧
      (∀ i : p, ∃ φ : TraceQuotient F → ℂ, Continuous φ ∧
        ⇑(M.vector i (fun w => (T w.val w.property).h (component w.val w.property i.val))) =ᵐ[Ω] φ ∧
        ∃ b : ℝ, ∀ y, ‖φ y‖ ≤ b) ∧
      (∀ i : p, harmonicKirillovTensor E η Y x H D₀ Q k i.val) ∧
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
            ∀ z w, d z * f w = d w * f z) := by
  intro T component K n sat
  have ht (i : p) := tensor i.val i.property
  unfold harmonicBlockDisk at ht
  dsimp only at ht
  choose arch t mem pair act tail low smooth using ht
  have away (i : p) (j : Places (mixedPrimeSet E) K) :
      ((D₀ (goodPlace j)).label (x (goodPlace j) i.val)).1 = 0 := by
    apply (away₀ i.val i.property)
    have bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ mixedPrimeSet E := fun w hw => ⟨w,hw,rfl⟩
    exact fun h => disjoint_left.mp (good_disjoint E bad K) h (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
  let good := fun (i : p) (j : Places (mixedPrimeSet E) K) =>
    harmonicGoodVector (goodPlace j) (Y _) (D₀ _) (x _ i.val) (away i j) 0
  have he (w : ↥E) (g : LocalPGL (fieldAt w.val)) :
      originalEquiv w.val (T w.val w.property) g = g :=
    harmonic_kirillov_original w.val (Y w.val) g
  let M : PacketModel E mixedTraceChar T component p (fun _ => 0) sat η n H₀ := {
    ρ := R
    rep := traceRight_mul m η
    cont := traceRight_continuous m η
    good := good
    arch := arch
    pure := t
    pair := pair
    orth := fun i j h u b c v d e => orth i.val j.val (fun h' => h (Subtype.ext h'))
      _ (mem i u b c) _ (mem j v d e)
    action := by
      intro i u b c g
      simp_rw [he]
      exact act i u b c g
    omitted := by
      intro i u b c
      apply harmonic_good_tail
      intro w hw a ha
      have hw' : w ∉ E := fun h => hw (mem_union_left _ h)
      have hs := (away₀ i.val i.property) w hw'
      obtain ⟨f,ref,inter⟩ := tail i u b c w hw
      rw [← ref,← inter,(harmonic_good_unit w (Y w) (D₀ w) (x w i.val) hs).2.2 a ha] }

  refine ⟨M,rfl,?_,fun i u => mem i u _ _,fun i j => ⟨LinearIsometry.id,fun _ _ => rfl⟩,
    low,?_,smooth⟩
  · exact fun i j => (harmonic_good_powers (goodPlace j) (Y _) (D₀ _) (x _ i.val) (away i j)).1
  intro i
  refine ⟨arch i,t i,mem i,pair i,act i,tail i,?_⟩
  intro j
  obtain ⟨basis,rot,mono,Z,grp,modZ,unif,addZ,smulZ,baire,first,σ,e,T₀,
    cont,unit,inter,orbit,unique⟩ := smooth i j
  have synthesis (z : Z) : ∃ f : RealPGL → ℂ, Continuous f ∧ Integrable f (η j) ∧
      T₀ z = ∫ g, f g • (arch i j).ρ g (arch i j).v ∂η j := by
    have hz := orbit z
    simp only [inter] at hz
    exact tt_smooth_synthesis basis rot mono (arch i j).data (T₀ z) hz
  refine ⟨Z,grp,modZ,unif,addZ,smulZ,baire,first,σ,e,T₀,cont,unit,inter,synthesis,?_,unique⟩
  intro z
  obtain ⟨f,hf,hi,eq⟩ := synthesis z
  rw [eq]
  exact harmonic_arch_convolution E η M rfl i
    (fun w => (M₀ w.val).h (x w.val i.val)) (low i) j f hf hi

theorem harmonic_block_disk_realization (k : ℕ)
    (orth : ∀ i j, i ≠ j → ∀ z ∈ Q i, ∀ y ∈ Q j, ⟪z,y⟫_ℂ = 0)
    (tensor : ∀ i, adm k i → (∀ w ∉ E, ((D₀ w).label (x w i)).1 = 0) →
      harmonicBlockDisk E η Y x H D₀ Q k i) :
    harmonicDiskTensors E η Y x H D₀ Q k ∧
      ∀ B, harmonicFiniteRealization E η Y x H D₀ Q B k := by
  have disk : harmonicDiskTensors E η Y x H D₀ Q k := by
    unfold harmonicDiskTensors
    intro T component K n sat p hp
    obtain ⟨M,hρ,_,inc,good,low,_,arch⟩ := harmonic_block_disk_packet E η Y x H D₀ Q k orth p
      (fun i hi => (hp i hi).2) (fun i hi => tensor i (hp i hi).1 (hp i hi).2)
    exact ⟨M,hρ,inc,good,low,arch⟩
  exact ⟨disk,harmonic_disk_realization E η Y x H D₀ Q k disk⟩

end QuadraticTwists.Hilbert.Hecke
