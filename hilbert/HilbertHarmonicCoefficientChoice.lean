import HilbertHarmonicCommonLine
import HilbertAdjointJointRows

/-! §28, lines 6687–6694. Choose coefficients for every weight,
index and finite set from the available shell realizations. Existence
of a suitable realization at large weights remains test by test.
Local norm comparisons may use independent phases at each endpoint. -/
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
set_option maxHeartbeats 400000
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
    (W : ℕ → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (block : ℕ → ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (sep : ∀ k i j, j ≠ i → ∀ y ∈ block k i, ∀ z ∈ block k j, ⟪y,z⟫_ℂ = 0)

/-- An actual active occurrence, with no stopping index or level
prescribed. Only the ambient summands and local data are shared. -/
def harmonicCoefficientAt (k : ℕ) (i : ι) (U : Finset P) (z : ℂ) : Prop :=
  let K := ∏ j, 2 * (H k j:ℝ)
  let n := fun j => 2*H k j-1
  let sat := fun b (q : Places (mixedPrimeSet U) K) => 2 * (α₀ k b (goodPlace q) : ℂ).re
  ∃ B : ∀ w ∈ U, SpectralTest (N w).D (N w).h,
  let T := fun w hw => { N w with B := B w hw }
  let component := fun w (_ : w ∈ U) => x w
  ∃ (p : Finset ι) (M : PacketModel U mixedTraceChar T component p
      (fun _ => 0) sat η n H₀)
    (A : TraceLevels U mixedTraceChar T component p)
    (reg : M.ρ = traceRight m η) (inc : ∀ (j : p) (u : ∀ w, A.localFixed j.val w), M.fixedVector A j u ∈ W k)
    (reps : ContinuousReps (KLFixed η (W k) (wwLevelIdeal U A.R))),
    KLFixed η (W k) (wwLevelIdeal U A.R) ≤ M.fixedSpan A ∧
    (∀ (j : p) (u : ∀ w, A.localFixed j.val w), M.fixedVector A j u ∈ block k j.val) ∧ i ∈ p ∧
    (∏ w ∈ U, if hw : w ∈ U then (B w hw).A (x w i) else 1) ≠ 0 ∧
    ∃ y : KLFixed η (W k) (wwLevelIdeal U A.R),
    y.val = (M.shellIn (W:=W k) (ν:=η) A reg (fun w => (mixed_prime_mem U w).mpr) inc i).val ∧
    z = ttLineCoefficient U (fun w _ => N w) ξ s (fun t =>
      evaluation (KLFixed η (W k) (wwLevelIdeal U A.R)) reps t y)

omit [ξ.IsAddHaarMeasure] [ξ.Regular] in
include sep in
theorem harmonic_coefficient_unique {k : ℕ} {i : ι} {U : Finset P} {a b : ℂ}
    (ha : harmonicCoefficientAt η ξ s N x H α₀ W block k i U a)
    (hb : harmonicCoefficientAt η ξ s N x H α₀ W block k i U b) :
    ‖a‖^2 = ‖b‖^2 := by
  obtain ⟨B,l,M,A,reg,low,reps,full,first,hi,_,y,hy,rfl⟩ := ha
  obtain ⟨D,p,Q,R,hq,inc,rep,_,second,hj,hz,y',hy',rfl⟩ := hb
  rw [show y = _ from Subtype.ext hy,show y' = _ from Subtype.ext hy']
  exact harmonic_reference_coefficient (W:=W k) (ν:=η) (L:=fun w hw => { N w with B := B w hw })
    (component:=fun w _ => x w) M A reg (fun w => (mixed_prime_mem U w).mpr) low full
    D Q R hq inc ξ s reps (block k) (sep k) first i hi second hj hz rep

omit [ξ.IsAddHaarMeasure] [ξ.Regular] in
include sep in
theorem harmonic_coefficient_selection :
    let occ := harmonicCoefficientAt η ξ s N x H α₀ W block
    ∃ a : ℕ → ι → Finset P → ℂ,
      (∀ k i U, (∃ z, occ k i U z) → occ k i U (a k i U)) ∧
      (∀ k i U, (¬ ∃ z, occ k i U z) → a k i U = 0) ∧
      ∀ k i U z, occ k i U z → ‖a k i U‖^2 = ‖z‖^2 := by
  intro occ
  let a := fun k i U => if h : ∃ z, occ k i U z then h.choose else 0
  have spec (k i U) (h : ∃ z, occ k i U z) : occ k i U (a k i U) := by
    rw [show a k i U = h.choose from dif_pos h]
    exact h.choose_spec
  exact ⟨a,spec,fun _ _ _ h => dif_neg h,fun k i U z hz =>
    harmonic_coefficient_unique η ξ s N x H α₀ W block sep (spec k i U ⟨z,hz⟩) hz⟩

/- Selection precedes both limits. Representatives at a given test
are obtained from the smooth real realization on the shell and
open-fixed irreducibility on the remaining tensors. -/
set_option maxHeartbeats 800000 in
include sep v cover axis ha in
theorem harmonic_chosen_models
    (D₀ : ∀ w, MixedFamily w (N w)) (hh₀ : ∀ k j, 2 ≤ H k j)
    (adm₀ : ℕ → ι → Prop) (L₀ : ℝ → ℕ → ι → ℂ → ℂ)
    (inputs : ∀ᶠ R in atTop, ∀ B : ∀ w ∈ adjointCutoff E R, SpectralTest (N w).D (N w).h,
      let U := adjointCutoff E R
      let T := fun w hw => { N w with B := B w hw }
      ∀ᶠ k in atTop,
      let h := H k
      let hh := hh₀ k
      let α := α₀ k
      let Lfin := L₀ R k
      let component := fun w (_ : w ∈ U) => x w
      let adm := fun i => adm₀ k i ∧ ∀ w ∉ U, ((D₀ w).label (x w i)).1 = 0
      ∃ (p : Finset ι) (A : TraceLevels U mixedTraceChar T component p),
      (∀ w : U, (T w.val w.property).D.μ ((A.family w).levels 0) = 1) ∧
      A.wwLevel.FullSupport ∧
      (∀ i, i ∈ p ↔ adm i ∧ ∀ w : U, Nontrivial (A.localFixed i w)) ∧
      (∀ i ∈ p, ∀ w : U, let D := (T w.val w.property).D
        let σ := component w.val w.property i
        ∀ (G : Subgroup D.G), IsOpen (G : Set D.G) →
        ∀ Q : Submodule ℂ (D.X σ), (∀ g, ∀ y ∈ Q, D.ρ σ g y ∈ Q) →
          (∃ y ∈ invariantSpace D G σ, y ≠ 0 ∧ y ∈ Q) → invariantSpace D G σ ≤ Q) ∧
      ∃ (J : Type) (Q : J → Submodule ℂ H₀),
      (∀ j, IsClosed (Q j : Set H₀)) ∧
      (∀ j g, ∀ z ∈ Q j, traceRight m η g z ∈ Q j) ∧
      (∀ j (Y : Submodule ℂ H₀), Y ≤ Q j → Y ≠ ⊥ →
        IsClosed (Y : Set H₀) → (∀ g, ∀ z ∈ Y, traceRight m η g z ∈ Y) → Y = Q j) ∧
      (∀ j, ∃ z ∈ Q j, z ≠ 0 ∧ z ∈ C ∧
        ∃ u : Set (AdeleRing (𝓞 F) F), IsAddFundamentalDomain F u ξ ∧
          ∀ᵐ g ∂(m).prod (Measure.pi η), ttConstantTerm ξ (⇑z) u g = 0) ∧
      (W k) ≤ (⨆ j, Q j).topologicalClosure ∧
      let K := ∏ j, 2 * (h j:ℝ)
      let n := fun j => 2*h j-1
      let even : ∀ j, Even (n j+1) := fun j => (tt_row_weight (hh j)).2
      let sat := fun i (q : Places (mixedPrimeSet U) K) => 2 * (α i (goodPlace q) : ℂ).re
      ∃ M : PacketModel U mixedTraceChar T component p (fun _ => 0) sat η n H₀,
      M.AllPowers ∧
      ∃ regular : M.ρ = traceRight m η,
      KLOperatorLaw η (W k) n even ∧
      ∃ low : ∀ (i : p) (u : ∀ w, A.localFixed i.val w), M.fixedVector A i u ∈ (W k),
      KLFixed η (W k) (wwLevelIdeal U A.R) ≤ M.fixedSpan A ∧
      let vec := M.shellIn (W:=W k) (ν:=η) A regular (fun w => (mixed_prime_mem U w).mpr) low
      (∀ i ∈ p, (∀ w ∉ U, ‖(α i w:ℂ)‖ = 1) ∧
        Differentiable ℂ (Lfin i) ∧ MixedEulerRay U (α i) (Lfin i)) ∧
      (∀ i ∈ p, ∀ w : P, w ∉ U → K < (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) →
          (∫ y in sphericalSet w 1,
            traceRight m η (ttFiniteInsert w (pglAtHomeo w y),1) (vec i).val ∂sphericalHaar w) =
          ((Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ) *
            ((2*(α i w:ℂ).re:ℝ):ℂ)) • (vec i).val) ∧
      (∀ i ∈ p, ∀ w (hw : w ∈ U), let D := T w hw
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
      (∀ (j : p) (u : ∀ w, A.localFixed j.val w), M.fixedVector A j u ∈ block k j.val)) :
    let occ := harmonicCoefficientAt η ξ s N x H α₀ W block
    ∃ a : ℕ → ι → Finset P → ℂ,
    (∀ k i U, (∃ z, occ k i U z) → occ k i U (a k i U)) ∧
    (∀ k i U, (¬ ∃ z, occ k i U z) → a k i U = 0) ∧
    (∀ k i U z, occ k i U z → ‖a k i U‖^2 = ‖z‖^2) ∧
    ∀ᶠ R in atTop, ∀ B : ∀ w ∈ adjointCutoff E R, SpectralTest (N w).D (N w).h,
      let T := fun w hw => { N w with B := B w hw }
      ∀ᶠ k in atTop, harmonicCapShell (adjointCutoff E R) T η ξ s (H k) (hh₀ k)
        (fun w _ => x w) (α₀ k) (L₀ R k) (fun i U => ‖a k i U‖^2)
        (fun i => adm₀ k i ∧ ∀ w ∉ adjointCutoff E R, ((D₀ w).label (x w i)).1 = 0) := by
  intro occ
  obtain ⟨a,sel,hzero,eq⟩ := harmonic_coefficient_selection η ξ s N x H α₀ W block sep
  refine ⟨a,sel,hzero,eq,?_⟩
  apply harmonic_cap_models E η v cover ξ s axis ha N D₀ x H hh₀ α₀ adm₀ a L₀
  filter_upwards [inputs] with R hR
  intro B U T
  filter_upwards [hR B] with k hk
  obtain ⟨p,A,vol,support,mem,irr,J,Q,hq,iq,simple,witness,total,M,powers,reg,law,
    low,full,data,tail,lc,arch,incl⟩ := hk
  refine ⟨p,A,vol,support,mem,irr,W k,J,Q,hq,iq,simple,witness,total,M,powers,reg,law,
    low,full,data,tail,lc,arch,?_⟩
  let bad := fun w => (mixed_prime_mem U w).mpr
  have smooth : M.fixedSpan A ≤ C := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,t,rfl⟩
    refine harmonic_packet_continuous M A reg bad j (irr j.val j.property) ?_ t
    obtain ⟨Z,_,_,_,_,_,_,_,σ,e,T₀,_,he,_,_,cont,_⟩ := arch j v
    have hc := cont e
    rw [he,Function.update_eq_self] at hc
    exact hc
  have reps : ContinuousReps (KLFixed η (W k) (wwLevelIdeal U A.R)) :=
    fun y => smooth (full y.property)
  intro i hi nz
  let y := M.shellIn (W:=W k) (ν:=η) A reg bad low i
  refine ⟨_,reps,y,?_,Submodule.subset_span (Set.mem_singleton _),?_⟩
  · unfold y
    rw [norm_eq_sqrt_re_inner (𝕜:=ℂ),packetShell_unit (W:=W k) (ν:=η) M A reg bad low i hi,
      RCLike.one_re,Real.sqrt_one]
  exact eq k i U _ ⟨B,p,M,A,reg,low,reps,full,incl,hi,nz,y,rfl,rfl⟩

end QuadraticTwists.Hilbert.Hecke
