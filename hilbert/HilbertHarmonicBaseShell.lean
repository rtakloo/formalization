import HilbertHarmonicCoefficientChoice
import HilbertAdjointBaseMajorant

/-! §28, lines 6687–6694. Realize the fixed base shell before varying
the adjoint cutoff. Active indices have actual nonzero Fourier
coefficients, independently of any default values for missing indices.
The same choice at all deletion sets can be used in the base WW estimate. -/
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
    (D₀ : ∀ w, MixedFamily w (N w)) (hh₀ : ∀ k j, 2 ≤ H k j)
    (adm₀ : ℕ → ι → Prop) (L₀ : ℕ → ι → ℂ → ℂ)

/-- The packet data of harmonic_chosen_models at a single fixed
set, with no scalar match or preselected continuous representative. -/
def harmonicBaseRaw (B : ∀ w ∈ E, SpectralTest (N w).D (N w).h) (k : ℕ) : Prop :=
  let T := fun w hw => { N w with B := B w hw }
  let h := H k
  let hh := hh₀ k
  let α := α₀ k
  let Lfin := L₀ k
  let component := fun w (_ : w ∈ E) => x w
  let adm := fun i => adm₀ k i ∧ ∀ w ∉ E, ((D₀ w).label (x w i)).1 = 0
  ∃ (p : Finset ι) (A : TraceLevels E mixedTraceChar T component p),
  (∀ w : E, (T w.val w.property).D.μ ((A.family w).levels 0) = 1) ∧
  A.wwLevel.FullSupport ∧
  (∀ i, i ∈ p ↔ adm i ∧ ∀ w : E, Nontrivial (A.localFixed i w)) ∧
  (∀ i ∈ p, ∀ w : E, let D := (T w.val w.property).D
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
  let sat := fun i (q : Places (mixedPrimeSet E) K) => 2 * (α i (goodPlace q) : ℂ).re
  ∃ M : PacketModel E mixedTraceChar T component p (fun _ => 0) sat η n H₀,
  M.AllPowers ∧
  ∃ regular : M.ρ = traceRight m η,
  KLOperatorLaw η (W k) n even ∧
  ∃ low : ∀ (i : p) (u : ∀ w, A.localFixed i.val w), M.fixedVector A i u ∈ (W k),
  KLFixed η (W k) (wwLevelIdeal E A.R) ≤ M.fixedSpan A ∧
  let vec := M.shellIn (W:=W k) (ν:=η) A regular (fun w => (mixed_prime_mem E w).mpr) low
  (∀ i ∈ p, (∀ w ∉ E, ‖(α i w:ℂ)‖ = 1) ∧
    Differentiable ℂ (Lfin i) ∧ MixedEulerRay E (α i) (Lfin i)) ∧
  (∀ i ∈ p, ∀ w : P, w ∉ E → K < (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) →
      (∫ y in sphericalSet w 1,
        traceRight m η (ttFiniteInsert w (pglAtHomeo w y),1) (vec i).val ∂sphericalHaar w) =
      ((Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ) *
        ((2*(α i w:ℂ).re:ℝ):ℂ)) • (vec i).val) ∧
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

include v cover axis ha in
set_option maxHeartbeats 1600000 in
theorem harmonic_base_realization (B : ∀ w ∈ E, SpectralTest (N w).D (N w).h) (k : ℕ)
    (raw : harmonicBaseRaw E η ξ N x H α₀ W block D₀ hh₀ adm₀ L₀ B k) :
    let occ := fun i => harmonicCoefficientAt η ξ s N x H α₀ W block k i E
    let T := fun w hw => { N w with B := B w hw }
    let adm := fun i => adm₀ k i ∧ ∀ w ∉ E, ((D₀ w).label (x w i)).1 = 0
    (∀ i, adm i → (∀ w : E, (B w.val w.property).A (x w i) ≠ 0) →
      ∃ z, occ i z ∧ z ≠ 0) ∧
    ∀ a : ι → Finset P → ℂ, (∀ i z, occ i z → ‖a i E‖^2 = ‖z‖^2) →
      harmonicCapShell E T η ξ s (H k) (hh₀ k) (fun w _ => x w) (α₀ k) (L₀ k)
        (fun i U => ‖a i U‖^2) adm := by
  intro occ T adm
  obtain ⟨p,A,vol,support,mem,irr,J,Q,hq,iq,simple,witness,total,M,powers,regular,law,
    low,exhaust,data,tail,lc,arch,incl⟩ := raw
  have domain : (ξ.restrict s).real Set.univ = 1 := by
    simp [measureReal_def,trace_domain_mass_one ξ ha axis]
  let h := H k
  let α := α₀ k
  let Lfin := L₀ k
  let component := fun w (_ : w ∈ E) => x w
  let vec := M.shellIn (W:=W k) (ν:=η) A regular (fun w => (mixed_prime_mem E w).mpr) low
  have inc := total.trans (tt_cusp_total η ξ s axis Q hq iq simple witness domain)
  have models :
    (∀ i ∈ p, ∃ (W : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : V → RealPGL → ℂ),
      (∀ w : P, TTPlaceRealization η (fun g => (ttFiniteInsert w g,1))
        (fun b => localClass (axisUnit b)) (mixedTraceChar w) (vec i).val (W w)) ∧
      (∀ j : V, TTPlaceRealization η (fun g : RealPGL => (1,Pi.mulSingle j g))
        (fun b : ℝ => localClass (axisUnit b)) charOne (vec i).val (R j)) ∧
      (∀ w (hw : w ∈ E) (y : (fieldAt w)ˣ) g,
        W w (localClass (mellinUnit y) * g) = whittakerAt w (T w hw) (component w hw i)
          ((T w hw).D.ρ (component w hw i) (originalEquiv w (T w hw) g)
            ((T w hw).h (component w hw i))) y.val) ∧
      (∀ w ∉ E, ‖(α i w:ℂ)‖ = 1) ∧
      (∀ w ∉ E, MixedSphericalTable w (W w) (α i w)) ∧
      (∀ j y hy, R j (mellinDiag y hy) = lowestWhittaker (h j) y) ∧
      (∀ j g θ, R j (g * realClass (klRotation θ)) =
        Complex.exp (θ * Complex.I) ^ (2*h j) * R j g) ∧
      Differentiable ℂ (Lfin i) ∧ MixedEulerRay E (α i) (Lfin i)) := by
    intro i hi
    let t : p := ⟨i,hi⟩
    have real (j : V) : ∃ R : RealPGL → ℂ, TTPlaceRealization η (fun g => (1,Pi.mulSingle j g))
        (fun b : ℝ => localClass (axisUnit b)) charOne (vec i).val R ∧
        (∀ y hy, R (mellinDiag y hy) = lowestWhittaker (h j) y) ∧
        (∀ g θ, R (g * realClass (klRotation θ)) = Complex.exp (θ*Complex.I)^(2*h j) * R g) := by
      obtain ⟨Z,_,_,_,_,_,_,_,σ,e,T₀,ht,he,eq,syn,rep,uniq⟩ := arch t j
      unfold vec
      rw [M.shellIn_val (W:=W k) (ν:=η) A regular (fun w => (mixed_prime_mem E w).mpr) low i hi]
      exact tt_real_packet_insert E T η (h:=h) M regular t j σ e T₀ ht he eq syn rep uniq
    choose R hR using real
    have smooth : (vec i).val ∈ C := by
      obtain ⟨Z,_,_,_,e,_,j,hj,_⟩ := (hR v).1
      rw [← hj]
      exact (j e).property
    obtain ⟨unit,hf,ray⟩ := data i hi
    obtain ⟨W,fin,hm,tables⟩ := tt_finite_packet η E T cover v ξ s axis domain α M regular t
      powers A inc low unit smooth (tail i hi) (lc i hi)
    exact ⟨W,R,fin,fun j => (hR j).1,hm,unit,tables,fun j => (hR j).2.1,
      fun j => (hR j).2.2,hf,ray⟩
  let Y := KLFixed η (W k) (wwLevelIdeal E A.R)
  let coeff := fun (rep : ContinuousReps Y) i =>
    ttLineCoefficient E (fun w _ => N w) ξ s (fun t => evaluation Y rep t (vec i))
  have realize (rep : ContinuousReps Y) (i) (hi : i ∈ p)
      (nz : (∏ w ∈ E, if hw : w ∈ E then (B w hw).A (x w i) else 1) ≠ 0) :
      occ i (coeff rep i) :=
    ⟨B,p,M,A,regular,low,rep,exhaust,incl,hi,nz,vec i,rfl,rfl⟩
  constructor
  · obtain ⟨rep,sel,_⟩ := harmonic_packet_shell E T η v cover ξ s axis ha h (hh₀ k)
      component α Lfin p p A vol support (fun _ _ => Iff.rfl) irr (W k) inc M powers
      regular law low exhaust models
    intro i had active
    let D : ∀ w hw, MixedFamily w (T w hw) := fun w _ =>
      ⟨(D₀ w).label,(D₀ w).x,(D₀ w).family,(D₀ w).unram⟩
    have hi : i ∈ p := (mem i).mpr ⟨had,fun w =>
      (harmonic_cap_dim E T D A w _).1.mpr (support w _ (active w))⟩
    refine ⟨coeff rep i,realize rep i hi ?_,(sel i hi).2.1⟩
    exact Finset.prod_ne_zero_iff.mpr fun w hw => by
      rw [dif_pos hw]
      exact active ⟨w,hw⟩
  intro a eq
  refine ⟨p,A,vol,support,mem,irr,W k,inc,M,powers,regular,law,low,exhaust,models,?_⟩
  intro rep ev φ ρ i hi nz
  exact eq i _ (realize rep i hi nz)

/- No hypothesis on the value chosen off the occurrence set is needed.
A growing cap is chosen only after getting every fixed cutoff test. -/
include v cover axis ha in
theorem harmonic_base_models
    (raw : ∀ B, ∀ᶠ k in atTop, harmonicBaseRaw E η ξ N x H α₀ W block D₀ hh₀ adm₀ L₀ B k)
    (a : ℕ → ι → Finset P → ℂ)
    (sel : ∀ k i, (∃ z, harmonicCoefficientAt η ξ s N x H α₀ W block k i E z) →
      harmonicCoefficientAt η ξ s N x H α₀ W block k i E (a k i E))
    (eq : ∀ k i z, harmonicCoefficientAt η ξ s N x H α₀ W block k i E z →
      ‖a k i E‖^2 = ‖z‖^2) :
    (∀ B : ∀ w ∈ E, SpectralTest (N w).D (N w).h,
      let T := fun w hw => { N w with B := B w hw }
      ∀ᶠ k in atTop, harmonicCapShell E T η ξ s (H k) (hh₀ k)
        (fun w _ => x w) (α₀ k) (L₀ k) (fun i U => ‖a k i U‖^2)
        (fun i => adm₀ k i ∧ ∀ w ∉ E, ((D₀ w).label (x w i)).1 = 0)) ∧
    ∃ R : ℕ → ℕ, Tendsto R atTop atTop ∧ ∀ᶠ k in atTop, ∀ i, adm₀ k i →
      (∀ w ∉ E, ((D₀ w).label (x w i)).1 = 0) →
      (∀ w ∈ E, ((D₀ w).label (x w i)).1 ≤ R k) →
      harmonicCoefficientAt η ξ s N x H α₀ W block k i E (a k i E) ∧ 0 < ‖a k i E‖^2 := by
  have realize := harmonic_base_realization E η v cover ξ s axis ha N x H α₀ W block D₀
    hh₀ adm₀ L₀
  constructor
  · intro B T
    filter_upwards [raw B] with k hk
    exact (realize B k hk).2 (a k) (eq k)
  let Good := fun r k : ℕ => ∀ i, adm₀ k i →
    (∀ w ∉ E, ((D₀ w).label (x w i)).1 = 0) →
    (∀ w ∈ E, ((D₀ w).label (x w i)).1 ≤ r) →
    harmonicCoefficientAt η ξ s N x H α₀ W block k i E (a k i E) ∧ 0 < ‖a k i E‖^2
  apply harmonic_cap_diagonal Good
  intro r
  choose B hb using fun w : P => harmonic_packet_cutoff w (N w) (D₀ w)
    (mixed_trace_exact w) 0 r
  filter_upwards [raw (fun w _ => B w)] with k hk
  intro i hi sph bound
  have active (w : E) : (B w.val).A (x w.val i) ≠ 0 := by
    rw [hb,if_pos]
    · exact one_ne_zero
    simpa only [mul_zero,add_zero] using (bound w.val w.property).trans (le_max_right 2 r)
  obtain ⟨z,hz,hn⟩ := (realize _ k hk).1 i ⟨hi,sph⟩ active
  exact ⟨sel k i ⟨z,hz⟩,(pow_pos (norm_pos_iff.mpr hn) 2).trans_eq (eq k i z hz).symm⟩

/- Use precisely the same coefficient at the base and in the varying
shells, even when a cutoff repeats an earlier finite set. -/
include v cover axis ha in
set_option maxHeartbeats 1000000 in
theorem harmonic_joint_shells
    (sep : ∀ k i j, j ≠ i → ∀ y ∈ block k i, ∀ z ∈ block k j, ⟪y,z⟫_ℂ = 0)
    (L₁ : ℝ → ℕ → ι → ℂ → ℂ)
    (base : ∀ B, ∀ᶠ k in atTop, harmonicBaseRaw E η ξ N x H α₀ W block D₀ hh₀ adm₀ L₀ B k)
    (large : ∀ᶠ R in atTop, ∀ B, ∀ᶠ k in atTop,
      harmonicBaseRaw (adjointCutoff E R) η ξ N x H α₀ W block D₀ hh₀ adm₀ (L₁ R) B k) :
    let occ := harmonicCoefficientAt η ξ s N x H α₀ W block
    ∃ a : ℕ → ι → Finset P → ℂ,
    (∀ k i U, (∃ z, occ k i U z) → occ k i U (a k i U)) ∧
    (∀ k i U, (¬ ∃ z, occ k i U z) → a k i U = 0) ∧
    (∀ k i U z, occ k i U z → ‖a k i U‖^2 = ‖z‖^2) ∧
    (∀ᶠ R in atTop, ∀ B : ∀ w ∈ adjointCutoff E R, SpectralTest (N w).D (N w).h,
      let T := fun w hw => { N w with B := B w hw }
      ∀ᶠ k in atTop, harmonicCapShell (adjointCutoff E R) T η ξ s (H k) (hh₀ k)
        (fun w _ => x w) (α₀ k) (L₁ R k) (fun i U => ‖a k i U‖^2)
        (fun i => adm₀ k i ∧ ∀ w ∉ adjointCutoff E R, ((D₀ w).label (x w i)).1 = 0)) ∧
    (∀ B : ∀ w ∈ E, SpectralTest (N w).D (N w).h,
      let T := fun w hw => { N w with B := B w hw }
      ∀ᶠ k in atTop, harmonicCapShell E T η ξ s (H k) (hh₀ k)
        (fun w _ => x w) (α₀ k) (L₀ k) (fun i U => ‖a k i U‖^2)
        (fun i => adm₀ k i ∧ ∀ w ∉ E, ((D₀ w).label (x w i)).1 = 0)) ∧
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧ ∀ᶠ k in atTop, ∀ i, adm₀ k i →
      (∀ w ∉ E, ((D₀ w).label (x w i)).1 = 0) →
      (∀ w ∈ E, ((D₀ w).label (x w i)).1 ≤ r k) →
      occ k i E (a k i E) ∧ 0 < ‖a k i E‖^2 := by
  intro occ
  obtain ⟨a,sel,zero,eq,models⟩ :=
    harmonic_chosen_models E η v cover ξ s axis ha N x H α₀ W block sep D₀ hh₀ adm₀ L₁ large
  exact ⟨a,sel,zero,eq,models,harmonic_base_models E η v cover ξ s axis ha N x H α₀ W block
    D₀ hh₀ adm₀ L₀ base a (fun k i => sel k i E) (fun k i => eq k i E)⟩

end QuadraticTwists.Hilbert.Hecke
