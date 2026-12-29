import HilbertHarmonicPacketRows
import HilbertTTLocalProduct
import HilbertWhittakerPacket
import HilbertTTCuspClosure
import HilbertWhittakerBadAction

/-! §24 and §28, v1 lines 5455–5472 and 6595–6622. From local realizations
of the actual shell vectors to harmonic packet data. The admissible tensor
span gives finite dimensionality. Unit length rules out a zero global
coefficient, and support is compared only within the local conductor bounds. -/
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
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] trace_product_haar trace_product_right

section
variable {ι J H : Type} [Fintype ι] [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Z : ι → J → Type} [∀ i j, NormedAddCommGroup (Z i j)] [∀ i j, InnerProductSpace ℂ (Z i j)]
    [∀ i j, FiniteDimensional ℂ (Z i j)]

theorem harmonic_tensor_finite (T : ∀ i, MultilinearMap ℂ (Z i) H) :
    FiniteDimensional ℂ ↥(Submodule.span ℂ {x | ∃ i, ∃ u, T i u = x}) := by
  let b := fun i j => Module.finBasis ℂ (Z i j)
  let ι₀ (i : ι) := ∀ j, Fin (Module.finrank ℂ (Z i j))
  let v := fun r : Σ i, ι₀ i => T r.1 (fun j => b r.1 j (r.2 j))
  let M := Submodule.span ℂ (Set.range v)
  letI : FiniteDimensional ℂ M := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  apply Submodule.finiteDimensional_of_le (S₂:=M)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,u,rfl⟩
  let g := fun j k => (b i j).repr (u j) k • b i j k
  have e : (fun j => ∑ k, g j k) = u := funext fun j => (b i j).sum_repr (u j)
  have eq := (T i).map_sum g
  rw [e] at eq
  rw [eq]
  apply Submodule.sum_mem
  intro r _
  unfold g
  rw [(T i).map_smul_univ (fun j => (b i j).repr (u j) (r j)) (fun j => b i j (r j))]
  exact Submodule.smul_mem M _ (Submodule.subset_span ⟨⟨i,r⟩,rfl⟩)
end

section
variable {F ι H : Type} [Field F] [NumberField F] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : Set (Ideal (𝓞 F))} {K : ℝ}
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {r : Places S K → ℕ} {x : ι → Places S K → ℝ}
    {ν : InfinitePlace F → Measure RealPGL} {n : InfinitePlace F → ℕ}
    (P : PacketModel E τ L component l r x ν n H)
    (A : TraceLevels E τ L component l)

theorem harmonic_fixed_finite : FiniteDimensional ℂ ↥(P.fixedSpan A) := by
  letI : ∀ i : l, ∀ w : E, FiniteDimensional ℂ ↥(A.localFixed i.val w) :=
    fun i w => (A.family w).finite (A.R w) (component w.val w.property i.val)
  exact harmonic_tensor_finite (Z:=fun i : l => fun w : E => ↥(A.localFixed i.val w))
    (fun i => pairMultilinear (P.fixedVector A i) (P.fixedVector_pair A i))

theorem harmonic_packet_support {S' : Finset ι} (support : A.wwLevel.FullSupport)
    (coverage : ∀ i, (∀ w : E, (A.wwLevel.label w (component w.val w.property i)).1 ≤ A.R w) →
      (i ∈ l ↔ i ∈ S')) :
    let c := fun i => ∏ w ∈ E, if hw : w ∈ E then (L w hw).B.A (component w hw i) else 1
    l.filter (fun i => c i ≠ 0) = S'.filter (fun i => c i ≠ 0) := by
  intro c
  ext i
  rw [Finset.mem_filter,Finset.mem_filter]
  by_cases hc : c i = 0
  · simp [hc]
  have h (w : E) : (L w.val w.property).B.A (component w.val w.property i) ≠ 0 := by
    intro hz
    apply hc
    exact Finset.prod_eq_zero w.property (by rw [dif_pos w.property,hz])
  rw [coverage i (fun w => support w _ (h w))]
end

section
theorem harmonic_packet_insert
    {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    {S : Set (Ideal (𝓞 F))} {K : ℝ}
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {r : Places S K → ℕ} {x : ι → Places S K → ℝ}
    {ν : InfinitePlace F → Measure RealPGL} [∀ j, (ν j).IsHaarMeasure] {n : InfinitePlace F → ℕ}
    (P : PacketModel E τ L component l r x ν n (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)))
    (he : P.ρ = traceRight (finitePGLHaar F) ν)
    (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    (i : l) (w : E) (u : BadVectors E τ L component i.val)
    (z : (L w.val w.property).D.X (component w.val w.property i.val))
    (g : LocalPGL (fieldAt w.val)) :
    traceRight (finitePGLHaar F) ν (ttFiniteInsert w.val g,1)
        (P.vector i (Function.update u w z)) =
      P.vector i (Function.update u w ((L w.val w.property).D.ρ
        (component w.val w.property i.val) (originalEquiv w.val (L w.val w.property) g) z)) := by
  have hg : ttFiniteInsert w.val g ∈ finiteCylinder (packetPlaces E S K) := by
    intro j hj
    rw [tt_finsert_other w.val j (fun e => hj (e.symm ▸ Finset.mem_union_left _ w.property))]
    exact (integralPGL (fieldAt j)).one_mem
  rw [← he,P.vector_action i _ (ttFiniteInsert w.val g,1) hg,PacketModel.vector]
  congr 1
  · funext v
    by_cases h : v = w
    · subst v
      simp only [Function.update_self,tt_finsert_same]
    have hn : v.val ≠ w.val := fun e => h (Subtype.ext e)
    simp only [Function.update_of_ne h,tt_finsert_other _ _ hn,map_one,packetBad_one]
  · funext j
    have hn : goodPlace j ≠ w.val := by
      intro e
      have h : goodPlace j ∈ E := e.symm ▸ w.property
      exact Finset.disjoint_left.mp (good_disjoint E bad K) h (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    simp only [tt_finsert_other _ _ hn]
    apply ((P.good i j).ρ 1).injective
    rw [← (P.good i j).rep,one_mul]
  · funext j
    exact (P.arch i j).one_action

/- Smooth irreducibility is used only through the following criterion.
An invariant subspace containing a nonzero open-fixed vector contains
every vector at that level. It need not be closed in the Hilbert norm. -/
theorem harmonic_packet_continuous
    {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    {S : Set (Ideal (𝓞 F))} {K : ℝ}
    {E : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {r : Places S K → ℕ} {x : ι → Places S K → ℝ}
    {ν : InfinitePlace F → Measure RealPGL} [∀ j, (ν j).IsHaarMeasure] {n : InfinitePlace F → ℕ}
    (P : PacketModel E τ L component l r x ν n (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)))
    (A : TraceLevels E τ L component l)
    (he : P.ρ = traceRight (finitePGLHaar F) ν)
    (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    (i : l)
    (irr : ∀ w : E, let D := (L w.val w.property).D
      let σ := component w.val w.property i.val
      ∀ (U : Subgroup D.G), IsOpen (U : Set D.G) →
      ∀ Q : Submodule ℂ (D.X σ), (∀ g, ∀ y ∈ Q, D.ρ σ g y ∈ Q) →
        (∃ y ∈ invariantSpace D U σ, y ≠ 0 ∧ y ∈ Q) → invariantSpace D U σ ≤ Q)
    (smooth : P.vector i (fun w => (L w.val w.property).h (component w.val w.property i.val)) ∈
      continuousClasses (traceVolume (finitePGLHaar F) ν)) (a : ∀ w, A.localFixed i.val w) :
    P.fixedVector A i a ∈ continuousClasses (traceVolume (finitePGLHaar F) ν) := by
  let b : BadVectors E τ L component i.val :=
    fun w => (L w.val w.property).h (component w.val w.property i.val)
  let u : Finset E → BadVectors E τ L component i.val :=
    fun t w => if w ∈ t then (a w).val else b w
  have step (t : Finset E) : P.vector i (u t) ∈ continuousClasses (traceVolume (finitePGLHaar F) ν) := by
    induction t using Finset.induction_on with
    | empty => simpa [u] using smooth
    | @insert w t hw ih =>
      let D := (L w.val w.property).D
      let σ := component w.val w.property i.val
      let T := (pairMultilinear (P.vector i) (P.vector_pair i)).toLinearMap (u t) w
      let Q := (continuousClasses (traceVolume (finitePGLHaar F) ν)).comap T
      have stable : ∀ g, ∀ y ∈ Q, D.ρ σ g y ∈ Q := by
        intro g y hy
        obtain ⟨g,rfl⟩ := (originalEquiv w.val (L w.val w.property)).surjective g
        change P.vector i (Function.update (u t) w (D.ρ σ (originalEquiv w.val (L w.val w.property) g) y)) ∈ continuousClasses (traceVolume (finitePGLHaar F) ν)
        rw [← harmonic_packet_insert P he bad]
        exact continuousRight_mem (finitePGLHaar F) ν _ ⟨_,hy⟩
      have hb : b w ≠ 0 := norm_ne_zero_iff.mp (by
        rw [show ‖b w‖ = 1 from (L w.val w.property).H.unit σ]
        exact one_ne_zero)
      have hq : b w ∈ Q := by
        change P.vector i (Function.update (u t) w (b w)) ∈ continuousClasses (traceVolume (finitePGLHaar F) ν)
        rw [show b w = u t w by simp [u,hw],Function.update_eq_self]
        exact ih
      have hz := irr w _ ((A.family w).opn (A.R w)) Q stable
        ⟨_,A.shell_mem i.val i.property w,hb,hq⟩ (a w).property
      have eq : u (insert w t) = Function.update (u t) w (a w).val := by
        funext v
        by_cases hv : v = w
        · subst v; simp [u]
        · simp [Function.update_of_ne hv,u,hv]
      rw [eq]
      exact hz
  simpa only [u,Finset.mem_univ,if_true,PacketModel.fixedVector] using step Finset.univ
end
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

/- Select the shell first and then compute its mass. Thus the coefficient
is independently available for every packet index, including terms where
a local test vanishes. Only active indices require matching a prescribed
family of masses. The Euler ray and the local representation data are
inputs for the actual line, with no global product law assumed. -/
include cover v axis ha in
theorem harmonic_packet_shell (h : V → ℕ) (hh : ∀ j, 2 ≤ h j)
    (component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω)
    (α : ι → P → ℂˣ) (Lfin : ι → ℂ → ℂ) (S p : Finset ι)
    (A : TraceLevels E mixedTraceChar L component p)
    (vol : ∀ w : E, (L w.val w.property).D.μ ((A.family w).levels 0) = 1)
    (support : A.wwLevel.FullSupport)
    (coverage : ∀ i, (∀ w : E, (A.label w (component w.val w.property i)).1 ≤ A.R w) →
      (i ∈ p ↔ i ∈ S))
    (irr : ∀ i ∈ p, ∀ w : E, let D := (L w.val w.property).D
      let σ := component w.val w.property i
      ∀ (U : Subgroup D.G), IsOpen (U : Set D.G) →
      ∀ Q : Submodule ℂ (D.X σ), (∀ g, ∀ y ∈ Q, D.ρ σ g y ∈ Q) →
        (∃ y ∈ invariantSpace D U σ, y ≠ 0 ∧ y ∈ Q) → invariantSpace D U σ ≤ Q)
    (cusp : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (inc : cusp ≤ harmonicCuspSpace (finitePGLHaar F) η ξ s) :
  let K := ∏ j, 2 * (h j:ℝ)
  let n := fun j => 2*h j-1
  let even : ∀ j, Even (n j+1) := fun j => (tt_row_weight (hh j)).2
  let sat := fun i (q : Places S₀ K) => 2 * (α i (goodPlace q) : ℂ).re
  let c := fun i => ∏ w ∈ E, if hw : w ∈ E then (L w hw).B.A (component w hw i) else 1
  ∀ M : PacketModel E mixedTraceChar L component p (fun _ => 0) sat η n
    (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)),
  M.AllPowers →
  ∀ regular : M.ρ = traceRight (finitePGLHaar F) η,
  KLOperatorLaw η cusp n even →
  ∀ low : ∀ i u, M.fixedVector A i u ∈ cusp,
  KLFixed η cusp (wwLevelIdeal E A.R) ≤ M.fixedSpan A →
  let vec := M.shellIn A regular (fun w => (mixed_prime_mem E w).mpr) low
  (∀ i ∈ p, ∃ (W : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : V → RealPGL → ℂ),
    (∀ w : P, TTPlaceRealization η (fun g => (ttFiniteInsert w g,1))
      (fun b => localClass (axisUnit b)) (mixedTraceChar w) (vec i).val (W w)) ∧
    (∀ j : V, TTPlaceRealization η (fun g : RealPGL => (1,Pi.mulSingle j g))
      (fun b : ℝ => localClass (axisUnit b)) charOne (vec i).val (R j)) ∧
    (∀ w (hw : w ∈ E) (y : (fieldAt w)ˣ) g,
      W w (localClass (mellinUnit y) * g) = whittakerAt w (L w hw) (component w hw i)
        ((L w hw).D.ρ (component w hw i) (originalEquiv w (L w hw) g)
          ((L w hw).h (component w hw i))) y.val) ∧
    (∀ w ∉ E, ‖(α i w:ℂ)‖ = 1) ∧
    (∀ w ∉ E, MixedSphericalTable w (W w) (α i w)) ∧
    (∀ j y hy, R j (mellinDiag y hy) = lowestWhittaker (h j) y) ∧
    (∀ j g θ, R j (g * realClass (klRotation θ)) =
      Complex.exp (θ * Complex.I) ^ (2*h j) * R j g) ∧
    Differentiable ℂ (Lfin i) ∧ MixedEulerRay E (α i) (Lfin i)) →
  ∃ reps : ContinuousReps (KLFixed η cusp (wwLevelIdeal E A.R)),
  let ev := evaluation (KLFixed η cusp (wwLevelIdeal E A.R)) reps
  let φ := fun i z => ev z (vec i)
  let ρ := fun i => ttLineCoefficient E L ξ s (φ i)
  (∀ i ∈ p, TTSelectedWhittaker E L (fun w hw => component w hw i) (α i) ξ s (φ i) h (Lfin i) ∧
    ρ i ≠ 0 ∧ 0 < spectralMass E n (ρ i)) ∧
  (∀ b : ι → Finset P → ℝ, (∀ i ∈ p, c i ≠ 0 → b i E = ‖ρ i‖^2) →
    harmonicPacketAt E L η ξ s h hh component α Lfin b S ∧
    ∀ i ∈ S, c i ≠ 0 → 0 < b i E ∧ 0 < adjointMass (b i) (harmonicScale h) E) := by
  intro K n even sat c M powers regular law low exhaust vec models
  have bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S₀ := fun w => (mixed_prime_mem E w).mpr
  have smooth : M.fixedSpan A ≤ continuousClasses (traceVolume (finitePGLHaar F) η) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,u,rfl⟩
    refine harmonic_packet_continuous M A regular bad i (irr i.val i.property) ?_ u
    obtain ⟨_,_,_,arch,_⟩ := models i.val i.property
    obtain ⟨Z,_,_,_,e,_,j,eq,_⟩ := arch v
    rw [← M.shellIn_val A regular bad low i.val i.property]
    exact eq ▸ (j e).property
  have reps : ContinuousReps (KLFixed η cusp (wwLevelIdeal E A.R)) :=
    fun x => smooth (exhaust x.property)
  refine ⟨reps,?_⟩
  intro ev φ ρ
  have domain : (ξ.restrict s).real Set.univ = 1 := by
    simp [measureReal_def,trace_domain_mass_one ξ ha axis]
  have sel (i) (hi : i ∈ p) :
      TTSelectedWhittaker E L (fun w hw => component w hw i) (α i) ξ s (φ i) h (Lfin i) ∧
      ρ i ≠ 0 ∧ 0 < spectralMass E n (ρ i) := by
    obtain ⟨W,R,fin,arch,hm,ha',tables,profile,rot,hf,ray⟩ := models i hi
    have hc : (vec i).val ∈ harmonicCuspSpace (finitePGLHaar F) η ξ s :=
      inc (vec i).property.1
    have e := tt_selected_local η E L cover v ξ s axis domain W R h A i hi reps (vec i)
      fin arch hm (α i) ha' tables hh profile rot (Lfin i) hf ray hc
    have hn : ρ i ≠ 0 := by
      apply e.2
      intro hz
      have hu : ⟪(vec i).val,(vec i).val⟫_ℂ = 1 := packetShell_unit M A regular bad low i hi
      rw [hz,inner_zero_left] at hu
      exact zero_ne_one hu
    exact ⟨e.1,hn,spectralMass_pos E n (fun j => (tt_row_weight (hh j)).1) _ hn⟩
  refine ⟨sel,?_⟩
  intro b norm
  have hs := harmonic_packet_support A support coverage
  letI : FiniteDimensional ℂ ↥(M.fixedSpan A) := harmonic_fixed_finite M A
  refine ⟨⟨p,hs,A,vol,M,powers,regular,support,cusp,law,low,exhaust,
    Submodule.finiteDimensional_of_le exhaust,reps,fun i hi => (sel i hi).1,norm⟩,?_⟩
  intro i hi hc
  have hp : i ∈ p := (Finset.mem_filter.mp (hs.symm ▸
    (show i ∈ S.filter (fun j => c j ≠ 0) from Finset.mem_filter.mpr ⟨hi,hc⟩) :
      i ∈ p.filter (fun j => c j ≠ 0))).1
  have hn := norm i hp hc
  have he : adjointMass (b i) (harmonicScale h) E = spectralMass E n (ρ i) :=
    adjoint_packet_mass E n (b i) _ hn
  rw [he,hn]
  exact ⟨pow_pos (norm_pos_iff.mpr (sel i hp).2.1) 2,(sel i hp).2.2⟩

end QuadraticTwists.Hilbert.Hecke
