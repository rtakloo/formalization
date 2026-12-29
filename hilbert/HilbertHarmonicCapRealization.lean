import HilbertHarmonicGrowingCap
import HilbertTTRealPacket
import HilbertAdjointWeightCutoff

/-! §28, v1 lines 6687–6694. Retain exact occurrence and the local
realizations at a fixed test. Count the full fixed tensors, including
those with zero spectral multiplier. Compare the normalized coefficient
on one line independently of its phase and of the evaluation space. -/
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

theorem harmonic_cap_tensor_upper (T : ∀ i, MultilinearMap ℂ (Z i) H) :
    Module.finrank ℂ ↥(Submodule.span ℂ {x | ∃ i, ∃ u, T i u = x}) ≤
      ∑ i, ∏ j, Module.finrank ℂ (Z i j) := by
  let b := fun i j => Module.finBasis ℂ (Z i j)
  let ι₀ (i : ι) := ∀ j, Fin (Module.finrank ℂ (Z i j))
  let v := fun r : Σ i, ι₀ i => T r.1 (fun j => b r.1 j (r.2 j))
  let M := Submodule.span ℂ (Set.range v)
  letI : FiniteDimensional ℂ M := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  refine (Submodule.finrank_mono (t:=M) ?_).trans ?_
  · apply Submodule.span_le.mpr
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
  · have he : Fintype.card (Σ i, ι₀ i) = ∑ i, ∏ j, Module.finrank ℂ (Z i j) := by
      simp [ι₀,Fintype.card_sigma,Fintype.card_pi]
    rw [← he]
    exact finrank_range_le_card (R:=ℂ) v

theorem harmonic_cap_tensor_lower [FiniteDimensional ℂ H]
    (T : ∀ i, (∀ j, Z i j) → H)
    (pair : ∀ i u v, ⟪T i u,T i v⟫_ℂ = ∏ j, ⟪u j,v j⟫_ℂ)
    (orth : ∀ i k, i ≠ k → ∀ u v, ⟪T i u,T k v⟫_ℂ = 0) :
    ∑ i, ∏ j, Module.finrank ℂ (Z i j) ≤ Module.finrank ℂ H := by
  let b := fun i j => stdOrthonormalBasis ℂ (Z i j)
  let ι₀ (i : ι) := ∀ j, Fin (Module.finrank ℂ (Z i j))
  let v := fun r : Σ i, ι₀ i => T r.1 (fun j => b r.1 j (r.2 j))
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    rintro ⟨i,x⟩ ⟨k,y⟩
    by_cases h : i = k
    · subst k
      change ⟪T i (fun j => b i j (x j)),T i (fun j => b i j (y j))⟫_ℂ = _
      rw [pair]
      by_cases eq : x = y
      · subst y
        rw [if_pos rfl]
        exact Finset.prod_eq_one fun j _ => by
          simp [inner_self_eq_norm_sq_to_K,(b i j).orthonormal.norm_eq_one]
      have hn : (⟨i,x⟩ : Σ i, ι₀ i) ≠ ⟨i,y⟩ := by simpa using eq
      rw [if_neg hn]
      obtain ⟨j,hj⟩ := Function.ne_iff.mp eq
      exact Finset.prod_eq_zero (Finset.mem_univ j) ((b i j).orthonormal.inner_eq_zero hj)
    have hn : (⟨i,x⟩ : Σ i, ι₀ i) ≠ ⟨k,y⟩ := fun e => h (congrArg Sigma.fst e)
    rw [if_neg hn]
    exact orth i k h _ _
  simpa [ι₀,Fintype.card_sigma,Fintype.card_pi] using hv.linearIndependent.fintype_card_le_finrank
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

/- The full admissible family needs only isometric pure tensors in the
common level space, with no spanning or compatibility with the chosen
finite packet. Compare their dimensions on every finite subfamily. -/
theorem harmonic_cap_occurrence (X : Submodule ℂ H) (exhaust : X ≤ P.fixedSpan A)
    (adm : ι → Prop) (valid : ∀ i ∈ l, adm i)
    (T : ∀ i, adm i → (∀ w : E, A.localFixed i w) → X)
    (pair : ∀ i hi u v, ⟪T i hi u,T i hi v⟫_ℂ = ∏ w, ⟪u w,v w⟫_ℂ)
    (orth : ∀ i hi j hj, i ≠ j → ∀ u v, ⟪T i hi u,T j hj v⟫_ℂ = 0) :
    ∀ i, i ∈ l ↔ adm i ∧ ∀ w : E, Nontrivial (A.localFixed i w) := by
  let d := fun i => ∏ w : E, Module.finrank ℂ ↥(A.localFixed i w)
  letI : FiniteDimensional ℂ ↥(P.fixedSpan A) := harmonic_fixed_finite P A
  letI : FiniteDimensional ℂ X := Submodule.finiteDimensional_of_le exhaust
  have upper : Module.finrank ℂ X ≤ ∑ i ∈ l, d i := by
    letI : ∀ i : l, ∀ w : E, FiniteDimensional ℂ ↥(A.localFixed i.val w) :=
      fun i w => (A.family w).finite (A.R w) (component w.val w.property i.val)
    rw [← Finset.sum_attach]
    exact (Submodule.finrank_mono exhaust).trans
      (harmonic_cap_tensor_upper (Z:=fun i : l => fun w : E => ↥(A.localFixed i.val w))
        (fun i => pairMultilinear (P.fixedVector A i) (P.fixedVector_pair A i)))
  have lower (t : Finset ι) (ht : ∀ i ∈ t, adm i) : ∑ i ∈ t, d i ≤ Module.finrank ℂ X := by
    letI : ∀ i : t, ∀ w : E, FiniteDimensional ℂ ↥(A.localFixed i.val w) :=
      fun i w => (A.family w).finite (A.R w) (component w.val w.property i.val)
    rw [← Finset.sum_attach]
    exact harmonic_cap_tensor_lower (Z:=fun i : t => fun w : E => ↥(A.localFixed i.val w))
      (fun i => T i.val (ht _ i.property)) (fun i => pair _ _)
      (fun i j ne => orth _ _ _ _ (fun e => ne (Subtype.ext e)))
  intro i
  constructor
  · intro hi
    refine ⟨valid i hi,fun w => ?_⟩
    refine ⟨⟨⟨_,A.shell_mem i hi w⟩,0,?_⟩⟩
    intro he
    have he' : (L w.val w.property).h (component w.val w.property i) = 0 :=
      congrArg Subtype.val he
    have hu := (L w.val w.property).H.unit (component w.val w.property i)
    rw [he',norm_zero] at hu
    exact zero_ne_one hu
  rintro ⟨hi,hfix⟩
  by_contra hn
  have pos : 0 < d i := by
    apply Finset.prod_pos
    intro w _
    letI := (A.family w).finite (A.R w) (component w.val w.property i)
    exact Module.finrank_pos_iff.mpr (hfix w)
  have he := (lower (insert i l) (by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hi
    exact valid j hj)).trans upper
  rw [Finset.sum_insert hn] at he
  omega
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
local notation "m" => finitePGLHaar F
local notation "Ω" => traceVolume m η
local notation "C" => continuousClasses Ω
local notation "H₀" => Lp ℂ 2 Ω
attribute [local instance] projMeas projBorel

/- A comparison may use a different evaluation space and a different
unit vector on the same line. -/
omit [ξ.IsAddHaarMeasure] [ξ.Regular] in
theorem harmonic_cap_match {X Y : Submodule ℂ H₀} (rx : ContinuousReps X)
    (ry : ContinuousReps Y) (x : X) (y : Y) (hx : ‖x.val‖ = 1) (hy : ‖y.val‖ = 1)
    (line : y.val ∈ Submodule.span ℂ {x.val}) :
    ‖ttLineCoefficient E L ξ s (fun z => evaluation X rx z x)‖ ^ 2 =
    ‖ttLineCoefficient E L ξ s (fun z => evaluation Y ry z y)‖ ^ 2 := by
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp line
  have unit : ‖a‖ = 1 := by
    rw [← ha,norm_smul,hx,mul_one] at hy
    exact hy
  have he := evaluation_across X rx Y ry (a • x) y ha
  rw [← he]
  have hc : ttLineCoefficient E L ξ s (fun z => evaluation X rx z (a • x)) =
      a * ttLineCoefficient E L ξ s (fun z => evaluation X rx z x) := by
    rw [ttLineCoefficient,ttLineCoefficient,← mul_div_assoc,← integral_const_mul]
    apply congrArg (· / _)
    apply integral_congr_ae
    filter_upwards with t
    rw [map_smul,smul_eq_mul,mul_left_comm]
  rw [hc,norm_mul,unit,one_mul]


/- The conclusion is the models binder of harmonic_ordinary_cap.
The coefficients a are fixed before R and B. At an active index it
suffices to match one unit vector on the indicated line, evaluated in
any continuous subspace and with the original local trace models. -/
include v cover axis ha in
theorem harmonic_cap_models
    (N : ∀ w : P, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (D₀ : ∀ w, MixedFamily w (N w))
    (x : ∀ w, ι → (N w).D.Ω) (H : ℕ → V → ℕ) (hh₀ : ∀ k j, 2 ≤ H k j)
    (α₀ : ℕ → ι → P → ℂˣ) (adm₀ : ℕ → ι → Prop)
    (a : ℕ → ι → Finset P → ℂ) (L₀ : ℝ → ℕ → ι → ℂ → ℂ)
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
      ∃ (cusp : Submodule ℂ H₀) (J : Type) (Q : J → Submodule ℂ H₀),
      (∀ j, IsClosed (Q j : Set H₀)) ∧
      (∀ j g, ∀ z ∈ Q j, traceRight m η g z ∈ Q j) ∧
      (∀ j (Y : Submodule ℂ H₀), Y ≤ Q j → Y ≠ ⊥ →
        IsClosed (Y : Set H₀) → (∀ g, ∀ z ∈ Y, traceRight m η g z ∈ Y) → Y = Q j) ∧
      (∀ j, ∃ z ∈ Q j, z ≠ 0 ∧ z ∈ C ∧
        ∃ u : Set (AdeleRing (𝓞 F) F), IsAddFundamentalDomain F u ξ ∧
          ∀ᵐ g ∂(m).prod (Measure.pi η), ttConstantTerm ξ (⇑z) u g = 0) ∧
      cusp ≤ (⨆ j, Q j).topologicalClosure ∧
      let K := ∏ j, 2 * (h j:ℝ)
      let n := fun j => 2*h j-1
      let even : ∀ j, Even (n j+1) := fun j => (tt_row_weight (hh j)).2
      let sat := fun i (q : Places (mixedPrimeSet U) K) => 2 * (α i (goodPlace q) : ℂ).re
      let c := fun i => ∏ w ∈ U, if hw : w ∈ U then (T w hw).B.A (component w hw i) else 1
      ∃ M : PacketModel U mixedTraceChar T component p (fun _ => 0) sat η n H₀,
      M.AllPowers ∧
      ∃ regular : M.ρ = traceRight m η,
      KLOperatorLaw η cusp n even ∧
      ∃ low : ∀ i u, M.fixedVector A i u ∈ cusp,
      KLFixed η cusp (wwLevelIdeal U A.R) ≤ M.fixedSpan A ∧
      let vec := M.shellIn A regular (fun w => (mixed_prime_mem U w).mpr) low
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
      ∀ i ∈ p, c i ≠ 0 →
        ∃ (Y : Submodule ℂ H₀) (ry : ContinuousReps Y) (y : Y),
          ‖y.val‖ = 1 ∧ (vec i).val ∈ Submodule.span ℂ {y.val} ∧
          ‖a k i U‖^2 = ‖ttLineCoefficient U (fun w _ => N w) ξ s
            (fun z => evaluation Y ry z y)‖^2) :
    ∀ᶠ R in atTop, ∀ B : ∀ w ∈ adjointCutoff E R, SpectralTest (N w).D (N w).h,
      let T := fun w hw => { N w with B := B w hw }
      ∀ᶠ k in atTop, harmonicCapShell (adjointCutoff E R) T η ξ s (H k) (hh₀ k)
        (fun w _ => x w) (α₀ k) (L₀ R k) (fun i U => ‖a k i U‖^2)
        (fun i => adm₀ k i ∧ ∀ w ∉ adjointCutoff E R, ((D₀ w).label (x w i)).1 = 0) := by
  have domain : (ξ.restrict s).real Set.univ = 1 := by
    simp [measureReal_def,trace_domain_mass_one ξ ha axis]
  filter_upwards [inputs] with R hR
  intro B T
  let U := adjointCutoff E R
  have cov : ∀ w : P, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ U :=
    fun w hw => (adjoint_cutoff_mem E R w).1 (cover w hw)
  filter_upwards [hR B] with k hk
  obtain ⟨p,A,vol,support,occ,irr,cusp,J,Q,hq,iq,simple,witness,total,M,powers,regular,law,
    low,exhaust,data,tail,lc,arch,coef⟩ := hk
  let h := H k
  let α := α₀ k
  let vec := M.shellIn A regular (fun w => (mixed_prime_mem U w).mpr) low
  have inc := total.trans (tt_cusp_total η ξ s axis Q hq iq simple witness domain)
  refine ⟨p,A,vol,support,occ,irr,cusp,inc,M,powers,regular,law,low,exhaust,?_,?_⟩
  · intro i hi
    let t : p := ⟨i,hi⟩
    have real (j : V) : ∃ R : RealPGL → ℂ, TTPlaceRealization η (fun g => (1,Pi.mulSingle j g))
        (fun b : ℝ => localClass (axisUnit b)) charOne (vec i).val R ∧
        (∀ y hy, R (mellinDiag y hy) = lowestWhittaker (h j) y) ∧
        (∀ g θ, R (g * realClass (klRotation θ)) = Complex.exp (θ*Complex.I)^(2*h j) * R g) := by
      obtain ⟨Z,_,_,_,_,_,_,_,σ,e,T₀,ht,he,eq,syn,rep,uniq⟩ := arch t j
      unfold vec
      rw [M.shellIn_val A regular (fun w => (mixed_prime_mem U w).mpr) low i hi]
      exact tt_real_packet_insert U T η (h:=h) M regular t j σ e T₀ ht he eq syn rep uniq
    choose R hR using real
    have smooth : (vec i).val ∈ C := by
      obtain ⟨Z,_,_,_,e,_,j,hj,_⟩ := (hR v).1
      rw [← hj]
      exact (j e).property
    obtain ⟨unit,hf,ray⟩ := data i hi
    obtain ⟨W,fin,hm,tables⟩ := tt_finite_packet η U T cov v ξ s axis domain α M regular t
      powers A inc low unit smooth (tail i hi) (lc i hi)
    exact ⟨W,R,fin,fun j => (hR j).1,hm,unit,tables,fun j => (hR j).2.1,
      fun j => (hR j).2.2,hf,ray⟩
  · intro reps ev φ ρ i hi hc
    obtain ⟨Y,ry,y,hy,line,matchY⟩ := coef i hi hc
    have hu : ‖(vec i).val‖ = 1 := by
      have e : ⟪(vec i).val,(vec i).val⟫_ℂ = 1 := packetShell_unit M A regular
        (fun w => (mixed_prime_mem U w).mpr) low i hi
      rw [norm_eq_sqrt_re_inner (𝕜:=ℂ),e,RCLike.one_re,Real.sqrt_one]
    exact matchY.trans (harmonic_cap_match U T η ξ s ry reps y (vec i) hy hu line)

end QuadraticTwists.Hilbert.Hecke
