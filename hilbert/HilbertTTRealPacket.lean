import HilbertTTRealWhittaker
import HilbertTTExceptionalRealization
import HilbertTTCuspSummand
import HilbertTTRealCover
import HilbertWWMajorant

/-! §24, v1 lines 5436–5438. Uniform unipotent integrability on
translates of the lowest vector and their integrable superpositions.
Insert the local models at the same packet shell for the three rows. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset
open scoped Classical ComplexConjugate
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
open scoped InnerProductSpace
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 200000

section Arch
local notation "N" => fun b : ℝ => realClass (axisUnit b)

theorem tt_axis_density (g : RealPGL) :
    ∃ a c : ℝ, 0 < a ∧ ∀ b : ℝ, (realHeight (N b * g))⁻¹ ^ 2 ≤ density a c b := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective g
  let A := u.val 1 0 ^ 2 + u.val 1 1 ^ 2
  let B := u.val 0 0 * u.val 1 0 + u.val 0 1 * u.val 1 1
  let d := |u.val.det|
  have hd : 0 < d := abs_pos.mpr (real_det_ne _)
  have hA : 0 < A := by
    have h := real_det_ne u
    rw [Matrix.det_fin_two] at h
    by_cases he : u.val 1 0 = 0
    · have hf : u.val 1 1 ≠ 0 := fun hf => h (by rw [he,hf]; ring)
      unfold A
      positivity
    unfold A
    positivity
  refine ⟨A/d,B/A,div_pos hA hd,?_⟩
  intro b
  let M := (axisUnit b * u).val
  have dm : |M.det| = d := by
    change |(!![(1:ℝ),b;0,1] * u.val).det| = _
    rw [Matrix.det_mul]
    simp [Matrix.det_fin_two,d]
  have hm : A * frobSq M = d^2 + (A*b+B)^2 + A^2 := by
    change A * frobSq (!![(1:ℝ),b;0,1] * u.val) = _
    simp [A,B,d,sq_abs,frobSq,Matrix.mul_apply,Fin.sum_univ_two,Matrix.det_fin_two]
    ring
  have hF : 0 < frobSq M := by
    have h := frob_det M
    rw [dm] at h
    linarith
  change (realHeight (realClass (axisUnit b) * realClass u))⁻¹ ^ 2 ≤ _
  rw [← map_mul,inv_pow,tt_real_height_formula,dm,inv_div]
  change d / frobSq M ≤ _
  have e : density (A/d) (B/A) b = d*A/(d^2+(A*b+B)^2) := by
    unfold density
    field_simp
    ring
  rw [e,div_le_div_iff₀ hF (by positivity),mul_assoc,hm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hd.le

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    {μ : Measure RealPGL} {n : ℕ} {ρ : RealPGL → X ≃ₗᵢ[ℂ] X} {v : X}
    (H : LowestInput μ n ρ v)
include H

theorem tt_real_orbit_mass (g : RealPGL) :
    Integrable (ttRealIntegrand ρ v (ρ g v)) ∧
    (∫ b, ‖ttRealIntegrand ρ v (ρ g v) b‖) ≤ 2^(n+1) * Real.pi := by
  obtain ⟨a,c,ha,he⟩ := tt_axis_density g
  obtain ⟨hi,hv⟩ := cauchy_mass ha c
  have hc : Continuous (N) := QuotientGroup.continuous_mk.comp axisUnit_cont
  have hf : Continuous (ttRealIntegrand ρ v (ρ g v)) :=
    (Complex.continuous_conj.comp (show Continuous charOne by unfold charOne; fun_prop)).mul
      (continuous_const.inner ((H.cont _).comp hc))
  have hb (b) : ‖ttRealIntegrand ρ v (ρ g v) b‖ ≤ (2:ℝ)^(n+1) * density a c b := by
    rw [ttRealIntegrand,norm_mul,RCLike.norm_conj,char_norm,one_mul,← H.rep]
    have h := real_decay_upper n H.even (N b * g)
    have hd := realDegree_pos H.weight
    rw [lowest_projector H,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,
      RCLike.norm_conj,mul_assoc] at h
    refine (le_of_mul_le_mul_left h hd).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hp := height_pos (N b * g)
    have hu : 1 ≤ realHeight (N b * g) := by nlinarith [tt_real_height_sq (N b * g)]
    exact (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hu)
      (show 2 ≤ n+1 by have := H.weight; omega)).trans (he b)
  refine ⟨(hi.const_mul _).mono' hf.aestronglyMeasurable (Eventually.of_forall hb),?_⟩
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (hi.const_mul _) (Eventually.of_forall hb)).trans_eq ?_
  rw [integral_const_mul,hv]

theorem tt_real_synthesis [CompleteSpace X] [μ.IsHaarMeasure]
    (f : RealPGL → ℂ) (hc : Continuous f) (hi : Integrable f μ) :
    Integrable (ttRealIntegrand ρ v (∫ g, f g • ρ g v ∂μ)) := by
  let F := fun p : RealPGL × ℝ => f p.1 * ttRealIntegrand ρ v (ρ p.1 v) p.2
  have hn : Continuous (N) := QuotientGroup.continuous_mk.comp axisUnit_cont
  have hm : Continuous F := by
    simp only [F,ttRealIntegrand,← H.rep]
    exact (hc.comp continuous_fst).mul
      ((Complex.continuous_conj.comp ((show Continuous charOne by unfold charOne; fun_prop).comp
        continuous_snd)).mul (continuous_const.inner ((H.cont v).comp
          ((hn.comp continuous_snd).mul continuous_fst))))
  have hF : Integrable F (μ.prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall fun g => (tt_real_orbit_mass H g).1.const_mul (f g),?_⟩
    apply (hi.norm.mul_const ((2:ℝ)^(n+1) * Real.pi)).mono'
      hm.norm.aestronglyMeasurable.integral_prod_right'
    filter_upwards with g
    simp only [F,norm_mul,integral_const_mul,Real.norm_eq_abs]
    rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left (tt_real_orbit_mass H g).2 (norm_nonneg _)
  have hv : Integrable (fun g => f g • ρ g v) μ := by
    refine hi.norm.mono' (hc.smul (H.cont v)).aestronglyMeasurable ?_
    filter_upwards with g
    simp [norm_smul,H.unit]
  apply hF.integral_prod_right.congr
  filter_upwards with b
  have hu : Integrable (fun g => ρ (N b) (f g • ρ g v)) μ := by
    exact (ρ (N b)).toContinuousLinearEquiv.toContinuousLinearMap.integrable_comp hv
  have eq : ρ (N b) (∫ g, f g • ρ g v ∂μ) = ∫ g, ρ (N b) (f g • ρ g v) ∂μ :=
    ((ρ (N b)).toLinearIsometry.integral_comp_comm (μ:=μ) (fun g => f g • ρ g v)).symm
  rw [ttRealIntegrand,eq,← integral_inner hu,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with g
  simp only [F,ttRealIntegrand,map_smul,inner_smul_right]
  ring
end Arch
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
attribute [local instance] projMeas projBorel

include axis in
theorem tt_cusp_total {J : Type} (Q : J → Submodule ℂ (Lp ℂ 2 Ω))
    (hq : ∀ j, IsClosed (Q j : Set (Lp ℂ 2 Ω)))
    (iq : ∀ j g, ∀ z ∈ Q j, traceRight m η g z ∈ Q j)
    (irr : ∀ j (U : Submodule ℂ (Lp ℂ 2 Ω)), U ≤ Q j → U ≠ ⊥ →
      IsClosed (U : Set (Lp ℂ 2 Ω)) → (∀ g, ∀ z ∈ U, traceRight m η g z ∈ U) → U = Q j)
    (witness : ∀ j, ∃ z ∈ Q j, z ≠ 0 ∧ z ∈ C ∧
      ∃ u : Set (AdeleRing (𝓞 F) F), IsAddFundamentalDomain F u ξ ∧
        ∀ᵐ g ∂(m).prod (Measure.pi η), ttConstantTerm ξ (⇑z) u g = 0)
    (vol : (ξ.restrict s).real Set.univ = 1) :
    (⨆ j, Q j).topologicalClosure ≤ harmonicCuspSpace m η ξ s := by
  apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
  exact iSup_le fun j => tt_cusp_summand m η ξ axis vol (Q j) (hq j) (iq j) (irr j) (witness j)

section Insert
variable {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {p : Finset ι}
    {D : Set (Ideal (𝓞 F))} {K : ℝ} {r : Places D K → ℕ} {x : ι → Places D K → ℝ}
    {h : InfinitePlace F → ℕ}
    (M : PacketModel E mixedTraceChar L component p r x η (fun j => 2*h j-1) (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (regular : M.ρ = traceRight (finitePGLHaar F) η) (i : p) (j : InfinitePlace F)
local notation "u₀" => (fun w : E => TracePlace.h (L (Subtype.val w) (Subtype.property w))
    (component (Subtype.val w) (Subtype.property w) (Subtype.val i)))
local notation "b₀" => (fun k => GoodVector.v (PacketModel.good M i k))
local notation "c₀" => (fun k => RealVector.v (PacketModel.arch M i k))
local notation "N" => fun b : ℝ => realClass (axisUnit b)

include regular in
theorem tt_real_packet_insert
    {Z : Type} [AddCommGroup Z] [Module ℂ Z] [UniformSpace Z] [IsUniformAddGroup Z]
    [ContinuousSMul ℂ Z] [BaireSpace Z] [FirstCountableTopology Z]
    (σ : RealPGL →* Module.End ℂ Z) (e : Z)
    (T : Z →ₗ[ℂ] (M.arch i j).X) (ht : Continuous T) (he : T e = (M.arch i j).v)
    (eq : ∀ g z, T (σ g z) = (M.arch i j).ρ g (T z))
    (syn : ∀ z, ∃ f : RealPGL → ℂ, Continuous f ∧ Integrable f (η j) ∧
      T z = ∫ g, f g • (M.arch i j).ρ g (M.arch i j).v ∂η j)
    (rep : ∀ z, M.pure i u₀ b₀ (Function.update c₀ j (T z)) ∈ C)
    (uniq : ∀ d f : Z →L[ℂ] ℂ,
      (∀ b z, d (σ (N b) z) = charOne b * d z) →
      (∀ b z, f (σ (N b) z) = charOne b * f z) →
      ∀ z w, d z * f w = d w * f z) :
    ∃ W : RealPGL → ℂ, TTPlaceRealization η (fun g => (1,Pi.mulSingle j g))
      (fun b : ℝ => localClass (axisUnit b)) charOne (M.vector i u₀) W ∧
      (∀ y hy, W (mellinDiag y hy) = lowestWhittaker (h j) y) ∧
      (∀ g θ, W (g * realClass (klRotation θ)) = Complex.exp (θ*Complex.I)^(2*h j) * W g) := by
  let B := M.pure i u₀ b₀
  have pair (z w) : ⟪B z,B w⟫_ℂ =
      ((∏ k, ⟪u₀ k,u₀ k⟫_ℂ) * ∏ k, ⟪b₀ k,b₀ k⟫_ℂ) * ∏ k, ⟪z k,w k⟫_ℂ :=
    M.pair i _ _ _ _ _ _
  let J := archInsertion B pair c₀ j T C rep
  have hj : Continuous J := archInsertion_cont B pair c₀ j T C rep ht
  have inter (g z) : J (σ g z) = continuousRight m η (1,Pi.mulSingle j g) (J z) := by
    apply Subtype.ext
    change B (Function.update c₀ j (T (σ g z))) =
      traceRight m η (1,Pi.mulSingle j g) (B (Function.update c₀ j (T z)))
    rw [← regular,eq]
    exact (packetArch_single M i u₀ b₀ c₀ j (T z) g).symm
  have hi (z) : Integrable (ttRealIntegrand (M.arch i j).ρ (M.arch i j).v (T z)) := by
    obtain ⟨f,hf,hf',hz⟩ := syn z
    rw [hz]
    exact tt_real_synthesis (M.arch i j).data f hf hf'
  have hv : (J e).val = M.vector i u₀ := by
    change B (Function.update c₀ j (T e)) = B c₀
    rw [he]
    exact congrArg B (Function.update_eq_self j c₀)
  rw [← hv]
  exact tt_real_realization η j (M.arch i j) σ e T ht he eq hi J hj inter uniq
end Insert
include cover v axis ha in
theorem tt_real_packet (h : V → ℕ) (hh : ∀ j, 2 ≤ h j)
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
    {J : Type} (Q : J → Submodule ℂ (Lp ℂ 2 Ω))
    (hq : ∀ j, IsClosed (Q j : Set (Lp ℂ 2 Ω)))
    (iq : ∀ j g, ∀ z ∈ Q j, traceRight m η g z ∈ Q j)
    (simple : ∀ j (U : Submodule ℂ (Lp ℂ 2 Ω)), U ≤ Q j → U ≠ ⊥ →
      IsClosed (U : Set (Lp ℂ 2 Ω)) → (∀ g, ∀ z ∈ U, traceRight m η g z ∈ U) → U = Q j)
    (witness : ∀ j, ∃ z ∈ Q j, z ≠ 0 ∧ z ∈ C ∧
      ∃ u : Set (AdeleRing (𝓞 F) F), IsAddFundamentalDomain F u ξ ∧
        ∀ᵐ g ∂(m).prod (Measure.pi η), ttConstantTerm ξ (⇑z) u g = 0)
    (total : cusp ≤ (⨆ j, Q j).topologicalClosure) :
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
  (∀ i ∈ p, (∀ w ∉ E, ‖(α i w:ℂ)‖ = 1) ∧
    Differentiable ℂ (Lfin i) ∧ MixedEulerRay E (α i) (Lfin i)) →
  (∀ i ∈ p, ∀ w : P, w ∉ E → K < (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) →
      (∫ y in sphericalSet w 1,
        traceRight m η (ttFiniteInsert w (pglAtHomeo w y),1) (vec i).val ∂sphericalHaar w) =
      ((Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ) *
        ((2*(α i w:ℂ).re:ℝ):ℂ)) • (vec i).val) →
  (∀ i ∈ p, ∀ w (hw : w ∈ E), let D := L w hw
    let σ := component w hw i
    ∀ g : D.D.G, IsLocallyConstant (fun y : (fieldAt w)ˣ =>
      D.P.W σ (D.D.ρ σ g (D.h σ)) y.val)) →
  (∀ (i : p) (j : V), let D := M.arch i j
    ∃ (Z : Type) (_ : AddCommGroup Z) (_ : Module ℂ Z) (_ : UniformSpace Z)
      (_ : IsUniformAddGroup Z) (_ : ContinuousSMul ℂ Z) (_ : BaireSpace Z)
      (_ : FirstCountableTopology Z) (σ : RealPGL →* Module.End ℂ Z) (e : Z) (T : Z →ₗ[ℂ] D.X),
      Continuous T ∧ T e = D.v ∧ (∀ g z, T (σ g z) = D.ρ g (T z)) ∧
      (∀ z, ∃ f : RealPGL → ℂ, Continuous f ∧ Integrable f (η j) ∧
        T z = ∫ g, f g • D.ρ g D.v ∂η j) ∧
      (∀ z, M.pure i (fun w => (L w.val w.property).h (component w.val w.property i.val))
        (fun k => (M.good i k).v) (Function.update (fun k => (M.arch i k).v) j (T z)) ∈ C) ∧
      ∀ d f : Z →L[ℂ] ℂ,
        (∀ b : ℝ, ∀ z, d (σ (realClass (axisUnit b)) z) = charOne b * d z) →
        (∀ b : ℝ, ∀ z, f (σ (realClass (axisUnit b)) z) = charOne b * f z) →
        ∀ z w, d z * f w = d w * f z) →
  ∃ reps : ContinuousReps (KLFixed η cusp (wwLevelIdeal E A.R)),
  let ev := evaluation (KLFixed η cusp (wwLevelIdeal E A.R)) reps
  let φ := fun i z => ev z (vec i)
  let ρ := fun i => ttLineCoefficient E L ξ s (φ i)
  (∀ i ∈ p, TTSelectedWhittaker E L (fun w hw => component w hw i) (α i) ξ s (φ i) h (Lfin i) ∧
    ρ i ≠ 0 ∧ 0 < spectralMass E n (ρ i)) ∧
  (∀ b : ι → Finset P → ℝ, (∀ i ∈ p, c i ≠ 0 → b i E = ‖ρ i‖^2) →
    harmonicPacketAt E L η ξ s h hh component α Lfin b S ∧
    ∀ i ∈ S, c i ≠ 0 → 0 < b i E ∧ 0 < adjointMass (b i) (harmonicScale h) E) := by
  intro K n even sat c M powers regular law low exhaust vec data tail lc arch
  have domain : (ξ.restrict s).real Set.univ = 1 := by
    simp [measureReal_def,trace_domain_mass_one ξ ha axis]
  have inc := total.trans (tt_cusp_total η ξ s axis Q hq iq simple witness domain)
  refine harmonic_packet_shell E L η v cover ξ s axis ha h hh component α Lfin S p
    A vol support coverage irr cusp inc M powers regular law low exhaust ?_
  intro i hi
  let t : p := ⟨i,hi⟩
  have real (j : V) : ∃ R : RealPGL → ℂ, TTPlaceRealization η (fun g => (1,Pi.mulSingle j g))
      (fun b : ℝ => localClass (axisUnit b)) charOne (vec i).val R ∧
      (∀ y hy, R (mellinDiag y hy) = lowestWhittaker (h j) y) ∧
      (∀ g θ, R (g * realClass (klRotation θ)) = Complex.exp (θ*Complex.I)^(2*h j) * R g) := by
    obtain ⟨Z,_,_,_,_,_,_,_,σ,e,T,ht,he,eq,syn,rep,uniq⟩ := arch t j
    unfold vec
    rw [M.shellIn_val A regular (fun w => (mixed_prime_mem E w).mpr) low i hi]
    exact tt_real_packet_insert E L η (h:=h) M regular t j σ e T ht he eq syn rep uniq
  choose R hR using real
  have smooth : (vec i).val ∈ C := by
    obtain ⟨Z,_,_,_,e,_,j,hj,_⟩ := (hR v).1
    rw [← hj]
    exact (j e).property
  obtain ⟨unit,hf,ray⟩ := data i hi
  obtain ⟨W,fin,hm,tables⟩ := tt_finite_packet η E L cover v ξ s axis domain α M regular t
    powers A inc low unit smooth (tail i hi) (lc i hi)
  exact ⟨W,R,fin,fun j => (hR j).1,hm,unit,tables,fun j => (hR j).2.1,
    fun j => (hR j).2.2,hf,ray⟩

end QuadraticTwists.Hilbert.Hecke
