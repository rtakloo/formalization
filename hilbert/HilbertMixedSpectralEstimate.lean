import HilbertMixedCalibratedEstimate
import HilbertKLPacketPeriods
import HilbertTraceCovolume
import HilbertRealFourierOne

/-! §25, v1 lines 5669–5766. The torus variable precedes the translated
unipotent variable. The translation is applied once, on the right. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical ComplexConjugate ENNReal
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "V" => InfinitePlace F

theorem mixed_mellin_one {k : Type} [Field k] : mellinUnit (1:kˣ) = 1 := by
  apply Units.ext
  change (!![1,0;0,1] : LocalMat k) = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

def mixedAxisLift {k : Type} [Field k] (p : U →+* k) (φ : F →+* k)
    (y D : Uˣ) (b : U) (m : GLRep F) : (LocalMat k)ˣ :=
  (mellinUnit (Units.map p.toMonoidHom y))⁻¹ * (mapUnits₂ φ (detUnit m) *
    (axisUnit (p b) * mellinUnit (Units.map p.toMonoidHom D)))

theorem mixed_axis_lift_val {k : Type} [Field k] (p : U →+* k) (φ : F →+* k)
    (hp : ∀ x, p (algebraMap F U x) = φ x) (y D : Uˣ) (b : U) (m : GLRep F) :
    (mixedAxisLift p φ y D b m).val =
      p.mapMatrix (mixedOrbitMatrix (algebraMap F U) y m.val b D) := by
  have hd (a : Uˣ) : p.mapMatrix !![a.val,0;0,1] =
      (mellinUnit (Units.map p.toMonoidHom a)).val := by
    change p.mapMatrix !![a.val,0;0,1] = !![p a.val,0;0,1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply]
  have hi : mellinUnit (Units.map p.toMonoidHom y⁻¹) =
      (mellinUnit (Units.map p.toMonoidHom y))⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← mellinUnit_mul,← map_mul,mul_inv_cancel,map_one,mixed_mellin_one]
  have hr : p.mapMatrix !![1,b;0,1] = (axisUnit (p b)).val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply,axisUnit]
  have hm : p.mapMatrix ((algebraMap F U).mapMatrix m.val) = (mapUnits₂ φ (detUnit m)).val := by
    ext i j
    exact hp (m.val i j)
  rw [mixedOrbitMatrix,map_mul,map_mul,map_mul,hd,hi,hm,hr,hd,mul_assoc,mul_assoc]
  rfl

variable [IsTotallyReal F]
variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
local notation "D" => mixedDomainDelta E τ L

theorem mixed_spectral_term (S : Set (Ideal (𝓞 F))) (K : ℝ) (I : Ideal (𝓞 F))
    (n : V → ℕ) (even : ∀ j, Even (n j+1)) (y : Uˣ) (b : U) (q : RationalPGL F) :
    wwGroupTest E τ L (heckeExponents (S:=S) (K:=K) I) n even
        ((mellinRepresentative y)⁻¹ * ((diagonalEquiv F q).val * translatedAxis E τ L b)) =
    eulerTest n (heckeExponents (S:=S) (K:=K) I) E (originalTests E τ L)
      (mixedOrbitMatrix (algebraMap F U) y (mixedAdeleRep q).val b D) := by
  conv_lhs => rw [← mixed_adele_rep_class q]
  let m := mixedAdeleRep q
  refine congrArg₂ (· * ·) ?_ ?_
  · let t := fun w => unitDet (mixedAxisLift (finiteAxisCoord w) (finiteEmbedding w) y D b m)
    refine Eq.trans (finite_hecke_lifts (S:=S) (K:=K) I E (originalTests E τ L)
      ((mellinFinite y)⁻¹ * (finiteDiagonal F (localClass (detUnit m)) *
        (axisFinite b * finiteShift E τ L))) t ?_) ?_
    · intro w
      change (mellinFinite y w)⁻¹ * (finiteDiagonal F (localClass (detUnit m)) w *
        (axisFinite b w * finiteShift E τ L w)) = _
      have hd : (mellinFiniteUnit w D).val = finiteDelta E τ L w :=
        (mixed_delta_exists E τ L).choose_spec.1 w
      dsimp only [t]
      simp only [finiteShift_coordinate,← hd]
      rw [pglAt_lift,detUnit_unitDet,mixedAxisLift,
        map_mul,map_inv,map_mul,map_mul]
      rfl
    exact finprod_congr fun w => congrArg
      (finiteTest (heckeExponents (S:=S) (K:=K) I) E (originalTests E τ L) w)
      (mixed_axis_lift_val (finiteAxisCoord w) (finiteEmbedding w) (fun _ => rfl) y D b m)
  refine Finset.prod_congr rfl fun v _ => ?_
  refine Eq.trans (congrArg (realTestPGL (n v) (even v)) (show _ =
    localClass (mixedAxisLift (realAxisCoord v) (realEmbedding v) y D b m) from ?_)) ?_
  · have hd : Units.map (realAxisCoord v).toMonoidHom D = 1 :=
      Units.ext ((mixed_delta_exists E τ L).choose_spec.2 v)
    rw [mixedAxisLift,hd,mixed_mellin_one,mul_one,map_mul,map_inv,map_mul]
    rfl
  exact (realTest_lift _ _ _).trans (congrArg (realProjector (n v))
    (mixed_axis_lift_val (realAxisCoord v) (realEmbedding v)
      (InfinitePlace.Completion.extensionEmbedding_of_isReal_coe (IsTotallyReal.isReal v)) y D b m))


theorem mixed_packet_lifts (f : TraceGroup F → ℂ) (a b : TraceGroup F) :
    packetSeries f (leftProjection (diagonalPGL F).range a)
      (leftProjection (diagonalPGL F).range b) =
    ∑' q : RationalPGL F, f (a⁻¹ * ((diagonalEquiv F q).val * b)) := by
  let Γ := (diagonalPGL F).range
  obtain ⟨u,hu⟩ := (leftProjection_fiber Γ _ a).mp
    (leftProjection_surj Γ (leftProjection Γ a)).choose_spec
  obtain ⟨v,hv⟩ := (leftProjection_fiber Γ _ b).mp
    (leftProjection_surj Γ (leftProjection Γ b)).choose_spec
  unfold packetSeries
  dsimp only
  rw [hu,hv]
  let e := ((Equiv.mulLeft u⁻¹).trans (Equiv.mulRight v)).trans (diagonalEquiv F).symm
  rw [← e.tsum_eq]
  apply tsum_congr
  intro γ
  dsimp only [e,Equiv.trans_apply]
  rw [Equiv.apply_symm_apply]
  change f ((u.val * a)⁻¹ * (γ.val * (v.val * b))) =
    f (a⁻¹ * ((u.val⁻¹ * γ.val * v.val) * b))
  simp only [_root_.mul_inv_rev,mul_assoc]

attribute [local instance] mixedIdeleMeas mixedIdeleBorel adelicMeas adelicBorel
variable [Countable F]
theorem mixed_packet_integral
    (μ : Measure Uˣ) [μ.IsHaarMeasure] (η : Measure U) [η.IsAddHaarMeasure]
    (s : Set Uˣ) (t : Set U)
    [MeasurableSpace (mellinClass F)] (hq : Measurable (fun y : Uˣ => (y : mellinClass F)))
    (data : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (n : V → ℕ) (even : ∀ j, Even (n j+1)) (K : ℝ) (I : Ideal (𝓞 F)) :
    let dm := (μ.restrict s).map (fun y : Uˣ => (y : mellinClass F))
    let r := heckeExponents (S:=mixedPrimeSet E) (K:=K) I
    let f := wwGroupTest E mixedTraceChar data r n even
    let TW := spectralAxisTW E (packetSeries f) mixedTraceChar data (mixedDomainChar mixedTraceChar)
    Integrable TW (dm.prod (η.restrict t)) →
    (∫ z, TW z ∂dm.prod (η.restrict t)) = mixedTraceIntegral μ η E data s t n K I := by
  intro dm r f TW hi
  letI := mixed_idele_sigma_finite μ
  letI := adelic_sigma F
  let q := fun y : Uˣ => (y : mellinClass F)
  have h : dm.prod (η.restrict t) = ((μ.prod η).restrict (s ×ˢ t)).map (Prod.map q id) := by
    rw [← Measure.prod_restrict,← Measure.map_prod_map _ _ hq measurable_id,Measure.map_id]
  rw [h] at hi ⊢
  rw [integral_map (hq.prodMap measurable_id).aemeasurable hi.aestronglyMeasurable]
  unfold mixedTraceIntegral
  apply integral_congr_ae
  filter_upwards with z
  change mixedDomainChar mixedTraceChar z.2 *
    packetSeries f (leftProjection (diagonalPGL F).range (mellinRepresentative z.1))
      (leftProjection (diagonalPGL F).range (translatedAxis E mixedTraceChar data z.2)) = _
  rw [mixed_packet_lifts]
  exact congrArg (_ * ·) (tsum_congr (mixed_spectral_term E mixedTraceChar data
    (mixedPrimeSet E) K I n even z.1 z.2))

attribute [local instance] adelicMeas adelicBorel fieldMeas localMeas localBorel
  localProper hHaar

attribute [local instance] addA axisAction axisConst axisMeas axisInv
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right

attribute [local instance] mixedUnitBorel mixedUnitCountable mixedTorusAction mixedTorusVAdd mixedPlaneAction
open Oscillation
set_option maxHeartbeats 9000000 in
theorem mixed_spectral_estimate {ι : Type} (v : V)
    (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) (ρ : Measure ℝˣ)
    [∀ w, (ν w).IsHaarMeasure] [ρ.IsHaarMeasure]
    (ξ : Measure Uˣ) [ξ.IsHaarMeasure]
    (h : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (hm : ξ (mixedIdeleStd F) = (∏ _v : V, ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)))
    (hr : ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (u : Set Uˣ) (hu : IsAddFundamentalDomain (Additive Fˣ) u ξ)
    (μ : Measure U) [μ.IsAddHaarMeasure] [μ.Regular]
    (s : Set U)
    (axis : IsAddFundamentalDomain F s μ)
    (ha : μ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
    (bad : Finset (FinitePlace F))
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ bad)
    (data : ∀ w ∈ bad, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (family : ∀ w hw, MixedFamily w (data w hw)) {ε : ℝ} (hε : 0 < ε) :
    let S := mixedPrimeSet bad
    let bad_eq := fun w => (mixed_prime_mem bad w).symm
    let τ := mixedTraceChar (F:=F)
    let ψ := mixedDomainChar τ
    let dm := (ξ.restrict u).map (fun y : Uˣ => (y : mellinClass F))
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : V → ℕ) (_hn : ∀ j, 3 ≤ n j) (even : ∀ j, Even (n j + 1))
      (K : ℝ) (_hK : (∏ j, mixedWeights n j) = K) (l : Finset ι)
    (component : ∀ w (hw : w ∈ bad), ι → (data w hw).D.Ω)
    (α : ι → FinitePlace F → ℂˣ)
    (_unitary : ∀ i ∈ l, ∀ w ∉ bad, ‖(α i w : ℂ)‖ = 1)
    {η : InfinitePlace F → Measure RealPGL} [∀ j, (η j).IsHaarMeasure]
    (_kl : ∀ j, Integrable (realTestPGL (n j) (even j)) (η j))
    {levels : TraceLevels bad τ data component l}
    (_hMass : ∀ w : bad, (data w.val w.property).D.μ ((levels.family w).levels 0) = 1)
    {P : PacketModel bad τ data component l (fun _ => 0)
      (fun i (q : Places S K) => 2 * (α i (goodPlace q) : ℂ).re) η n
      (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))}
    (_powers : P.AllPowers)
    (regular : P.ρ = traceRight (finitePGLHaar F) η)
    (_support : levels.wwLevel.FullSupport)
    {cusp : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))}
    (_law : KLOperatorLaw η cusp n even)
    (low : ∀ i u, P.fixedVector levels i u ∈ cusp)
    (_exhaust : KLFixed η cusp (wwLevelIdeal bad levels.R) ≤ P.fixedSpan levels)
    (_dim : FiniteDimensional ℂ ↥(KLFixed η cusp (wwLevelIdeal bad levels.R)))
    (reps : ContinuousReps (KLFixed η cusp (wwLevelIdeal bad levels.R))),
    let vec := P.shellIn levels regular (fun w => (bad_eq w).mp) low
    let evalAt := evaluation (KLFixed η cusp (wwLevelIdeal bad levels.R)) reps
    let φ := fun i y => evalAt y (vec i)
    let A := fun i => ∏ w ∈ bad, if hw : w ∈ bad then (data w hw).B.A (component w hw i) else 1
    ∀ I : Ideal (𝓞 F), 1 ≤ (Ideal.absNorm I : ℝ) → (Ideal.absNorm I : ℝ) ≤ K →
    (∀ w ∈ bad, ¬ w.maximalIdeal.asIdeal ∣ I) →
    let lam := fun i => wwEulerCoeff bad (fun w => (α i w : ℂ)) I
    let active := l.filter (fun i => (A i : ℂ) * lam i ≠ 0)
    let T := fun i y => φ i (mellinPoint (F:=F) y)
    let W := fun i b => conj (ψ b) * φ i (traceAxis bad τ data b)
    (∀ i ∈ active, Integrable (T i) dm) →
    let Z := ∑ i ∈ active, (A i : ℂ) * lam i *
        ((∫ y, T i y ∂dm) * conj (∫ b in s, W i b ∂μ))
    Z = mixedTraceIntegral ξ μ bad data u s n K I ∧
    ‖Z / (mixedDen bad n:ℂ) -
      mixedBPlus n (mixedBProduct bad τ data false) (mixedBProduct bad τ data true) *
        (↑((Ideal.absNorm I:ℝ)^(-(1:ℝ)/2)) : ℂ)‖ ≤
      C * K^(-3/2+ε) * (Ideal.absNorm I:ℝ)^(5/2+ε) := by
  intro S bad_eq τ ψ dm
  have vol := volume_one_iff.mpr (trace_domain_mass_one μ ha axis)
  letI := mixed_idele_sigma_finite ξ
  obtain ⟨_,_,_,_,_,_,estimate⟩ := mixed_canonical_estimate ν ρ ξ h hm μ bad data hr ha
    (mixed_trace_outside bad cover) (fun w _ => mixed_trace_exact w) cover
    (different_norm_discriminant F) family real_fourier_one
  obtain ⟨C,hC,hbound⟩ := estimate ε hε
  refine ⟨C,hC,?_⟩
  intro n hn even K hK l component α unitary η hη kl levels hMass P powers regular support
    cusp law low exhaust dim reps vec ev φ A I hl hI cop lam active T W it Z
  obtain ⟨_,hi,hval⟩ := kl_packet_mixed_periods (P:=P) (levels:=levels) v n hn even bad bad_eq
    μ s axis vol l dm τ mixed_trace_exact data component α unitary kl hMass powers regular support
    law low exhaust dim reps (mixed_different_support bad cover) ψ mixed_trace_diagonal
    (fun _ => rfl) I hl hI cop it
  have hz : Z = mixedTraceIntegral ξ μ bad data u s n K I :=
    hval.symm.trans (mixed_packet_integral bad ξ μ u s QuotientGroup.measurable_coe data n even K I hi)
  refine ⟨hz,?_⟩
  rw [hz]
  exact (hbound n hn even K hK I hl hI cop u s hu axis).2

end QuadraticTwists.Hilbert.Hecke
