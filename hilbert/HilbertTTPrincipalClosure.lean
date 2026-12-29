import HilbertTTPrincipalAction
import HilbertHarmonicSliceTotal
import Mathlib.Analysis.Convex.Integral

/-!
# §24, lines 5439–5440. Principal series on a closed span

Apply the degree-one identity of WW-F604 to compact averages of
algebraic principal series images. Smoothness makes each such average
a member of the original image. The two operators on the ambient
Hilbert space are bounded, so the identity extends to the closed span.
Cyclicity as in WW-F542 reduces membership in this span to one nonzero
image vector per global summand at the given place.
-/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Filter Topology
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 50000
attribute [local instance] localMeas localBorel localProper projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
  sphericalHaar_finite
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "G" => LocalPGL K
local notation "U" => unitAt w
local notation "μ₀" => localPGLHaar w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)

section Abstract
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

omit [CompleteSpace X] in
theorem tt_compact_orbit_operator {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [T2Space Y] (ν : Measure Y) [IsFiniteMeasureOnCompacts ν]
    (S : Set Y) (hs : IsCompact S) (π : Y → X ≃ₗᵢ[ℂ] X)
    (hc : ∀ v, Continuous (fun y => π y v)) :
    ∃ P : X →L[ℂ] X, ∀ v, P v = ∫ y in S, π y v ∂ν := by
  have hi (v : X) := (hc v).continuousOn.integrableOn_compact (μ:=ν) hs
  let T : X →ₗ[ℂ] X :=
    { toFun := fun v => ∫ y in S, π y v ∂ν
      map_add' := fun x y => by simp only [map_add,integral_add (hi x) (hi y)]
      map_smul' := fun c x => by simp only [map_smul,integral_smul,RingHom.id_apply] }
  have hb (v : X) : ‖T v‖ ≤ ν.real S * ‖v‖ := by
    rw [mul_comm]
    exact norm_setIntegral_le_of_norm_le_const hs.measure_lt_top fun y _ => (π y).norm_map v |>.le
  exact ⟨T.mkContinuous _ hb,fun _ => rfl⟩

variable (α : ℂˣ) (ρ : (LocalPGL (fieldAt w)) → (X ≃ₗᵢ[ℂ] X))
local notation "V" => ttPrincipalSpace w α
local notation "R" => ttPrincipalAction w α

/-- The images may overlap and the intertwining maps need only be linear. -/
def ttPrincipalImages : Set X :=
  {v | ∃ T : V →ₗ[ℂ] X, (∀ (g : G) (z : V), T (R g z) = ρ g (T z)) ∧ v ∈ LinearMap.range T}

variable (rep : ∀ g h x, ρ (g*h) x = ρ g (ρ h x))
    (hc : ∀ v, Continuous (fun g => ρ g v))

omit [CompleteSpace X] in
theorem tt_principal_average_fixed {D : Type} [Group D] [MeasurableSpace D]
    [MeasurableMul D] (ν : Measure D) [ν.IsMulLeftInvariant] (A : Subgroup D)
    (hm : MeasurableSet (A : Set D)) (π : D → X ≃ₗᵢ[ℂ] X)
    (mul : ∀ g h x, π (g*h) x = π g (π h x)) (v : X) (k : D) (hk : k ∈ A) :
    π k (∫ g in (A : Set D), π g v ∂ν) = ∫ g in (A : Set D), π g v ∂ν := by
  refine ((π k).toContinuousLinearEquiv.integral_comp_comm (μ:=ν.restrict A) (fun g => π g v)).symm.trans ?_
  change (∫ g in (A : Set D), π k (π g v) ∂ν) = _
  rw [← integral_indicator hm,← integral_indicator hm,
    ← integral_mul_left_eq_self (Set.indicator (A : Set D) (fun g => π g v)) k]
  apply integral_congr_ae
  filter_upwards with g
  have h : k*g ∈ (A : Set D) ↔ g ∈ (A : Set D) := A.mul_mem_cancel_left hk
  by_cases hg : g ∈ (A : Set D)
  · rw [Set.indicator_of_mem hg,Set.indicator_of_mem (h.mpr hg),mul]
  rw [Set.indicator_of_not_mem hg,Set.indicator_of_not_mem (mt h.mp hg)]

include hc in
theorem tt_principal_average_range (T : V →ₗ[ℂ] X)
    (inter : ∀ (g : G) (z : V), T (R g z) = ρ g (T z)) (f : V) :
    (∫ g in U, ρ g (T f) ∂μ₀) ∈ LinearMap.range T := by
  let A := integralPGL K
  letI : CompactSpace A := isCompact_iff_compactSpace.mp (integralPGL_compact w)
  let b := fun g : A => ρ g.val (T f)
  have hb : IsLocallyConstant b := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro k
    have ht : Tendsto (fun y : A => k.val⁻¹*y.val) (𝓝 k) (𝓝 1) := by
      simpa using ((continuous_const.mul continuous_subtype_val) :
        Continuous (fun y : A => k.val⁻¹*y.val)).tendsto k
    filter_upwards [ht.eventually f.property.1] with y hy
    change ρ y.val (T f) = ρ k.val (T f)
    rw [← inter,← inter]
    apply congrArg T
    apply Subtype.ext
    funext g
    simpa only [← mul_assoc,mul_inv_cancel_right] using hy (g*k.val)
  let M := Submodule.span ℂ (Set.range b)
  letI : FiniteDimensional ℂ M := FiniteDimensional.span_of_finite ℂ hb.range_finite
  have sub : M ≤ LinearMap.range T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact ⟨R k.val f,inter _ _⟩
  have cv : Convex ℝ (M : Set X) := (M.restrictScalars ℝ).convex
  have h0 : μ₀ U ≠ 0 := (localPGLHaar_unit w).trans_ne one_ne_zero
  have ha := cv.set_average_mem M.closed_of_finiteDimensional h0
    (integralPGL_compact w).measure_lt_top.ne
    (f:=fun g => ρ g (T f))
    (ae_restrict_of_forall_mem (integralPGL_open w).measurableSet fun g hg =>
      Submodule.subset_span (show ρ g (T f) ∈ Set.range b from ⟨⟨g,hg⟩,rfl⟩))
    ((hc (T f)).continuousOn.integrableOn_compact (integralPGL_compact w))
  rw [setAverage_eq,Measure.real,localPGLHaar_unit,ENNReal.toReal_one,inv_one,one_smul] at ha
  exact sub ha


set_option maxHeartbeats 800000 in
include hc rep in
theorem tt_principal_closed_span (ha : ‖(α:ℂ)‖ = 1) (v : X)
    (mem : v ∈ (Submodule.span ℂ (ttPrincipalImages w α ρ)).topologicalClosure)
    (fix : ∀ k ∈ U, ρ k v = v) :
    (∫ y in sphericalSet w 1, ρ (pglAtHomeo w y) v ∂sphericalHaar w) =
      ((Real.sqrt q:ℂ) * ((2*(α:ℂ).re:ℝ):ℂ)) • v := by
  obtain ⟨P,hP⟩ := tt_compact_orbit_operator μ₀ U (integralPGL_compact w) ρ hc
  letI : T2Space (ProjectiveAt w) := (pglAtHomeo w).isEmbedding.t2Space
  obtain ⟨B,hB⟩ := tt_compact_orbit_operator (sphericalHaar w) (sphericalSet w 1)
    (spherical_set_compact w 1) (fun y => ρ (pglAtHomeo w y))
    (fun x => (hc x).comp (pglAtHomeo w).continuous)
  let c := (Real.sqrt q:ℂ) * ((2*(α:ℂ).re:ℝ):ℂ)
  let L := B.comp P - c • P
  have sub : Submodule.span ℂ (ttPrincipalImages w α ρ) ≤ LinearMap.ker L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨T,inter,f,rfl⟩
    have ran : P (T f) ∈ LinearMap.range T := by
      rw [hP]
      exact tt_principal_average_range w α ρ hc T inter f
    obtain ⟨z,hz⟩ := ran
    have hf (k : G) (hk : k ∈ U) : T (R k z) = T z := by
      rw [inter,hz,hP]
      exact tt_principal_average_fixed μ₀ (integralPGL K) (integralPGL_open w).measurableSet ρ rep (T f) k hk
    have e := tt_principal_transfer w α ha T z hf
      (by intro g x hx; rw [inter,hx,map_zero])
    change B (P (T f)) - c • P (T f) = 0
    rw [sub_eq_zero,hB]
    simp_rw [inter,hz] at e
    exact e
  have pv : P v = v := by
    rw [hP,setIntegral_congr_fun (integralPGL_open w).measurableSet (g:=fun _ => v) fix,
      setIntegral_const,Measure.real,localPGLHaar_unit,ENNReal.toReal_one,one_smul]
  have h := Submodule.topologicalClosure_minimal _ sub (ContinuousLinearMap.isClosed_ker L) mem
  change B (P v) - c • P v = 0 at h
  rw [pv,sub_eq_zero,hB] at h
  exact h

end Abstract

section Packet
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
variable [Countable F] [IsTotallyReal F]
local notation "m₀" => finitePGLHaar F
variable (η : InfinitePlace F → Measure RealPGL) [∀ v, (η v).IsHaarMeasure]
local notation "H₀" => Lp ℂ 2 (traceVolume m₀ η)
variable (E : Finset (FinitePlace F))
    (L : ∀ j ∈ E, TracePlace j (mixedTraceChar j) (localExponent (differentIdeal ℤ (𝓞 F)) j))
    (A : WWLevelData E mixedTraceChar L)

local notation "R₀" => traceRight (finitePGLHaar F) η
local notation "J" => (fun g : G => ((ttFiniteInsert w g,1) : TraceGroup F))

/-- A single nonzero image vector in an irreducible summand suffices.
Only the translates away from the chosen place change the intertwiner. -/
theorem tt_principal_summand (α : ℂˣ) (Q : Submodule ℂ H₀) (hq : IsClosed (Q : Set H₀))
    (iq : ∀ x, ∀ z ∈ Q, R₀ x z ∈ Q)
    (irr : ∀ W : Submodule ℂ H₀, W ≤ Q → W ≠ ⊥ → IsClosed (W : Set H₀) →
      (∀ x, ∀ z ∈ W, R₀ x z ∈ W) → W = Q)
    (hit : ∃ v ∈ Q, v ≠ 0 ∧ v ∈ ttPrincipalImages w α (fun g => R₀ (J g))) :
    Q ≤ (Submodule.span ℂ (ttPrincipalImages w α (fun g => R₀ (J g)))).topologicalClosure := by
  obtain ⟨v,hv,hn,T,inter,f,hf⟩ := hit
  rw [← harmonic_cyclic m₀ η Q hq iq irr v hv hn]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,m,hy,rfl⟩ := harmonic_external_factor w x
  let S := (R₀ y).toLinearEquiv.toLinearMap.comp T
  refine ⟨S,?_,ttPrincipalAction w α (pglAtHomeo w (projAt w m)) f,?_⟩
  · intro g z
    change R₀ y (T (ttPrincipalAction w α g z)) = R₀ (J g) (R₀ y (T z))
    rw [inter,← traceRight_mul,← traceRight_mul]
    obtain ⟨a,rfl⟩ := pglAt_surj w g
    change R₀ (y * harmonicInsert w a) (T z) = R₀ (harmonicInsert w a * y) (T z)
    rw [harmonic_external_commute w y hy]
  · change R₀ y (T (ttPrincipalAction w α _ f)) = _
    rw [inter,hf]
    exact (traceRight_mul m₀ η y (harmonicInsert w m) v).symm


set_option maxHeartbeats 1200000 in
theorem tt_principal_closed_tail {ι : Type} {cusp : Submodule ℂ H₀} (p : Finset ι) (B : ℝ)
    (vec : ι → KLFixed η cusp (wwLevelIdeal E A.R))
    (sat : ι → FinitePlace F → ℂˣ)
    (ha : ∀ i ∈ p, ∀ j : FinitePlace F, j ∉ E → ‖(sat i j:ℂ)‖ = 1)
    (model : ∀ i ∈ p, ∀ j : FinitePlace F, j ∉ E → B < (Ideal.absNorm j.maximalIdeal.asIdeal:ℝ) →
      (vec i).val ∈ (Submodule.span ℂ (ttPrincipalImages j (sat i j)
        (fun g => R₀ (ttFiniteInsert j g,1)))).topologicalClosure) :
    ∀ i ∈ p, ∀ j : FinitePlace F, j ∉ E → B < (Ideal.absNorm j.maximalIdeal.asIdeal:ℝ) →
      (∫ y in sphericalSet j 1,
        R₀ (ttFiniteInsert j (pglAtHomeo j y),1) (vec i).val ∂sphericalHaar j) =
      ((Real.sqrt (Ideal.absNorm j.maximalIdeal.asIdeal:ℝ):ℂ) *
        ((2*(sat i j:ℂ).re:ℝ):ℂ)) • (vec i).val := by
  intro i hi j hj hB
  let I₀ := fun g : LocalPGL (fieldAt j) => ((ttFiniteInsert j g,1) : TraceGroup F)
  have mul (g h : LocalPGL (fieldAt j)) : I₀ (g*h) = I₀ g * I₀ h := by
    refine Prod.ext (Subtype.ext (funext fun a => ?_)) (one_mul _).symm
    change ttFiniteInsert j (g*h) a = ttFiniteInsert j g a * ttFiniteInsert j h a
    by_cases e : a = j
    · subst a; simp only [tt_finsert_same]
    simp only [tt_finsert_other _ _ e,one_mul]
  refine tt_principal_closed_span j (sat i j) (fun g => R₀ (I₀ g))
    (by intro g h z; dsimp only; rw [mul,traceRight_mul])
    (fun z => (traceRight_continuous m₀ η z).comp ((tt_good_insert_continuous j).prodMk continuous_const))
    (ha i hi j hj) (vec i).val (model i hi j hj hB) ?_
  intro k hk
  apply tt_omitted_fixed η E L A (vec i)
  constructor
  · intro a _
    by_cases h : a = j
    · subst a; rwa [tt_finsert_same]
    rw [tt_finsert_other _ _ h]
    exact (integralPGL _).one_mem
  change finiteProjection E (ttFiniteInsert j k) = 1
  funext a
  exact tt_finsert_other j a.val (fun e => hj (e ▸ a.property)) k

/- One occurrence at each omitted place suffices, even when the
chosen shell vector belongs only to the completed global summand. -/
set_option maxHeartbeats 1500000 in
theorem tt_principal_irred_tail {ι : Type} {cusp : Submodule ℂ H₀} (p : Finset ι) (B : ℝ)
    (vec : ι → KLFixed η cusp (wwLevelIdeal E A.R))
    (sat : ι → FinitePlace F → ℂˣ)
    (ha : ∀ i ∈ p, ∀ j : FinitePlace F, j ∉ E → ‖(sat i j:ℂ)‖ = 1)
    (Q : ι → Submodule ℂ H₀) (hq : ∀ i ∈ p, IsClosed (Q i : Set H₀))
    (iq : ∀ i ∈ p, ∀ x, ∀ z ∈ Q i, R₀ x z ∈ Q i)
    (irr : ∀ i ∈ p, ∀ W : Submodule ℂ H₀, W ≤ Q i → W ≠ ⊥ → IsClosed (W : Set H₀) →
      (∀ x, ∀ z ∈ W, R₀ x z ∈ W) → W = Q i)
    (mem : ∀ i ∈ p, (vec i).val ∈ Q i)
    (hit : ∀ i ∈ p, ∀ j : FinitePlace F, j ∉ E → B < (Ideal.absNorm j.maximalIdeal.asIdeal:ℝ) →
      ∃ v ∈ Q i, v ≠ 0 ∧ v ∈ ttPrincipalImages j (sat i j) (fun g => R₀ (ttFiniteInsert j g,1))) :
    ∀ i ∈ p, ∀ j : FinitePlace F, j ∉ E → B < (Ideal.absNorm j.maximalIdeal.asIdeal:ℝ) →
      (∫ y in sphericalSet j 1,
        R₀ (ttFiniteInsert j (pglAtHomeo j y),1) (vec i).val ∂sphericalHaar j) =
      ((Real.sqrt (Ideal.absNorm j.maximalIdeal.asIdeal:ℝ):ℂ) *
        ((2*(sat i j:ℂ).re:ℝ):ℂ)) • (vec i).val := by
  apply tt_principal_closed_tail η E L A p B vec sat ha
  intro i hi j hj hb
  exact tt_principal_summand j η (sat i j) (Q i) (hq i hi) (iq i hi) (irr i hi)
    (hit i hi j hj hb) (mem i hi)

end Packet
end QuadraticTwists.Hilbert.Hecke
