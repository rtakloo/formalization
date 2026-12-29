import HilbertHarmonicJointSpectrum

/-! §24, lines 5516–5519. Realize the commuting operators of the joint
spectrum on the fixed space. Boundedness of the first integral operator
allows it to pass through the second compact integral. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Module
open scoped Classical InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    (w : FinitePlace F) (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
    (n : InfinitePlace F → ℕ) (N : Ideal (𝓞 F))
local notation "m" => finitePGLHaar F
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "R" => traceRight (finitePGLHaar F) ν
local notation "V" => KLFixed ν (harmonicArchSpace ν n) N
local notation "M" => harmonicUnitSpace w ν
local notation "G" => LocalPGL (fieldAt w)
local notation "J" => (fun g => ((ttFiniteInsert w g,1) : TraceGroup F))
local notation "U" => unitAt w
local notation "μ" => localPGLHaar w
local notation "C" => (Homeomorph.symm (pglAtHomeo w) ⁻¹' sphericalSet w 1)

theorem harmonic_degree_operator :
    ∃ T : H →L[ℂ] H, ∀ z, T z = harmonicDegreeOne w ν z := by
  have hc : IsCompact C := by
    rw [Homeomorph.preimage_symm]
    exact (spherical_set_compact w 1).image (pglAtHomeo w).continuous
  have hi (z : H) : IntegrableOn (fun g => R (J g) z) C μ :=
    ((traceRight_continuous m ν z).comp ((tt_good_insert_continuous w).prodMk
      continuous_const)).continuousOn.integrableOn_compact hc
  let T : H →ₗ[ℂ] H :=
    { toFun := fun z => ∫ g in C, R (J g) z ∂μ
      map_add' := fun x y => by simp only [map_add]; exact integral_add (hi x) (hi y)
      map_smul' := fun c x => by simp only [map_smul,RingHom.id_apply,integral_smul] }
  have bound (z : H) : ‖T z‖ ≤ (μ).real C * ‖z‖ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [LinearIsometryEquiv.norm_map,setIntegral_const,smul_eq_mul,le_refl]
  refine ⟨T.mkContinuous _ bound,fun z => ?_⟩
  rw [harmonicDegreeOne,sphericalHaar,(pglAtHomeo w).symm.measurableEmbedding.setIntegral_map]
  simp only [Homeomorph.apply_symm_apply]
  rfl

theorem harmonic_degree_external (x : TraceGroup F) (hx : x.1 w = 1) (z : H) :
    harmonicDegreeOne w ν (R x z) = R x (harmonicDegreeOne w ν z) := by
  unfold harmonicDegreeOne
  refine Eq.trans ?_ ((R x).toLinearIsometry.integral_comp_comm
    («μ»:=(sphericalHaar w).restrict (sphericalSet w 1))
    (fun y => R (J (pglAtHomeo w y)) z))
  apply integral_congr_ae
  filter_upwards with y
  change R (J (pglAtHomeo w y)) (R x z) = R x (R (J (pglAtHomeo w y)) z)
  rw [← traceRight_mul,← traceRight_mul,harmonic_level_external w x hx]

theorem harmonic_degree_commute (v : FinitePlace F) (z : H) :
    harmonicDegreeOne v ν (harmonicDegreeOne w ν z) =
      harmonicDegreeOne w ν (harmonicDegreeOne v ν z) := by
  by_cases h : v = w
  · subst v; rfl
  letI : IsFiniteMeasureOnCompacts (sphericalHaar w) := sphericalHaar_finite w
  letI : T2Space (ProjectiveAt w) := (pglAtHomeo w).isEmbedding.t2Space
  have hi : IntegrableOn (fun g => R (J (pglAtHomeo w g)) z)
      (sphericalSet w 1) (sphericalHaar w) :=
    ((traceRight_continuous m ν z).comp
      (((tt_good_insert_continuous w).comp (pglAtHomeo w).continuous).prodMk
        continuous_const)).continuousOn.integrableOn_compact (spherical_set_compact w 1)
  obtain ⟨T,ht⟩ := harmonic_degree_operator v ν
  refine (ht _).symm.trans ((T.integral_comp_comm hi).symm.trans ?_)
  apply integral_congr_ae
  filter_upwards with g
  rw [ht]
  exact harmonic_degree_external v ν (J (pglAtHomeo w g)) (tt_finsert_other _ _ h _) z

theorem harmonic_degree_preserves (z : H) (hz : z ∈ V) :
    harmonicDegreeOne w ν z ∈ V := by
  have hc : IsCompact C := by
    rw [Homeomorph.preimage_symm]
    exact (spherical_set_compact w 1).image (pglAtHomeo w).continuous
  have red : harmonicReducing ν ⊤ := ⟨isClosed_univ,fun _ _ _ => trivial⟩
  have h := harmonic_level_average w ν n N ⊤ red z hz trivial 1 C hc
    (fun f k hk => tt_principal_integral_right w f k hk)
  have he : J 1 = (1 : TraceGroup F) := by
    have t := harmonic_level_insert_mul w 1 1
    rw [one_mul] at t
    exact mul_left_cancel ((mul_one _).trans t).symm
  rw [he,traceRight_one] at h
  rw [harmonicDegreeOne,sphericalHaar,(pglAtHomeo w).symm.measurableEmbedding.setIntegral_map]
  simp only [Homeomorph.apply_symm_apply]
  exact h.1.1

variable (E : Finset (FinitePlace F))
local notation "Good" => {w : FinitePlace F // w ∉ E}

theorem harmonic_fixed_satake [FiniteDimensional ℂ (V)]
    (away : ∀ v ∉ E, localExponent N v = 0)
    (bound : ∀ v ∉ E, harmonicLevelBound v ν n N ⊤) :
    ∃ (I : Type) (u : I → H) (α : I → FinitePlace F → ℂˣ),
      V = Submodule.span ℂ (Set.range u) ∧
      (∀ i, u i ≠ 0) ∧ (∀ i, ∀ v ∉ E, ‖(α i v:ℂ)‖ = 1) ∧
      ∀ i, ∀ v ∉ E, harmonicDegreeOne v ν (u i) =
        ((Real.sqrt (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ):ℂ) *
          ((α i v:ℂ)+(α i v:ℂ)⁻¹)) • u i := by
  choose L hL using fun v : Good => harmonic_degree_operator v.val ν
  have keep (v : Good) (z : H) (hz : z ∈ V) : L v z ∈ V := by
    rw [hL]
    exact harmonic_degree_preserves _ ν n N z hz
  let T : Good → Module.End ℂ (V) := fun v => (L v).toLinearMap.restrict (keep v)
  have ht (v : Good) (z : V) : (T v z : H) = harmonicDegreeOne v.val ν z := hL _ _
  refine harmonic_joint_satake ν n E N away T ht ?_ bound
  intro v t _
  show T v * T t = T t * T v
  apply LinearMap.ext
  intro z
  apply Subtype.ext
  change (T v (T t z) : H) = (T t (T v z) : H)
  rw [ht,ht,ht,ht]
  exact harmonic_degree_commute _ ν _ _

end QuadraticTwists.Hilbert.Hecke
