import HilbertHarmonicCartanOccurrence
import HilbertHarmonicLevelSplit
import HilbertHarmonicArchClosure
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! §24, lines 5439–5440 and 5495–5503. Obtain a spherical Hecke eigenvector
in the actual intersection of a summand with the finite level. At a prime
dividing the level the unit projection can kill the reference vector.
First translate it locally so the average is nonzero. -/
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

omit [Countable F] [IsTotallyReal F] in
theorem harmonic_level_unit_mem {u : FinitePGL F} (hu : u ∈ KLLevelSet N) :
    u w ∈ U := by
  have h := hu w
  rw [kOneImage_eq] at h
  obtain ⟨a,ha,e⟩ := h
  rw [← kOneImage_zero,kOneImage_eq]
  refine ⟨a,?_,e⟩
  change levelRep w _ a at ha
  refine ⟨ha.1,ha.2.1,ha.2.2.1,ha.2.2.2.1.trans ?_,ha.2.2.2.2⟩
  rw [pow_zero,inv_one]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast
    (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le))

omit [Countable F] [IsTotallyReal F] in
theorem harmonic_level_insert_mul (a b : G) : J (a*b) = J a * J b := by
  refine Prod.ext (Subtype.ext (funext fun j => ?_)) (one_mul _).symm
  change ttFiniteInsert w (a*b) j = ttFiniteInsert w a j * ttFiniteInsert w b j
  by_cases e : j = w
  · subst j; simp only [tt_finsert_same]
  simp only [tt_finsert_other _ _ e,one_mul]

omit [Countable F] [IsTotallyReal F] in
theorem harmonic_level_external (x : TraceGroup F) (hx : x.1 w = 1) (g : G) :
    x * J g = J g * x := by
  obtain ⟨a,rfl⟩ := pglAt_surj w g
  exact harmonic_external_commute w x hx a

/-- A compact local average of the translates of a fixed vector returns
to the same level as soon as the domain is left unit invariant. -/
theorem harmonic_level_average (Q : Submodule ℂ H) (hq : harmonicReducing ν Q)
    (v : H) (hv : v ∈ V) (hvq : v ∈ Q) (a : G)
    (S : Set G) (hs : IsCompact S)
    (inv : ∀ (f : G → H) k, k ∈ U → (∫ g in S, f (k*g) ∂μ) = ∫ g in S, f g ∂μ) :
    (∫ g in S, R (J g) (R (J a) v) ∂μ) ∈ ((V) ⊓ Q) ⊓ M := by
  let ρ := fun g => R (J g) * R (J a)
  have he (g : G) (z : H) : ρ g z = R (J g) (R (J a) z) := rfl
  have cont (z : H) : Continuous (fun g => ρ g z) :=
    (traceRight_continuous m ν (R (J a) z)).comp
      ((tt_good_insert_continuous w).prodMk continuous_const)
  have hi (z : H) : IntegrableOn (fun g => ρ g z) S μ :=
    (cont z).continuousOn.integrableOn_compact hs
  let A : H →ₗ[ℂ] H :=
    { toFun := fun z => ∫ g in S, ρ g z ∂μ
      map_add' := fun x y => by simp only [map_add]; exact integral_add (hi x) (hi y)
      map_smul' := fun c x => by simp only [map_smul,RingHom.id_apply,integral_smul] }
  have bound (z : H) : ‖A z‖ ≤ (μ).real S * ‖z‖ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [LinearIsometryEquiv.norm_map,setIntegral_const,smul_eq_mul,le_refl]
  let T := A.mkContinuous _ bound
  have comm (x : TraceGroup F) (hx : x.1 w = 1) (z : H) : R x (T z) = T (R x z) := by
    change R x (∫ g in S, ρ g z ∂μ) = ∫ g in S, ρ g (R x z) ∂μ
    refine Eq.trans ((R x).toLinearIsometry.integral_comp_comm («μ»:=(μ).restrict S) (fun g => ρ g z)).symm ?_
    apply integral_congr_ae
    filter_upwards with g
    change R x (ρ g z) = _
    rw [he,he,← traceRight_mul,harmonic_level_external w x hx,traceRight_mul,
      ← traceRight_mul (m) ν x,harmonic_level_external w x hx,traceRight_mul]
  have fixed : T v ∈ M := by
    intro k hk
    change R (J k) (∫ g in S, ρ g v ∂μ) = ∫ g in S, ρ g v ∂μ
    refine Eq.trans ((R (J k)).toLinearIsometry.integral_comp_comm («μ»:=(μ).restrict S) (fun g => ρ g v)).symm ?_
    refine Eq.trans ?_ (inv (fun g => ρ g v) k hk)
    apply integral_congr_ae
    filter_upwards with g
    change R (J k) (ρ g v) = ρ (k*g) v
    rw [he,he,harmonic_level_insert_mul,traceRight_mul]
  refine ⟨⟨⟨harmonic_arch_intertwine ν n T (fun b => comm (1,b) rfl) v hv.1,?_⟩,?_⟩,fixed⟩
  · intro u hu
    let b := u * (ttFiniteInsert w (u w))⁻¹
    have eb : b w = 1 := by
      change u w * (ttFiniteInsert w (u w) w)⁻¹ = 1
      rw [tt_finsert_same,mul_inv_cancel]
    have hb : b ∈ KLLevelSet N := by
      intro j
      by_cases hj : j = w
      · subst j; rw [eb]; exact harmonic_kl_one N w
      change u j * (ttFiniteInsert w (u w) j)⁻¹ ∈ _
      rw [tt_finsert_other _ _ hj,inv_one,mul_one]
      exact hu j
    have e : ((u,1) : TraceGroup F) = (b,1) * J (u w) :=
      Prod.ext (inv_mul_cancel_right _ _).symm (one_mul _).symm
    change R (u,1) (T v) = T v
    rw [e,traceRight_mul,fixed _ (harmonic_level_unit_mem w N hu),comm _ eb,hv.2 _ hb]
  · letI : CompleteSpace Q := hq.1.completeSpace_coe
    let f : G → Q := fun g => ⟨ρ g v,hq.2 _ _ (hq.2 _ _ hvq)⟩
    have e : (∫ g in S, ρ g v ∂μ) = Q.subtypeₗᵢ (∫ g in S, f g ∂μ) :=
      Q.subtypeₗᵢ.integral_comp_comm f
    change (∫ g in S, ρ g v ∂μ) ∈ Q
    rw [e]
    exact (∫ g in S, f g ∂μ).property


theorem harmonic_level_spherical (Q : Submodule ℂ H) (hq : harmonicReducing ν Q)
    (irr : ∀ Y, Y ≤ Q → Y ≠ ⊥ → harmonicReducing ν Y → Y = Q)
    (v : H) (hv : v ∈ V) (hvq : v ∈ Q) (hne : v ≠ 0)
    (u : H) (hu : u ∈ Q) (hun : u ≠ 0) (hf : u ∈ M) :
    ∃ z ∈ ((V) ⊓ Q) ⊓ M, z ≠ 0 := by
  have ex : ∃ x, ⟪u,R x v⟫_ℂ ≠ 0 := by
    by_contra! h
    have ker : Q ≤ LinearMap.ker (innerSL ℂ u).toLinearMap := by
      rw [← harmonic_cyclic m ν Q hq.1 hq.2 (fun Y l ne hc i => irr Y l ne ⟨hc,i⟩) v hvq hne]
      apply Submodule.topologicalClosure_minimal _ _ (ContinuousLinearMap.isClosed_ker (innerSL ℂ u))
      apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      exact h x
    exact hun (inner_self_eq_zero.mp (show ⟪u,u⟫_ℂ = 0 from ker hu))
  obtain ⟨x,hx⟩ := ex
  obtain ⟨y,b,hy,rfl⟩ := harmonic_external_factor w x
  let a := pglAtHomeo w (projAt w b)
  have inv (f : G → H) (k : G) (hk : k ∈ U) :
      (∫ g in U, f (k*g) ∂μ) = ∫ g in U, f g ∂μ := by
    have hm : MeasurableSet U := (integralPGL_open w).measurableSet
    rw [← integral_indicator hm,← integral_indicator hm,← integral_mul_left_eq_self
      (Set.indicator (U) f) k]
    apply integral_congr_ae
    filter_upwards with g
    have ek : k*g ∈ U ↔ g ∈ U := (integralPGL (fieldAt w)).mul_mem_cancel_left hk
    simp only [Set.indicator,ek]
  refine ⟨_,harmonic_level_average w ν n N Q hq v hv hvq a U (integralPGL_compact w) inv,?_⟩
  have hi : IntegrableOn (fun g => R (J g) (R (J a) v)) U μ :=
    ((traceRight_continuous m ν (R (J a) v)).comp ((tt_good_insert_continuous w).prodMk
      continuous_const)).continuousOn.integrableOn_compact (integralPGL_compact w)
  have eq (g : G) (hg : g ∈ U) :
      ⟪u,R y (R (J g) (R (J a) v))⟫_ℂ = ⟪u,R (y * harmonicInsert w b) v⟫_ℂ := by
    rw [← traceRight_mul,harmonic_level_external w y hy g,traceRight_mul,traceRight_mul]
    have h := (R (J g)).inner_map_map u (R y (R (J a) v))
    rw [hf g hg] at h
    exact h
  intro hz
  apply hx
  have e := congrArg (fun t => ⟪u,R y t⟫_ℂ) hz
  change ⟪u,R y (∫ g in U, R (J g) (R (J a) v) ∂μ)⟫_ℂ = ⟪u,R y 0⟫_ℂ at e
  let L := (innerSL ℂ u).comp (R y).toContinuousLinearEquiv.toContinuousLinearMap
  have h := L.integral_comp_comm hi
  change (∫ g in U, ⟪u,R y (R (J g) (R (J a) v))⟫_ℂ ∂μ) =
    ⟪u,R y (∫ g in U, R (J g) (R (J a) v) ∂μ)⟫_ℂ at h
  rw [e,map_zero,inner_zero_right,setIntegral_congr_fun (integralPGL_open w).measurableSet
    (g:=fun _ => ⟪u,R (y * harmonicInsert w b) v⟫_ℂ) eq,setIntegral_const,Measure.real,
    localPGLHaar_unit,ENNReal.toReal_one,one_smul] at h
  exact h


/-- Restrict the actual degree-one operator to the finite-dimensional
intersection. No commutativity of different Hecke operators is used. -/
theorem harmonic_level_eigen [FiniteDimensional ℂ (V)]
    (Q : Submodule ℂ H) (hq : harmonicReducing ν Q)
    (nonzero : ∃ z ∈ ((V) ⊓ Q) ⊓ M, z ≠ 0) :
    ∃ c : ℂ, ∃ z ∈ V, z ∈ Q ∧ z ∈ M ∧ z ≠ 0 ∧
      (∫ y in sphericalSet w 1, R (J (pglAtHomeo w y)) z ∂sphericalHaar w) = c • z := by
  let P := ((V) ⊓ Q) ⊓ M
  letI : FiniteDimensional ℂ P :=
    Submodule.finiteDimensional_of_le (show P ≤ V from inf_le_left.trans inf_le_left)
  obtain ⟨v,hv,ne⟩ := nonzero
  letI : Nontrivial P := ⟨⟨⟨v,hv⟩,0,fun h => ne (congrArg Subtype.val h)⟩⟩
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
  have stable : ∀ z ∈ P, T z ∈ P := by
    intro z hz
    have h := harmonic_level_average w ν n N Q hq z hz.1.1 hz.1.2 1 C hc
      (fun f k hk => tt_principal_integral_right w f k hk)
    rw [hz.2 1 (integralPGL (fieldAt w)).one_mem] at h
    exact h
  let A : Module.End ℂ P := T.restrict stable
  obtain ⟨c,he⟩ := A.exists_eigenvalue
  obtain ⟨z,hz⟩ := he.exists_hasEigenvector
  refine ⟨c,z.val,z.property.1.1,z.property.1.2,z.property.2,
    fun e => hz.2 (Subtype.ext e),?_⟩
  rw [sphericalHaar,(pglAtHomeo w).symm.measurableEmbedding.setIntegral_map]
  simp only [Homeomorph.apply_symm_apply]
  exact congrArg Subtype.val hz.apply_eq_smul


local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)

/-- At a prime away from the level there is no extra local assumption.
At a dividing prime a spherical vector anywhere in Q suffices, without
archimedean or level conditions on that vector. Matching to a tempered
model is a separate hypothesis after the eigenvalue has been chosen. -/
theorem harmonic_level_occurrence [FiniteDimensional ℂ (V)]
    (Q : Submodule ℂ H) (hq : harmonicReducing ν Q)
    (irr : ∀ Y, Y ≤ Q → Y ≠ ⊥ → harmonicReducing ν Y → Y = Q)
    (v : H) (hv : v ∈ V) (hvq : v ∈ Q) (hne : v ≠ 0)
    (sph : localExponent N w = 0 ∨ ∃ u ∈ Q, u ≠ 0 ∧ u ∈ M) :
    ∃ c : ℂ, (∃ z ∈ V, z ∈ Q ∧ z ∈ M ∧ z ≠ 0 ∧
      (∫ y in sphericalSet w 1, R (J (pglAtHomeo w y)) z ∂sphericalHaar w) = c • z) ∧
    ∀ (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
      (D : MixedFamily w L) (σ : L.D.Ω), (D.label σ).1 = 0 →
      c = ((q:ℂ)+1)*(D.x σ:ℂ) →
      harmonicMixedOccurrence w ν Q ∧
      ∃ α : ℂˣ, ‖(α:ℂ)‖ = 1 ∧
        (D.family.table σ).table.b = ((α:ℂ)+(α:ℂ)⁻¹) * (Real.sqrt q:ℂ)⁻¹ ∧
        ∀ t ∈ Q, t ∈ M →
          (∫ y in sphericalSet w 1, R (J (pglAtHomeo w y)) t ∂sphericalHaar w) =
            ((Real.sqrt q:ℂ) * ((2*(α:ℂ).re:ℝ):ℂ)) • t := by
  have nz : ∃ z ∈ ((V) ⊓ Q) ⊓ M, z ≠ 0 := by
    rcases sph with away | ⟨u,hu,hun,hf⟩
    · refine ⟨v,⟨⟨hv,hvq⟩,?_⟩,hne⟩
      intro k hk
      apply hv.2
      intro j
      by_cases h : j = w
      · subst j
        rwa [tt_finsert_same,away,kOneImage_zero]
      rw [tt_finsert_other _ _ h]
      exact harmonic_kl_one N j
    exact harmonic_level_spherical w ν n N Q hq irr v hv hvq hne u hu hun hf
  obtain ⟨c,z,hz,hqz,fz,ne,he⟩ := harmonic_level_eigen w ν n N Q hq nz
  refine ⟨c,⟨z,hz,hqz,fz,ne,he⟩,?_⟩
  intro L D σ hs matchc
  rw [matchc] at he
  obtain ⟨hit,all⟩ := harmonic_cartan_occurrence w ν L D σ hs Q z hqz ne fz he
  obtain ⟨a,b,ha,hab,hb⟩ := D.unram σ hs
  have hn : a ≠ 0 := left_ne_zero_of_mul (hab.trans_ne one_ne_zero)
  let α := Units.mk0 a hn
  have hα : (D.family.table σ).table.b = ((α:ℂ)+(α:ℂ)⁻¹) * (Real.sqrt q:ℂ)⁻¹ := by
    have e : b = a⁻¹ := mul_left_cancel₀ hn (hab.trans (mul_inv_cancel₀ hn).symm)
    rw [hb,e]
    rfl
  refine ⟨hit,α,ha,hα,?_⟩
  intro t ht ft
  rw [← tt_mixed_match w L D σ hs α ha hα]
  exact all hq.1 hq.2 (fun Y l ne' hc i => irr Y l ne' ⟨hc,i⟩) t ht ft

end QuadraticTwists.Hilbert.Hecke
