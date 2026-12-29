import HilbertHarmonicLevelEigen
import HilbertLocalShift
import HilbertOldLevel

/-! §22, v1 line 5091. Two old directions in a single summand.
Unit averaging extends orthogonality from the level intersection
to every local unit invariant, including the images of local slices. -/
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

local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)

/-- Conjugating the level-one subgroup by the diagonal brings it into
the maximal compact, while all other coordinates keep their level. -/
theorem harmonic_old_shift_level (Q : Submodule ℂ H) (red : harmonicReducing ν Q)
    (lev : localExponent N w = 1) (a : fieldAt w) (ha : a ≠ 0) (hn : ‖a‖ = q^1)
    (y : H) (hy : y ∈ ((V) ⊓ Q) ⊓ M) :
    R (J (shiftAt w a ha)) y ∈ (V) ⊓ Q := by
  let d := shiftAt w a ha
  have lower (u : G) (hu : u ∈ kOneImage w 1) : d⁻¹ * u * d ∈ U := by
    rw [kOneImage_eq] at hu
    obtain ⟨r,hr,rfl⟩ := hu
    change (shiftAt w a ha)⁻¹ * pglAtHomeo w (projAt w r) * shiftAt w a ha ∈ U
    rw [← level_zero_unit,Set.mem_preimage,shift_conjugate,Homeomorph.symm_apply_apply]
    exact ⟨conjugateRep w a ha r,
      lowered_level w (r:=1) (c:=0) (j:=1) (by decide) a ha hn r hr,rfl⟩
  let T := (R (J d)).toContinuousLinearEquiv.toContinuousLinearMap
  have comm (x : TraceGroup F) (hx : x.1 w = 1) (z : H) :
      R x (T z) = T (R x z) := by
    change R x (R (J d) z) = R (J d) (R x z)
    rw [← traceRight_mul,harmonic_level_external w x hx,traceRight_mul]
  refine ⟨⟨harmonic_arch_intertwine ν n T (fun b => comm (1,b) rfl) y hy.1.1.1,?_⟩,
    red.2 (J d) y hy.1.2⟩
  intro u hu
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
  have hu' : u w ∈ kOneImage w 1 := by
    rw [← lev]
    exact hu w
  have fix : R (J (u w)) (R (J d) y) = R (J d) y := by
    have hmul : u w * d = d * (d⁻¹ * u w * d) := by
      rw [← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul]
    rw [← traceRight_mul,← harmonic_level_insert_mul,hmul,harmonic_level_insert_mul,
      traceRight_mul,hy.2 _ (lower _ hu')]
  change R (u,1) (R (J d) y) = R (J d) y
  rw [e,traceRight_mul,fix]
  exact (comm (b,1) eb y).trans (congrArg T (hy.1.1.2 b hb))

/-- Against a level vector in Q, it suffices to test orthogonality to
translates of vectors that also lie at the level in Q. -/
theorem harmonic_old_average_orthogonal (Q : Submodule ℂ H) (red : harmonicReducing ν Q)
    (e : G) (δ : H) (hδ : δ ∈ (V) ⊓ Q)
    (orth : ∀ y ∈ ((V) ⊓ Q) ⊓ M, ⟪R (J e) y,δ⟫_ℂ = 0) :
    ∀ u ∈ M, ⟪R (J e) u,δ⟫_ℂ = 0 := by
  let a := e⁻¹
  let A := ∫ g in U, R (J g) (R (J a) δ) ∂μ
  have inv (f : G → H) (k : G) (hk : k ∈ U) :
      (∫ g in U, f (k*g) ∂μ) = ∫ g in U, f g ∂μ := by
    have hm : MeasurableSet U := (integralPGL_open w).measurableSet
    rw [← integral_indicator hm,← integral_indicator hm,← integral_mul_left_eq_self
      (Set.indicator (U) f) k]
    apply integral_congr_ae
    filter_upwards with g
    have ek : k*g ∈ U ↔ g ∈ U := (integralPGL (fieldAt w)).mul_mem_cancel_left hk
    simp only [Set.indicator,ek]
  have mem : A ∈ ((V) ⊓ Q) ⊓ M := harmonic_level_average w ν n N Q red δ hδ.1 hδ.2 a U
    (integralPGL_compact w) inv
  have hi : IntegrableOn (fun g => R (J g) (R (J a) δ)) U μ :=
    ((traceRight_continuous m ν (R (J a) δ)).comp ((tt_good_insert_continuous w).prodMk
      continuous_const)).continuousOn.integrableOn_compact (integralPGL_compact w)
  have one : J 1 = (1 : TraceGroup F) := by
    have t := harmonic_level_insert_mul w 1 1
    rw [one_mul] at t
    exact mul_left_cancel ((mul_one _).trans t).symm
  have pair (u : H) (hu : u ∈ M) : ⟪u,A⟫_ℂ = ⟪R (J e) u,δ⟫_ℂ := by
    have eq (g : G) (hg : g ∈ U) :
        ⟪u,R (J g) (R (J a) δ)⟫_ℂ = ⟪R (J e) u,δ⟫_ℂ := by
      have h := (R (J g)).inner_map_map u (R (J a) δ)
      rw [hu g hg] at h
      have t := (R (J e)).inner_map_map u (R (J a) δ)
      rw [← traceRight_mul,← harmonic_level_insert_mul,show e * a = 1 from mul_inv_cancel e,
        one,traceRight_one] at t
      exact h.trans t.symm
    have h := (innerSL ℂ u).integral_comp_comm hi
    change (∫ g in U, ⟪u,R (J g) (R (J a) δ)⟫_ℂ ∂μ) = ⟪u,A⟫_ℂ at h
    rw [setIntegral_congr_fun (integralPGL_open w).measurableSet
      (g:=fun _ => ⟪R (J e) u,δ⟫_ℂ) eq,setIntegral_const,Measure.real,
      localPGLHaar_unit,ENNReal.toReal_one,one_smul] at h
    exact h.symm
  have zero : A = 0 := inner_self_eq_zero.mp ((pair A mem.2).trans (orth A mem))
  intro u hu
  rw [← pair u hu,zero,inner_zero_right]

/-- Orthogonality to the algebraic sum at the level detects both
unit-fixed directions in the ambient space. -/
theorem harmonic_old_orthogonal (Q : Submodule ℂ H) (red : harmonicReducing ν Q) (d : G)
    (δ : H) (hδ : δ ∈ (V) ⊓ Q)
    (orth : δ ∈ ((((V) ⊓ Q) ⊓ M) ⊔
      (((V) ⊓ Q) ⊓ M).map (R (J d)).toLinearEquiv.toLinearMap)ᗮ) :
    (∀ u ∈ M, ⟪u,δ⟫_ℂ = 0) ∧ (∀ u ∈ M, ⟪R (J d) u,δ⟫_ℂ = 0) := by
  constructor
  · have one : J 1 = (1 : TraceGroup F) := by
      have t := harmonic_level_insert_mul w 1 1
      rw [one_mul] at t
      exact mul_left_cancel ((mul_one _).trans t).symm
    have h := harmonic_old_average_orthogonal w ν n N Q red 1 δ hδ
    simp only [one,traceRight_one] at h
    exact h fun y hy => orth y (Submodule.mem_sup_left hy)
  apply harmonic_old_average_orthogonal w ν n N Q red d δ hδ
  intro y hy
  exact orth (R (J d) y) (Submodule.mem_sup_right ⟨y,hy,rfl⟩)

/-- Split a level vector as a pair of old directions and a residual
vector at the same level in the same summand. The residual vector
annihilates all unit invariants and their diagonal translates. -/
theorem harmonic_old_projection (Q : Submodule ℂ H) [FiniteDimensional ℂ (V)]
    (red : harmonicReducing ν Q)
    (lev : localExponent N w = 1) (a : fieldAt w) (ha : a ≠ 0) (hn : ‖a‖ = q^1)
    (z : H) (hz : z ∈ (V) ⊓ Q) :
    ∃ x ∈ ((V) ⊓ Q) ⊓ M, ∃ y ∈ ((V) ⊓ Q) ⊓ M, ∃ δ ∈ (V) ⊓ Q,
      z = x + R (J (shiftAt w a ha)) y + δ ∧
      (∀ u ∈ M, ⟪u,δ⟫_ℂ = 0) ∧ (∀ u ∈ M, ⟪R (J (shiftAt w a ha)) u,δ⟫_ℂ = 0) := by
  let d := shiftAt w a ha
  let T := R (J d)
  let W := ((V) ⊓ Q) ⊓ M
  let S := W ⊔ W.map T.toLinearEquiv.toLinearMap
  have sub : S ≤ (V) ⊓ Q := by
    refine sup_le inf_le_left ?_
    rintro _ ⟨y,hy,rfl⟩
    exact harmonic_old_shift_level w ν n N Q red lev a ha hn y hy
  letI : FiniteDimensional ℂ S :=
    Submodule.finiteDimensional_of_le (show S ≤ V from sub.trans inf_le_left)
  let p := S.orthogonalProjection z
  let δ := z - p.val
  have hδ : δ ∈ (V) ⊓ Q := ((V) ⊓ Q).sub_mem hz (sub p.property)
  have orth : δ ∈ Sᗮ := S.sub_orthogonalProjection_mem_orthogonal z
  obtain ⟨x,hx,_,⟨y,hy,rfl⟩,he⟩ := Submodule.mem_sup.mp p.property
  refine ⟨x,hx,y,hy,δ,hδ,?_,harmonic_old_orthogonal w ν n N Q red d δ hδ orth⟩
  change x + T y = p.val at he
  change z = x + T y + (z - p.val)
  rw [he,add_sub_cancel]

end QuadraticTwists.Hilbert.Hecke
