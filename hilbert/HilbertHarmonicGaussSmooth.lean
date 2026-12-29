import HilbertHarmonicGaussComponent
import HilbertHarmonicPolarPeriod

/-! §22, line 5097. Smoothness of the twisted finite Gauss sum. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter
open scoped Classical
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "m" => finitePGLHaar ℚ
local notation "Ω" => traceVolume (finitePGLHaar ℚ) ν
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) ν)
local notation "R" => traceRight (finitePGLHaar ℚ) ν
local notation "Q" => TraceQuotient ℚ
local notation "Λ" => MonoidHom.range (diagonalPGL ℚ)
local notation "G" => TraceGroup ℚ
open scoped Topology

theorem harmonic_rotation_square (j : InfinitePlace ℚ) (θ : ℝ) :
    ∃ g : G, ((1,Pi.mulSingle j (realClass (klRotation θ))) : G) = g^2 := by
  refine ⟨(1,Pi.mulSingle j (realClass (klRotation (θ/2)))),?_⟩
  rw [pow_two]
  apply Prod.ext
  · exact (one_mul _).symm
  funext k
  rw [Subsingleton.elim k j]
  have h := harmonic_rotation_add (θ/2) (θ/2)
  rw [add_halves] at h
  simpa using h.symm

variable (n : InfinitePlace ℚ → ℕ)
local notation "V" => harmonicFiniteSmooth ν n
theorem harmonic_multiplier_smooth (Ξ : G →* ℂ) (U : H ≃ₗᵢ[ℂ] H)
    (hc : Continuous Ξ) (sq : ∀ x, Ξ x ^ 2 = 1)
    (tr : ∀ g z, R g (U z) = Ξ g • U (R g z))
    (z : V) : U z.val ∈ V := by
  constructor
  · intro j
    constructor
    · intro θ
      obtain ⟨g,hg⟩ := harmonic_rotation_square j θ
      have he := congrArg Ξ hg
      rw [map_pow,sq] at he
      rw [tr,he,one_smul,(z.property.1 j).1 θ,map_smul]
    let ρ := fun g : RealPGL => R (1,Pi.mulSingle j g)
    let L := U.toContinuousLinearEquiv
    change DifferentiableOn ℂ (harmonicHolOrbit (n j) ρ (U z.val)) harmonicUpper
    apply (L.differentiable.comp_differentiableOn (z.property.1 j).2).congr
    intro s hs
    change 0 < 1+s.im at hs
    obtain ⟨g,hg⟩ := harmonic_lift_square (s+Complex.I)
      (by simpa [add_comm] using hs)
    rw [add_sub_cancel_right,harmonic_real_lift_single j] at hg
    have he := congrArg Ξ hg
    rw [map_pow,sq] at he
    simp only [harmonicHolOrbit,ρ,Function.comp_apply,tr,he,one_smul,map_smul]
    rfl
  have ht : Tendsto (fun a : FinitePGL ℚ => Ξ (a,1)) (𝓝 1) (𝓝 1) := by
    have h : Continuous (fun a : FinitePGL ℚ => Ξ (a,1)) :=
      hc.comp (continuous_id.prodMk continuous_const)
    exact (show Ξ ((1,1) : G) = 1 from map_one Ξ) ▸ h.continuousAt.tendsto
  filter_upwards [z.property.2,ht.eventually (isOpen_ne.mem_nhds
    (show (1:ℂ) ≠ -1 by norm_num))] with a ha hne
  have he := (sq_eq_one_iff.mp (sq (a,1))).resolve_right hne
  rw [tr,he,one_smul,ha]

variable {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)

theorem harmonic_gauss_smooth (Ξ : G →* ℂ) (U : H ≃ₗᵢ[ℂ] H)
    (hc : Continuous Ξ) (sq : ∀ x, Ξ x ^ 2 = 1)
    (tr : ∀ g z, R g (U z) = Ξ g • U (R g z))
    (z : V) :
    U (harmonicGaussLpVector ν χ z.val) ∈ V := by
  have h : harmonicGaussLpVector ν χ z.val ∈ V := by
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    exact harmonic_finite_translate ν n
      (harmonicGoodRep ((ZMod.val i:ℚ)/d) 1 one_ne_zero).1 z
  exact harmonic_multiplier_smooth ν n Ξ U hc sq tr ⟨_,h⟩

theorem harmonic_gauss_smooth_realization (Ξ : G →* ℂ) (U : H ≃ₗᵢ[ℂ] H)
    (hc : Continuous Ξ) (sq : ∀ x, Ξ x ^ 2 = 1)
    (tr : ∀ g z, R g (U z) = Ξ g • U (R g z))
    (f : Q → ℂ) (hf : Continuous f)
    (hm : ∀ z, ∀ᵐ y ∂Ω, U z y = f y * z y) (z : V) :
    ⇑(harmonicRealization ν n
      ⟨_,harmonic_gauss_smooth ν n χ Ξ U hc sq tr z⟩) =
    fun x => f x * harmonicFiniteGauss χ (harmonicRealization ν n z) x := by
  let w : V := ⟨_,harmonic_gauss_smooth ν n χ Ξ U hc sq tr z⟩
  refine Measure.eq_of_ae_eq (μ := Ω) ?ha (harmonicRealization ν n w).continuous ?hcont
  case hcont =>
    apply hf.mul
    unfold harmonicFiniteGauss
    apply continuous_finset_sum
    intro i _
    exact continuous_const.mul ((harmonicRealization ν n z).continuous.comp
      ((quotientRight_joint Λ).comp (continuous_const.prodMk continuous_id)))
  apply (harmonic_realization_ae ν n w).symm.trans
  filter_upwards [hm (harmonicGaussLpVector ν χ z.val),
    harmonic_gauss_vector_ae ν χ z.val _ (harmonic_realization_ae ν n z)] with x hx hx'
  exact hx.trans (congrArg (f x * ·) hx')

end QuadraticTwists.Hilbert.Hecke
