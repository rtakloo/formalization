import HilbertHarmonicTemperedInduction
import HilbertHarmonicTwistPhase

/-! §23, lines 5317–5332. Quadratic twists of the left regular
coefficients and the corresponding permutation of the tempered dual. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter
open scoped Classical InnerProductSpace ComplexConjugate
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] localMeas localBorel localProper hHaar

theorem harmonic_regular_quadratic (D : TestDual) (φ : D.G →* ℂ)
    (hc : Continuous φ) (hs : ∀ z, φ z ^ 2 = 1) (u : Lp ℂ 2 D.μ) :
    ∃ v : Lp ℂ 2 D.μ, ∀ z, harmonicRegCoeff D v z = φ z * harmonicRegCoeff D u z := by
  let f := fun x => φ x * u x
  have hf : MemLp f 2 D.μ := by
    apply (Lp.memLp u).mono (hc.aestronglyMeasurable.mul (Lp.memLp u).1)
    exact Eventually.of_forall fun x => by
      rcases sq_eq_one_iff.mp (hs x) with h|h <;> simp [f,h]
  refine ⟨hf.toLp f,fun z => ?_⟩
  rw [harmonic_reg_formula D (hf.coeFn_toLp),harmonic_reg_formula D
    (show (⇑u) =ᵐ[D.μ] ⇑u from EventuallyEq.rfl),← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    have inv : φ z⁻¹ = φ z := by
      have h : φ z⁻¹ * φ z = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
      rcases sq_eq_one_iff.mp (hs z) with hz|hz <;> simp [hz] at h ⊢
    dsimp only [f]
    rw [map_mul φ,inv]
    rcases sq_eq_one_iff.mp (hs x) with h|h <;> simp [h] <;> ring

variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))

theorem harmonic_twist_occurs (φ : L.D.G →* ℂ) (hc : Continuous φ)
    (hs : ∀ z, φ z ^ 2 = 1) (exh : harmonicExhaustiveTemperedDual w L)
    (σ : L.D.Ω) (fell : harmonicFell L.D σ)
    (irr : ∀ W : Submodule ℂ (L.D.X σ), IsClosed (W : Set (L.D.X σ)) →
      (∀ g, ∀ z ∈ W, L.D.ρ σ g z ∈ W) → W ≠ ⊥ → W = ⊤) :
    ∃ (π : L.D.Ω) (U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π), ∀ g z,
      L.D.ρ π g (U z) = φ g • U (L.D.ρ σ g z) := by
  have hn (g) : ‖φ g‖ = 1 := by
    rcases sq_eq_one_iff.mp (hs g) with h|h <;> simp [h]
  let S : L.D.G → L.D.X σ ≃ₗᵢ[ℂ] L.D.X σ := fun g => {
    toLinearEquiv := (L.D.ρ σ g).toLinearEquiv.trans
      (LinearEquiv.smulOfUnit (Units.mk0 (φ g) (norm_ne_zero_iff.mp ((hn g).trans_ne one_ne_zero))))
    norm_map' := by
      intro x
      change ‖φ g • L.D.ρ σ g x‖ = ‖x‖
      rw [norm_smul,hn,one_mul,L.D.norm] }
  have ev (g z) : S g z = φ g • L.D.ρ σ g z := rfl
  have rep (g h z) : S (g*h) z = S g (S h z) := by
    rw [ev,ev,ev,L.D.rep,map_mul,map_smul,smul_smul]
  have ir (W : Submodule ℂ (L.D.X σ)) (cl : IsClosed (W : Set (L.D.X σ)))
      (st : ∀ g, ∀ z ∈ W, S g z ∈ W) (ne : W ≠ ⊥) : W = ⊤ := by
    apply irr W cl _ ne
    intro g z hz
    simpa only [ev,smul_smul,← pow_two,hs,one_smul] using W.smul_mem (φ g) (st g z hz)
  have ap (v) : harmonicRegularApprox w L (fun g => ⟪v,S g v⟫_ℂ) := by
    intro C hC ε hε
    obtain ⟨n,u,hu⟩ := fell v C hC ε hε
    choose y hy using fun i => harmonic_regular_quadratic L.D φ hc hs (u i)
    refine ⟨n,y,fun z hz => ?_⟩
    simp only [ev,inner_smul_right,hy,← Finset.mul_sum,← mul_sub,norm_mul,hn,one_mul]
    exact hu z hz
  letI : Nontrivial (L.D.X σ) := ⟨L.h σ,0, norm_ne_zero_iff.mp ((L.H.unit σ).trans_ne one_ne_zero)⟩
  obtain ⟨π,U,h⟩ := exh (L.D.X σ) S rep (fun x => hc.smul (L.D.cont σ x)) ir ap
  exact ⟨π,U,fun g z => by rw [← h,ev,map_smul]⟩

theorem harmonic_tempered_twist (χ : (fieldAt w)ˣ →* ℂ) (sq : ∀ x, χ x ^ 2 = 1)
    (hc : Continuous χ) (exh : harmonicExhaustiveTemperedDual w L)
    (fell : ∀ σ, harmonicFell L.D σ)
    (irr : ∀ σ, ∀ W : Submodule ℂ (L.D.X σ), IsClosed (W : Set (L.D.X σ)) →
      (∀ g, ∀ z ∈ W, L.D.ρ σ g z ∈ W) → W ≠ ⊥ → W = ⊤)
    (sep : ∀ σ π, ∀ U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π,
      (∀ g v, L.D.ρ π g (U v) = U (L.D.ρ σ g v)) → σ = π) :
    ∃ (t : L.D.Ω → L.D.Ω) (V : ∀ σ, L.D.X σ ≃ₗᵢ[ℂ] L.D.X (t σ)),
      Function.Involutive t ∧ ∀ σ g v, L.D.ρ (t σ) (originalEquiv w L g) (V σ v) =
        harmonicLocalDet χ sq g • V σ (L.D.ρ σ (originalEquiv w L g) v) := by
  let φ := (harmonicLocalDet χ sq).comp (originalEquiv w L).symm.toMulEquiv.toMonoidHom
  have cont : Continuous φ := (harmonic_local_cont_det χ sq hc).comp (originalEquiv w L).symm.continuous
  choose t V h using fun σ => harmonic_twist_occurs w L φ cont
    (fun z => harmonic_local_square χ sq ((originalEquiv w L).symm z)) exh σ (fell σ) (irr σ)
  have inter (σ g v) : L.D.ρ (t σ) (originalEquiv w L g) (V σ v) =
      harmonicLocalDet χ sq g • V σ (L.D.ρ σ (originalEquiv w L g) v) := by
    rw [h]
    change harmonicLocalDet χ sq ((originalEquiv w L).symm (originalEquiv w L g)) • _ = _
    rw [(originalEquiv w L).symm_apply_apply]
  exact ⟨t,V,harmonic_dual_involutive w L χ sq t V inter sep,inter⟩

end QuadraticTwists.Hilbert.Hecke
