import HilbertHarmonicSphericalMoments
import HilbertHarmonicPolynomialTest
import HilbertOriginalHaar
import Mathlib.Analysis.NormedSpace.Real

/-! §§24 and 30, lines 5487–5498 and 7004–7021.
Convert the positive determinant-shell coefficient of Knightly–Li,
Proposition 4.4, into the action needed for local equidistribution.
Use the original projective equivalence before translation by the different.
The conductor dimension theorem and left invariance recover the vector
action from one diagonal matrix coefficient on the unit sphere. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical InnerProductSpace
attribute [local instance] localMeas localBorel localProper hHaar
  localPGLMeas localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff
  localPGLHaar_isHaar projMeas projBorel sphericalHaar_finite
set_option maxHeartbeats 1400000

/-- If the range is in a space of dimension at most one, the diagonal
coefficient on unit vectors determines the restriction to that space.
For a positive conductor there is no spherical vector to test. -/
theorem harmonic_line_action {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (V : Submodule ℂ X) [FiniteDimensional ℂ V] (c : ℕ)
    (hd : Module.finrank ℂ V = 1-c) (T : X →ₗ[ℂ] X) (ht : LinearMap.range T ≤ V)
    (a : ℂ) (h : c = 0 → ∀ v ∈ V, ‖v‖ = 1 → ⟪v,T v⟫_ℂ = a)
    (u : X) (hu : u ∈ V) : T u = a • u := by
  by_cases h0 : u = 0
  · simp [h0]
  have hn : (⟨u,hu⟩ : V) ≠ 0 := fun he => h0 (congrArg Subtype.val he)
  have hp : 0 < Module.finrank ℂ V :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_,hn⟩
  have hc : c = 0 := by omega
  have hdim : Module.finrank ℂ V = 1 := by omega
  let v := (‖u‖ : ℂ)⁻¹ • u
  have hv : v ∈ V := V.smul_mem _ hu
  have hv1 : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg u),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
  have hv0 : (⟨v,hv⟩ : V) ≠ 0 := by
    intro e
    have ez : v = 0 := congrArg Subtype.val e
    simp [ez] at hv1
  have hspan (z : X) (hz : z ∈ V) : ∃ b : ℂ, b • v = z := by
    obtain ⟨b,hb⟩ := exists_smul_eq_of_finrank_eq_one hdim hv0 (⟨z,hz⟩ : V)
    exact ⟨b,congrArg Subtype.val hb⟩
  obtain ⟨b,hb⟩ := hspan (T v) (ht ⟨v,rfl⟩)
  have he := h hc v hv hv1
  rw [← hb,inner_smul_right,inner_self_eq_norm_sq_to_K,hv1] at he
  have e : b = a := by simpa using he
  obtain ⟨d,hd'⟩ := hspan u hu
  rw [← hd',map_smul,← hb,e,smul_comm]

variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d) (D : MixedFamily w L)
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)

/-- Pull the diagonal coefficient back to the normalized projective
measure. Both Haar comparisons are for the undilated group. -/
theorem harmonic_shell_pairing (mass : L.D.μ (D.family.levels 0) = 1)
    (σ : L.D.Ω) (v : L.D.X σ) (r : ℕ) :
    ⟪v,∫ g, harmonicShell w L r g • L.D.ρ σ g v ∂L.D.μ⟫_ℂ =
      ∫ y, sphericalTest w r y * ⟪v,L.D.ρ σ (L.H.e y) v⟫_ℂ ∂sphericalHaar w := by
  let b := fun g => ⟪v,L.D.ρ σ g v⟫_ℂ
  have hb : Continuous b := continuous_const.inner (L.D.cont σ v)
  have hc : Continuous (fun y => b (L.H.e y)) := hb.comp L.homeo.continuous
  have hp := (original_preserving_iff w L D.family).mpr mass
  have hi := integral_inner (𝕜:=ℂ) (smooth_integrable L.D (harmonic_shell_regular w L r) σ v) v
  rw [← hi]
  simp only [inner_smul_right]
  change (∫ g, harmonicShell w L r g * b g ∂L.D.μ) =
    ∫ y, sphericalTest w r y * b (L.H.e y) ∂sphericalHaar w
  rw [← sphericalHaar_integral w r _ hc,← hp.map_eq,
    integral_map hp.measurable.aemeasurable
      ((harmonic_shell_regular w L r).1.continuous.mul hb).aestronglyMeasurable]
  simp only [harmonicShell,Function.comp_apply,ContinuousMulEquiv.symm_apply_apply]
  rfl

/-- The external clause is the positive-exponent, unweighted shell
formula of [KL], Proposition 4.4, on a spherical unit vector, for the
reciprocal pair read from the normalized Whittaker table. -/
theorem harmonic_shell_action (mass : L.D.μ (D.family.levels 0) = 1)
    (coeff : ∀ σ, (D.label σ).1 = 0 → ∀ α : ℂ, ‖α‖ = 1 →
      (D.family.table σ).table.b = (α+α⁻¹) * (Real.sqrt q:ℂ)⁻¹ →
      ∀ v ∈ invariantSpace L.D (D.family.levels 0) σ, ‖v‖ = 1 →
      ∀ r : ℕ, 0 < r →
        (∫ y in sphericalSet w r, ⟪v,L.D.ρ σ (L.H.e y) v⟫_ℂ ∂sphericalHaar w) =
          (↑(q^((r:ℝ)/2)) : ℂ) * ∑ j ∈ range (r+1), α^(2*(j:ℤ)-(r:ℤ)))
    (r : ℕ) (σ : L.D.Ω) (u : L.D.X σ)
    (hu : u ∈ invariantSpace L.D (D.family.levels 0) σ) :
    (∫ g, harmonicShell w L r g • L.D.ρ σ g u ∂L.D.μ) =
      (Typical.U r ((Real.sqrt q + (Real.sqrt q)⁻¹) * D.x σ):ℂ) • u := by
  letI := D.family.finite 0 σ
  let x := (Real.sqrt q + (Real.sqrt q)⁻¹) * D.x σ
  refine harmonic_line_action _ (D.label σ).1 (D.family.dim 0 σ) _
    (harmonic_shell_range w L D r σ) (Typical.U r x:ℂ) ?_ u hu
  intro hs v hv hn
  let b := fun y => ⟪v,L.D.ρ σ (L.H.e y) v⟫_ℂ
  have h : SphericalInput w (sphericalHaar w) b x r := by
    refine ⟨continuous_const.inner ((L.D.cont σ v).comp L.homeo.continuous),
      sphericalHaar_mass w,?_,?_⟩
    · intro m hm
      have hmem : L.H.e (projAt w m) ∈ D.family.levels 0 :=
        (D.family.member _ _).mpr ⟨m,hm,rfl⟩
      unfold b
      rw [hv _ hmem,inner_self_eq_norm_sq_to_K,hn]
      simp
    intro hr
    obtain ⟨α,β,ha,hm,hb,hx⟩ := (harmonic_satake_coordinate w L D σ hs).2
    have hα : α ≠ 0 := left_ne_zero_of_mul (hm.trans_ne one_ne_zero)
    have hβ : β = α⁻¹ := mul_left_cancel₀ hα (hm.trans (mul_inv_cancel₀ hα).symm)
    subst β
    refine ⟨α,α⁻¹,hm,hx.symm,?_⟩
    rw [satake_laurent α hα]
    exact coeff σ hs α ha hb v hv hn r hr
  exact (harmonic_shell_pairing w L D mass σ v r).trans
    (spherical_scalar w (sphericalHaar w) b x r h).2

end QuadraticTwists.Hilbert.Hecke
