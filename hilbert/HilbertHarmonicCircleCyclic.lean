import HilbertHarmonicCircleModel

/-! §§23–24, lines 5439–5440. Detection on the cyclic span of the smooth spherical section. Only one orientation of each reciprocal pair is needed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar projMeas projBorel
  localPGLMeas localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff
  localPGLHaar_isHaar sphericalHaar_finite
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
local notation "G" => LocalPGL (fieldAt w)
variable (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (D : MixedFamily w L)

theorem harmonic_cyclic_section (α : ℂˣ) (σ : L.D.Ω)
    (T : ttPrincipalSpace w α →ₗ[ℂ] L.D.X σ) (hn : T ≠ 0)
    (inter : ∀ (g : G) f, T (ttPrincipalAction w α g f) = L.D.ρ σ (originalEquiv w L g) (T f))
    (cyc : Submodule.span ℂ (Set.range fun g : G =>
      ttPrincipalAction w α g (ttPrincipalVector w α)) = ⊤) :
    T (ttPrincipalVector w α) ≠ 0 := by
  intro h
  have sub : Submodule.span ℂ (Set.range fun g : G =>
      ttPrincipalAction w α g (ttPrincipalVector w α)) ≤ LinearMap.ker T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    change T (ttPrincipalAction w α g (ttPrincipalVector w α)) = 0
    rw [inter,h,map_zero]
  rw [cyc] at sub
  apply hn
  ext f
  exact LinearMap.mem_ker.mp (sub (Submodule.mem_top : f ∈ (⊤ : Submodule ℂ (ttPrincipalSpace w α))))

theorem harmonic_upper_circle (α : ℂˣ) (ha : ‖(α:ℂ)‖ = 1) :
    ∃ β : ℂˣ, ‖(β:ℂ)‖ = 1 ∧ 0 ≤ (β:ℂ).im ∧
      (β:ℂ)+(β:ℂ)⁻¹ = (α:ℂ)+(α:ℂ)⁻¹ := by
  by_cases h : 0 ≤ (α:ℂ).im
  · exact ⟨α,ha,h,rfl⟩
  refine ⟨α⁻¹,?_,?_,?_⟩
  · rw [Units.val_inv_eq_inv_val,norm_inv,ha,inv_one]
  · rw [Units.val_inv_eq_inv_val, Complex.inv_im]
    exact div_nonneg (neg_nonneg.mpr (le_of_not_ge h)) (Complex.normSq_nonneg _)
  · rw [Units.val_inv_eq_inv_val,inv_inv,add_comm]

theorem harmonic_circle_cyclic
    (cyc : ∀ α : ℂˣ, ‖(α:ℂ)‖ = 1 → 0 ≤ (α:ℂ).im →
      Submodule.span ℂ (Set.range fun g : G =>
        ttPrincipalAction w α g (ttPrincipalVector w α)) = ⊤)
    (occ : ∀ α : ℂˣ, ‖(α:ℂ)‖ = 1 → 0 ≤ (α:ℂ).im →
      ∃ (j : L.D.Ω) (T : ttPrincipalSpace w α →ₗ[ℂ] L.D.X j),
        T ≠ 0 ∧ ∀ (g : G) f,
          T (ttPrincipalAction w α g f) = L.D.ρ j (originalEquiv w L g) (T f)) :
    harmonicCircleCoverage w L D := by
  intro α ha
  obtain ⟨β,hb,hi,he⟩ := harmonic_upper_circle α ha
  obtain ⟨j,T,hn,inter⟩ := occ β hb hi
  have det := harmonic_cyclic_section w L β j T hn inter (cyc β hb hi)
  obtain ⟨hs,ht⟩ := harmonic_circle_image w L D j β hb T det inter
  rw [he] at ht
  exact ⟨j,hs,ht⟩

end QuadraticTwists.Hilbert.Hecke
