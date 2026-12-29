import HilbertLocalShift
import HilbertFiniteRestricted
import HilbertTraceFamily

/-! §24, Hexagon v1 lines 5482–5515. Convolution uses the original
exceptional tests. Simultaneous right translation of both kernel
arguments gives the conjugated packet of the Euler calculation. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter
open scoped Classical
variable {F : Type} [Field F] [NumberField F]

section Place
variable (w : FinitePlace F) {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)

def originalAt : ProjectiveAt w → ℂ := L.B.f ∘ L.H.e

theorem original_regular : Continuous (originalAt w L) ∧ HasCompactSupport (originalAt w L) :=
  ⟨L.B.smooth.1.continuous.comp (IsHomeomorph.homeomorph L.H.e L.homeo).continuous,
    L.B.smooth.2.comp_homeomorph (IsHomeomorph.homeomorph L.H.e L.homeo)⟩

def originalEquiv : LocalPGL (fieldAt w) ≃ₜ* L.D.G :=
  pglModelEquiv w (IsHomeomorph.homeomorph L.H.e L.homeo) L.H.mul

theorem original_lift (x : LocalPGL (fieldAt w)) :
    originalAt w L ((pglAtHomeo w).symm x) = L.B.f (originalEquiv w L x) := rfl

def deltaClass := shiftAt w L.Δ (delta_ne w (placeModel w L))

theorem original_conjugate (x : LocalPGL (fieldAt w)) :
    originalAt w L ((pglAtHomeo w).symm ((deltaClass w L)⁻¹ * x * deltaClass w L)) =
      placeTest w L ((pglAtHomeo w).symm x) := by
  rw [deltaClass,shift_conjugate]
  rfl

end Place

variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  {S : Set (Ideal (𝓞 F))} {K : ℝ}

def originalTests : LocalTests F where
  test := fun w => if h : w ∈ E then originalAt w (L w h) else 0
  cont := by
    intro w
    split
    · exact (original_regular w _).1
    exact continuous_const
  compact := by
    intro w
    split
    · exact (original_regular w _).2
    exact HasCompactSupport.zero

def finiteShift : FinitePGL F :=
  ⟨fun w => if hw : w ∈ E then deltaClass w (L w hw) else 1,by
    refine eventually_cofinite.mpr (E.finite_toSet.subset ?_)
    intro w hw
    by_contra he
    apply hw
    change w ∉ E at he
    dsimp only
    rw [dif_neg he]
    exact (integralPGL (fieldAt w)).one_mem⟩

theorem factor_shift (r : Places S K → ℕ) (x : FinitePGL F) (w : FinitePlace F) :
    pglFactor r E (originalTests E τ L) w (((finiteShift E τ L)⁻¹ * x * finiteShift E τ L) w) =
      pglFactor r E (traceTests E τ L) w (x w) := by
  change pglFactor r E (originalTests E τ L) w
    (((finiteShift E τ L) w)⁻¹ * x w * (finiteShift E τ L) w) = _
  unfold pglFactor
  by_cases hw : w ∈ E
  · have he : finiteShift E τ L w = deltaClass w (L w hw) := dif_pos hw
    have ho : (originalTests E τ L).test w = originalAt w (L w hw) := dif_pos hw
    rw [if_pos hw,if_pos hw,he,ho,test_at E τ L w hw]
    exact original_conjugate w (L w hw) (x w)
  have he : finiteShift E τ L w = 1 := dif_neg hw
  rw [if_neg hw,if_neg hw,he,inv_one,one_mul,mul_one]

theorem finite_shift (r : Places S K → ℕ) (x : FinitePGL F) :
    finitePGLTest r E (originalTests E τ L) ((finiteShift E τ L)⁻¹ * x * finiteShift E τ L) =
      finitePGLTest r E (traceTests E τ L) x :=
  finprod_congr (factor_shift E τ L r x)

theorem finite_coordinate_lifts (x : FinitePGL F) :
    ∃ m : ∀ w : FinitePlace F, InvertibleAt w, ∀ w, x w = pglAtHomeo w (projAt w (m w)) := by
  choose m hm using fun w => pglAt_surj w (x w)
  exact ⟨m,fun w => (hm w).symm⟩

theorem shifted_kernel_term (I : Ideal (𝓞 F)) (x γ y : FinitePGL F)
    (m : ∀ w : FinitePlace F, InvertibleAt w)
    (hm : ∀ w, (x⁻¹ * (γ * y)) w = pglAtHomeo w (projAt w (m w))) :
    finitePGLTest (heckeExponents (S:=S) (K:=K) I) E (originalTests E τ L)
      ((x * finiteShift E τ L)⁻¹ * (γ * (y * finiteShift E τ L))) =
      ∏ᶠ w, finiteTest (heckeExponents (S:=S) (K:=K) I) E (traceTests E τ L) w (m w).val := by
  rw [show (x * finiteShift E τ L)⁻¹ * (γ * (y * finiteShift E τ L)) =
      (finiteShift E τ L)⁻¹ * (x⁻¹ * (γ * y)) * finiteShift E τ L by simp [mul_assoc],
    finite_shift]
  exact finite_hecke_lifts I E (traceTests E τ L) _ m hm

end QuadraticTwists.Hilbert.Hecke
