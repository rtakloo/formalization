import HilbertTraceShift

/-! §§22–24, v1 lines 5044, 5152. The exceptional set contains the
different support for the norm assertion. The class identity needs
no such coverage. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))

def finiteDelta (w : FinitePlace F) : fieldAt w :=
  if hw : w ∈ E then (L w hw).Δ else 1

theorem finiteDelta_off (w : FinitePlace F) (hw : w ∉ E) : finiteDelta E τ L w = 1 :=
  dif_neg hw

theorem finiteDelta_ne (w : FinitePlace F) : finiteDelta E τ L w ≠ 0 := by
  by_cases hw : w ∈ E
  · rw [finiteDelta,dif_pos hw]
    exact delta_ne w (placeModel w (L w hw))
  rw [finiteDelta_off E τ L w hw]
  exact one_ne_zero

theorem different_cover (h : ∀ w : FinitePlace F,
    w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E) :
    ∀ w ∉ E, localExponent (differentIdeal ℤ (𝓞 F)) w = 0 := by
  intro w hw
  by_contra hn
  exact hw (h w ((Associates.count_ne_zero_iff_dvd (trace_different_nonzero F)
    w.maximalIdeal.irreducible).mp hn))

theorem finiteDelta_norm (cover : ∀ w ∉ E, localExponent (differentIdeal ℤ (𝓞 F)) w = 0)
    (w : FinitePlace F) :
    ‖finiteDelta E τ L w‖ = (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) ^
      localExponent (differentIdeal ℤ (𝓞 F)) w := by
  by_cases hw : w ∈ E
  · rw [finiteDelta,dif_pos hw]
    exact (L w hw).hd
  rw [finiteDelta_off E τ L w hw,cover w hw,norm_one,pow_zero]

theorem finiteShift_coordinate (w : FinitePlace F) :
    finiteShift E τ L w = shiftAt w (finiteDelta E τ L w) (finiteDelta_ne E τ L w) := by
  by_cases hw : w ∈ E
  · have he : finiteDelta E τ L w = (L w hw).Δ := dif_pos hw
    have hf : finiteShift E τ L w = deltaClass w (L w hw) := dif_pos hw
    simp only [hf,he]
    rfl
  have he : finiteShift E τ L w = 1 := dif_neg hw
  rw [he,shiftAt,pglAt_lift]
  symm
  refine Eq.trans (congrArg localClass ?_) (map_one localClass)
  apply Units.ext
  change diagAt w (finiteDelta E τ L w) = 1
  rw [finiteDelta_off E τ L w hw]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagAt]

end QuadraticTwists.Hilbert.Hecke
