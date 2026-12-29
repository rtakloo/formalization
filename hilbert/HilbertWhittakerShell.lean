import HilbertTracePlace

/-! §24, coefficient formula, exceptional factors. The smooth shell vector
is given pointwise in the conductor-zero model. Changing the Whittaker
character here involves no rescaling of its value at the normalizing point. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Matrix
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
attribute [local instance] localMeas localBorel localProper hHaar
variable {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)

def whittakerAt (σ : L.D.Ω) (v : L.D.X σ) (y : K) : ℂ :=
  L.P.W σ v (L.Δ⁻¹ * y)

theorem place_unip_add (b c : K) : L.P.N (b+c) = L.P.N b * L.P.N c := by
  rw [L.H.unip,L.H.unip,L.H.unip,unipAt,unipAt,unipAt,← L.H.mul]
  apply congrArg L.H.e
  apply congrArg (projAt w)
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,add_comm]

theorem place_unip_inv (b : K) : (L.P.N (-b))⁻¹ = L.P.N b := by
  have h0 : L.P.N 0 = 1 := by
    apply mul_left_cancel (a := L.P.N 0)
    rw [← place_unip_add,zero_add,mul_one]
  exact inv_eq_of_mul_eq_one_right (by rw [← place_unip_add,neg_add_cancel,h0])

theorem whittaker_inverse_action (σ : L.D.Ω) (b y : K) :
    whittakerAt w L σ (L.D.ρ σ (L.P.N b)⁻¹ (L.h σ)) y =
      τ (-b*y) * whittakerAt w L σ (L.h σ) y := by
  have hΔ : L.Δ ≠ 0 := delta_ne w (placeModel w L)
  rw [whittakerAt,whittakerAt,L.H.action,L.hψ,mul_left_comm L.Δ,mul_inv_cancel_left₀ hΔ]

theorem whittaker_forward_action (σ : L.D.Ω) (b y : K) :
    whittakerAt w L σ (L.D.ρ σ (L.P.N b) (L.h σ)) y =
      τ (b*y) * whittakerAt w L σ (L.h σ) y := by
  simpa only [place_unip_inv,neg_neg] using whittaker_inverse_action w L σ (-b) y

theorem whittaker_shell_value (σ : L.D.Ω) :
    whittakerAt w L σ (L.h σ) L.Δ = 1 := by
  have hΔ : L.Δ ≠ 0 := delta_ne w (placeModel w L)
  rw [whittakerAt,L.H.vector,inv_mul_cancel₀ hΔ,unitIndicator,
    Set.indicator_of_mem (show (1:K) ∈ unitShell w from norm_one)]

theorem whittaker_shell_mellin (σ : L.D.Ω) :
    Integrable (whittakerAt w L σ (L.h σ)) L.P.ν ∧
      (∫ y, whittakerAt w L σ (L.h σ) y ∂L.P.ν) = 1 := by
  have hΔ : L.Δ ≠ 0 := delta_ne w (placeModel w L)
  have hp := L.H.inv L.Δ⁻¹ (inv_ne_zero hΔ)
  have hm := shell_mass w (placeModel w L)
  rw [place_torus_measure] at hm
  have hi : Integrable (unitIndicator w) L.P.ν :=
    Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have he : whittakerAt w L σ (L.h σ) = (unitIndicator w) ∘ (fun y => L.Δ⁻¹ * y) := by
    funext y
    rw [whittakerAt,L.H.vector]
    rfl
  rw [he]
  refine ⟨(hp.integrable_comp hi.aestronglyMeasurable).mpr hi,?_⟩
  exact (hp.integral_comp (Homeomorph.mulLeft₀ L.Δ⁻¹ (inv_ne_zero hΔ)).measurableEmbedding
    (unitIndicator w)).trans hm

end QuadraticTwists.Hilbert.Hecke
