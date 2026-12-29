import HilbertMainIdeals

/-! §28. Passage from the two exact differences in main_ideals to little-oh.
T denotes log X, D the logarithmic slice sum. No rate for either is required. -/
namespace QuadraticTwists.Hilbert.Hecke
open Filter Topology Real

theorem main_limits {α : Type*} {l : Filter α} {κ B : ℝ} (hk : κ ≠ 0)
    (K T H D C E₁ E₂ M₁ M₂ : α → ℝ)
    (hT : ∀ᶠ x in l, T x ≠ 0)
    (hH : Tendsto (fun x => H x / T x) l (𝓝 κ))
    (hD : Tendsto (fun x => D x / T x ^ 2) l (𝓝 κ))
    (hC : Tendsto (fun x => C x / T x) l (𝓝 0))
    (h₁ : Tendsto (fun x => E₁ x / T x) l (𝓝 0))
    (h₂ : Tendsto (fun x => E₂ x / T x ^ 2) l (𝓝 0))
    (eq : ∀ᶠ x in l, M₁ x - B*H x = E₁ x ∧
      M₂ x - 2*κ*B*H x*(log (K x) + T x) =
        E₂ x + 2*κ*(B*(D x - T x*H x) + C x*H x)) :
    Tendsto (fun x => (M₁ x - B*H x)/H x) l (𝓝 0) ∧
    Tendsto (fun x => (M₂ x - 2*κ*B*H x*(log (K x) + T x))/H x^2) l (𝓝 0) := by
  constructor
  · have a := h₁.div hH hk
    rw [zero_div] at a
    refine a.congr' ?_
    filter_upwards [eq,hT] with x e ht
    simp only [Pi.div_apply]
    rw [e.1,div_div_div_cancel_right₀ ht]
  · have a := (h₂.add (((hD.sub hH).const_mul B |>.add (hC.mul hH)).const_mul
      (2*κ))).div (hH.pow 2) (pow_ne_zero 2 hk)
    simp only [sub_self,mul_zero,zero_mul,add_zero,zero_div] at a
    refine a.congr' ?_
    filter_upwards [eq,hT] with x e ht
    simp only [Pi.div_apply]
    rw [e.2,div_pow,div_div_eq_mul_div]
    by_cases h : H x = 0
    · simp [h]
    field_simp
    ring

end QuadraticTwists.Hilbert.Hecke
