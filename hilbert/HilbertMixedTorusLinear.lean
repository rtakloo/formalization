import HilbertMixedTorusSample

/-! §23. Integrate three translates with identical periods. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
variable {τ : fieldAt w → ℂ} {d : ℕ} (M : KirillovModel (F:=F) w τ d)
  {t : LocalTests F} (R : TestRealization w M t)
  {σ : M.P.Ω} {c : ℕ} (L : LevelTable w M R σ c)
  {ε : ℂ} (B : FrickeData w M R L ε)

theorem mixed_sample_linear (φ : M.P.X σ →ₗ[ℂ] ℂ)
    (a b : ℂ) (v₀ v₁ v₂ : M.P.X σ) (z : K) :
    mixedSample w M R φ (v₀ - a • v₁ + b • v₂) z =
      mixedSample w M R φ v₀ z - a * mixedSample w M R φ v₁ z +
        b * mixedSample w M R φ v₂ z := by
  unfold mixedSample
  split <;> simp

theorem mixed_sample_three (ν : Measure (fieldAt w)) (φ : M.P.X σ →ₗ[ℂ] ℂ)
    (a b : ℂ) (v : ℕ → M.P.X σ) (I : ℂ)
    (h : ∀ j, Integrable (mixedSample w M R φ (v j)) ν ∧
      (∫ z, mixedSample w M R φ (v j) z ∂ν) = I) :
    Integrable (mixedSample w M R φ (v 0 - a • v 1 + b • v 2)) ν ∧
    (∫ z, mixedSample w M R φ (v 0 - a • v 1 + b • v 2) z ∂ν) = I - a*I + b*I := by
  have he := funext (mixed_sample_linear w M R φ a b (v 0) (v 1) (v 2))
  rw [he]
  have h₁ := (h 1).1.const_mul a
  have h₂ := (h 2).1.const_mul b
  have hd : Integrable (fun z => mixedSample w M R φ (v 0) z - a * mixedSample w M R φ (v 1) z) ν := (h 0).1.sub h₁
  refine ⟨hd.add h₂,?_⟩
  dsimp only
  rw [integral_add hd h₂,integral_sub (h 0).1 h₁,integral_const_mul,
    integral_const_mul,(h 0).2,(h 1).2,(h 2).2]

theorem mixed_sample_smul (φ : M.P.X σ →ₗ[ℂ] ℂ)
    (a : ℂ) (v : M.P.X σ) :
    mixedSample w M R φ (a • v) = fun z => a * mixedSample w M R φ v z := by
  funext z
  unfold mixedSample
  split <;> simp

end QuadraticTwists.Hilbert.Hecke
