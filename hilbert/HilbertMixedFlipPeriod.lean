import HilbertMixedTorusLinear

/-! §23. The Fricke sign survives torus integration because all
positive and negative translates of the newvector have equal periods. -/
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

theorem mixed_flip_period (ν : Measure (fieldAt w))
    (inv : ∀ a : K, a ≠ 0 → MeasurePreserving (fun y => a*y) ν ν)
    (φ : M.P.X σ →ₗ[ℂ] ℂ) (hi : Integrable (mixedSample w M R φ (oldVector L.table 0)) ν) :
    Integrable (mixedSample w M R φ (M.P.ρ σ (frickeAt w M R B.a B.ne 0) (M.P.h σ))) ν ∧
    (∫ z, mixedSample w M R φ (M.P.ρ σ (frickeAt w M R B.a B.ne 0) (M.P.h σ)) z ∂ν) =
      ε * (∫ z, mixedSample w M R φ (M.P.h σ) z ∂ν) := by
  let I := ∫ z, mixedSample w M R φ (oldVector L.table 0) z ∂ν
  have hf := mixed_sample_three w M R ν φ (oldFirst L.table) (oldSecond L.table)
    (oldVector L.table) I (fun j => by
      rw [B.shifts j]
      exact mixed_sample_shift w M R ν inv φ _ hi (B.a^j) (pow_ne_zero _ B.ne))
  have hr := mixed_sample_three w M R ν φ (oldFirst L.table) (oldSecond L.table)
    (mixedReverse w M R L B) I (fun j =>
      mixed_sample_shift w M R ν inv φ _ hi (B.a^(c+j))⁻¹ (inv_ne_zero (pow_ne_zero _ B.ne)))
  rw [mixed_flip_shell w M R L B,mixed_sample_smul]
  refine ⟨hr.1.const_mul ε,?_⟩
  rw [integral_const_mul,hr.2]
  conv_rhs => rw [shell_expansion L.table,hf.2]

end QuadraticTwists.Hilbert.Hecke
