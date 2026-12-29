import HilbertMixedFricke

/-! §23. Negative translates in the Weyl transform of the unit shell. -/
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

def mixedReverse (j : ℕ) :=
  M.P.ρ σ (torusAt w M R (B.a^(c+j))⁻¹ (inv_ne_zero (pow_ne_zero _ B.ne)))
    (oldVector L.table 0)

theorem mixed_flip_shell :
    M.P.ρ σ (frickeAt w M R B.a B.ne 0) (M.P.h σ) =
      ε • (mixedReverse w M R L B 0 -
        oldFirst L.table • mixedReverse w M R L B 1 +
        oldSecond L.table • mixedReverse w M R L B 2) := by
  conv_lhs => rw [shell_expansion L.table]
  rw [map_add,map_sub,map_smul,map_smul]
  simp only [mixed_fricke_shift w M R L B,mixedReverse,smul_add,smul_sub,
    smul_comm (oldFirst L.table) ε,smul_comm (oldSecond L.table) ε]

end QuadraticTwists.Hilbert.Hecke
