import HilbertFrickeMatrix

/-! §25. At Weyl level zero the conductor and the oldvector index
both contribute to the inverse torus translation. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Matrix
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
variable {τ : fieldAt w → ℂ} {d : ℕ} (M : KirillovModel (F:=F) w τ d)
  {t : LocalTests F} (R : TestRealization w M t)

theorem mixed_fricke_matrix (a : K) (ha : a ≠ 0) (c j : ℕ) :
    torusAt w M R (a^(c+j))⁻¹ (inv_ne_zero (pow_ne_zero _ ha)) * frickeAt w M R a ha c =
      frickeAt w M R a ha 0 * torusAt w M R (a^j) (pow_ne_zero _ ha) := by
  unfold torusAt frickeAt realizedRep
  rw [← R.mul,← R.mul]
  apply congrArg R.e
  apply Quotient.sound (s:=scalarRel w)
  refine ⟨Units.mk0 (a^j) (pow_ne_zero _ ha),?_⟩
  have he : a^j * ((a^(c+j))⁻¹ * a^c) = 1 := by
    rw [mul_left_comm,pow_add,mul_comm (a^j) (a^c),inv_mul_cancel₀
      (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ ha))]
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp [frickeRep,diagAt,Matrix.smul_apply,Matrix.mul_apply,Fin.sum_univ_two,he]

variable {σ : M.P.Ω} {c : ℕ} (L : LevelTable w M R σ c)
  {ε : ℂ} (B : FrickeData w M R L ε)

theorem mixed_fricke_shift (j : ℕ) :
    M.P.ρ σ (frickeAt w M R B.a B.ne 0) (oldVector L.table j) =
      ε • M.P.ρ σ (torusAt w M R (B.a^(c+j))⁻¹ (inv_ne_zero (pow_ne_zero _ B.ne)))
        (oldVector L.table 0) := by
  rw [B.shifts j,← M.P.rep,← mixed_fricke_matrix w M R B.a B.ne c j,
    M.P.rep,B.eigen,map_smul]

end QuadraticTwists.Hilbert.Hecke
