import HilbertLevelOne

/-! §23. Both level-one operators. Symmetry transfers U from a
general vector to a level-one vector under the pairing. Hence E U
is rank at most one, even before applying the signed companion.
This avoids a separate self-adjointness input for V. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke

def frickeScalar (c : ℕ) (x ε : ℂ) := if c = 0 then -x else if c = 1 then ε else 0

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {h : X} {c : ℕ} (T : NewvectorTable X h c)
  (U E : X →ₗ[ℂ] X) (H : UnitLevel T U E 1)
  {J V : X →ₗ[ℂ] X} {x ε : ℂ} (F : LevelFricke T J V x ε)

include H

theorem level_unit_image (v : X) :
    E (U v) = inner (𝕜:=ℂ) h v • E h := by
  apply ext_inner_left ℂ
  intro u
  rw [← H.es,← H.us,mask_on_oldspace T U E H _ (level_old_mem T U E H _),
    inner_smul_left,inner_conj_symm,inner_smul_right,← H.es,mul_comm]

include F in
theorem level_one_lines (hc : c ≤ 1) :
    U (E h) = levelDensity T.q • h ∧
      U (V (E h)) = levelDensity T.q • (frickeScalar c x ε • h) := by
  by_cases h0 : c = 0
  · obtain ⟨e0,e1⟩ := F.swap h0
    rw [level_one_spherical T U E H F h0]
    simp only [map_smul,map_sub,e0,e1,mask_translate T H.mask,frickeScalar,h0]
    simp
  have h1 : c = 1 := by omega
  rw [level_one_special T U E H F h1]
  simp only [map_smul,F.eigen h1,mask_translate T H.mask,frickeScalar,h1]
  simp

include F in
theorem level_one_actions (hq : 1 < T.q) (v : X) :
    (levelDensity T.q)⁻¹ • U (E (U v)) =
      (if c ≤ 1 then inner (𝕜:=ℂ) h v • h else 0) ∧
    (levelDensity T.q)⁻¹ • U (V (E (U v))) =
      frickeScalar c x ε • (inner (𝕜:=ℂ) h v • h) := by
  by_cases hc : c ≤ 1
  · obtain ⟨e0,e1⟩ := level_one_lines T U E H F hc
    have hd := level_density_ne hq
    rw [if_pos hc,level_unit_image T U E H v]
    simp only [map_smul,e0,e1]
    constructor
    · rw [smul_comm (levelDensity T.q)⁻¹,inv_smul_smul₀ hd]
    rw [smul_comm (levelDensity T.q)⁻¹,inv_smul_smul₀ hd,smul_comm]
  simp [level_empty T U E H (lt_of_not_ge hc),hc,frickeScalar,
    show c ≠ 0 by omega,show c ≠ 1 by omega]

end QuadraticTwists.Hilbert.Hecke
