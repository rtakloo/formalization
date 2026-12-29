import HilbertLevelOne

/-! §23. Recover the printed Gram identities by pairing the level-one
projection with each fixed translate. Lean uses the second slot for the
linear argument. The two off-diagonal entries agree by Fricke symmetry. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {h : X} {c : ℕ} (T : NewvectorTable X h c) (U E : X →ₗ[ℂ] X)
  (H : UnitLevel T U E 1)
local notation "W" => oldVector T
local notation "ip" => inner (𝕜:=ℂ)
include H

theorem fixed_pairing (j : ℕ) (hj : c+j ≤ 1) :
    ip (W j) (E h) = if j = 0 then 1 else 0 := by
  rw [← H.es, H.fixed j hj]
  have e := H.us (W j) h
  rw [mask_shell T H.mask] at e
  rw [← e, mask_translate T H.mask]
  split
  · rw [inner_self_eq_norm_sq_to_K,H.unit]
    simp
  simp

theorem special_gram (hc : c = 1) {D : ℂ} (hp : E h = D • W 0) :
    ip (W 0) (W 0) = D⁻¹ := by
  have e := fixed_pairing T U E H 0 (by omega)
  rw [hp,inner_smul_right,if_pos rfl] at e
  exact (inv_eq_of_mul_eq_one_right e).symm

theorem spherical_gram (hc : c = 0) {D x : ℂ}
    (hp : E h = D • (W 0 - x • W 1))
    (hs : ∀ i j : ℕ, i ≤ 1 → j ≤ 1 →
      ip (W (1-i)) (W (1-j)) = ip (W i) (W j)) :
    ip (W 1) (W 1) = ip (W 0) (W 0) ∧
    ip (W 0) (W 1) = x * ip (W 0) (W 0) ∧
    ip (W 1) (W 0) = x * ip (W 0) (W 0) ∧
    (ip (W 0) (W 0))⁻¹ = D * (1-x^2) := by
  have a := fixed_pairing T U E H 0 (by omega)
  have b := fixed_pairing T U E H 1 (by omega)
  have n : ip (W 1) (W 1) = ip (W 0) (W 0) := hs 0 0 (by decide) (by decide)
  have m : ip (W 1) (W 0) = ip (W 0) (W 1) := hs 0 1 (by decide) (by decide)
  rw [hp,inner_smul_right,inner_sub_right,inner_smul_right,if_pos rfl] at a
  rw [hp,inner_smul_right,inner_sub_right,inner_smul_right,n,m,if_neg one_ne_zero] at b
  have e := sub_eq_zero.mp ((mul_eq_zero.mp b).resolve_left (left_ne_zero_of_mul_eq_one a))
  refine ⟨n,e,m.trans e,inv_eq_of_mul_eq_one_right ?_⟩
  rw [e] at a
  linear_combination a

variable {J V : X →ₗ[ℂ] X} {x ε : ℂ} (F : LevelFricke T J V x ε)
include F in
theorem level_one_gram (hu : ∀ v u, ip (V v) (V u) = ip v u) :
    (c = 0 →
      ip (W 1) (W 1) = ip (W 0) (W 0) ∧
      ip (W 0) (W 1) = x * ip (W 0) (W 0) ∧
      ip (W 1) (W 0) = x * ip (W 0) (W 0) ∧
      (ip (W 0) (W 0))⁻¹ = levelDensity T.q * (1-x^2)) ∧
    (c = 1 → ip (W 0) (W 0) = (levelDensity T.q)⁻¹) := by
  constructor
  · intro hc
    apply spherical_gram T U E H hc (level_one_spherical T U E H F hc)
    intro i j hi hj
    have flip (k : ℕ) (hk : k ≤ 1) : V (W k) = W (1-k) := by
      interval_cases k
      · exact (F.swap hc).1
      · exact (F.swap hc).2
    rw [← flip i hi,← flip j hj,hu]
  · intro hc
    exact special_gram T U E H hc (level_one_special T U E H F hc)

end QuadraticTwists.Hilbert.Hecke
