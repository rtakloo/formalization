import HilbertLevelProjector

/-! §23. The level-one correction follows directly from the Fricke
action on translates. Write J = ε σ(w₂), V = σ(w₁). Then J h₀ is
orthogonal to every oldvector of level one. Subtracting a multiple
of J h₀ gives the projection of h₀ without dividing by a Gram
determinant. The signs and newvector data are those of Schmidt,
§2.4 and Theorem 3.2.2. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke

def levelDensity (q : ℝ) : ℂ := 1 - ((q:ℂ)⁻¹)^2

theorem level_density_ne {q : ℝ} (hq : 1 < q) : levelDensity q ≠ 0 := by
  have h : 0 < 1 - (q⁻¹)^2 := by
    have h1 := inv_lt_one_of_one_lt₀ hq
    nlinarith [inv_pos.mpr (zero_lt_one.trans hq)]
  unfold levelDensity
  exact_mod_cast h.ne'

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {h : X} {c : ℕ} (T : NewvectorTable X h c)

structure LevelFricke (J V : X →ₗ[ℂ] X) (x ε : ℂ) : Prop where
  unitary : ∀ v u, inner (𝕜:=ℂ) (J v) (J u) = inner (𝕜:=ℂ) v u
  flip : ∀ i j, c+i+j = 2 → J (oldVector T i) = oldVector T j
  satake : c = 0 → T.b = (1+(T.q:ℂ)⁻¹) * x
  special : c = 1 → T.b^2 = ((T.q:ℂ)⁻¹)^2
  swap : c = 0 → V (oldVector T 0) = oldVector T 1 ∧ V (oldVector T 1) = oldVector T 0
  eigen : c = 1 → V (oldVector T 0) = ε • oldVector T 0

variable (U E : X →ₗ[ℂ] X) (H : UnitLevel T U E 1)
  {J V : X →ₗ[ℂ] X} {x ε : ℂ} (F : LevelFricke T J V x ε)

include H F in
theorem flipped_orthogonal (v : X) (hv : v ∈ oldSpace T 1) :
    inner (𝕜:=ℂ) v (J h) = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨i,rfl⟩
    have hi := i.isLt
    let j := 2-c-i.val
    have hj : c+j+i.val = 2 := by unfold j; omega
    have hp : j ≠ 0 := by unfold j; omega
    dsimp only
    rw [← F.flip _ _ hj,F.unitary]
    calc
      _ = inner (𝕜:=ℂ) (oldVector T j) (U h) := by rw [mask_shell T H.mask]
      _ = inner (𝕜:=ℂ) (U (oldVector T j)) h := (H.us _ _).symm
      _ = 0 := by rw [mask_translate T H.mask,if_neg hp,inner_zero_left]
  · exact inner_zero_left _
  · intro v u _ _ hv hu
    rw [inner_add_left,hv,hu,add_zero]
  intro a v _ hv
  rw [inner_smul_left,hv,mul_zero]

include H F in
theorem level_one_flipped : E (J h) = 0 := by
  apply ext_inner_left ℂ
  intro v
  rw [← H.es,inner_zero_right]
  exact flipped_orthogonal T U E H F _ (level_old_mem T U E H v)

include F in
theorem spherical_correction (hc : c = 0) :
    h - (T.q:ℂ)⁻¹ • J h = levelDensity T.q • (oldVector T 0 - x • oldVector T 1) := by
  have he := shell_expansion T
  rw [oldFirst,oldSecond,if_pos (by omega),if_pos hc,F.satake hc] at he
  refine (congrArg (fun y => y - (T.q:ℂ)⁻¹ • J y) he).trans ?_
  rw [map_add,map_sub,map_smul,map_smul,F.flip 0 2 (by omega),F.flip 1 1 (by omega),
    F.flip 2 0 (by omega),levelDensity]
  module

include F in
theorem special_correction (hc : c = 1) :
    h + T.b • J h = levelDensity T.q • oldVector T 0 := by
  have he : h = oldVector T 0 - T.b • oldVector T 1 := by
    simpa [oldFirst,oldSecond,hc] using shell_expansion T
  refine (congrArg (fun y => y + T.b • J y) he).trans ?_
  rw [map_sub,map_smul,F.flip 0 1 (by omega),F.flip 1 0 (by omega),
    levelDensity,← F.special hc]
  module

include H F in
theorem level_one_spherical (hc : c = 0) :
    E h = levelDensity T.q • (oldVector T 0 - x • oldVector T 1) := by
  have he := congrArg E (spherical_correction T F hc)
  rw [map_sub,map_smul,level_one_flipped T U E H F,smul_zero,sub_zero,map_smul,
    map_sub,map_smul,H.fixed 0 (by omega),H.fixed 1 (by omega)] at he
  exact he

include H F in
theorem level_one_special (hc : c = 1) :
    E h = levelDensity T.q • oldVector T 0 := by
  have he := congrArg E (special_correction T F hc)
  rw [map_add,map_smul,level_one_flipped T U E H F,smul_zero,add_zero,map_smul,
    H.fixed 0 (by omega)] at he
  exact he

end QuadraticTwists.Hilbert.Hecke
