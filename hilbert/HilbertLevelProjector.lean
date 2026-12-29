import HilbertOldspace
import HilbertOldLevel

/-! §23. The two unit masks around the level average give the exact
projection for r ≥ 2. We use only symmetry, the dimension from local
newform theory and fixedness of the old translates. The latter follows
from the conductor-level newvector by the matrix computation in
HilbertOldLevel. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField LinearMap
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {h : X} {c : ℕ} (T : NewvectorTable X h c) (U E : X →ₗ[ℂ] X)

structure UnitLevel (r : ℕ) where
  mask : UnitMask T U
  unit : ‖h‖ = 1
  us : IsSymmetric U
  es : IsSymmetric E
  space : range E = oldSpace T r
  fixed : ∀ j, c+j ≤ r → E (oldVector T j) = oldVector T j

def unitLevelOfDim {r : ℕ} (D : UnitMask T U) (hh : ‖h‖ = 1)
    (hu : IsSymmetric U) (he : IsSymmetric E)
    [FiniteDimensional ℂ (range E)] (dim : Module.finrank ℂ (range E) = r+1-c)
    (fix : ∀ j, c+j ≤ r → E (oldVector T j) = oldVector T j) :
    UnitLevel T U E r where
  mask := D
  unit := hh
  us := hu
  es := he
  space := (old_span T r (range E) dim (fun j hj => ⟨_,fix j hj⟩)).symm
  fixed := fix

variable {r : ℕ} (H : UnitLevel T U E r)
include H

theorem level_old_mem (x : X) : E x ∈ oldSpace T r := by
  rw [← H.space]
  exact mem_range_self E x

theorem level_empty (hc : r < c) (x : X) : E x = 0 := by
  have hi := level_old_mem T U E H x
  unfold oldSpace at hi
  have he : Set.range (fun j : Fin (r+1-c) => oldVector T j.val) = ∅ := by
    ext y
    refine ⟨?_,fun h => False.elim h⟩
    rintro ⟨j,_⟩
    have hj := j.isLt
    omega
  rw [he,Submodule.span_empty,Submodule.mem_bot] at hi
  exact hi

theorem mask_on_oldspace (x : X) (hx : x ∈ oldSpace T r) :
    U x = inner (𝕜:=ℂ) h x • h := by
  obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp (mask_span T H.mask r x hx)
  have e : inner (𝕜:=ℂ) h x = z := by
    calc
      _ = inner (𝕜:=ℂ) (U h) x := by rw [mask_shell T H.mask]
      _ = inner (𝕜:=ℂ) h (U x) := H.us _ _
      _ = z := by
        rw [← hz,inner_smul_right,inner_self_eq_norm_sq_to_K,H.unit]
        simp
  rw [e,hz]

theorem level_projector (hr : 2 ≤ r) (v : X) :
    U (E (U v)) = if c ≤ r then inner (𝕜:=ℂ) h v • h else 0 := by
  by_cases hc : c ≤ r
  · have hh := shell_fixed T E r hr hc H.fixed
    rw [if_pos hc,mask_on_oldspace T U E H _ (level_old_mem T U E H _),
      ← H.es h,hh,← H.us h,mask_shell T H.mask]
  rw [if_neg hc,level_empty T U E H (lt_of_not_ge hc),map_zero]

omit H
section Matrix
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
  {τ : fieldAt w → ℂ} {d : ℕ} (M : KirillovModel (F:=F) w τ d)
  {t : LocalTests F} (R : TestRealization w M t)
  (σ : M.P.Ω) (L : LevelTable w M R σ c)

theorem translate_fixed {r : ℕ} (A : M.P.X σ →ₗ[ℂ] M.P.X σ)
    (hf : ∀ v, (∀ m, levelRep w r m → M.P.ρ σ (realizedRep w M R m) v = v) → A v = v)
    (j : ℕ) (hj : c+j ≤ r) : A (oldVector L.table j) = oldVector L.table j := by
  apply hf
  obtain ⟨a,ha,hn,he⟩ := L.translate j
  rw [he]
  exact oldvector_level w M R σ hj a ha hn _ L.fixed

theorem exact_cutoff (r : ℕ) (hr : 2 ≤ r) (A B : M.P.X σ →ₗ[ℂ] M.P.X σ)
    (D : UnitMask L.table A) (hu : IsSymmetric A) (he : IsSymmetric B)
    [FiniteDimensional ℂ (range B)] (dim : Module.finrank ℂ (range B) = r+1-c)
    (hf : ∀ v, (∀ m, levelRep w r m → M.P.ρ σ (realizedRep w M R m) v = v) → B v = v)
    (v : M.P.X σ) :
    A (B (A v)) = if c ≤ r then inner (𝕜:=ℂ) (M.P.h σ) v • M.P.h σ else 0 :=
  level_projector L.table A B
    (unitLevelOfDim L.table A B D (M.P.unit σ) hu he dim (translate_fixed w M R σ L B hf)) hr v

end Matrix
end QuadraticTwists.Hilbert.Hecke
