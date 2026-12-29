import HilbertNewvectorTable

/-! §23. At valuation i, Wᵢ has value one and Wⱼ vanishes if
j>i. This proves independence before using the fixed-space dimension
of Schmidt, Theorem 1.2.1(ii), to identify the oldspace. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {h : X} {c : ℕ} (T : NewvectorTable X h c)

theorem old_independent (n : ℕ) :
    LinearIndependent ℂ (fun j : Fin n => oldVector T j.val) := by
  obtain ⟨u⟩ := T.u
  have e : LinearIndependent ℂ (fun j : Fin n => T.W j.val) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have eq := congrArg (fun x => T.kir x i.val u) ha
      simp only [map_sum,map_smul,sum_apply,Pi.smul_apply,T.values,smul_eq_mul,
        map_zero,Pi.zero_apply] at eq
      rw [sum_eq_single i,sub_self,T.zero,mul_one] at eq
      · exact eq
      · intro j _ hj
        rcases lt_or_gt_of_ne hj with hji|hij
        · rw [ih j hji,zero_mul]
        rw [T.neg _ (by omega),mul_zero]
      · simp
  exact e.map' T.embed (LinearMap.ker_eq_bot.mpr T.embedding)

def oldSpace (r : ℕ) : Submodule ℂ X :=
  Submodule.span ℂ (Set.range (fun j : Fin (r+1-c) => oldVector T j.val))

theorem old_span (r : ℕ) (H : Submodule ℂ X) [FiniteDimensional ℂ H]
    (dim : Module.finrank ℂ H = r+1-c)
    (mem : ∀ j, c+j ≤ r → oldVector T j ∈ H) : oldSpace T r = H := by
  unfold oldSpace
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact mem j.val (by omega)
  rw [finrank_span_eq_card (old_independent T _),Fintype.card_fin,dim]

/-- Multiplication by the unit indicator in the smooth model. -/
structure UnitMask (U : X →ₗ[ℂ] X) where
  act : T.S →ₗ[ℂ] T.S
  lift : ∀ v, U (T.embed v) = T.embed (act v)
  mask : ∀ v n i, T.kir (act v) n i = if n = 0 then T.kir v n i else 0

variable {U : X →ₗ[ℂ] X} (D : UnitMask T U)
include D

theorem mask_shell : U h = h := by
  have e : D.act T.v = T.v := by
    apply T.inj
    funext n i
    rw [D.mask,T.shell]
    split <;> rfl
  rw [← T.hv,D.lift,e]

theorem mask_translate (j : ℕ) :
    U (oldVector T j) = if j = 0 then h else 0 := by
  unfold oldVector
  rw [D.lift]
  by_cases hj : j = 0
  · rw [if_pos hj]
    refine Eq.trans ?_ T.hv
    apply congrArg T.embed
    apply T.inj
    funext n i
    rw [D.mask,T.values,T.shell]
    split
    · subst j n
      simp [T.zero]
    rfl
  rw [if_neg hj,← map_zero T.embed]
  apply congrArg T.embed
  apply T.inj
  funext n i
  rw [D.mask,T.values,map_zero]
  split
  · subst n
    exact T.neg _ (by omega)
  rfl

theorem mask_span (r : ℕ) (x : X) (hx : x ∈ oldSpace T r) :
    U x ∈ Submodule.span ℂ {h} := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨j,rfl⟩
    rw [mask_translate T D]
    split
    · exact Submodule.subset_span (Set.mem_singleton h)
    exact Submodule.zero_mem _
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  intro s a _ ha
  rw [map_smul]
  exact Submodule.smul_mem _ _ ha

end QuadraticTwists.Hilbert.Hecke
