import QuadraticTwists.MixedEntry

/-! # Expanding the product of local replacements in §12 -/
noncomputable section
namespace QuadraticTwists.MixedSeries
open Finset

def vol (S : Finset ℕ) (m : ↥S → Bool) : ℝ :=
  ∏ j : ↥S, if m j then (j.val:ℝ) else 1

def evolve (ψ : ℕ → ℝ) (S : Finset ℕ) (f : Plane) (x y : ℝ) :=
  ∑ m : ↥S → Bool, ∑ n : ↥S → Bool,
    (∏ j : ↥S, entry j.val (ψ j.val) (m j) (n j)) * f (x / vol S m) (y / vol S n)

theorem evolve_empty (ψ : ℕ → ℝ) (f : Plane) : evolve ψ ∅ f = f := by
  funext x y
  simp [evolve,vol]

/-- Split a divisor into the bit at the new prime and the older bits. -/
def splitBits {S : Finset ℕ} {p : ℕ} (ho : p ∉ S) :
    (↥(insert p S) → Bool) ≃ Bool × (↥S → Bool) where
  toFun m := (m ⟨p,mem_insert_self p S⟩, fun j => m ⟨j.val,mem_insert_of_mem j.property⟩)
  invFun t j := if h : j.val = p then t.1
    else t.2 ⟨j.val,(mem_insert.mp j.property).resolve_left h⟩
  left_inv m := by
    funext j
    dsimp only
    split
    · rename_i h
      exact congrArg m (Subtype.ext h.symm)
    · rfl
  right_inv t := by
    apply Prod.ext
    · exact dif_pos rfl
    · funext j
      exact dif_neg (ne_of_mem_of_not_mem j.property ho)

theorem split_sum {S : Finset ℕ} {p : ℕ} (ho : p ∉ S)
    (g : (↥(insert p S) → Bool) → ℝ) :
    ∑ m, g m = ∑ u : Bool, ∑ m : ↥S → Bool, g ((splitBits ho).symm (u,m)) := by
  rw [← (splitBits ho).symm.sum_comp g,Fintype.sum_prod_type]

theorem split_prod {S : Finset ℕ} {p : ℕ} (ho : p ∉ S)
    (g : ↥(insert p S) → ℝ) :
    ∏ j, g j = g ⟨p,mem_insert_self p S⟩ *
      ∏ j : ↥S, g ⟨j.val,mem_insert_of_mem j.property⟩ := by
  rw [← (subtypeInsertEquivOption ho).symm.prod_comp g,Fintype.prod_option]
  rfl

theorem split_here {S : Finset ℕ} {p : ℕ} (ho : p ∉ S) (u : Bool) (m : ↥S → Bool) :
    (splitBits ho).symm (u,m) ⟨p,mem_insert_self p S⟩ = u :=
  congrArg Prod.fst ((splitBits ho).apply_symm_apply (u,m))

theorem split_old {S : Finset ℕ} {p : ℕ} (ho : p ∉ S) (u : Bool) (m : ↥S → Bool)
    (j : ↥S) :
    (splitBits ho).symm (u,m) ⟨j.val,mem_insert_of_mem j.property⟩ = m j :=
  congrFun (congrArg Prod.snd ((splitBits ho).apply_symm_apply (u,m))) j

theorem evolve_insert (ψ : ℕ → ℝ) (S : Finset ℕ) {p : ℕ} (ho : p ∉ S) (f : Plane) :
    evolve ψ (insert p S) f = patch p (ψ p) (evolve ψ S f) := by
  funext x y
  calc
    _ = ∑ u : Bool, ∑ v : Bool, entry p (ψ p) u v *
        evolve ψ S f (x / (if u then (p:ℝ) else 1)) (y / (if v then (p:ℝ) else 1)) := by
      unfold evolve
      simp_rw [split_sum ho]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun n _ => ?_
      simp only [vol,split_prod ho,split_here,split_old,mul_assoc,div_div]
    _ = _ := by
      simp [Fintype.sum_bool,entry,patch]
      ring

end QuadraticTwists.MixedSeries
