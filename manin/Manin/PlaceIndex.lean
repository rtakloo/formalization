import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma

/-! §3. A finite family of coordinate primes at each place, grouped
by place while retaining their coordinate labels. -/

namespace Manin

variable {I : Type*} [Fintype I] (B : I → ℕ → Type*) [∀ j v, Fintype (B j v)]

noncomputable def placeCount (v : ℕ) : ℕ := Fintype.card (Σ j, B j v)

noncomputable def placeIndex : (Σ j, Σ v, B j v) ≃ (Σ v : ℕ, Fin (placeCount B v)) :=
  let swap : (Σ j, Σ v, B j v) ≃ (Σ v, Σ j, B j v) :=
    ⟨fun p => ⟨p.2.1,p.1,p.2.2⟩,fun p => ⟨p.2.1,p.1,p.2.2⟩,fun _ => rfl,fun _ => rfl⟩
  swap.trans (Equiv.sigmaCongrRight fun v => Fintype.equivFin (Σ j, B j v))

theorem placeCount_le {D : I → ℕ} (hd : ∀ j v, Fintype.card (B j v) ≤ D j) (v : ℕ) :
    placeCount B v ≤ ∑ j, D j := by
  rw [placeCount,Fintype.card_sigma]
  exact Finset.sum_le_sum fun j _ => hd j v

variable {B} {M : Type*} [Zero M]

/-- Extend each finite list by zero beyond the valid indices. -/
noncomputable def atPlace (f : ∀ j v, B j v → M) (v i : ℕ) : M :=
  if h : i < placeCount B v then
    let p := (Fintype.equivFin (Σ j, B j v)).symm ⟨i,h⟩
    f p.1 v p.2
  else 0

theorem atPlace_apply (f : ∀ j v, B j v → M) (v : ℕ) (p : Σ j, B j v) :
    atPlace f v (Fintype.equivFin (Σ j, B j v) p) = f p.1 v p.2 := by
  let i := Fintype.equivFin (Σ j, B j v) p
  have hi : (Fintype.equivFin (Σ j, B j v) p).val < placeCount B v := i.isLt
  rw [atPlace,dif_pos hi]
  exact congrArg (fun x : Σ j, B j v => f x.1 v x.2)
    ((Fintype.equivFin (Σ j, B j v)).symm_apply_apply p)

theorem atPlace_index (f : ∀ j v, B j v → M) (p : Σ j, Σ v, B j v) :
    atPlace f (placeIndex B p).1 (placeIndex B p).2 = f p.1 p.2.1 p.2.2 :=
  atPlace_apply f p.2.1 ⟨p.1,p.2.2⟩

theorem atPlace_forall (v : ℕ) {P : ℕ → Prop}
    (h : ∀ j (x : B j v), P (Fintype.equivFin (Σ j, B j v) ⟨j,x⟩)) :
    ∀ i < placeCount B v, P i := by
  intro i hi
  obtain ⟨⟨j,x⟩,hx⟩ := (Fintype.equivFin (Σ j, B j v)).surjective ⟨i,hi⟩
  simpa only [hx] using h j x

theorem prod_atPlace {R : Type*} [CommMonoid R] (v : ℕ) (f : ℕ → R) :
    (∏ i ∈ Finset.range (placeCount B v), f i) =
      ∏ j, ∏ x : B j v, f (Fintype.equivFin (Σ j, B j v) ⟨j,x⟩) := by
  rw [← Fin.prod_univ_eq_prod_range]
  exact ((Fintype.equivFin (Σ j, B j v)).prod_comp (fun i => f i)).symm.trans
    (Fintype.prod_sigma _)

theorem sum_atPlace {R : Type*} [AddCommMonoid R] (v : ℕ) (f : ℕ → R) :
    (∑ i ∈ Finset.range (placeCount B v), f i) =
      ∑ j, ∑ x : B j v, f (Fintype.equivFin (Σ j, B j v) ⟨j,x⟩) := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact ((Fintype.equivFin (Σ j, B j v)).sum_comp (fun i => f i)).symm.trans
    (Fintype.sum_sigma _)

end Manin
