import Manin.TorusTrace
import Manin.TorusSection

/-! §8.1. The one-parameter subgroup of each invariant integral
cocharacter lies in the image of the logarithmic section. The
evaluation homomorphism is needed only on invariant cocharacters. -/

namespace Manin
open Multiplicative

variable (Γ M : Type*) [Group Γ] [AddCommGroup M] [DistribMulAction Γ M]

noncomputable def torusInvariantDual : AddSubgroup (M →+ ℤ) where
  carrier := {w | ∀ (g : Γ) (m : M), w (g • m) = w m}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {w z} hw hz g m => by
    change w (g • m) + z (g • m) = w m + z m
    rw [hw g m, hz g m]
  neg_mem' := fun {w} hw g m => by
    change -w (g • m) = -w m
    rw [hw g m]

variable {M} [Fintype Γ] {J : Type*} (b : Basis J ℤ ↥(torusFixed Γ M))

noncomputable def torusTraceDual (i : J) : ↥(torusInvariantDual Γ M) :=
  ⟨torusTracePair Γ b i, torus_trace_pair_invariant Γ b i⟩

variable [Fintype J]

theorem torus_trace_expansion (w : M →+ ℤ) (hw : ∀ (g : Γ) (m : M), w (g • m) = w m) :
    Fintype.card Γ • w = ∑ i, w (b i).val • torusTracePair Γ b i := by
  apply AddMonoidHom.ext
  intro m
  let f : ↥(torusFixed Γ M) →+ ℤ := w.comp (torusFixed Γ M).subtype
  have ht : f (torusTrace Γ M m) = Fintype.card Γ • w m := by
    change w (∑ g : Γ, g • m) = _
    simp only [map_sum, hw, Finset.sum_const, Finset.card_univ]
  let ev : (M →+ ℤ) →+ ℤ := AddMonoidHom.eval m
  change ev (Fintype.card Γ • w) = ev (∑ i, w (b i).val • torusTracePair Γ b i)
  rw [map_nsmul, map_sum]
  change Fintype.card Γ • w m = _
  rw [← ht, ← b.sum_repr (torusTrace Γ M m), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, map_zsmul]
  change (torusTracePair Γ b i m) • w (b i).val = w (b i).val • (torusTracePair Γ b i m)
  rw [zsmul_eq_mul, zsmul_eq_mul, Int.cast_id, Int.cast_id, mul_comm]

theorem torus_trace_dual_expansion (w : ↥(torusInvariantDual Γ M)) :
    Fintype.card Γ • w = ∑ i, w.val (b i).val • torusTraceDual Γ b i := by
  apply (torusInvariantDual Γ M).subtype_injective
  rw [map_nsmul, map_sum]
  simp only [map_zsmul]
  exact torus_trace_expansion Γ b w.val w.property

variable {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    (E : Multiplicative ↥(torusInvariantDual Γ M) →* (Multiplicative ℝ →ₜ* A))
    (c : J → Multiplicative ℝ →ₜ* A)
    (hc : ∀ i, c i = E (ofAdd (torusTraceDual Γ b i)))

include hc in
theorem torus_diagonal_value (w : M →+ ℤ) (hw : ∀ (g : Γ) (m : M), w (g • m) = w m)
    (t : ℝ) :
    E (ofAdd (⟨w,hw⟩ : ↥(torusInvariantDual Γ M))) (ofAdd t) = torusSection (torusTraceScale Γ J) c
      (ofAdd (fun i => (w (b i).val : ℝ) * t)) := by
  let W : ↥(torusInvariantDual Γ M) := ⟨w,hw⟩
  let r := t / (Fintype.card Γ : ℝ)
  have hn : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hr : Fintype.card Γ • r = t := by
    rw [nsmul_eq_mul, mul_comm]
    exact div_mul_cancel₀ _ hn
  let H : Multiplicative ↥(torusInvariantDual Γ M) →* A :=
    { toFun := fun z => E z (ofAdd r)
      map_one' := congrArg (fun f : Multiplicative ℝ →ₜ* A => f (ofAdd r)) (map_one E)
      map_mul' := fun x y =>
        congrArg (fun f : Multiplicative ℝ →ₜ* A => f (ofAdd r)) (map_mul E x y) }
  calc
    _ = H (ofAdd W) ^ Fintype.card Γ := by
      change E (ofAdd W) (ofAdd t) = E (ofAdd W) (ofAdd r) ^ Fintype.card Γ
      rw [← map_pow, ← ofAdd_nsmul, hr]
    _ = ∏ i, H (ofAdd (W.val (b i).val • torusTraceDual Γ b i)) := by
      rw [← map_pow, ← ofAdd_nsmul, torus_trace_dual_expansion Γ b W, ofAdd_sum, map_prod]
    _ = _ := by
      rw [torusSection_apply, toAdd_ofAdd]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [ofAdd_zsmul, map_zpow, torus_trace_scale_apply, hc i]
      change E (ofAdd (torusTraceDual Γ b i)) (ofAdd r) ^ w (b i).val =
        E (ofAdd (torusTraceDual Γ b i)) (ofAdd ((w (b i).val : ℝ) * t / (Fintype.card Γ : ℝ)))
      rw [← map_zpow, ← ofAdd_zsmul, zsmul_eq_mul, mul_div_assoc]

include hc in
theorem torus_diagonal_mem_range (w : M →+ ℤ) (hw : ∀ (g : Γ) (m : M), w (g • m) = w m)
    (t : ℝ) :
    E (ofAdd (⟨w,hw⟩ : ↥(torusInvariantDual Γ M))) (ofAdd t) ∈ Set.range (torusSection (torusTraceScale Γ J) c) :=
  ⟨_, (torus_diagonal_value Γ b E c hc w hw t).symm⟩

include hc in
theorem torus_diagonal_character {B : Type*} [One B] (χ : A → B)
    (hχ : ∀ u, χ (torusSection (torusTraceScale Γ J) c u) = 1)
    (w : M →+ ℤ) (hw : ∀ (g : Γ) (m : M), w (g • m) = w m) (t : ℝ) :
    χ (E (ofAdd (⟨w,hw⟩ : ↥(torusInvariantDual Γ M))) (ofAdd t)) = 1 := by
  rw [torus_diagonal_value Γ b E c hc w hw t, hχ]

end Manin
