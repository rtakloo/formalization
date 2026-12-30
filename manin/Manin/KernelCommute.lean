import Manin.KernelAlgebra
import Manin.RegularProduct
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-! §3, Lemma 3.3. Translation kernels commute by Fubini, so the order
of the factors in a finite regularized product is immaterial. -/

namespace Manin

open MeasureTheory Filter
open scoped BoundedContinuousFunction

variable {W : Type*} [NormedAddCommGroup W] [MeasurableSpace W] [BorelSpace W]

theorem commute_of_hasKernel [MeasurableAdd₂ W] {A B : ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))}
    (hA : HasKernel A) (hB : HasKernel B) : Commute A B := by
  obtain ⟨Y, mY, μ, hμ, u, χ, hu, _, hχ, hA⟩ := hA
  obtain ⟨Z, mZ, ν, hν, v, ψ, hv, _, hψ, hB⟩ := hB
  have hu' : Measurable (fun p : Y × Z => u p.1 + v p.2) :=
    (hu.comp measurable_fst).add (hv.comp measurable_snd)
  change A * B = B * A
  ext F t
  change A (B F) t = B (A F) t
  rw [hA (B F), hB (A F)]
  simp_rw [hB, hA, ← integral_const_mul]
  have hi : Integrable (Function.uncurry fun y z =>
      χ y * (ψ z * F (t - u y - v z))) (μ.prod ν) := by
    simpa only [Function.uncurry, mul_assoc, sub_add_eq_sub_sub] using
      integrable_shifted_box hu' (hχ.mul_prod hψ) F t
  rw [integral_integral_swap hi]
  refine integral_congr_ae (Eventually.of_forall fun z =>
    integral_congr_ae (Eventually.of_forall fun y => ?_))
  dsimp only
  rw [sub_right_comm, mul_left_comm]

theorem regularProduct_eq_list_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : ℕ → (E →L[ℂ] E)) (n : ℕ) :
    regularProduct A n = ((List.range n).map A).prod := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [regularProduct, ih, List.range_succ, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton]
    rfl

theorem regularProduct_perm [MeasurableAdd₂ W] {A B : ℕ → ((W →ᵇ ℂ) →L[ℂ] (W →ᵇ ℂ))} {n : ℕ}
    (hA : ∀ i < n, HasKernel (A i))
    (hp : ((List.range n).map A).Perm ((List.range n).map B)) :
    regularProduct A n = regularProduct B n := by
  rw [regularProduct_eq_list_prod, regularProduct_eq_list_prod]
  apply hp.prod_eq'
  rw [List.pairwise_map]
  exact List.nodup_range.pairwise_of_forall_ne fun i hi j hj _ =>
    commute_of_hasKernel (hA i (List.mem_range.mp hi)) (hA j (List.mem_range.mp hj))

end Manin
