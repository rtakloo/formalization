import Manin.RelativeMean
import Manin.TubeCondition

/-! Proposition 9.2, Step 4. On a fixed slice with a simple pole the
phase is constant on each residue ball, up to a common unit rotation.
Equal ball masses turn the bound for each level set into a bound on the
weights of an additive character average. -/

namespace Manin

open MeasureTheory Set

variable {Z B : Type*} [Fintype Z] [Fintype B] [DecidableEq B]

theorem relative_group_fibers {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (L : Z → B) (f : B → E) :
    (∑ z, (1 / (Fintype.card Z : ℝ)) • f (L z)) =
      ∑ b, (((Finset.univ.filter (fun z => L z = b)).card : ℝ) / Fintype.card Z) • f b := by
  rw [← Finset.sum_fiberwise' Finset.univ L (fun b => (1 / (Fintype.card Z : ℝ)) • f b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_one_div]

theorem relative_fibers_sum [Nonempty Z] (L : Z → B) :
    (∑ b, ((Finset.univ.filter (fun z => L z = b)).card : ℝ) / Fintype.card Z) = 1 := by
  have h := relative_group_fibers L (fun _ => (1 : ℝ))
  have hZ : (Fintype.card Z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [smul_eq_mul, mul_one] at h
  rw [← h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div, div_self hZ]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : Set X}
    {D : Z → Set X} {M : ℝ} {g : X → ℂ}
    (hT : T = ⋃ z, D z) (hd : Pairwise (fun i j => Disjoint (D i) (D j)))
    (hm : ∀ z, MeasurableSet (D z)) (hM : 0 < M) (he : ∀ z, μ.real (D z) = M)
    (hi : Integrable g (ProbabilityTheory.cond μ T))

include hT hd hm hM he hi

theorem relative_tube_integral (L : Z → B) (f : B → ℂ)
    (hg : ∀ z, ∀ x ∈ D z, g x = f (L z)) :
    (∫ x, g x ∂ProbabilityTheory.cond μ T) =
      ∑ b, (((Finset.univ.filter (fun z => L z = b)).card : ℝ) / Fintype.card Z) • f b := by
  have hrestr : (ProbabilityTheory.cond μ T).restrict T = ProbabilityTheory.cond μ T := by
    rw [ProbabilityTheory.cond, Measure.restrict_smul, Measure.restrict_restrict_of_subset
      (Subset.refl T)]
  rw [← relative_group_fibers L f]
  calc
    _ = ∫ x in T, g x ∂ProbabilityTheory.cond μ T := by rw [hrestr]
    _ = ∑ z, ∫ x in D z, g x ∂ProbabilityTheory.cond μ T := by
      simpa only [← hT] using integral_fintype_iUnion hm hd (fun _ => hi.integrableOn)
    _ = _ := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [setIntegral_congr_fun (g := fun _ => f (L z)) (hm z) (hg z),
        setIntegral_const, cond_real_tube_point hT hd hm hM he z]

theorem relative_weighted [Nonempty Z] {p N : ℕ} [Fact p.Prime] {C : ℝ} {u : ℂ}
    (L : Z → ZMod p) (ψ : AddChar (ZMod p) ℂ) (hψ : ψ ≠ 0)
    (hunit : ∀ b, ‖ψ b‖ = 1) (hu : ‖u‖ = 1)
    (hg : ∀ z, ∀ x ∈ D z, g x = u * ψ (L z))
    (hcap : ∀ b, ((Finset.univ.filter (fun z => L z = b)).card : ℝ) /
      Fintype.card Z ≤ C / p)
    (hC : 4 * C ≤ N) (hn : 0 < N) (hnp : N ≤ p) :
    ‖∫ x, g x ∂ProbabilityTheory.cond μ T‖ ≤ 1 - 1 / (8 * (N : ℝ) ^ 2) := by
  let w := fun b => ((Finset.univ.filter (fun z => L z = b)).card : ℝ) / Fintype.card Z
  have hw (b : ZMod p) : 0 ≤ w b := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have heq : (∫ x, g x ∂ProbabilityTheory.cond μ T) = u * ∑ b, w b • ψ b := by
    rw [relative_tube_integral hT hd hm hM he hi L (fun b => u * ψ b) hg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => (mul_smul_comm (w b) u (ψ b)).symm
  rw [heq, norm_mul, hu, one_mul]
  exact relative_mean_bound ψ hψ hunit w hw (relative_fibers_sum L) hcap hC hn hnp

end Manin
