import Manin.TorusSplit
import Manin.TorusDegree
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Topology.Algebra.Module.LinearMap

/-! §7. The archimedean cocharacter section on the torus quotient.
The integer matrix records evaluation on rational characters. Its real
right inverse gives the coefficients of the cocharacter combination. -/

namespace Manin

open NumberField Multiplicative

variable {I J A : Type*} [Fintype I] [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A]

/-- Combine the one-parameter homomorphisms using the real coordinates
selected by the right inverse of the pairing. -/
noncomputable def torusSection (R : (J → ℝ) →L[ℝ] (I → ℝ)) (c : I → Multiplicative ℝ →ₜ* A) :
    Multiplicative (J → ℝ) →ₜ* A where
  toFun u := ∏ i, c i (ofAdd (R u.toAdd i))
  map_one' := by
    simp only [toAdd_one, map_zero, Pi.zero_apply, ofAdd_zero, map_one, Finset.prod_const_one]
  map_mul' u v := by
    simp only [toAdd_mul, map_add, Pi.add_apply, ofAdd_add, map_mul, Finset.prod_mul_distrib]
  continuous_toFun := by
    refine continuous_finset_prod Finset.univ fun i _ => ?_
    exact (map_continuous (c i)).comp (continuous_ofAdd.comp
      ((continuous_apply i).comp (R.continuous.comp continuous_toAdd)))

theorem torusSection_apply (R : (J → ℝ) →L[ℝ] (I → ℝ)) (c : I → Multiplicative ℝ →ₜ* A)
    (u : Multiplicative (J → ℝ)) :
    torusSection R c u = ∏ i, c i (ofAdd (R u.toAdd i)) := rfl

variable (F : Type*) [Field F] [NumberField F] (ℓ : A →ₜ* Multiplicative (J → ℝ))
    (k : I → J → ℤ) (R : (J → ℝ) →L[ℝ] (I → ℝ)) (c : I → Multiplicative ℝ →ₜ* A)
    (hR : ∀ (u : J → ℝ) (j : J), ∑ i, R u i * (k i j : ℝ) = u j)
    (hpair : ∀ (i : I) (j : J) (t : ℝ), (ℓ (c i (ofAdd t))).toAdd j =
      -Real.log (∏ v : InfinitePlace F,
        |Real.exp (-t / (Module.finrank ℚ F : ℝ)) ^ (k i j)| ^ v.mult))

include hpair in
omit [IsTopologicalGroup A] in
/-- The negative logarithm on the cocharacter combination is precisely
the pairing against each rational character, with the local degrees included. -/
theorem torus_log_cocharacters (t : I → ℝ) (j : J) :
    (ℓ (∏ i, c i (ofAdd (t i)))).toAdd j = ∑ i, t i * (k i j : ℝ) := by
  rw [map_prod, toAdd_prod, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (hpair i j (t i)).trans (torus_degree_log F (t i) (k i j))

include hR hpair in
theorem torusSection_log (u : Multiplicative (J → ℝ)) :
    ℓ (torusSection R c u) = u := by
  apply toAdd.injective
  funext j
  rw [torusSection_apply, torus_log_cocharacters F ℓ k c hpair, hR]

/-- The resulting continuous product coordinates on the torus quotient. -/
noncomputable def torusSectionSplit :
    A ≃ₜ* ℓ.toMonoidHom.ker × Multiplicative (J → ℝ) :=
  torusSplit ℓ (torusSection R c) (torusSection_log F ℓ k R c hR hpair)

end Manin
