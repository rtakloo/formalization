import Manin.IdealLimit
import Mathlib.GroupTheory.OrderOfElement

/-! §3, Lemma 3.3, Step 1. The finite-order case of the cancellation
in Lemma 8.1 follows from a common main term for the narrow ray classes.
The class counts and the factorization through the finite group are inputs. -/

namespace Manin

open Filter Topology

variable {P H : Type*} [Fintype H] [DecidableEq H]

/-- The residue ρ is for the full family of ideals prime to the excluded set. -/
def RayClassCount (W : ℝ → Finset P) (c : P → H) (ρ : ℝ) : Prop :=
  ∀ h, Tendsto (fun X : ℝ => (((W X).filter fun i => c i = h).card : ℝ) / X)
    atTop (𝓝 (ρ / Fintype.card H))

variable {W : ℝ → Finset P} {c : P → H} {ρ : ℝ}

/-- Sum the common asymptotic against any function on the finite classes. -/
theorem tendsto_ray_class_sum (hcount : RayClassCount W c ρ) (f : H → ℂ) :
    Tendsto (fun X : ℝ => (∑ i ∈ W X, f (c i)) / (X : ℂ)) atTop
      (𝓝 (((ρ / Fintype.card H : ℝ) : ℂ) * ∑ h, f h)) := by
  rw [Finset.mul_sum]
  have h := tendsto_finset_sum Finset.univ fun j _ =>
    (Filter.tendsto_ofReal_iff.mpr (hcount j)).mul_const (f j)
  refine h.congr' (Eventually.of_forall fun X => ?_)
  dsimp only
  rw [← Finset.sum_fiberwise' (W X) c f, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul, Complex.ofReal_div, Complex.ofReal_natCast,
    div_mul_eq_mul_div]

theorem tendsto_ray_class_trivial [Nonempty H] (hcount : RayClassCount W c ρ) :
    Tendsto (fun X : ℝ => (∑ _i ∈ W X, (1 : ℂ)) / (X : ℂ)) atTop (𝓝 (ρ : ℂ)) := by
  have h := tendsto_ray_class_sum hcount (fun _ => 1)
  have hn : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Complex.ofReal_div, Complex.ofReal_natCast, div_mul_cancel₀ _ hn] using h

theorem tendsto_ray_class_count [Nonempty H] (hcount : RayClassCount W c ρ) :
    Tendsto (fun X : ℝ => ((W X).card : ℝ) / X) atTop (𝓝 ρ) := by
  apply Filter.tendsto_ofReal_iff.mp
  simpa using tendsto_ray_class_trivial hcount

variable [CommGroup H] {χ : H →* ℂ}

omit [DecidableEq H] in
/-- Translation by an element detected by χ leaves the sum unchanged
and multiplies it by a scalar different from one. -/
theorem sum_ray_character_eq_zero (hχ : χ ≠ 1) : (∑ h, χ h) = 0 := by
  obtain ⟨g, hg⟩ : ∃ g, χ g ≠ 1 := by
    by_contra! h
    exact hχ (MonoidHom.ext h)
  have he : χ g * (∑ h, χ h) = ∑ h, χ h := by
    simp_rw [Finset.mul_sum, ← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft g) χ
  apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hg)
  rw [sub_mul, one_mul, he, sub_self]

theorem tendsto_ray_class_nontrivial (hcount : RayClassCount W c ρ) (hχ : χ ≠ 1) :
    Tendsto (fun X : ℝ => (∑ i ∈ W X, χ (c i)) / (X : ℂ)) atTop (𝓝 0) := by
  simpa only [sum_ray_character_eq_zero hχ, mul_zero] using tendsto_ray_class_sum hcount χ

omit [DecidableEq H] in
theorem norm_ray_character (χ : H →* ℂ) (j : H) : ‖χ j‖ = 1 := by
  refine Complex.norm_eq_one_of_pow_eq_one ?_ (Fintype.card_ne_zero (α := H))
  rw [← map_pow, pow_card_eq_one, map_one]

theorem tendsto_ray_character (hcount : RayClassCount W c ρ)
    (χ : H →* ℂ) [Decidable (χ = 1)] :
    Tendsto (fun X : ℝ => (∑ i ∈ W X, χ (c i)) / (X : ℂ))
      atTop (𝓝 (if χ = 1 then (ρ : ℂ) else 0)) := by
  by_cases hχ : χ = 1
  · rw [if_pos hχ, hχ]
    exact tendsto_ray_class_trivial hcount
  · rw [if_neg hχ]
    exact tendsto_ray_class_nontrivial hcount hχ

/-- Partial summation over the same norm windows gives the weighted interval limit. -/
theorem tendsto_ray_class_interval [DecidableEq P] {N : P → ℝ} {a b : ℝ}
    (hN : ∀ i, 1 ≤ N i) (hW : ∀ X i, i ∈ W X ↔ N i ≤ X)
    (hcount : RayClassCount W c ρ) (χ : H →* ℂ) [Decidable (χ = 1)] (hab : a ≤ b) :
    Tendsto (fun t : ℝ => ∑ i ∈ W (Real.exp (t+b)) \ W (Real.exp (t+a)), χ (c i) / (N i : ℂ))
      atTop (𝓝 ((if χ = 1 then (ρ : ℂ) else 0) * ((b-a : ℝ) : ℂ))) := by
  exact tendsto_ideal_interval (χ := fun i => χ (c i)) hN hW
    (tendsto_ray_character hcount χ) hab

/-- Finite-order form of the one-dimensional test limit in Lemma 3.3. -/
theorem tendsto_ray_class_series [DecidableEq P] {N : P → ℝ} {ψ : ℝ → ℂ}
    (hN : ∀ i, 1 ≤ N i) (hW : ∀ X i, i ∈ W X ↔ N i ≤ X)
    (hcount : RayClassCount W c ρ) (χ : H →* ℂ) [Decidable (χ = 1)]
    (hc : Continuous ψ) (hk : HasCompactSupport ψ) :
    (∀ t : ℝ, Summable fun i => χ (c i) / (N i : ℂ) * ψ (Real.log (N i) - t)) ∧
    Tendsto (fun t : ℝ => ∑' i, χ (c i) / (N i : ℂ) * ψ (Real.log (N i) - t))
      atTop (𝓝 ((if χ = 1 then (ρ : ℂ) else 0) * ∫ x, ψ x)) := by
  exact tendsto_ideal_series (χ := fun i => χ (c i)) hN hW (tendsto_ray_class_count hcount)
    (fun i => (norm_ray_character χ (c i)).le) (tendsto_ray_character hcount χ) hc hk

end Manin
