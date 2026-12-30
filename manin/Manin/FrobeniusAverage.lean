import Manin.RayClassCount

/-! §3, Lemma 3.2, Step 4. Cancellation in a Frobenius coset.
The geometry supplies a common estimate for the twists of the torsor.
The factors k and m count lifts of each point and geometric components. -/

namespace Manin

variable {H : Type*} [Fintype H] [CommGroup H] {χ : H →* ℂ} {θ M Q : ℂ}
    {N : H → ℂ} {δ D : ℝ} {k m : ℕ}

/-- The common main term cancels for every translate of a nontrivial character. -/
theorem norm_frobenius_sum_le (hχ : χ ≠ 1) (hθ : ‖θ‖ = 1)
    (hN : ∀ h, ‖N h - M‖ ≤ δ) :
    ‖∑ h, θ * χ h * N h‖ ≤ (Fintype.card H : ℝ) * δ := by
  have he : (∑ h, θ * χ h * (N h - M)) = ∑ h, θ * χ h * N h := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      sum_ray_character_eq_zero hχ, mul_zero, zero_mul, sub_zero]
  rw [← he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _h : H, δ := Finset.sum_le_sum fun h _ => by
      rw [norm_mul, norm_mul, hθ, norm_ray_character χ, one_mul, one_mul]
      exact hN h
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Divide by the number of lifts to recover the main term per coset value. -/
theorem frobenius_fiber_bound_of_lifts (hk : k = m * Fintype.card H) (hm : 0 < m)
    (hL : ∀ h, ‖(k : ℂ) * N h - (m : ℂ) * Q‖ ≤ D) :
    ∀ h, ‖N h - Q / (Fintype.card H : ℂ)‖ ≤ D / (k : ℝ) := by
  have hcard : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (hk.symm ▸ Nat.mul_pos hm Fintype.card_pos)
  have he : (k : ℂ) * (Q / (Fintype.card H : ℂ)) = (m : ℂ) * Q := by
    rw [hk, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ hcard]
  intro h
  rw [le_div_iff₀ hk', mul_comm, ← Complex.norm_natCast k, ← norm_mul, mul_sub, he]
  exact hL h

theorem norm_frobenius_sum_of_lifts (hχ : χ ≠ 1) (hθ : ‖θ‖ = 1)
    (hk : k = m * Fintype.card H) (hm : 0 < m)
    (hL : ∀ h, ‖(k : ℂ) * N h - (m : ℂ) * Q‖ ≤ D) :
    ‖∑ h, θ * χ h * N h‖ ≤ D / (m : ℝ) := by
  refine (norm_frobenius_sum_le hχ hθ (frobenius_fiber_bound_of_lifts hk hm hL)).trans_eq ?_
  rw [hk, Nat.cast_mul, ← div_div, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr
    (Fintype.card_ne_zero (α := H)))]

variable {P : Type*} [DecidableEq H]

theorem sum_frobenius_eq_fibers (T : Finset P) (c : P → H) (θ : ℂ) (χ : H →* ℂ) :
    (∑ x ∈ T, θ * χ (c x)) =
      ∑ h, θ * χ h * ((T.filter fun x => c x = h).card : ℂ) := by
  rw [← Finset.sum_fiberwise' T c (fun h => θ * χ h)]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem norm_frobenius_points_of_lifts (T : Finset P) (c : P → H)
    (hχ : χ ≠ 1) (hθ : ‖θ‖ = 1) (hk : k = m * Fintype.card H) (hm : 0 < m)
    (hL : ∀ h, ‖(k : ℂ) * ((T.filter fun x => c x = h).card : ℂ) - (m : ℂ) * Q‖ ≤ D) :
    ‖∑ x ∈ T, θ * χ (c x)‖ ≤ D / (m : ℝ) := by
  rw [sum_frobenius_eq_fibers]
  exact norm_frobenius_sum_of_lifts hχ hθ hk hm hL

end Manin
