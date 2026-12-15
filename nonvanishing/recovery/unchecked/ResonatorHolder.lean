import QuadraticTwists.ResonatorCubic
import QuadraticTwists.Resonance

/-! # Resonance with the original unnormalized Petersson weights -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Large
open Real Filter Topology Finset Sieve TraceError Resonance

/-- Normalize by the actual Petersson mass only inside Hölder. -/
theorem count8 {F : Population} (hw : ∀ i, 0 < weight F i)
    {x y : Fin F.d → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (r : Fin F.d → ℝ) {u v b W : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ b)
    (hW : ∀ i, weight F i ≤ W)
    (h : b ≤ mean F (fun i => x i*y i*r i^2) - u*mean F (fun i => y i*r i^2)
      -v*mean F (fun i => x i*r i^2)) :
    b^12 ≤ (mean F (fun i => x i^3) * mean F (fun i => y i^3))^4 *
      (((Law.hits x y u v).card:ℝ) * W * mean F (fun i => r i^8)^3) := by
  let m := Transfer.total F 1
  let μ := Transfer.tilted F 1 hw
  have hm : 0 < m := by
    unfold m Transfer.total
    simp_rw [Transfer.raw_one]
    exact sum_pos (fun i _ => hw i) ⟨⟨0,F.positive⟩,mem_univ _⟩
  have he (i) : m * μ.w i = weight F i := (Transfer.scaled F 1 hw i).trans (Transfer.raw_one F i)
  have hμ (g : Fin F.d → ℝ) : μ.avg g = mean F g / m := by
    rw [eq_div_iff hm.ne',mul_comm,Law.avg,mul_sum]
    exact sum_congr rfl fun i _ => by rw [← mul_assoc,he]
  have hup (i) : μ.w i ≤ W/m := by rw [le_div_iff₀ hm,mul_comm,he]; exact hW i
  have hs : b/m ≤ μ.avg (fun i => x i*y i*r i^2) - u*μ.avg (fun i => y i*r i^2)
      -v*μ.avg (fun i => x i*r i^2) := by
    rw [hμ,hμ,hμ,← mul_div_assoc,← mul_div_assoc,← sub_div,← sub_div]
    exact div_le_div_of_nonneg_right h hm.le
  have hl := μ.count_resonance r hx hy hu hv (div_nonneg hb hm.le) hup hs
  rw [hμ,hμ,hμ] at hl
  field_simp at hl
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hl
  apply le_of_mul_le_mul_right _ (pow_pos hm 12)
  linarith only [hl]

set_option maxHeartbeats 400000 in
theorem exponential_count {F : Population} (hp : ∀ i, 0 < weight F i) {K ε H : ℝ} (hK : 0 < K) (hH : 0 ≤ H)
    {x y : Fin F.d → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (r : Fin F.d → ℝ) (hw : ∀ i, weight F i ≤ K^(ε/24) / K)
    (h₁ : mean F (fun i => x i^3) ≤ K^(ε/24))
    (h₂ : mean F (fun i => y i^3) ≤ K^(ε/24))
    (h₈ : mean F (fun i => r i^8) ≤ K^(ε/24))
    (hxy : 1 / K^(ε/24) ≤ mean F (fun i => x i*y i*r i^2)
      - H * mean F (fun i => y i*r i^2) - H * mean F (fun i => x i*r i^2)) :
    K^(1-ε) ≤ ((Law.hits x y H H).card : ℝ) := by
  let U := K^(ε/24)
  have hU : 0 < U := Real.rpow_pos_of_pos hK _
  let C : ℝ := (Law.hits x y H H).card
  have hc : 0 ≤ C := Nat.cast_nonneg _
  have e : K^ε = U^24 := by
    unfold U
    rw [← Real.rpow_mul_natCast hK.le]
    push_cast
    ring_nf
  have a : 0 ≤ mean F (fun i => x i^3) :=
    sum_nonneg fun i _ => mul_nonneg (hp i).le (pow_nonneg (hx i) _)
  have b : 0 ≤ mean F (fun i => y i^3) :=
    sum_nonneg fun i _ => mul_nonneg (hp i).le (pow_nonneg (hy i) _)
  have d : 0 ≤ mean F (fun i => r i^8) :=
    sum_nonneg fun i _ => mul_nonneg (hp i).le (by positivity)
  have hprod := pow_le_pow_left₀ (mul_nonneg a b) (mul_le_mul h₁ h₂ b hU.le) 4
  have up : (1/U)^12 ≤ (U*U)^4 * (C * (U/K) * U^3) := by
    apply (count8 hp hx hy r hH hH (by positivity) hw hxy).trans
    exact mul_le_mul hprod
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d h₈ 3) (by positivity))
      (by positivity) (by positivity)
  rw [Real.rpow_sub hK, Real.rpow_one, e]
  change K / U^24 ≤ C
  field_simp at up ⊢
  rw [div_le_div_iff₀ (by positivity) hK] at up
  rw [div_le_iff₀ (by positivity)]
  linarith only [up]

end QuadraticTwists.Arithmetic.Large
