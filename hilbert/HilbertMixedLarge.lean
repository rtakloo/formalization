import HilbertMixedShell

/-! §25. Large scalar valuations force a translated ball and a short range. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)

theorem mixed_large_ball (b t : K) (ht : t ≠ 0) (r j e : ℕ)
    (he : ‖t‖ = q^(-(e:ℝ))) (hj : j ≤ e+r) :
    ‖b*t+1‖ ≤ q^((r:ℝ)-j) ↔
      b ∈ Metric.closedBall (-t⁻¹) (q^(e+r-j)) := by
  have hp : 0 < q := by
    exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  rw [Metric.mem_closedBall,dist_eq_norm,sub_neg_eq_add,
    show b*t+1 = (b+t⁻¹)*t by rw [add_mul,inv_mul_cancel₀ ht],
    norm_mul,he,Real.rpow_neg hp.le,← div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos hp _),
    ← Real.rpow_add hp,← Real.rpow_natCast, Nat.cast_sub hj, Nat.cast_add]
  ring_nf

theorem mixed_large_range (b t : K) (r j : ℕ) (hj : r < j)
    (ht : ‖t‖ ≤ q^((r:ℝ)-j)) (hb : ‖b‖ ≤ q^j) (hu : ‖b*t+1‖ ≤ q^((r:ℝ)-j)) :
    ∃ e : ℕ, ‖t‖ = q^(-(e:ℝ)) ∧ e ≤ j ∧ j ≤ e+r ∧
      b ∈ Metric.closedBall (-t⁻¹) (q^(e+r-j)) := by
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hp := zero_lt_one.trans hq
  have hsmall : q^((r:ℝ)-j) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq
    (sub_neg.mpr (by exact_mod_cast hj))
  have h1 : 1 ≤ ‖b*t‖ := by
    by_contra! h
    have hm := (IsUltrametricDist.norm_add_le_max (b*t+1) (-(b*t))).trans_lt
      (max_lt (hu.trans_lt hsmall) (by rwa [norm_neg]))
    simp at hm
  have hn : t ≠ 0 := by intro h; simp [h] at h1; linarith
  obtain ⟨e,he⟩ := integral_order w t (ht.trans hsmall.le) hn
  have hm : StrictMono (fun x : ℝ => q^x) :=
    fun _ _ h => Real.rpow_lt_rpow_of_exponent_lt hq h
  have h2 := hm.le_iff_le.mp (he ▸ ht : q^(-(e:ℝ)) ≤ q^((r:ℝ)-j))
  have h3 : j ≤ e+r := by exact_mod_cast (show (j:ℝ) ≤ e+r by linarith)
  refine ⟨e,he,?_,h3,(mixed_large_ball w b t hn r j e he h3).mp hu⟩
  rw [norm_mul,he,Real.rpow_neg hp.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hp _),
    one_mul] at h1
  rw [Real.rpow_natCast] at h1
  exact (pow_le_pow_iff_right₀ hq).mp (h1.trans hb)

end QuadraticTwists.Hilbert.Hecke
