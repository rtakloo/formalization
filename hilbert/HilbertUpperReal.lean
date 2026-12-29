import HilbertUpperMass

/-! §25. Absolute unipotent integral for a positive diagonal ratio.
The scalar 2^k f_k(1) is kept separate. An arbitrary phase of norm one
is allowed, so the estimate precedes orthogonality. -/
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Real

theorem upper_real {z : ℝ} (hz : 0 < z) {k : ℕ} (hk : 2 ≤ k)
    (u : ℝ → ℂ) (hu : AEStronglyMeasurable u volume)
    (h : ∀ x : ℝ, ‖u x‖ ≤ z^((k:ℝ)/2) / ‖((1+z:ℝ):ℂ) + x*Complex.I‖^k) :
    Integrable u ∧ massIntegral volume u ≤ π * upperDecay k z := by
  let s := 1+z
  have hs : 0 < s := by unfold s; positivity
  have hm (x : ℝ) : ‖u x‖ ≤ upperDecay k z * density s⁻¹ 0 x := by
    let D := ‖(s:ℂ) + x*Complex.I‖
    have he : D^2 = s^2+x^2 := by
      unfold D
      rw [Complex.sq_norm,Complex.normSq_apply]
      simp [pow_two]
    have hd : s ≤ D := by unfold D at *; nlinarith [norm_nonneg ((s:ℂ) + x*Complex.I)]
    have hp := hs.trans_le hd
    refine (h x).trans ?_
    change z^((k:ℝ)/2) / D^k ≤ _
    have hx : (s/D)^k ≤ (s/D)^2 :=
      pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ hd hp.le) hk
    rw [div_pow,div_pow,he] at hx
    have hu' : upperDecay k z = z^((k:ℝ)/2) / (s^k / s) := by
      unfold upperDecay
      rw [rpow_sub (by positivity),rpow_natCast,rpow_one]
    rw [hu',density,add_zero]
    calc
      _ = (z^((k:ℝ)/2) / s^k) * (s^k / D^k) := by field_simp
      _ ≤ (z^((k:ℝ)/2) / s^k) * (s^2 / (s^2+x^2)) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      _ = _ := by field_simp; ring
  obtain ⟨hi,hπ⟩ := cauchy_mass (inv_pos.mpr hs) 0
  have H := hi.const_mul (upperDecay k z)
  have hiu := H.mono' hu (Filter.Eventually.of_forall hm)
  refine ⟨hiu,(integral_mono hiu.norm H hm).trans_eq ?_⟩
  rw [integral_const_mul,hπ,mul_comm]

open Finset

theorem upper_factors {V : Type} [Fintype V] (z : V → ℝ) (hz : ∀ j, 0 < z j)
    (n : V → ℕ) (hn : ∀ j, 3 ≤ n j)
    (u : V → ℝ → ℂ) (hu : ∀ j, AEStronglyMeasurable (u j) volume)
    (h : ∀ j (x : ℝ), ‖u j x‖ ≤ z j^(((n j:ℝ)+1)/2) /
      ‖((1+z j:ℝ):ℂ) + x*Complex.I‖^(n j+1)) :
    let f := fun y : V → ℝ => ∏ j, u j (y j)
    Integrable f ∧ massIntegral volume f ≤
      π^Fintype.card V * ∏ j, upperDecay ((n j:ℝ)+1) (z j) := by
  intro f
  have H (j) := upper_real (hz j) (k := n j+1) (by have := hn j; omega)
    (u j) (hu j) (by simpa using h j)
  obtain ⟨hi,_,hm⟩ := tensor_integral (Y := fun _ : V => ℝ) u (fun j => (H j).1)
  refine ⟨hi,hm.trans_le ?_⟩
  rw [← card_univ,← prod_const,← prod_mul_distrib]
  exact prod_le_prod (fun _ _ => integral_nonneg fun _ => norm_nonneg _)
    (fun j _ => by simpa using (H j).2)

end QuadraticTwists.Hilbert.Hecke
