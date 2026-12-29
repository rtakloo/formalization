import HilbertHarmonic
import QuadraticTwists.TiltMarkov

/-! §28. Write z = √(log log K), t = √(log K). Use r = min(h/4,z)
so that the elementary lower bound exp(-2rz) for the tilt suffices.
The threshold still uses h itself. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Density
open Finset Filter Topology Real
variable {ι : Type*}

theorem normalized_square (s : Finset ι) (w f : ι → ℝ) (D : ℝ) :
    ∑ i ∈ s, w i * (f i/D)^2 = (∑ i ∈ s, w i * f i^2) / D^2 := by
  simp only [div_pow, ← mul_div_assoc, Finset.sum_div]

theorem divided_moment {s : ℕ → Finset ι} {w f : ℕ → ι → ℝ}
    {D r : ℕ → ℝ} {C : ℝ} (hw : ∀ k, ∀ i ∈ s k, 0 ≤ w k i)
    (hr : Tendsto r atTop atTop)
    (hd : ∀ᶠ k in atTop, 0 < D k)
    (h : ∀ᶠ k in atTop, ∑ i ∈ s k, w k i * f k i^2 ≤ C * D k^2) :
    Tendsto (fun k => ∑ i ∈ s k, w k i * (f k i / (r k * D k))^2) atTop (𝓝 0) := by
  have he := tendsto_const_nhds (x := C) |>.div_atTop
    ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hr)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · exact Eventually.of_forall fun k => sum_nonneg fun i hi =>
      mul_nonneg (hw k i hi) (sq_nonneg _)
  filter_upwards [hd,h,hr.eventually (eventually_gt_atTop 0)] with k hk h1 h2
  change _ ≤ C/r k^2
  rw [normalized_square, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg (r k))]

/-- Both normalizations used by Estimates.smooth, from (typ) in the paper. -/
theorem typ_moments {s : ℕ → Finset ι} {w S F : ℕ → ι → ℝ}
    {z r t : ℕ → ℝ} {C₁ C₂ : ℝ}
    (hw : ∀ k, ∀ i ∈ s k, 0 ≤ w k i)
    (hz : Tendsto z atTop atTop) (hr : Tendsto r atTop atTop)
    (ht : ∀ᶠ k in atTop, 0 < t k)
    (hp : ∀ᶠ k in atTop, ∑ i ∈ s k, w k i * S k i^2 ≤ C₁ * z k^2)
    (hq : ∀ᶠ k in atTop, ∑ i ∈ s k, w k i * F k i^2 ≤ C₂ * t k^6 * z k^16) :
    Tendsto (fun k => ∑ i ∈ s k, w k i * (S k i / (r k*z k))^2) atTop (𝓝 0) ∧
    Tendsto (fun k => ∑ i ∈ s k, w k i * (F k i / (z k^2*(t k^3*z k^8)))^2)
      atTop (𝓝 0) := by
  have hz' := hz.eventually (eventually_gt_atTop 0)
  refine ⟨divided_moment hw hr hz' hp, ?_⟩
  apply divided_moment (D := fun k => t k^3*z k^8) (r := fun k => z k^2)
    (C := C₂) hw ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp hz)
  · filter_upwards [ht,hz'] with k hk hk'
    positivity
  filter_upwards [hq] with k hk
  exact hk.trans_eq (by ring)

/-- Small values on the typical set. H ≥ c t² and J ≥ 2rz are sufficient. -/
theorem typical_point {z t h r S L M H c : ℝ} {J : ℕ}
    (hz : 0 < z) (ht : 0 < t) (hc : 0 < c) (hr : 0 < r)
    (hh : 2*r+1 ≤ h) (hj : 2*(r*z) ≤ J) (hH : c*t^2 ≤ H)
    (hl : |L| ≤ exp (-h*z)/t)
    (hp : |S/(r*z)| ≤ 1)
    (hq : |M * QuadraticTwists.Typical.amp J S / (z^2*(t^3*z^8))| ≤ 1) :
    |M*L/H| ≤ z^10 * exp (-z) / c := by
  have hH' : 0 < H := lt_of_lt_of_le (by positivity) hH
  rw [abs_div, abs_of_pos (mul_pos hr hz), div_le_iff₀ (by positivity), one_mul] at hp
  have hF := QuadraticTwists.Typical.amp_lower (mul_pos hr hz) hj hp
  rw [abs_div,abs_mul,abs_of_pos ((exp_pos _).trans_le hF),
    abs_of_pos (by positivity : 0 < z^2*(t^3*z^8)), div_le_iff₀ (by positivity), one_mul] at hq
  have hm := (mul_le_mul_of_nonneg_left hF (abs_nonneg M)).trans hq
  rw [abs_div,abs_of_pos hH',abs_mul,div_le_iff₀ hH']
  have he : exp (-h*z) ≤ exp (-2*(r*z))*exp (-z) := by
    rw [← exp_add,exp_le_exp]
    nlinarith
  calc
    _ ≤ |M| * (exp (-2*(r*z))*exp (-z)/t) :=
      mul_le_mul_of_nonneg_left (hl.trans (div_le_div_of_nonneg_right he ht.le)) (abs_nonneg M)
    _ = |M| * exp (-2*(r*z)) * (exp (-z)/t) := by ring
    _ ≤ z^2*(t^3*z^8) * (exp (-z)/t) := mul_le_mul_of_nonneg_right hm (by positivity)
    _ = z^10 * exp (-z) / c * (c*t^2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hH (by positivity)

end QuadraticTwists.Hilbert.Density
