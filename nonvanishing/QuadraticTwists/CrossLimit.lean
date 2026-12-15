import QuadraticTwists.ListCrossIntegral
import QuadraticTwists.ZetaPole

/-! Pointwise convergence of the normalized kernel for moving nonexceptional pairs. -/
noncomputable section
namespace QuadraticTwists.Exceptions.PairEuler
open Filter Topology DirichletCharacter

theorem pole_quotient {U : ℕ → ℝ} (hu : Tendsto U atTop atTop) {z : ℂ} (hz : z ≠ 0) :
    Tendsto (fun k => riemannZeta (1+z/U k)/U k) atTop (𝓝 z⁻¹) := by
  have h : Tendsto (fun k => (z/U k) * riemannZeta (1+z/U k)) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨A,_,ha⟩ := Ratio.zeta_pole_uniform ‖z‖ (half_pos he)
    filter_upwards [hu.eventually (eventually_ge_atTop A)] with k hk
    rw [dist_eq_norm]
    exact (ha _ hk z hz le_rfl).trans_lt (half_lt_self he)
  simpa only [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hz, one_mul, mul_one, mul_comm]
    using h.const_mul z⁻¹

structure MovingPair where
  i : ℕ
  j : ℕ
  nz : NeZero (i*j)
  ψ : DirichletCharacter ℂ (i*j)
  P : Finset ℕ
  primes : ∀ p ∈ P, p.Prime

attribute [instance] MovingPair.nz

namespace MovingPair
def width (a : MovingPair) : ℝ := Ratio.splitJ (a.i*a.j*∏ p ∈ a.P, p)

def good (a : MovingPair) (θ K t : ℝ) : Prop :=
  a.ψ ≠ 1 ∧ ((a.i*a.j : ℕ) : ℝ) ≤ K ∧
    ∀ s : ℂ, ‖s-1‖ ≤ radius θ K t → LFunction a.ψ.primitiveCharacter s ≠ 0

theorem correction_limit (a : ℕ → MovingPair) {U : ℕ → ℝ} (hu : Tendsto U atTop atTop)
    (hw : Tendsto (fun k => (a k).width / U k) atTop (𝓝 0))
    {z w : ℂ} (hz : 0 < z.re) (hv : 0 < w.re) :
    Tendsto (fun k => crossG (a k).P (a k).ψ (z/U k) (w/U k) / crossBase (a k).P (a k).ψ)
      atTop (𝓝 1) := by
  let A := 8 * (4 * Real.log 2)
  let B := 8 * Real.log 2 + 3328 * Ratio.zeta32
  have ht := ((hw.const_mul A).add ((tendsto_inv_atTop_zero.comp hu).const_mul B)).const_mul
    (‖z‖ + ‖w‖)
  have he := (ht.rexp.sub_const 1)
  simp only [mul_zero, add_zero, Real.exp_zero, sub_self] at he
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [hu.eventually (eventually_gt_atTop 0)] with k hk
  have hp (x : ℂ) (hx : 0 < x.re) : 0 < (x/U k).re := by
    simp [div_eq_mul_inv, ← Complex.ofReal_inv, hx, hk]
  apply (cross_bounds (a k).P (a k).ψ (a k).primes (hp z hz) (hp w hv)).1.trans
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk, Function.comp_apply]
  unfold A B width
  exact le_of_eq (by ring_nf)

/-- Pointwise limit for varying levels, excluded primes and characters.
The only arithmetic growth input beyond good pairs is J = o(U). -/
theorem kernel_limit (a : ℕ → MovingPair) {C θ : ℝ} (hH : Ratio.Hadamard C)
    (hθ : 0 < θ) {K t : ℕ → ℝ} (hK : Tendsto K atTop atTop)
    (ht : Tendsto t atTop atTop) (htK : ∀ᶠ k in atTop, t k ≤ K k)
    (hg : ∀ᶠ k in atTop, (a k).good θ (K k) (t k))
    (hw : Tendsto (fun k => (a k).width / (θ * Real.log (K k))) atTop (𝓝 0))
    {z w : ℂ} (hz : 0 < z.re) (hv : 0 < w.re) :
    Tendsto (fun k => crossKernel (a k).P (a k).ψ (θ * Real.log (K k)) z w)
      atTop (𝓝 (z⁻¹ * w⁻¹)) := by
  let U := fun k => θ * Real.log (K k)
  have hu : Tendsto U atTop atTop := (Real.tendsto_log_atTop.comp hK).const_mul_atTop hθ
  have hr : Tendsto (fun k => LFunction (a k).ψ 1 * LFunction (a k).ψ (1+(z+w)/U k) /
      (LFunction (a k).ψ (1+z/U k) * LFunction (a k).ψ (1+w/U k))) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [hg, Ratio.ratio_all hH hθ hK ht htK (max ‖z‖ ‖w‖) (half_pos he)]
      with k hk h
    rw [dist_eq_norm]
    exact (h _ (a k).ψ hk.1 hk.2.1 hk.2.2 z w hz.le hv.le
      (le_max_left _ _) (le_max_right _ _)).trans_lt (half_lt_self he)
  have hn {x : ℂ} (hx : 0 < x.re) : x ≠ 0 := fun e => by simp [e] at hx
  simpa only [mul_one] using (((pole_quotient hu (hn hz)).mul
    (pole_quotient hu (hn hv))).mul hr).mul (correction_limit a hu hw hz hv)

end MovingPair
end QuadraticTwists.Exceptions.PairEuler
