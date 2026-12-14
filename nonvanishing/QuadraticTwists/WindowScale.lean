import QuadraticTwists.DetectorWindow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Logarithmic rescaling of the prime sums in §14

A single logarithmically weighted prime asymptotic implies uniform
convergence of its rescaled prefixes on every compact positive window.
The signed weights need no monotonicity.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint
open Sieve Finset Real Filter Topology

def logPrefix (D E : Twist) (x : ℝ) :=
  ∑ p ∈ primes x, wt D E p * Real.log (p:ℝ)

def scaled (X : ℝ) (D E : Twist) (t : ℝ) :=
  logPrefix D E (X^t) / Real.log X

theorem scaled_ratio (D E : Twist) {X t : ℝ} (hx : 1 < X) (ht : 0 < t) :
    scaled X D E t = logPrefix D E (X^t) / Real.log (X^t) * t := by
  have hl := Real.log_pos hx
  rw [scaled,Real.log_rpow (zero_lt_one.trans hx)]
  field_simp
  rw [mul_assoc]

theorem scaled_uniform (D E : Twist) {c a b : ℝ} (ha : 0 < a) (hb : a < b)
    (h : Tendsto (fun x => logPrefix D E x / Real.log x) atTop (𝓝 c)) :
    TendstoUniformlyOn (fun (X : ℝ) t => scaled X D E t)
      (fun t => c*t) atTop (Set.Icc a b) := by
  have hb' := ha.trans hb
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨Y,hY⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp h (ε/b) (div_pos hε hb'))
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop ha).eventually (eventually_ge_atTop Y)] with X hx hX
  intro t ht
  have ht' := ha.trans_le ht.1
  have hy := hY (X^t) (hX.trans (Real.rpow_le_rpow_of_exponent_le hx.le ht.1))
  rw [Real.dist_eq] at hy
  rw [dist_comm,Real.dist_eq,scaled_ratio D E hx ht',← sub_mul,abs_mul,abs_of_pos ht']
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _))
    ((lt_div_iff₀ hb').mp hy)

theorem prefix_primes {X t : ℝ} (hx : 1 < X) (ht : t ≤ 2) :
    primes (X^t) = (primes (X^2)).filter (fun p => time X p ≤ t) := by
  have hx' := zero_lt_one.trans hx
  have he : X^t ≤ X^2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hx.le ht
  ext p
  rw [mem_filter]
  simp only [primes,mem_filter,mem_range,Nat.lt_succ_iff,
    Nat.le_floor_iff (Real.rpow_nonneg hx'.le t),Nat.le_floor_iff (sq_nonneg X)]
  have hi (hp : Nat.Prime p) : time X p ≤ t ↔ (p:ℝ) ≤ X^t := by
    have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    rw [time,div_le_iff₀ (Real.log_pos hx),← Real.log_le_log_iff hp' (by positivity),
      Real.log_rpow hx']
  exact ⟨fun ⟨h,hp⟩ => ⟨⟨h.trans he,hp⟩,(hi hp).mpr h⟩,
    fun ⟨⟨_,hp⟩,h⟩ => ⟨(hi hp).mp h,hp⟩⟩

theorem scaled_eq (D E : Twist) {X t : ℝ} (hx : 1 < X) (ht : t ≤ 2) :
    scaled X D E t =
      ∑ p ∈ primes (X^2), if time X p ≤ t then wt D E p * time X p else 0 := by
  rw [scaled,logPrefix,prefix_primes hx ht,Finset.sum_div,Finset.sum_filter]
  simp only [time,mul_div_assoc]

end QuadraticTwists.Arithmetic.Joint
