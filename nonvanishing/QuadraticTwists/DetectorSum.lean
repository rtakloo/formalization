import QuadraticTwists.DetectorPrincipal

/-! # Summation over the active detector labels after a short shift -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LinearGaussian
open Sieve Finset Real Filter Topology TraceError PrimeMoment ShortGaussian DetectorIndex Projection

section
variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

theorem sum_shift (J : Instance) (P : Finset ℕ) (D : Twist)
    (hh : SecondStart.Hecke) (s n : ℕ) (hn : 0 < n)
    (hsmall : (n:ℝ) < (K J^dl.a)^(1/100:ℝ))
    (hm : (∑ a ∈ active (K J^dl.a), 1/(idx a:ℝ)) ≤ 90300)
    {e : ℝ} (he : 0 ≤ e)
    (ht : ∀ a ∈ active (K J^dl.a),
      |mean J.F (fun t => eigen J.F t s * (V J P t * eigen J.F t (n*idx a)))| ≤
        e / √((n*idx a:ℕ):ℝ)) :
    |mean J.F (fun t => (eigen J.F t s * (V J P t * UAt J D t)) * eigen J.F t n)| ≤
      90300 * e / √(n:ℝ) := by
  let X := K J^dl.a
  have hx : 1 < X := one_lt_rpow (weight_gt _) (by linarith only [dl.pos,dl.lt])
  have h : mean J.F (fun t => (eigen J.F t s * (V J P t * UAt J D t)) * eigen J.F t n) =
      ∑ a ∈ active X, factorAt X D a *
        mean J.F (fun t => eigen J.F t s * (V J P t * eigen J.F t (n*idx a))) := by
    simp only [mean,detector_expansion,X,mul_sum,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun a ha => sum_congr rfl fun t _ => ?_
    rw [eigen_coprime hh _ _ hn (range_bound hx ha).1 (DetectorIndex.coprime hx hn hsmall ha)]
    ring
  rw [h]
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hm (div_nonneg he (sqrt_nonneg (n:ℝ)))).trans_eq
    (by ring))
  rw [sum_mul]
  refine sum_le_sum fun a ha => ?_
  rw [abs_mul]
  refine (mul_le_mul (factor_decay D ha) (ht a ha) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg n)]
  have hp : 0 < (idx a:ℝ) := by exact_mod_cast (range_bound hx ha).1
  field_simp
  ring_nf
  all_goals simp [Real.sq_sqrt hp.le,mul_comm]

end

theorem trace_cost {k t M : ℝ} (hk : 1 < k) (ht : t ≤ 1) (hm : 0 < M)
    (hr : 1 ≤ k * rate k) {n : ℕ} (hn : 0 < n) (hlen : (n:ℝ) ≤ (k^t)^2) :
    M*k^(-(2:ℝ)) ≤ M*rate k/√(n:ℝ) := by
  have hp := zero_lt_one.trans hk
  have hnK := (sqrt_le_iff.mpr ⟨by positivity,hlen⟩).trans (rpow_le_self_of_one_le hk.le ht)
  rw [rpow_neg hp.le,rpow_two,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  have hi : √(n:ℝ) ≤ k * (k * rate k) := hnK.trans (le_mul_of_one_le_right hp.le hr)
  exact (mul_le_mul_of_nonneg_left hi hm.le).trans_eq (by ring)

end QuadraticTwists.Arithmetic.Joint.LinearGaussian
