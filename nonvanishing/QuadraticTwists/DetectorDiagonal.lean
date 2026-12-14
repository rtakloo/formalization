import QuadraticTwists.WindowLimits
import QuadraticTwists.DetectorPass

/-! # The diagonal detector variance without a short interval hypothesis -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint
open Real Finset Filter Topology Sieve TraceError Projection

theorem prefix_self (D : Twist) (X : ℝ) (hx : (D.q:ℝ) ≤ X) :
    logPrefix D D X = PrimeSum.A X - ∑ p ∈ D.q.primeFactors, PrimeSum.a p := by
  have hS : D.q.primeFactors ⊆ primes X := by
    intro p hp
    obtain ⟨h,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have hh : (p:ℝ) ≤ X := (Nat.cast_le.mpr (Nat.le_of_dvd D.positive hd)).trans hx
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hh)),h⟩
  rw [eq_sub_iff_add_eq, PrimeSum.A,← sum_sdiff hS]
  refine congrArg (· + ∑ p ∈ D.q.primeFactors, PrimeSum.a p) ?_
  rw [logPrefix,sdiff_eq_filter, sum_filter]
  refine sum_congr rfl fun p hp => ?_
  have h := (mem_filter.mp hp).2
  rw [wt,← sq,SecondStart.square_character]
  simp only [ZMod.isUnit_iff_coprime,h.coprime_iff_not_dvd,Nat.mem_primeFactors,h,true_and,D.positive.ne',ne_eq,not_false_eq_true,
    and_true,ite_mul,zero_mul,PrimeSum.a]
  split <;> ring

theorem self_windows (D : Twist) (E : PrimeEstimates) : WindowMoments D D 1 := by
  obtain ⟨M,hm,_⟩ := E
  let N := ∑ p ∈ D.q.primeFactors, PrimeSum.a p
  apply window_limits
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun X : ℝ => (M+|N|) / log X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_ge_atTop (D.q:ℝ),eventually_gt_atTop (1:ℝ)] with X hx hx'
  have hl := log_pos hx'
  rw [norm_norm,Real.norm_eq_abs,prefix_self D X hx,div_sub_one hl.ne',
    abs_div,abs_of_pos hl,sub_right_comm]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans
    (add_le_add_right (hm.2 X hx'.le) _)) hl.le

end QuadraticTwists.Arithmetic.Joint
