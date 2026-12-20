import QuadraticTwists.RankDiagonalInner
import QuadraticTwists.RankEulerZero

/-!
# The diagonal of §21.1 with both differentiated weights

The inner series of the diagonal carries the second weight, not its
residue polynomial.  The two differ by the zero frequency of the dual
sum, which `RankEulerZero.coprime_error` evaluates as its integral with
an arbitrary power saved.  Combining it with `RankDiagonalInner` gives
the diagonal with both weights: the product action of the manuscript,
less the integral of the zero frequency, with an error that is an
arbitrary power of the two quotients by the weight.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankDiagonalWeight
open Finset Set MeasureTheory
open scoped Classical
open Arithmetic.RankDiagonalInner Arithmetic.RankEulerZero Sieve Arithmetic.MellinBounds
open Arithmetic.EulerZero hiding T
open Arithmetic.Joint.LogTilt.RankProfile

/-- One summand of the inner series of the diagonal, with both weights. -/
def innerV (J : Instance) (j k u v : ℕ) (i : ℕ) : ℝ :=
  if IsUnit (i : ZMod J.D.q) then
    RankKernel.V J j ((u*i : ℕ):ℝ) * RankKernel.V J k ((v*i : ℕ):ℝ) / i else 0

/-- **The two inner series differ by the zero frequency.** -/
theorem inner_sub (J : Instance) (j k u v : ℕ) (i : ℕ) :
    innerB J j k u v i - innerV J j k u v i
      = if IsUnit (i : ZMod J.D.q) then RankKernel.G J j k (u:ℝ) (v:ℝ) i else 0 := by
  by_cases hc : IsUnit (i : ZMod J.D.q)
  · rw [innerB,innerV,if_pos hc,if_pos hc,if_pos hc,RankKernel.G]
    push_cast
    ring
  · simp [innerB,innerV,hc]

/-- **The diagonal of §21.1 with both differentiated weights.** -/
theorem inner_weight (hps : DiffTrace.PolyShift) (H : RankZetaGrowth.ZetaGrowth)
    (hs : DiffTrace.GaussianShift) (hem : EulerMaclaurin) (j k N : ℕ) (hN : 2 ≤ N)
    (hkN : k < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : Instance) (u v : ℕ), 0 < u → 0 < v → 1 ≤ T J →
      4*((N+2:ℕ):ℝ) ≤ K J →
      Summable (innerV J j k u v) ∧
      |(∑' i, innerV J j k u v i) -
        (TraceError.cq J.D * T J *
            DiffTrace.eval j k (DiffTrace.actual (K J) (T J) J.D.q j k) DiffTrace.power
              (Real.log (u:ℝ)/T J) (Real.log (v:ℝ)/T J)
          - TraceError.cq J.D * (∫ x in Ioi (0:ℝ), RankKernel.G J j k (u:ℝ) (v:ℝ) x))|
        ≤ C * (∑ b ∈ range (k+1), |wcoeff J k b (Real.log (v:ℝ)/T J)| * (J.D.q:ℝ)^b) *
            T J * ((u:ℝ)/K J)^N
          + C * ((v:ℝ)/u) * ((v:ℝ)/K J)^N := by
  obtain ⟨C₁,hC₁,h₁⟩ := inner_value hps H j k N (by omega) hkN
  obtain ⟨C₂,hC₂,h₂⟩ := coprime_error hs hem j k N hN
  refine ⟨C₁+C₂,by linarith,fun J u v hu hv hT hk => ?_⟩
  have hN' : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
  have hkN' : 4*(N:ℝ) ≤ K J := by push_cast at hk; linarith
  have hell : 1 < ell J := by
    rw [twice_ell] at hk
    push_cast at hk
    linarith
  have hu' : (0:ℝ) < u := by exact_mod_cast hu
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  obtain ⟨hsB,hB⟩ := h₁ J u v hu hv hT hkN'
  have hsG := summable hs J hT hell j k N (by omega) hk hu' hv'
  have hG := h₂ J hT hell hk (u:ℝ) (v:ℝ) hu' hv'
  have hsplit : innerV J j k u v =
      fun i => innerB J j k u v i -
        (if IsUnit (i : ZMod J.D.q) then RankKernel.G J j k (u:ℝ) (v:ℝ) i else 0) := by
    funext i
    rw [← inner_sub J j k u v i]
    ring
  have hsV : Summable (innerV J j k u v) := by
    rw [hsplit]
    exact hsB.sub hsG
  have hK0 : (0:ℝ) < K J := by linarith [weight_gt J]
  refine ⟨hsV,?_⟩
  have htsum : (∑' i, innerV J j k u v i) = (∑' i, innerB J j k u v i) -
      (∑' m : ℕ, if IsUnit (m : ZMod J.D.q) then RankKernel.G J j k (u:ℝ) (v:ℝ) m else 0) := by
    rw [hsplit]
    exact Summable.tsum_sub hsB hsG
  rw [htsum]
  have hkey : (∑' i, innerB J j k u v i) -
      (∑' m : ℕ, if IsUnit (m : ZMod J.D.q) then RankKernel.G J j k (u:ℝ) (v:ℝ) m else 0) -
      (TraceError.cq J.D * T J *
          DiffTrace.eval j k (DiffTrace.actual (K J) (T J) J.D.q j k) DiffTrace.power
            (Real.log (u:ℝ)/T J) (Real.log (v:ℝ)/T J)
        - TraceError.cq J.D * (∫ x in Ioi (0:ℝ), RankKernel.G J j k (u:ℝ) (v:ℝ) x))
      = ((∑' i, innerB J j k u v i) - TraceError.cq J.D * T J *
          DiffTrace.eval j k (DiffTrace.actual (K J) (T J) J.D.q j k) DiffTrace.power
            (Real.log (u:ℝ)/T J) (Real.log (v:ℝ)/T J))
        - ((∑' m : ℕ, if IsUnit (m : ZMod J.D.q) then RankKernel.G J j k (u:ℝ) (v:ℝ) m else 0)
          - TraceError.cq J.D * (∫ x in Ioi (0:ℝ), RankKernel.G J j k (u:ℝ) (v:ℝ) x)) := by
    ring
  rw [hkey]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine hB.trans ?_
    have hw : 0 ≤ ∑ b ∈ range (k+1), |wcoeff J k b (Real.log (v:ℝ)/T J)| * (J.D.q:ℝ)^b :=
      Finset.sum_nonneg fun b _ => mul_nonneg (abs_nonneg _) (by positivity)
    have hx : (0:ℝ) ≤ ((u:ℝ)/K J)^N :=
      pow_nonneg (div_nonneg (Nat.cast_nonneg u) hK0.le) N
    have hT0 : (0:ℝ) ≤ T J := by linarith
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hw) hT0) hx
  · refine hG.trans ?_
    have hx : (0:ℝ) ≤ ((v:ℝ)/K J)^N :=
      pow_nonneg (div_nonneg (Nat.cast_nonneg v) hK0.le) N
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (div_nonneg (Nat.cast_nonneg v) hu'.le)) hx

end QuadraticTwists.Arithmetic.RankDiagonalWeight
