import QuadraticTwists.RankDiagonalValue

/-!
# The inner series of the §21.1 diagonal

The residue polynomial of the second statistic is a polynomial in the
tilted logarithm of the summation variable, so the inner series of the
diagonal with that polynomial in place of the second weight is a finite
combination of the series of `RankDiagonalValue`.  Summing the residues
of the model against the coefficients of the polynomial is exactly the
pairing of the two residues: the inner series of the diagonal is
`c_q·T·D_{j,k}(log u/T, log v/T)` with an error that is an arbitrary
power of the quotient of the first divisor by the weight.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankDiagonalInner
open Complex Finset
open scoped Classical
open Arithmetic.RankDiagonalSum Arithmetic.RankDiagonalValue
open MellinBounds Sieve
open Arithmetic.Joint.LogTilt.RankProfile

/-- The coefficients of the residue polynomial of the second statistic
as a polynomial in the tilted logarithm. -/
def wcoeff (J : Instance) (k b : ℕ) (v : ℝ) : ℝ :=
  (k.factorial:ℝ) *
    (∑ i ∈ range (k-b+1), DiffTrace.jet (DiffTrace.arch (K J) (J.D.q:ℝ) (T J)) (k-b-i) *
      DiffTrace.ec (-1) i * v^i) * DiffTrace.ec (-1) b

theorem arch_coeff (J : Instance) (hK : 2 < K J) (hT : 1 ≤ T J) (n : ℕ) :
    DiffTrace.coeff (DiffTrace.arch (K J) (J.D.q:ℝ) (T J)) n =
      ((DiffTrace.jet (DiffTrace.arch (K J) (J.D.q:ℝ) (T J)) n : ℝ):ℂ) :=
  (DiffTrace.arch_real hK hT n).symm

theorem wcoeff_cast (J : Instance) (hK : 2 < K J) (hT : 1 ≤ T J) (k b : ℕ) (v : ℝ) :
    ((wcoeff J k b v : ℝ):ℂ) = (k.factorial:ℂ) *
      DiffTrace.coeff (DiffTrace.arch (K J) (J.D.q:ℝ) (T J) * DiffTrace.twistExp v) (k-b) *
        (DiffTrace.ec (-1) b : ℂ) := by
  have hd : AnalyticAt ℂ (DiffTrace.arch (K J) (J.D.q:ℝ) (T J)) 0 :=
    (DiffTrace.arch_diff hK hT).analyticAt (Metric.ball_mem_nhds _ (by norm_num))
  rw [DiffTrace.twist_series hd,wcoeff]
  push_cast
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [arch_coeff J hK hT]

/-- **The residue polynomial of the second statistic, expanded in the
tilted logarithm.** -/
theorem residue_split (J : Instance) (hK : 2 < K J) (hT : 1 ≤ T J) (k : ℕ) (v y : ℝ) :
    DiffTrace.residue k (DiffTrace.jet (DiffTrace.arch (K J) (J.D.q:ℝ) (T J))) (v+y)
      = ∑ b ∈ range (k+1), wcoeff J k b v * y^b := by
  have h := DiffTrace.B_split (K := K J) (q := (J.D.q:ℝ)) (T := T J) hK hT k v y
  have hc : ((∑ b ∈ range (k+1), wcoeff J k b v * y^b : ℝ):ℂ) =
      ∑ b ∈ range (k+1), (k.factorial:ℂ) *
        DiffTrace.coeff (DiffTrace.arch (K J) (J.D.q:ℝ) (T J) * DiffTrace.twistExp v) (k-b) *
          (DiffTrace.ec (-1) b : ℂ) * (y:ℂ)^b := by
    push_cast
    exact Finset.sum_congr rfl fun b _ => by rw [wcoeff_cast J hK hT]
  exact_mod_cast h.trans hc.symm

/-- One summand of the inner series of the diagonal, with the residue
polynomial of the second statistic in place of the second weight. -/
def innerB (J : Instance) (j k u v : ℕ) (i : ℕ) : ℝ :=
  if IsUnit (i : ZMod J.D.q) then
    RankKernel.V J j ((u*i : ℕ):ℝ) * DiffTrace.B J (T J) k ((v*i : ℕ):ℝ) / i else 0

/-- **The summand of the inner series is a finite combination of the
summands of the monomial series.** -/
theorem inner_split (J : Instance) (hK : 2 < K J) (hT : 1 ≤ T J) (j k : ℕ) {u v : ℕ}
    (hv : 0 < v) (i : ℕ) :
    innerB J j k u v i =
      ∑ b ∈ range (k+1), wcoeff J k b (Real.log (v:ℝ)/T J) * dterm J j b u i := by
  have hT0 : (0:ℝ) < T J := by linarith
  rcases Nat.eq_zero_or_pos i with rfl|hi
  · simp [innerB,dterm]
  by_cases hc : IsUnit (i : ZMod J.D.q)
  · have hv' : (0:ℝ) < (v:ℝ) := by exact_mod_cast hv
    have hi' : (0:ℝ) < (i:ℝ) := by exact_mod_cast hi
    have hx : ((v*i : ℕ):ℝ) =
        Real.exp (T J * (Real.log (v:ℝ)/T J + Real.log (i:ℝ)/T J)) := by
      rw [show T J * (Real.log (v:ℝ)/T J + Real.log (i:ℝ)/T J)
          = Real.log (v:ℝ) + Real.log (i:ℝ) by field_simp,
        ← Real.log_mul hv'.ne' hi'.ne',Real.exp_log (by positivity)]
      push_cast
      ring
    have hB : DiffTrace.B J (T J) k ((v*i : ℕ):ℝ) =
        ∑ b ∈ range (k+1), wcoeff J k b (Real.log (v:ℝ)/T J) * (Real.log (i:ℝ)/T J)^b := by
      rw [hx,DiffTrace.B_eq J hT hK k,residue_split J hK hT]
    rw [innerB,if_pos hc,hB,Finset.mul_sum,Finset.sum_div]
    exact Finset.sum_congr rfl fun b _ => by rw [dterm,if_pos hc]; ring
  · simp [innerB,dterm,hc]

theorem sum_prod_le {k : ℕ} (a c : ℕ → ℝ) (ha : ∀ b ∈ range (k+1), 0 ≤ a b)
    (hc : ∀ b ∈ range (k+1), 0 ≤ c b) :
    ∑ b ∈ range (k+1), a b * c b
      ≤ (∑ b ∈ range (k+1), a b) * (∑ b ∈ range (k+1), c b) := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun b hb =>
    mul_le_mul_of_nonneg_left (Finset.single_le_sum hc hb) (ha b hb)

/-- **The residues of the model, paired against the coefficients of the
residue polynomial of the second statistic, are the pairing of §21.1.** -/
theorem value_pairing (J : Instance) (hK : 2 < K J) (hT : 1 ≤ T J) (j k u v : ℕ) :
    ∑ b ∈ range (k+1), wcoeff J k b (Real.log (v:ℝ)/T J) * value J j b u
      = TraceError.cq J.D * T J *
        DiffTrace.eval j k (DiffTrace.actual (K J) (T J) J.D.q j k) DiffTrace.power
          (Real.log (u:ℝ)/T J) (Real.log (v:ℝ)/T J) := by
  refine Complex.ofReal_injective ?_
  simp only [DiffTrace.eval,DiffTrace.power]
  push_cast
  rw [DiffTrace.double_eq hK hT J.D.q j k (Real.log (u:ℝ)/T J) (Real.log (v:ℝ)/T J),
    ← cQ_eq_cq,Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by
    rw [wcoeff_cast J hK hT,value_cast J hK hT]; ring

/-- **The inner series of the diagonal of §21.1.**  With the residue
polynomial of the second statistic in place of the second weight the
inner series of the diagonal is `c_q·T` times the pairing of the two
residues, with an error that is an arbitrary power of the quotient of
the first divisor by the weight.  The coefficients of the residue
polynomial are carried along explicitly; they are bounded by the jets
of the archimedean factor. -/
theorem inner_value (hps : DiffTrace.PolyShift) (H : RankZetaGrowth.ZetaGrowth)
    (j k m : ℕ) (hm : 0 < m) (hkm : k < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (J : Instance) (u v : ℕ), 0 < u → 0 < v → 1 ≤ T J → 4*(m:ℝ) ≤ K J →
      Summable (innerB J j k u v) ∧
      |(∑' i, innerB J j k u v i) - TraceError.cq J.D * T J *
          DiffTrace.eval j k (DiffTrace.actual (K J) (T J) J.D.q j k) DiffTrace.power
            (Real.log (u:ℝ)/T J) (Real.log (v:ℝ)/T J)|
        ≤ C * (∑ b ∈ range (k+1), |wcoeff J k b (Real.log (v:ℝ)/T J)| * (J.D.q:ℝ)^b) *
            T J * ((u:ℝ)/K J)^m := by
  have hex : ∀ b ∈ range (k+1), ∃ Cb : ℝ, 0 ≤ Cb ∧
      ∀ (J : Instance) (u : ℕ), 0 < u → 1 ≤ T J → 4*(m:ℝ) ≤ K J →
        Summable (dterm J j b u) ∧
        |(∑' i, dterm J j b u i) - value J j b u| ≤ Cb * T J * (J.D.q:ℝ)^b * ((u:ℝ)/K J)^m :=
    fun b hb => diagonal_value hps H j b m hm
      (lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hb)) hkm)
  choose! C hC hcb using hex
  refine ⟨∑ b ∈ range (k+1), C b, Finset.sum_nonneg hC, fun J u v hu hv hT hKJ => ?_⟩
  have hm' : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast hm
  have hK2 : 2 < K J := by linarith
  have hT0 : (0:ℝ) ≤ T J := by linarith
  have hX : (0:ℝ) ≤ ((u:ℝ)/K J)^m := by positivity
  have he : innerB J j k u v =
      fun i => ∑ b ∈ range (k+1), wcoeff J k b (Real.log (v:ℝ)/T J) * dterm J j b u i :=
    funext (inner_split J hK2 hT j k hv)
  have hsb : ∀ b ∈ range (k+1),
      Summable (fun i => wcoeff J k b (Real.log (v:ℝ)/T J) * dterm J j b u i) :=
    fun b hb => ((hcb b hb J u hu hT hKJ).1).mul_left _
  refine ⟨by rw [he]; exact summable_sum hsb,?_⟩
  rw [he,Summable.tsum_finsetSum hsb,← value_pairing J hK2 hT j k u v,← Finset.sum_sub_distrib]
  simp only [tsum_mul_left]
  calc |∑ b ∈ range (k+1), (wcoeff J k b (Real.log (v:ℝ)/T J) * (∑' i, dterm J j b u i)
            - wcoeff J k b (Real.log (v:ℝ)/T J) * value J j b u)|
      ≤ ∑ b ∈ range (k+1), |wcoeff J k b (Real.log (v:ℝ)/T J)| *
          (C b * T J * (J.D.q:ℝ)^b * ((u:ℝ)/K J)^m) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b hb => ?_)
        rw [← mul_sub,abs_mul]
        exact mul_le_mul_of_nonneg_left (hcb b hb J u hu hT hKJ).2 (abs_nonneg _)
    _ = (∑ b ∈ range (k+1), C b * (|wcoeff J k b (Real.log (v:ℝ)/T J)| * (J.D.q:ℝ)^b)) *
          (T J * ((u:ℝ)/K J)^m) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun b _ => by ring
    _ ≤ ((∑ b ∈ range (k+1), C b) *
          (∑ b ∈ range (k+1), |wcoeff J k b (Real.log (v:ℝ)/T J)| * (J.D.q:ℝ)^b)) *
          (T J * ((u:ℝ)/K J)^m) :=
        mul_le_mul_of_nonneg_right
          (sum_prod_le _ _ hC (fun b _ => by positivity)) (mul_nonneg hT0 hX)
    _ = _ := by ring

end QuadraticTwists.Arithmetic.RankDiagonalInner
