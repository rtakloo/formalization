import HilbertTTBoxSaving

/-! §27, v1 lines 6459–6463. Sum the cost of the logarithmically many
boxes and the dyadic intervals in T. The square roots of the dyadic
scales form a geometric series and the logarithms are absorbed in K^τ.
Auxiliary exponents η/3 give the exponent −1/3+η. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset Real
open scoped Classical
set_option maxHeartbeats 1000000

theorem tt_dyadic_sqrt_sum (n : ℕ) :
    ∑ i ∈ range (n+1), ((2:ℝ)^i)^((1:ℝ)/2) ≤
      (2+(2:ℝ)^((1:ℝ)/2))*((2:ℝ)^n)^((1:ℝ)/2) := by
  have hsq : (2:ℝ)^((1:ℝ)/2)*(2:ℝ)^((1:ℝ)/2) = 2 := by
    rw [← rpow_add zero_lt_two]
    norm_num
  have hp (i : ℕ) : ((2:ℝ)^i)^((1:ℝ)/2) = ((2:ℝ)^((1:ℝ)/2))^i := by
    rw [← rpow_natCast,← rpow_mul zero_le_two,mul_comm,rpow_mul zero_le_two,rpow_natCast]
  simp only [hp]
  induction n with
  | zero =>
    simp only [zero_add,range_one,sum_singleton,pow_zero,mul_one]
    linarith [rpow_nonneg zero_le_two ((1:ℝ)/2)]
  | succ n ih =>
    rw [sum_range_succ]
    have e : (2+(2:ℝ)^((1:ℝ)/2))*((2:ℝ)^((1:ℝ)/2))^n+((2:ℝ)^((1:ℝ)/2))^(n+1) =
        (2+(2:ℝ)^((1:ℝ)/2))*((2:ℝ)^((1:ℝ)/2))^(n+1) := by
      rw [pow_succ]
      linear_combination (-(((2:ℝ)^((1:ℝ)/2))^n))*hsq
    exact le_of_le_of_eq (add_le_add_right ih _) e

theorem tt_quarter_sum {ι : Type} (K R ε τ D Nb : ℝ) (q n : ℕ)
    (hK : 1 ≤ K) (hτ : 0 < τ) (hD : 0 ≤ D) (hNb : 0 ≤ Nb) (hn : (2:ℝ)^n ≤ R)
    (s : ℕ → Finset ι) (cost : ℕ → ι → ℝ)
    (hcard : ∀ i ≤ n, ((s i).card:ℝ) ≤ Nb*(1+Real.log K)^q)
    (hcost : ∀ i ≤ n, ∀ β ∈ s i,
      cost i β ≤ D*(K^(-(1:ℝ)/3+ε+τ)*((2:ℝ)^i)^((1:ℝ)/2))) :
    ∑ i ∈ range (n+1), ∑ β ∈ s i, cost i β ≤
      (2+(2:ℝ)^((1:ℝ)/2))*D*Nb*(1+(q:ℝ)/τ)^q*(K^(-(1:ℝ)/3+ε+2*τ)*R^((1:ℝ)/2)) := by
  have hk0 := zero_lt_one.trans_le hK
  have hKe : 0 < K^(-(1:ℝ)/3+ε+τ) := rpow_pos_of_pos hk0 _
  have hlog := tt_log_power hK hτ q
  have hl0 : 0 ≤ (1+Real.log K)^q := pow_nonneg (by linarith [Real.log_nonneg hK]) _
  have hq0 : 0 ≤ (1+(q:ℝ)/τ)^q := by positivity
  have h2 (i : ℕ) : 0 ≤ ((2:ℝ)^i)^((1:ℝ)/2) := rpow_nonneg (by positivity) _
  have hR : ((2:ℝ)^n)^((1:ℝ)/2) ≤ R^((1:ℝ)/2) :=
    rpow_le_rpow (by positivity) hn (by norm_num)
  have hin : ∀ i ∈ range (n+1), ∑ β ∈ s i, cost i β ≤
      Nb*(1+Real.log K)^q*D*K^(-(1:ℝ)/3+ε+τ)*((2:ℝ)^i)^((1:ℝ)/2) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hb : 0 ≤ D*(K^(-(1:ℝ)/3+ε+τ)*((2:ℝ)^i)^((1:ℝ)/2)) :=
      mul_nonneg hD (mul_nonneg hKe.le (h2 i))
    calc
      _ ≤ (s i).card • (D*(K^(-(1:ℝ)/3+ε+τ)*((2:ℝ)^i)^((1:ℝ)/2))) :=
        sum_le_card_nsmul _ _ _ (hcost i hi')
      _ = ((s i).card:ℝ)*(D*(K^(-(1:ℝ)/3+ε+τ)*((2:ℝ)^i)^((1:ℝ)/2))) := nsmul_eq_mul _ _
      _ ≤ Nb*(1+Real.log K)^q*(D*(K^(-(1:ℝ)/3+ε+τ)*((2:ℝ)^i)^((1:ℝ)/2))) :=
        mul_le_mul_of_nonneg_right (hcard i hi') hb
      _ = _ := by ring
  have hpre : 0 ≤ Nb*(1+Real.log K)^q*D*K^(-(1:ℝ)/3+ε+τ) :=
    mul_nonneg (mul_nonneg (mul_nonneg hNb hl0) hD) hKe.le
  have eK : K^(-(1:ℝ)/3+ε+2*τ) = K^(-(1:ℝ)/3+ε+τ)*K^τ := by
    rw [← rpow_add hk0]
    congr 1
    ring
  calc
    _ ≤ ∑ i ∈ range (n+1),
        Nb*(1+Real.log K)^q*D*K^(-(1:ℝ)/3+ε+τ)*((2:ℝ)^i)^((1:ℝ)/2) := sum_le_sum hin
    _ = Nb*(1+Real.log K)^q*D*K^(-(1:ℝ)/3+ε+τ) *
        ∑ i ∈ range (n+1), ((2:ℝ)^i)^((1:ℝ)/2) := by rw [mul_sum]
    _ ≤ Nb*(1+Real.log K)^q*D*K^(-(1:ℝ)/3+ε+τ) *
        ((2+(2:ℝ)^((1:ℝ)/2))*R^((1:ℝ)/2)) :=
      mul_le_mul_of_nonneg_left ((tt_dyadic_sqrt_sum n).trans
        (mul_le_mul_of_nonneg_left hR (by positivity))) hpre
    _ = (1+Real.log K)^q*(Nb*D*K^(-(1:ℝ)/3+ε+τ) *
        ((2+(2:ℝ)^((1:ℝ)/2))*R^((1:ℝ)/2))) := by ring
    _ ≤ ((1+(q:ℝ)/τ)^q*K^τ)*(Nb*D*K^(-(1:ℝ)/3+ε+τ) *
        ((2+(2:ℝ)^((1:ℝ)/2))*R^((1:ℝ)/2))) :=
      mul_le_mul_of_nonneg_right hlog (mul_nonneg (mul_nonneg (mul_nonneg hNb hD) hKe.le)
        (mul_nonneg (by positivity) (rpow_nonneg (le_trans (by positivity) hn) _)))
    _ = _ := by rw [eK]; ring

theorem tt_quarter_exponent {ι : Type} (K R η D Nb : ℝ) (q n : ℕ)
    (hK : 1 ≤ K) (hη : 0 < η) (hD : 0 ≤ D) (hNb : 0 ≤ Nb) (hn : (2:ℝ)^n ≤ R)
    (s : ℕ → Finset ι) (cost : ℕ → ι → ℝ)
    (hcard : ∀ i ≤ n, ((s i).card:ℝ) ≤ Nb*(1+Real.log K)^q)
    (hcost : ∀ i ≤ n, ∀ β ∈ s i,
      cost i β ≤ D*(K^(-(1:ℝ)/3+η/3+η/3)*((2:ℝ)^i)^((1:ℝ)/2))) :
    ∑ i ∈ range (n+1), ∑ β ∈ s i, cost i β ≤
      (2+(2:ℝ)^((1:ℝ)/2))*D*Nb*(1+(q:ℝ)/(η/3))^q*(K^(-(1:ℝ)/3+η)*R^((1:ℝ)/2)) := by
  have h := tt_quarter_sum K R (η/3) (η/3) D Nb q n hK (by positivity) hD hNb hn s cost
    hcard hcost
  have e : -(1:ℝ)/3+η/3+2*(η/3) = -(1:ℝ)/3+η := by ring
  rwa [e] at h

end QuadraticTwists.Hilbert.Hecke
