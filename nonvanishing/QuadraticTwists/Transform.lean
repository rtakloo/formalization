import QuadraticTwists.MainTerm
import QuadraticTwists.ApplyPoisson

/-! # The square trace after two Poisson summations
For each modulus sum the nonzero Fourier series on each smooth
piece, then reassemble the pieces, and only then add the moduli. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Transform
open Real Finset Filter Topology Poisson DoublePoisson
open Sieve TraceError SecondStart OffSeries
variable {ι : Type} (T : Partition ι) (J : Instance)

def datum := Gauss.data J.D

def coeff (v c : ℕ) : ℂ := if h : c = 0 then 0 else
  haveI : NeZero c := ⟨h⟩
  P c (individual (datum J)) (individual (datum J)) v 0 0

theorem coeff_pos (v c : ℕ) [NeZero c] :
    coeff J v c = P c (individual (datum J)) (individual (datum J)) v 0 0 := by
  rw [coeff,dif_neg (NeZero.ne c)]

def wave (u v k : ℕ) (b : ι) (z : ℤ × ℤ) :=
  packet T J J (individual (datum J)) (individual (datum J)) u v (k+1) b z

def term (u v k : ℕ) := ∑' b, ∑' z, wave T J u v k b z
def waves (u v : ℕ) := ∑' k, term T J u v k
def part (u v : ℕ) := 4 * (alpha J.D u : ℂ) * outer J * waves T J u v
def oscillation (r : ℕ) := ∑ u ∈ r.divisors, part T J u (r/u)

theorem coeff_sum (v : ℕ) :
    HasSum (fun k : ℕ => coeff J v (k+1)) (coeff J v J.D.q) := by
  apply (hasSum_ite_eq J.D.q.pred (coeff J v J.D.q)).congr_fun
  intro k
  have he : J.D.q.pred + 1 = J.D.q := Nat.succ_pred_eq_of_pos J.D.positive
  by_cases h : k = J.D.q.pred
  · rw [if_pos h,h,he]
  rw [if_neg h, coeff_pos]
  apply other_moduli
  change k+1 ≠ J.D.q
  omega

variable [Countable ι]

theorem unweighted (A : Formula) (H : MellinBounds.Inputs) (hk : 6 ≤ K J)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    HasSum (term T J u v)
      ((∑' k : ℕ, ∑' p, original (datum J) (datum J) v (k+1)
        (Kernel.F J J u v (k+1)) p) - coeff J v J.D.q * (Complement.I₀ J u v:ℂ)) := by
  have hs := original_absolute J (datum J) (Gauss.nat_value J.D) H hk hu hv
  apply (hs.prod.hasSum.sub ((coeff_sum J v).mul_right (Complement.I₀ J u v:ℂ))).congr_fun
  intro k
  rw [coeff_pos]
  exact (square_boxes (c:=k+1) T J A H (individual (datum J))
    (Gauss.nat_value J.D) rfl hk hu hv).tsum_eq


theorem zero_term (H : MellinBounds.Inputs) (Hd : Complement.DLMF)
    (hk : 6 ≤ K J) (hs : sign J.F J.D = 1)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    4 * (alpha J.D u : ℂ) * outer J * coeff J v J.D.q * (Complement.I₀ J u v:ℂ) =
      (Diagonal.prefactor J (u*v) * (cq J.D * Diagonal.integral J u v):ℝ) := by
  letI : NeZero J.D.q := ⟨J.D.positive.ne'⟩
  letI : NeZero (datum J).q := ⟨J.D.positive.ne'⟩
  have hh : (-1:ℂ)^J.F.halfWeight * (datum J).χ (-1) = 1 := by
    rw [datum,Gauss.neg_one]
    exact hs
  have he := Complement.contribution J (datum J) rfl hh hu hv (by linarith) Hd H
  rw [← Nat.cast_mul, ← Nat.cast_mul] at he
  rw [coeff_pos,Diagonal.prefactor,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_ofNat,
    char_eq J (datum J) (Gauss.nat_value _),char_eq J (datum J) (Gauss.nat_value _)]
  unfold outer Diagonal.integral
  simp only [← mul_div_assoc,← mul_assoc] at he ⊢
  exact he


theorem one_divisor (A : Formula) (H : MellinBounds.Inputs) (Hd : Complement.DLMF)
    (hk : 6 ≤ K J) (hs : sign J.F J.D = 1)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    4*((alpha J.D u : ℂ) * ∑' k : ℕ, kernel J u v (k+1)) =
      part T J u v + (Diagonal.prefactor J (u*v) * (cq J.D * Diagonal.integral J u v):ℝ) := by
  rw [← zero_term J H Hd hk hs hu hv,part,waves,(unweighted T J A H hk hu hv).tsum_eq]
  simp_rw [kernel_original J (datum J) (Gauss.nat_value J.D),tsum_mul_left]
  ring

theorem all_divisors (A : Formula) (H : MellinBounds.Inputs) (Hd : Complement.DLMF)
    (hk : 6 ≤ K J) (hs : sign J.F J.D = 1) (r : ℕ) :
    total J r = oscillation T J r + (Diagonal.zero J r:ℂ) := by
  rw [total,oscillation,Diagonal.zero,Finset.mul_sum,Finset.mul_sum,Complex.ofReal_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun u hu => ?_
  have hu' := Nat.pos_of_mem_divisors hu
  have hv := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hu).2)
    (Nat.mem_divisors.mp hu).1) hu'
  rw [one_divisor T J A H Hd hk hs hu' hv,Nat.mul_div_cancel' (Nat.mem_divisors.mp hu).1]


/-- Exact separation of the square error into an oscillatory expression
and the combined diagonal error. -/
theorem exact_split (A : Formula) (H : FirstMoment.External) (hh : Hecke)
    (Hd : Complement.DLMF) (hk : 6 ≤ K J) (hs : sign J.F J.D = 1)
    (r : ℕ) (hr : 0 < r) :
    (squareError J r : ℂ) = oscillation T J r + (Diagonal.error J r : ℂ) := by
  have ht := tendsto_nhds_unique (OffSeries.limit J H hk r)
    ((Complex.continuous_ofReal.tendsto _).comp (Diagonal.off_limit J H hh hs r hr))
  rw [all_divisors T J A H.contour Hd hk hs] at ht
  rw [Complex.ofReal_sub] at ht
  rw [squareError,Diagonal.error,Complex.ofReal_sub,Complex.ofReal_sub,Complex.ofReal_add]
  linear_combination -ht

end QuadraticTwists.Arithmetic.Transform
