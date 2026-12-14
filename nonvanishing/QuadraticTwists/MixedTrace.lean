import QuadraticTwists.ApplyPoisson
import QuadraticTwists.Primitive
import QuadraticTwists.Diagonal
import QuadraticTwists.Projected

/-!
# The mixed trace for two distinct admissible twists, §9

Use the larger conductor in the first variable and keep the cutoff
um < N, n < N after the Hecke substitution. The zero frequency in
the common period is identically zero for every modulus.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.MixedTrace
open Filter Topology Real Finset Sieve Functional TraceError SecondStart
open DoublePoisson
variable (P : Pair)

def ψ (m : ℕ) := (P.D₁.value m * P.D₂.value m).re
def term (u v m : ℕ) :=
  ψ P m / (m:ℝ) * V (left P) (u*m) * V (Joint.second P) (v*m)

def constant (u v : ℕ) := alpha P.D₁ u * alpha P.D₂ v
def main (r : ℕ) :=
  4 * ∑ u ∈ r.divisors, constant P u (r/u) * ∑' m, term P u (r/u) m

def error (r : ℕ) := main P r - mixedMain P r

def outcome (r : ℕ) :=
  mean P.F (fun i => eigen P.F i r * (P.X.central i).re * (P.Y.central i).re)

def block (r N : ℕ) :=
  4 * ∑ u ∈ r.divisors, alpha P.D₁ u * ∑ m ∈ SecondStart.support u N, ∑ n ∈ range N,
      piece (left P) u m * (alpha P.D₂ n * V (Joint.second P) n) * trace (left P) (r/u*m) n

def diagonal (r N : ℕ) :=
  4 * ∑ u ∈ r.divisors, constant P u (r/u) *
    ∑ m ∈ Diagonal.window u (r/u) N, term P u (r/u) m

def outside (r N : ℕ) :=
  4 * ∑ u ∈ r.divisors, alpha P.D₁ u * ∑ m ∈ SecondStart.support u N, ∑ n ∈ range N,
      piece (left P) u m * (alpha P.D₂ n * V (Joint.second P) n) * off (left P) (r/u*m) n

theorem finite (H : Hecke) (r N : ℕ) (hr : 0 < r) :
    mean P.F (fun i => eigen P.F i r * partialValue (left P) i N *
      partialValue (Joint.second P) i N) = block P r N := by
  unfold block trace mean
  have h (i : Fin P.F.d) := SecondStart.insert (left P) H i N r hr
  change ∀ i : Fin P.F.d, eigen P.F i r * partialValue (left P) i N = _ at h
  simp_rw [h,partialValue]
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  simp_rw [sum_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by dsimp only [coeffV,left,Joint.second]; ring

theorem block_limit (H : FirstMoment.External) (hh : Hecke) (r : ℕ) (hr : 0 < r) :
    Tendsto (block P r) atTop (𝓝 (outcome P r)) := by
  have h := tendsto_finset_sum (univ : Finset (Fin P.F.d))
    (fun i _ => (((SecondStart.limit (left P) H P.admissible₁ i).const_mul
      (eigen P.F i r)).mul (SecondStart.limit (Joint.second P) H P.admissible₂ i)).const_mul
        (weight P.F i))
  exact h.congr fun N => finite P hh r N hr

theorem alpha_product (m : ℕ) :
    alpha P.D₁ m * alpha P.D₂ m = ψ P m / m := by
  rw [alpha,alpha,div_mul_div_comm,← sq,Real.sq_sqrt (by positivity)]
  unfold ψ
  rw [FirstMoment.chi_real P.D₁ m, FirstMoment.chi_real P.D₂ m]
  simp

theorem diagonal_term (u v m : ℕ) :
    alpha P.D₁ u * (piece (left P) u m *
      (alpha P.D₂ (v*m) * V (Joint.second P) (v*m))) =
    constant P u v * term P u v m := by
  rw [SecondStart.piece,alpha_mul P.D₂ v m,constant,term,← alpha_product]
  dsimp only [left]
  ring

theorem split_trace (r N : ℕ) : block P r N = diagonal P r N + outside P r N := by
  unfold block diagonal outside off
  rw [← mul_add,← sum_add_distrib]
  refine congrArg ((4:ℝ) * ·) (sum_congr rfl ?_)
  intro u hu
  rw [Diagonal.window,sum_filter,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  simp_rw [mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero]
  simp only [sum_ite_eq',mem_range,mul_sub]
  have hd := diagonal_term P u (r/u) m
  by_cases hh : r/u*m < N
  · simp only [hh,if_true]
    linarith only [hd]
  · simp [hh]

theorem summable_term {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    Summable (term P u v) := by
  let J := left P
  let L := Joint.second P
  have hs := ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left
    (Diagonal.mass J)).mul_right (Diagonal.mass L)
  refine Summable.of_norm_bounded _ hs ?_
  intro m
  rw [Real.norm_eq_abs,term,← alpha_product,abs_mul,abs_mul,abs_mul]
  by_cases hm : m = 0
  · simp [hm,alpha]
  have h : (1:ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have ha := mul_le_one₀ (FirstMoment.character P.D₁ m) (abs_nonneg _) (FirstMoment.character P.D₂ m)
  have hb := (mul_le_of_le_one_left (abs_nonneg _) ha).trans
    (Diagonal.v_bound J hu (Nat.pos_of_ne_zero hm))
  have hc := (Diagonal.v_bound L hv (Nat.pos_of_ne_zero hm)).trans
    (mul_le_of_le_one_right (Diagonal.mass_nonneg L) ((div_le_one (by positivity)).mpr
      (one_le_pow₀ h)))
  exact mul_le_mul hb hc (abs_nonneg _) ((by positivity : 0 ≤ |alpha P.D₁ m| * |alpha P.D₂ m| *
    |V (left P) (u*m)|).trans hb)

theorem indices {r u : ℕ} (h : u ∈ r.divisors) : 0 < u ∧ 0 < r/u :=
  ⟨Nat.pos_of_mem_divisors h,Nat.div_pos (Nat.le_of_dvd
    (Nat.pos_of_ne_zero (Nat.mem_divisors.mp h).2) (Nat.mem_divisors.mp h).1)
      (Nat.pos_of_mem_divisors h)⟩

theorem diagonal_limit (r : ℕ) : Tendsto (diagonal P r) atTop (𝓝 (main P r)) := by
  unfold diagonal main
  apply Tendsto.const_mul
  apply tendsto_finset_sum
  intro u hu
  apply Tendsto.const_mul
  have h := (summable_term P (indices hu).1 (indices hu).2).hasSum
  unfold HasSum at h
  exact h.comp (Diagonal.exhaustive _ _)

theorem outside_limit (H : FirstMoment.External) (hh : Hecke) (r : ℕ) (hr : 0 < r) :
    Tendsto (outside P r) atTop (𝓝 (outcome P r - main P r)) := by
  have ht := (block_limit P H hh r hr).sub (diagonal_limit P r)
  exact ht.congr fun N => by rw [split_trace,add_sub_cancel_left]

theorem constant_eq (u v : ℕ) : constant P u v =
    (P.D₁.value u * P.D₂.value v).re / √((u*v:ℕ):ℝ) := by
  rw [constant,alpha,alpha,div_mul_div_comm,Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg _)]
  rw [FirstMoment.chi_real P.D₁ u,FirstMoment.chi_real P.D₂ v]
  simp

theorem constant_bound (u v : ℕ) : |constant P u v| ≤ 1 / √((u*v:ℕ):ℝ) := by
  rw [constant_eq,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul,Twist.value,Twist.value]
  exact mul_le_one₀ (P.D₁.χ.norm_le_one _) (norm_nonneg _) (P.D₂.χ.norm_le_one _)

theorem mixed_main (r : ℕ) :
    mixedMain P r = 4 * ∑ u ∈ r.divisors, constant P u (r/u) * Lproduct P := by
  unfold mixedMain convolution
  rw [Nat.sum_divisorsAntidiagonal (fun u v => (P.D₁.value u * P.D₂.value v).re),
    Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [constant_eq,Nat.mul_div_cancel' (Nat.mem_divisors.mp hu).1]
  ring

theorem error_formula (r : ℕ) :
    error P r = 4 * ∑ u ∈ r.divisors, constant P u (r/u) *
      ((∑' m, term P u (r/u) m) - Lproduct P) := by
  rw [error,main,mixed_main,← mul_sub,← sum_sub_distrib]
  exact congrArg ((4:ℝ) * ·) (sum_congr rfl fun _ _ => (mul_sub _ _ _).symm)

/-- The natural common period, before multiplication by the modulus c. -/
def Q := Nat.lcm P.D₁.q P.D₂.q

def lift (D : Twist) {N : ℕ} (h : D.q ∣ N) (hn : 0 < N) : Poisson.Period N (Gauss.data D) :=
  ⟨N/D.q,Nat.div_pos (Nat.le_of_dvd hn h) D.positive,(Nat.div_mul_cancel h).symm⟩

theorem Q_pos : 0 < Q P := Nat.lcm_pos P.D₁.positive P.D₂.positive

def firstPeriod : Poisson.Period (Q P) (Gauss.data P.D₁) :=
  lift P.D₁ (Nat.dvd_lcm_left _ _) (Q_pos P)
def secondPeriod : Poisson.Period (Q P) (Gauss.data P.D₂) :=
  lift P.D₂ (Nat.dvd_lcm_right _ _) (Q_pos P)

def originalSum (u v : ℕ) (p : ℕ × ℕ × ℕ) :=
  original (Gauss.data P.D₁) (Gauss.data P.D₂) v (p.1+1)
    (Kernel.F (left P) (Joint.second P) u v (p.1+1)) p.2

def full (u v : ℕ) (p : ℕ × ℕ × ℕ) :=
  OffSeries.outer (left P) * originalSum P u v p

theorem original_absolute (H : MellinBounds.Inputs) (hk : 6 ≤ K (left P))
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) : Summable (originalSum P u v) :=
  OffSeries.mixed_absolute (left P) (Joint.second P) _ _
    (Gauss.nat_value P.D₁) (Gauss.nat_value P.D₂) H hk hk hu hv

theorem absolute (H : MellinBounds.Inputs) (hk : 6 ≤ K (left P))
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) : Summable (full P u v) :=
  (original_absolute P H hk hu hv).mul_left _

theorem summand (u v k m n : ℕ) :
    full P u v (k,m,n) = ((piece (left P) u m *
      (alpha P.D₂ n * V (Joint.second P) n) : ℝ):ℂ) *
      Petersson.term (left P) (v*m) n (k+1) :=
  (OffSeries.mixed_summand (left P) (Joint.second P) (Gauss.data P.D₁) (Gauss.data P.D₂)
    (Gauss.nat_value P.D₁) (Gauss.nat_value P.D₂) u v (k+1) m n).symm

def tracePiece (u v : ℕ) (p : ℕ × ℕ) : ℂ :=
  ((piece (left P) u p.1 * (alpha P.D₂ p.2 * V (Joint.second P) p.2) *
    off (left P) (v*p.1) p.2 : ℝ) : ℂ)

def modTrace (u v : ℕ) := ∑' k : ℕ, ∑' p : ℕ × ℕ, full P u v (k,p)

def total (r : ℕ) := 4 * ∑ u ∈ r.divisors, (alpha P.D₁ u : ℂ) * modTrace P u (r/u)

theorem per_indices (H : FirstMoment.External) (hk : 6 ≤ K (left P))
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (p : ℕ × ℕ) :
    (∑' k, full P u v (k,p)) = tracePiece P u v p := by
  obtain ⟨m,n⟩ := p
  by_cases hm : m = 0
  · simp [tracePiece,summand,hm,SecondStart.piece,alpha]
  by_cases hn : n = 0
  · simp [tracePiece,summand,hn,alpha]
  have hs := (absolute P H.contour hk hu hv).prod_symm.prod_factor (m,n)
  apply tendsto_nhds_unique hs.hasSum.tendsto_sum_nat
  have h := H.petersson.formula (left P) (by linarith) (v*m) n
    (Nat.mul_pos hv (Nat.pos_of_ne_zero hm)) (Nat.pos_of_ne_zero hn)
  simpa only [tracePiece,Prod.swap_prod_mk,summand,Complex.ofReal_mul,Finset.mul_sum] using
    h.const_mul ((piece (left P) u m * (alpha P.D₂ n * V (Joint.second P) n) : ℝ):ℂ)

theorem reordered (H : FirstMoment.External) (hk : 6 ≤ K (left P))
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    HasSum (tracePiece P u v) (modTrace P u v) := by
  have hs := absolute P H.contour hk hu hv
  have ht : ∑' p : (ℕ × ℕ) × ℕ, full P u v p.swap = modTrace P u v := by
    rw [← show (∑' p, full P u v p) = modTrace P u v from hs.tsum_prod]
    exact (Equiv.prodComm (ℕ × ℕ) ℕ).tsum_eq (full P u v)
  rw [← ht]
  apply hs.prod_symm.hasSum.prod_fiberwise
  intro p
  rw [← per_indices P H hk hu hv p]
  exact (hs.prod_symm.prod_factor p).hasSum

theorem box_limit (H : FirstMoment.External) (hk : 6 ≤ K (left P))
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    Tendsto (fun N : ℕ => ∑ m ∈ SecondStart.support u N, ∑ n ∈ range N, tracePiece P u v (m,n))
      atTop (𝓝 (modTrace P u v)) := by
  have hs := reordered P H hk hu hv
  unfold HasSum at hs
  simpa only [Function.comp_def,sum_product] using hs.comp (OffSeries.rectangle u)

theorem outside_total (H : FirstMoment.External) (hk : 6 ≤ K (left P)) (r : ℕ) :
    Tendsto (fun N => (outside P r N : ℂ)) atTop (𝓝 (total P r)) := by
  have hs := tendsto_finset_sum r.divisors (fun u hu =>
    (box_limit P H hk (indices hu).1 (indices hu).2).const_mul (alpha P.D₁ u : ℂ))
  simpa only [total,outside,tracePiece,Complex.ofReal_mul,Complex.ofReal_sum,
    Complex.ofReal_ofNat] using hs.const_mul 4

variable {ι : Type} (T : Partition ι)

def wave (u v k : ℕ) (b : ι) (z : ℤ × ℤ) := packet T (left P) (Joint.second P)
  (firstPeriod P) (secondPeriod P) u v (k+1) b z

def packetSum (u v k : ℕ) := ∑' b, ∑' z, wave P T u v k b z
def waves (u v : ℕ) := ∑' k, packetSum P T u v k
def part (u v : ℕ) := 4 * (alpha P.D₁ u : ℂ) * OffSeries.outer (left P) * waves P T u v
def oscillation (r : ℕ) := ∑ u ∈ r.divisors, part P T u (r/u)

variable [Countable ι]

theorem pieces (A : Formula) (H : MellinBounds.Inputs)
    (hk : 6 ≤ K (left P)) (hlt : P.D₂.q < P.D₁.q)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (k : ℕ) :
    HasSum (fun b => ∑' z, wave P T u v k b z)
      (∑' p, originalSum P u v (k,p)) :=
  mixed_boxes (c:=k+1) T (left P) (Joint.second P) A H (firstPeriod P) (secondPeriod P)
    (Gauss.nat_value P.D₁) (Gauss.nat_value P.D₂) hk hk hu hv hlt

theorem unweighted (A : Formula) (H : MellinBounds.Inputs)
    (hk : 6 ≤ K (left P)) (hlt : P.D₂.q < P.D₁.q)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    HasSum (packetSum P T u v) (∑' k, ∑' p, originalSum P u v (k,p)) := by
  have hs := original_absolute P H hk hu hv
  exact hs.prod.hasSum.congr_fun (fun k => (pieces P T A H hk hlt hu hv k).tsum_eq)

theorem one_divisor (A : Formula) (H : MellinBounds.Inputs)
    (hk : 6 ≤ K (left P)) (hlt : P.D₂.q < P.D₁.q)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    4*((alpha P.D₁ u : ℂ) * modTrace P u v) = part P T u v := by
  rw [part,waves,(unweighted P T A H hk hlt hu hv).tsum_eq,modTrace]
  simp_rw [full,tsum_mul_left]
  ring

theorem all_divisors (A : Formula) (H : MellinBounds.Inputs)
    (hk : 6 ≤ K (left P)) (hlt : P.D₂.q < P.D₁.q) (r : ℕ) :
    total P r = oscillation P T r := by
  rw [total,oscillation,Finset.mul_sum]
  exact sum_congr rfl fun u hu => one_divisor P T A H hk hlt (indices hu).1 (indices hu).2

/-- The exact mixed error as the nonzero frequencies plus the
diagonal discrepancy in the normalization of §2. -/
theorem exact_split (A : Formula) (H : FirstMoment.External) (hh : Hecke)
    (hk : 6 ≤ K (left P)) (hlt : P.D₂.q < P.D₁.q) (r : ℕ) (hr : 0 < r) :
    (mixedError P r : ℂ) = oscillation P T r + (error P r : ℂ) := by
  have ht := tendsto_nhds_unique (outside_total P H hk r)
    ((Complex.continuous_ofReal.tendsto _).comp (outside_limit P H hh r hr))
  rw [all_divisors P T A H.contour hk hlt,Complex.ofReal_sub] at ht
  change ((outcome P r - mixedMain P r:ℝ):ℂ) = _
  rw [error,Complex.ofReal_sub,Complex.ofReal_sub]
  linear_combination -ht

end QuadraticTwists.Arithmetic.MixedTrace

namespace QuadraticTwists.Arithmetic.MixedTrace
open Filter Topology Real Finset Sieve TraceError SecondStart
open DoublePoisson
variable (P : Pair)

def complexMoment (r : ℕ) :=
  ∑ i, (weight P.F i:ℂ) * eigen P.F i r * P.X.central i * P.Y.central i

def complexMain (r : ℕ) :=
  4*(Lproduct P:ℂ) / (√(r:ℝ):ℂ) *
    ∑ d ∈ r.divisorsAntidiagonal, P.D₁.value d.1 * P.D₂.value d.2

theorem character_real (r : ℕ) :
    (convolution P r:ℂ) =
      ∑ d ∈ r.divisorsAntidiagonal, P.D₁.value d.1 * P.D₂.value d.2 := by
  rw [convolution,Complex.ofReal_sum]
  apply sum_congr rfl
  intro d _
  rw [FirstMoment.chi_real P.D₁ d.1,FirstMoment.chi_real P.D₂ d.2]
  simp

theorem real_error (H : FirstMoment.External) (r : ℕ) :
    complexMoment P r - complexMain P r = (mixedError P r:ℂ) := by
  have hl (i : Fin P.F.d) : ((P.X.central i).re:ℂ) = P.X.central i :=
    FirstMoment.center_real H (left P) P.admissible₁ i
  have hr (i : Fin P.F.d) : ((P.Y.central i).re:ℂ) = P.Y.central i :=
    FirstMoment.center_real H (Joint.second P) P.admissible₂ i
  unfold complexMoment complexMain mixedError mean mixedMain
  push_cast
  simp only [hl,hr,character_real,mul_assoc]

def swap : Pair where
  F := P.F
  D₁ := P.D₂
  D₂ := P.D₁
  distinct := Ne.symm P.distinct
  admissible₁ := P.admissible₂
  admissible₂ := P.admissible₁
  X := P.Y
  Y := P.X

theorem swap_twice : swap (swap P) = P := rfl

theorem swap_product : Lproduct (swap P) = Lproduct P := by
  have he : partialL (swap P) = partialL P := by
    funext N
    unfold partialL
    exact sum_congr rfl fun m _ => by dsimp only [swap]; rw [mul_comm]
  exact congrArg (limUnder atTop) he

theorem swap_convolution (r : ℕ) : convolution (swap P) r = convolution P r := by
  refine Finset.sum_bij' (fun d _ => d.swap) (fun d _ => d.swap)
    (fun d hd => Nat.swap_mem_divisorsAntidiagonal.mpr hd)
    (fun d hd => Nat.swap_mem_divisorsAntidiagonal.mpr hd)
    (fun d _ => d.swap_swap) (fun d _ => d.swap_swap) ?_
  intro d _
  dsimp only [swap,Prod.fst_swap,Prod.snd_swap]
  rw [mul_comm]

theorem swap_error (r : ℕ) : mixedError (swap P) r = mixedError P r := by
  unfold mixedError mixedMain
  rw [swap_product,swap_convolution]
  dsimp only [swap]
  congr 1
  refine congrArg (mean P.F) ?_
  funext i
  ring

theorem swap_period : period (swap P) = period P := by
  dsimp only [TraceError.period,swap]
  rw [Nat.lcm_comm]

theorem equality {ι : Type} [Countable ι] (T : Partition ι) (A : Formula)
    (H : FirstMoment.External) (hh : Hecke) (hk : 6 ≤ K (left P))
    (hlt : P.D₂.q < P.D₁.q) (r : ℕ) (hr : 0 < r) :
    complexMoment P r = complexMain P r + oscillation P T r + (error P r : ℂ) := by
  have h := exact_split P T A H hh hk hlt r hr
  rw [← real_error P H] at h
  linear_combination h

/-- For the same conductor and parity, there is at most one primitive
quadratic character. This is the corresponding specialization of the
classical parametrization by fundamental discriminants. -/
def Classification : Prop := ∀ X Y : Twist, X.q = Y.q → X.χ (-1) = Y.χ (-1) →
  X.value = Y.value

theorem unequal (h : Classification) : P.D₁.q ≠ P.D₂.q := by
  intro he
  apply P.distinct
  apply h _ _ he
  exact mul_left_cancel₀ (pow_ne_zero P.F.halfWeight (by norm_num : (-1:ℂ) ≠ 0))
    (P.admissible₁.trans P.admissible₂.symm)

theorem order_free {ι : Type} [Countable ι] (T : Partition ι) (A : Formula)
    (H : FirstMoment.External) (hh : Hecke) (hk : 6 ≤ K (left P))
    (h : Classification) (r : ℕ) (hr : 0 < r) :
    ∃ R : Pair, (R = P ∨ R = swap P) ∧ R.D₂.q < R.D₁.q ∧
      complexMoment P r = complexMain P r + oscillation R T r + (error R r : ℂ) := by
  rcases lt_or_gt_of_ne (unequal P h) with hlt|hlt
  · refine ⟨swap P,Or.inr rfl,hlt,?_⟩
    have he := exact_split (swap P) T A H hh hk hlt r hr
    rw [swap_error,← real_error P H] at he
    linear_combination he
  exact ⟨P,Or.inl rfl,hlt,equality P T A H hh hk hlt r hr⟩

theorem swap_conclusion {X Y : Twist} {ε : ℝ}
    (h : MixedConclusion X Y ε) : MixedConclusion Y X ε := by
  obtain ⟨C,K₀,hC,hK⟩ := h
  refine ⟨C,K₀,hC,?_⟩
  intro R h₁ h₂ hk S hS hS'
  have hr := hK (swap R) h₂ h₁ hk S hS (by rwa [swap_period])
  rw [funext (swap_error R)] at hr
  exact hr

end QuadraticTwists.Arithmetic.MixedTrace
