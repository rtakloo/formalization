import QuadraticTwists.Mollifier
import QuadraticTwists.Aggregate
import Mathlib.NumberTheory.Divisors

/-!
# Arithmetic errors of §2 and reductions of (2.1), (2.2) and (2.4)

The Petersson factors here are unnormalized. We use real parts throughout,
as in the paper after establishing reality. The convergence and positivity
of the integrals, the identification of the conditional Dirichlet limit
at one and the trace decomposition still have to be justified.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.TraceError
open Real Filter Finset Sieve Aggregate

/-- Euler's constant, specified by the sequence of partial sums. -/
def euler := limUnder atTop fun n : ℕ =>
  (∑ m ∈ Icc 1 n, 1 / (m:ℝ)) - Real.log n

def cq (D : Twist) := (D.q.totient : ℝ) / D.q

def Cq (J : Instance) :=
  deriv Real.Gamma (K J / 2) / Real.Gamma (K J / 2) +
  Real.log ((J.D.q:ℝ) / (2*Real.pi)) + euler +
  ∑ p ∈ J.D.q.primeFactors, Real.log p / ((p:ℝ)-1)

def tau (r : ℕ) : ℝ := r.divisorsAntidiagonal.card

def central (J : Instance) (i : Fin J.F.d) : ℝ := (J.X.central i).re

def harmonicKernel (F : Population) (i : Fin F.d) (x y : ℝ) : ℝ :=
  if h : 0 < y then
    ‖F.forms i ⟨(x:ℂ)+(y:ℂ)*Complex.I,by simpa using h⟩‖^2 *
      y^(2*F.halfWeight-2)
  else 0

def pNorm (F : Population) (i : Fin F.d) : ℝ :=
  ∫ x in (-(1/2):ℝ)..(1/2),
    ∫ y in Set.Ioi (√(1-x^2)), harmonicKernel F i x y

def weight (F : Population) (i : Fin F.d) : ℝ :=
  Real.Gamma (2*(F.halfWeight:ℝ)-1) /
    ((4*Real.pi)^(2*F.halfWeight-1) * pNorm F i)

def mean (F : Population) (f : Fin F.d → ℝ) := ∑ i, weight F i * f i

def firstMain (J : Instance) (r : ℕ) :=
  2*(J.D.value r).re / √(r:ℝ)
def squareMain (J : Instance) (r : ℕ) :=
  4*cq J.D*(J.D.value r).re*tau r / √(r:ℝ) * (Cq J - Real.log r / 2)

def firstError (J : Instance) (r : ℕ) :=
  mean J.F (fun i => eigen J.F i r * central J i) - firstMain J r
def squareError (J : Instance) (r : ℕ) :=
  mean J.F (fun i => eigen J.F i r * (central J i)^2) - squareMain J r

def partialL (P : Pair) (n : ℕ) :=
  ∑ m ∈ Icc 1 n, (P.D₁.value m * P.D₂.value m).re / (m:ℝ)

/-- Use ordered partial sums at one rather than absolute convergence. -/
def Lproduct (P : Pair) := limUnder atTop (partialL P)

def convolution (P : Pair) (r : ℕ) :=
  ∑ d ∈ r.divisorsAntidiagonal, (P.D₁.value d.1 * P.D₂.value d.2).re

def mixedMain (P : Pair) (r : ℕ) :=
  4*Lproduct P / √(r:ℝ) * convolution P r

def mixedError (P : Pair) (r : ℕ) :=
  mean P.F (fun i => eigen P.F i r * (P.X.central i).re * (P.Y.central i).re)
    - mixedMain P r

def period (P : Pair) : ℝ := Nat.lcm P.D₁.q P.D₂.q
def left (P : Pair) : Instance := ⟨P.F,P.D₁,P.X⟩


theorem log_symmetry (r : ℕ) :
    ∑ d ∈ r.divisorsAntidiagonal, Real.log d.1 = tau r * Real.log r / 2 := by
  have hc : (∑ d ∈ r.divisorsAntidiagonal, Real.log d.1) =
      ∑ d ∈ r.divisorsAntidiagonal, Real.log d.2 :=
    Finset.sum_bij' (fun d _ => d.swap) (fun d _ => d.swap)
      (fun _ hd => Nat.swap_mem_divisorsAntidiagonal.mpr hd)
      (fun _ hd => Nat.swap_mem_divisorsAntidiagonal.mpr hd)
      (fun d _ => d.swap_swap) (fun d _ => d.swap_swap) (fun _ _ => rfl)
  have hs : (∑ d ∈ r.divisorsAntidiagonal, Real.log d.1) +
      (∑ d ∈ r.divisorsAntidiagonal, Real.log d.2) = tau r * Real.log r := by
    rw [← Finset.sum_add_distrib]
    have hs' : ∀ d ∈ r.divisorsAntidiagonal,
        Real.log d.1 + Real.log d.2 = Real.log r := by
      intro d hd
      rw [← Real.log_mul (Nat.cast_ne_zero.mpr (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hd))
        (Nat.cast_ne_zero.mpr (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hd)),
        ← Nat.cast_mul,(Nat.mem_divisorsAntidiagonal.mp hd).1]
    rw [sum_congr rfl hs', sum_const,nsmul_eq_mul]
    rfl
  linarith only [hs,hc]

/-- After the diagonal and the zero frequency are combined, summing
the residues of §5 recovers the logarithmic main term of §2. -/
theorem square_residues (J : Instance) (r : ℕ) :
    (4*(J.D.value r).re / √(r:ℝ)) *
      (∑ d ∈ r.divisorsAntidiagonal, cq J.D * (Cq J - Real.log d.1)) = squareMain J r := by
  rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul,log_symmetry]
  unfold squareMain tau
  ring

theorem conductor_ge (D : Twist) : (1:ℝ) ≤ D.q := by exact_mod_cast D.positive

theorem period_ge (P : Pair) : 1 ≤ period P := by
  unfold period
  exact_mod_cast show 1 ≤ Nat.lcm P.D₁.q P.D₂.q from Nat.lcm_pos P.D₁.positive P.D₂.positive

/-- Real cutoff range (2.1), including the condition used before the
final summation to justify saddle-point analysis. -/
def InRange (J : Instance) (η R : ℝ) :=
  sign J.F J.D = 1 ∧ 1 ≤ R ∧
  (J.D.q:ℝ)^2*R ≤ K J ^ (1-η) ∧
  (J.D.q:ℝ)^(4/3:ℝ)*R ≤ K J ^ (2/3:ℝ)

theorem saddle_range {J : Instance} {η R : ℝ} (h : InRange J η R)
    {u v : ℕ} (hu : u ∈ indices R) (hv : v ∈ indices (R/u)) :
    (J.D.q:ℝ)^2*((u:ℝ)*v) ≤ K J ^ (1-η) := by
  have hR := h.2.1
  have hR' : 0 < R := by linarith
  have hu' := pos_index hu
  have hh := (le_div_iff₀ hu').mp (le_index hv (by positivity))
  rw [mul_comm] at hh
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans h.2.2.1

/-- The remaining trace construction is specific to this manuscript.
The constants and the lower threshold are uniform in twists and weights. -/
def SquareConstruction (η δ : ℝ) : Prop :=
  ∃ C K₀ : ℝ, 1 ≤ C ∧ ∀ J : Instance, K₀ ≤ K J → ∀ R : ℝ, InRange J η R →
    ∃ D : Expansion, Estimates D (squareError J) (K J) (J.D.q:ℝ) R (C * K J ^ δ)

def SquareConclusion (η ε : ℝ) : Prop :=
  ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → ∀ R : ℝ, InRange J η R →
    weighted R (squareError J) ≤ C * K J ^ (-(1/3:ℝ)+ε) * (J.D.q:ℝ)^(2/3:ℝ) * √R

theorem square_deduction {η ε : ℝ} (hε : 0 < ε)
    (H : SquareConstruction η (ε/2)) : SquareConclusion η ε := by
  obtain ⟨C,K₀,hC,h⟩ := H
  refine ⟨constant C,K₀,constant_pos hC,?_⟩
  intro J hj R hr
  obtain ⟨D,hD⟩ := h J hj R hr
  exact weighted_bound (weight_gt J).le (conductor_ge J.D) hr.2.1 hC hε hr.2.2.2 hD

/-- A fixed-pair construction must work for all instances with the
given two characters. The common period is independent of the weight. -/
def MixedConstruction (X Y : Twist) (δ : ℝ) : Prop :=
  ∃ C K₀ : ℝ, 1 ≤ C ∧ ∀ P : Pair, P.D₁ = X → P.D₂ = Y → K₀ ≤ K (left P) →
    ∀ R : ℝ, 1 ≤ R → R ≤ period P ^ (-(4/3:ℝ)) * K (left P) ^ (2/3:ℝ) →
      ∃ D : Expansion, Estimates D (mixedError P) (K (left P)) (period P) R
        (C * K (left P) ^ δ)

def MixedConclusion (X Y : Twist) (ε : ℝ) : Prop :=
  ∃ C K₀ : ℝ, 0 < C ∧ ∀ P : Pair, P.D₁ = X → P.D₂ = Y → K₀ ≤ K (left P) →
    ∀ R : ℝ, 1 ≤ R → R ≤ period P ^ (-(4/3:ℝ)) * K (left P) ^ (2/3:ℝ) →
      weighted R (mixedError P) ≤ C * K (left P) ^ (-(1/3:ℝ)+ε) * √R

theorem mixed_deduction {X Y : Twist} {ε : ℝ} (hε : 0 < ε)
    (H : MixedConstruction X Y (ε/2)) : MixedConclusion X Y ε := by
  obtain ⟨C,K₀,hC,h⟩ := H
  have hp : 0 < (Nat.lcm X.q Y.q:ℝ) := by exact_mod_cast Nat.lcm_pos X.positive Y.positive
  have hc := constant_pos hC
  refine ⟨constant C * (Nat.lcm X.q Y.q:ℝ)^(2/3:ℝ),K₀,by positivity,?_⟩
  intro P hx hy hk R hR hr
  obtain ⟨D,hD⟩ := h P hx hy hk R hR hr
  have hh := mixed_bound (weight_gt (left P)).le (period_ge P) hR hC hε hr hD
  rw [show period P = (Nat.lcm X.q Y.q:ℝ) by rw [period,hx,hy]] at hh
  exact hh


/-! ## The first moment of §5 -/

def trace (J : Instance) (r n : ℕ) :=
  mean J.F (fun i => eigen J.F i r * eigen J.F i n)

def coeffV (J : Instance) (V : ℕ → ℝ) (n : ℕ) :=
  2 * alpha J.D n * V n

def off (J : Instance) (r n : ℕ) :=
  trace J r n - if n = r then (1:ℝ) else 0

def FirstRange (J : Instance) (η : ℝ) (r : ℕ) :=
  sign J.F J.D = 1 ∧ 1 ≤ r ∧ (J.D.q:ℝ)*r ≤ K J ^ (1-η)

/-- Analytic input before summing (2.2). M is chosen sufficiently
large for the two shifts of the Mellin contour. Delta is the trace
computed with the actual weights, not a free variable. -/
structure FirstData (J : Instance) (V : ℕ → ℝ) (η A M C : ℝ) : Prop where
  afe : ∀ i : Fin J.F.d, HasSum (fun n => coeffV J V n * eigen J.F i n) (central J i)
  twist : ∀ n : ℕ, |alpha J.D n| ≤ 1
  bounded : ∀ n : ℕ, 0 < n → |V n| ≤ C
  high : ∀ n : ℕ, 0 < n →
    |V n| ≤ C * ((K J*J.D.q)/n) ^ M * ((K J*J.D.q)/n)^2
  low : ∀ r : ℕ, 0 < r → |V r - 1| ≤ C * ((r:ℝ)/(K J*J.D.q)) ^ M
  full : ∀ r n : ℕ, 1 ≤ (r:ℝ) → (r:ℝ) ≤ K J → 0 < n →
    |off J r n| ≤ C * √(n:ℝ)
  small : ∀ r n : ℕ, 1 ≤ (r:ℝ) → 0 < n → (r:ℝ)*n ≤ K J ^ (2-η/2) →
    |off J r n| ≤ C * K J ^ (-A-4)

variable {J : Instance} {r n : ℕ} {η A M C : ℝ} {V : ℕ → ℝ}

theorem first_ranges (hη : 0 < η) (hr : FirstRange J η r) :
    (1:ℝ) ≤ r ∧ (r:ℝ) ≤ K J ∧ (J.D.q:ℝ) ≤ K J ∧
    (r:ℝ)/(K J * J.D.q) ≤ K J ^ (-η/2) := by
  have hk := weight_gt J
  have hk' : 0 < K J := by linarith
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr.2.1
  have hq := conductor_ge J.D
  have hq' : 0 < (J.D.q:ℝ) := by linarith
  have h₁ := (le_mul_of_one_le_left (Nat.cast_nonneg r) hq).trans hr.2.2
  have h₂ := (le_mul_of_one_le_right (Nat.cast_nonneg J.D.q) hr').trans hr.2.2
  have h₃ : K J ^ (1-η) ≤ K J := by
    apply (Real.rpow_le_rpow_of_exponent_le hk.le (show 1-η ≤ 1 by linarith)).trans_eq
    exact Real.rpow_one _
  refine ⟨hr',h₁.trans h₃,h₂.trans h₃,?_⟩
  calc
    _ ≤ K J ^ (1-η) / K J :=
      (div_le_div_of_nonneg_right h₁ (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) hk' (le_mul_of_one_le_right hk'.le hq))
    _ = K J ^ (-η) := by rw [← Real.rpow_sub_one hk'.ne', show 1-η-1 = -η by ring]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hk.le (by linarith)

theorem cutoff (hη : 0 < η) (hr : FirstRange J η r) (hn : 0 < n)
    (hl : ¬ K J*J.D.q/n ≤ K J ^ (-η/2)) :
    (r:ℝ)*n ≤ K J ^ (2-η/2) ∧ (n:ℝ) ≤ (K J)^2 := by
  have hk := weight_gt J
  have hk' : 0 < K J := by linarith
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : K J ^ (-η/2) * n ≤ K J*J.D.q :=
    ((lt_div_iff₀ hn').mp (lt_of_not_ge hl)).le
  have hsmall : (r:ℝ)*n ≤ K J ^ (2-η/2) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < K J ^ (-η/2))
    calc
      _ = K J ^ (-η/2)*n*r := by ring
      _ ≤ (K J*J.D.q)*r := mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)
      _ ≤ K J * K J ^ (1-η) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hr.2.2 hk'.le
      _ = _ := by
        rw [mul_comm,← Real.rpow_add_one hk'.ne',← Real.rpow_add hk',
          show 1-η+1 = -η/2 + (2-η/2) by ring]
  refine ⟨hsmall,?_⟩
  have hr' := (first_ranges hη hr).1
  exact ((le_mul_of_one_le_left hn'.le hr').trans hsmall).trans
    ((Real.rpow_le_rpow_of_exponent_le hk.le (show 2-η/2 ≤ 2 by linarith)).trans_eq
      (Real.rpow_two _))

theorem pow_loss (hM : 0 < M) (hAM : A+4 ≤ η/2*M)
    {x : ℝ} (hx : 0 ≤ x) (h : x ≤ K J ^ (-η/2)) :
    x^M ≤ K J ^ (-A-4) := by
  have hk := weight_gt J
  apply (Real.rpow_le_rpow hx h hM.le).trans
  rw [← Real.rpow_mul (by linarith : 0 ≤ K J)]
  apply Real.rpow_le_rpow_of_exponent_le hk.le
  linarith


/-- A common summable majorant for the tail and the small-index range. -/
theorem majorant (hη : 0 < η) (hM : 0 < M) (hAM : A+4 ≤ η/2*M)
    (hC : 1 ≤ C) (hr : FirstRange J η r) (H : FirstData J V η A M C) (n : ℕ) :
    |coeffV J V n * off J r n| ≤ (2*C^2*K J ^ (-A))*decay n := by
  by_cases hn : n = 0
  · simp [hn,coeffV,alpha,decay]
  have hn' := Nat.pos_of_ne_zero hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hn0 : 0 < (n:ℝ) := by linarith
  have hsn : 1 ≤ √(n:ℝ) := Real.one_le_sqrt.mpr hn1
  have hc : 0 < C := by linarith
  have hk := weight_gt J
  have hk' : 0 < K J := by linarith
  obtain ⟨hr1,hrk,hqk,_⟩ := first_ranges hη hr
  have h₀ : K J ^ (-A-4) * (K J)^4 = K J ^ (-A) := by
    rw [show (-A-4:ℝ) = -A - (↑(4:ℕ):ℝ) by norm_num, Real.rpow_sub_natCast hk'.ne']
    field_simp
  have hmain : |V n| * |off J r n| ≤
      C^2*K J ^ (-A-4) * ((K J)^4/(n:ℝ)^2) * √(n:ℝ) := by
    by_cases h : K J*J.D.q/n ≤ K J ^ (-η/2)
    · have hq := mul_le_mul_of_nonneg_left hqk hk'.le
      have ht : (K J * J.D.q / n)^2 ≤ (K J)^4/(n:ℝ)^2 := by
        rw [div_pow]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact (pow_le_pow_left₀ (by positivity) hq 2).trans_eq (by ring)
      have hw := (H.high n hn').trans
        (mul_le_mul (mul_le_mul_of_nonneg_left (pow_loss hM hAM (by positivity) h) hc.le)
          ht (by positivity) (by positivity))
      exact (mul_le_mul hw (H.full r n hr1 hrk hn') (abs_nonneg _) (by positivity)).trans_eq
        (by ring)
    · obtain ⟨hrs,hns⟩ := cutoff hη hr hn' h
      have hratio : 1 ≤ (K J)^4/(n:ℝ)^2 := by
        rw [le_div_iff₀ (by positivity),one_mul]
        exact (pow_le_pow_left₀ (by positivity) hns 2).trans_eq (by ring)
      calc
        _ ≤ C * (C * K J ^ (-A-4)) :=
          mul_le_mul (H.bounded n hn') (H.small r n hr1 hn' hrs) (abs_nonneg _) hc.le
        _ = C^2*K J ^ (-A-4) := by ring
        _ ≤ C^2*K J ^ (-A-4) * ((K J)^4/(n:ℝ)^2) :=
          le_mul_of_one_le_right (by positivity) hratio
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hsn
  rw [coeffV,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc]
  have hδ : 2 * |alpha J.D n| ≤ 2 := mul_le_of_le_one_right (by norm_num) (H.twist n)
  apply (mul_le_mul hδ hmain (by positivity) (by norm_num)).trans_eq
  unfold decay
  rw [← h₀]
  have hs : 0 < √(n:ℝ) := by positivity
  field_simp
  ring_nf
  rw [Real.sq_sqrt hn0.le]
  ring

theorem series_majorant {f : ℕ → ℝ} {a c : ℝ} (hf : HasSum f a)
    (h : ∀ n, |f n| ≤ c * decay n) : |a| ≤ c * Z := by
  apply le_of_tendsto_of_tendsto' hf.tendsto_sum_nat.abs
    (decay_summable.hasSum.mul_left c).tendsto_sum_nat
  intro n
  exact (abs_sum_le_sum_abs f _).trans (sum_le_sum fun i _ => h i)

theorem first_series (H : FirstData J V η A M C) (r : ℕ) :
    HasSum (fun n => coeffV J V n * trace J r n)
      (mean J.F (fun i => eigen J.F i r * central J i)) := by
  have hs := hasSum_sum (s := (univ : Finset (Fin J.F.d)))
    (f := fun i n => weight J.F i * (eigen J.F i r * (coeffV J V n * eigen J.F i n)))
    (a := fun i => weight J.F i * (eigen J.F i r * central J i))
    (fun i _ => ((H.afe i).mul_left (eigen J.F i r)).mul_left (weight J.F i))
  convert hs using 1
  funext n
  unfold trace mean
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem twisted_tail (hη : 0 < η) (hM : 0 < M) (hAM : A+4 ≤ η/2*M)
    (hC : 1 ≤ C) (hr : FirstRange J η r) (H : FirstData J V η A M C) :
    |mean J.F (fun i => eigen J.F i r * central J i) - coeffV J V r| ≤
    2*C^2*K J ^ (-A) * Z := by
  have hs := (first_series H r).sub (hasSum_ite_eq r (coeffV J V r))
  apply series_majorant hs
  intro n
  have hh := majorant hη hM hAM hC hr H n
  rw [off,mul_sub] at hh
  by_cases e : n = r
  · simpa [e] using hh
  · simpa [e] using hh


theorem first_finite (hη : 0 < η) (hM : 0 < M) (hAM : A+4 ≤ η/2*M)
    (hC : 1 ≤ C) (hr : FirstRange J η r) (H : FirstData J V η A M C) :
    |firstError J r| ≤ (2*C^2*Z + 2*C) * K J ^ (-A) := by
  have ht := twisted_tail hη hM hAM hC hr H
  have hk := weight_gt J
  have hk' : 0 < K J := by linarith
  have hc : 0 < C := by linarith
  have hd : |coeffV J V r - firstMain J r| ≤ 2*C * K J ^ (-A) := by
    have hp := pow_loss hM hAM (by positivity) (first_ranges hη hr).2.2.2
    have hv := (H.low r hr.2.1).trans (mul_le_mul_of_nonneg_left
      (hp.trans (Real.rpow_le_rpow_of_exponent_le hk.le
        (show -A-4 ≤ -A by linarith))) hc.le)
    rw [show coeffV J V r - firstMain J r = 2*alpha J.D r*(V r-1) by
      unfold coeffV firstMain alpha; ring]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hδ : 2 * |alpha J.D r| ≤ 2 := mul_le_of_le_one_right (by norm_num) (H.twist r)
    exact (mul_le_mul hδ hv (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  unfold firstError
  apply (abs_sub_le _ (coeffV J V r) _).trans
  exact (add_le_add ht hd).trans_eq (by ring)

/-- Construction required in §5. M is quantified before the constants.
They may depend on M, η and A, independently of J and r. -/
def FirstConstruction (η A : ℝ) : Prop :=
  ∀ M : ℝ, 2 < M → ∃ C K₀ : ℝ, 1 ≤ C ∧
    ∀ J : Instance, sign J.F J.D = 1 → K₀ ≤ K J →
      ∃ V : ℕ → ℝ, FirstData J V η A M C

def FirstConclusion (η A : ℝ) : Prop :=
  ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → ∀ r : ℕ, FirstRange J η r →
    |firstError J r| ≤ C * K J ^ (-A)

theorem first_deduction (hη : 0 < η) (hA : 0 < A) (H : FirstConstruction η A) :
    FirstConclusion η A := by
  let M := (A+4)/(η/2)+2
  have hp : 0 < (A+4)/(η/2) := by positivity
  have hm : 2 < M := by unfold M; linarith
  have hAM : A+4 ≤ η/2*M := by
    unfold M
    rw [mul_add,mul_div_cancel₀ _ (by positivity : η/2 ≠ 0)]
    linarith
  obtain ⟨C,K₀,hC,h⟩ := H M hm
  have hz := Z_nonneg
  have hc : 0 < C := by linarith
  refine ⟨2*C^2*Z + 2*C,K₀,by positivity,?_⟩
  intro J hj r hr
  obtain ⟨V,hv⟩ := h J hr.1 hj
  exact first_finite hη (by linarith : 0 < M) hAM hC hr hv

end QuadraticTwists.Arithmetic.TraceError

