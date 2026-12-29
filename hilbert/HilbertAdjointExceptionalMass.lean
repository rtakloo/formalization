import HilbertAdjointExceptional
import HilbertAdjointEventError
import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! §29 lines 6905–6919. Combine the cardinality and individual-mass
bounds on the exceptional rows. The constants are uniform in the
individual real weights, with the Euler cutoff held fixed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter Topology Real
open scoped Classical
variable {F ι : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F

theorem adjoint_density_height {K : ℝ} (hk : 3 ≤ K) : 2 ≤ 2 * log K ^ 2 := by
  have h : 1 ≤ log K := (le_log_iff_exp_le (by linarith)).mpr (by linarith [exp_one_lt_d9])
  nlinarith

def adjointCutoffCap (S : Finset P) (R : ℝ) :=
  ∏ w ∈ adjointCutoff S R \ S, (1+(adjointQ w)⁻¹)/(1-(adjointQ w)⁻¹)^2

theorem adjoint_exceptional_mass (S : Finset P) (R K c H D : ℝ)
    (hk : 3 ≤ K) (hc : 0 ≤ c) (hd : 0 ≤ D)
    (k : V → ℕ) (hmin : ∀ v, 4 ≤ k v) (hK : ∏ v, (k v:ℝ) = K)
    (X : Finset ι) (hX : (X.card:ℝ) ≤ H * K^(1/16:ℝ))
    (d W : ι → ℝ) (x : ι → P → ℝ)
    (hp : ∀ i ∈ X, 0 ≤ d i)
    (hw : ∀ i ∈ X, d i * W i = c / (∏ v, ((k v:ℝ)-1)))
    (hi : ∀ i ∈ X, d i ≤ D * log K / K^(1/8:ℝ))
    (ht : ∀ i ∈ X, ∀ w ∈ adjointCutoff S R \ S, |x i w| ≤ 2) :
    (0 ≤ ∑ i ∈ X, d i * W i) ∧
    (∑ i ∈ X, d i * W i) ≤ (H * c * 2^Fintype.card V) / K^(15/16:ℝ) ∧
    (0 ≤ ∑ i ∈ X, d i * adjointCorrection S R (x i)) ∧
    (∑ i ∈ X, d i * adjointCorrection S R (x i)) ≤
      (H * D * adjointCutoffCap S R) * (log K / K^(1/16:ℝ)) := by
  have h0 : 0 < K := by linarith
  have hl : 0 ≤ log K := log_nonneg (by linarith)
  have hv (v : V) : (4:ℝ) ≤ k v := by exact_mod_cast hmin v
  have hden : 0 < ∏ v, ((k v:ℝ)-1) := prod_pos fun v _ => by linarith [hv v]
  have hcomp : K ≤ 2^Fintype.card V * ∏ v, ((k v:ℝ)-1) := by
    rw [← hK,← card_univ,← prod_const,← prod_mul_distrib]
    exact prod_le_prod (fun _ _ => by positivity) (fun v _ => by linarith [hv v])
  have hcap : 0 ≤ adjointCutoffCap S R :=
    prod_nonneg fun w _ => by unfold adjointQ; positivity
  have bound (i) (h : i ∈ X) (w) (u : w ∈ adjointCutoff S R \ S) :=
    adjoint_weight_bound (adjointQ w) (x i w)
      (by unfold adjointQ; exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
      (ht i h w u)
  have pp (i) (h : i ∈ X) : 0 ≤ adjointCorrection S R (x i) :=
    prod_nonneg fun w u => (bound i h w u).1.le
  refine ⟨sum_nonneg fun i h => by rw [hw i h]; positivity,?_,
    sum_nonneg fun i h => mul_nonneg (hp i h) (pp i h),?_⟩
  · have h : c / (∏ v, ((k v:ℝ)-1)) ≤ c * 2^Fintype.card V / K := by
      rw [div_le_div_iff₀ hden h0,mul_assoc]
      exact mul_le_mul_of_nonneg_left hcomp hc
    refine (sum_le_sum (s := X) (fun i u => (hw i u).le.trans h)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hX (by positivity : 0 ≤ c * 2^Fintype.card V / K)).trans_eq ?_
    have e : K = K^(1/16:ℝ)*K^(15/16:ℝ) := by rw [← rpow_add h0]; norm_num
    conv => lhs; rhs; rhs; rw [e]
    field_simp
    ring
  · have h (i) (u : i ∈ X) : d i * adjointCorrection S R (x i) ≤
        (D * log K / K^(1/8:ℝ)) * adjointCutoffCap S R :=
      mul_le_mul (hi i u) (prod_le_prod (fun w hw => (bound i u w hw).1.le)
        (fun w hw => (bound i u w hw).2)) (pp i u) (by positivity)
    refine (sum_le_sum h).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hX (show 0 ≤ (D * log K / K^(1/8:ℝ)) *
      adjointCutoffCap S R by positivity)).trans_eq ?_
    rw [show K^(1/8:ℝ) = K^(1/16:ℝ)*K^(1/16:ℝ) by rw [← rpow_add h0]; norm_num]
    field_simp
    ring

/-- Apply the finite bounds at fixed R along any admissible sequence. -/
theorem adjoint_exceptional_limits (S : Finset P) (R c H D : ℝ)
    (K : ℕ → ℝ) (hK : Tendsto K atTop atTop)
    (X : ℕ → Finset ι) (d W : ℕ → ι → ℝ) (x : ℕ → ι → P → ℝ)
    (h : ∀ᶠ n in atTop,
      (0 ≤ ∑ i ∈ X n, d n i * W n i) ∧
      (∑ i ∈ X n, d n i * W n i) ≤ (H * c * 2^Fintype.card V) / (K n)^(15/16:ℝ) ∧
      (0 ≤ ∑ i ∈ X n, d n i * adjointCorrection S R (x n i)) ∧
      (∑ i ∈ X n, d n i * adjointCorrection S R (x n i)) ≤
        (H * D * adjointCutoffCap S R) * (log (K n) / (K n)^(1/16:ℝ))) :
    Tendsto (fun n => ∑ i ∈ X n, d n i * W n i) atTop (𝓝 0) ∧
    Tendsto (fun n => ∑ i ∈ X n, d n i * adjointCorrection S R (x n i)) atTop (𝓝 0) := by
  have a := (tendsto_rpow_atTop (show (0:ℝ) < 15/16 by norm_num)).comp hK
  have b := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/16 by norm_num)).tendsto_div_nhds_zero.comp hK
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop a) (h.mono fun _ e => e.1) (h.mono fun _ e => e.2.1),?_⟩
  have hb := b.const_mul (H * D * adjointCutoffCap S R)
  rw [mul_zero] at hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (h.mono fun _ e => e.2.2.1) (h.mono fun _ e => e.2.2.2)

end QuadraticTwists.Hilbert.Hecke
