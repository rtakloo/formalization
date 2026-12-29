import HilbertAdjointExponentialTail
import Mathlib.Analysis.Normed.Group.Tannery

/-! §29, lines 6960–6974. Dominated convergence in the square sum
of the smoothed coefficients minus the truncated prime product. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Real Filter Topology
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "I" => Ideal (𝓞 F)
local notation "N" => Ideal.absNorm
set_option maxHeartbeats 1200000

theorem adjoint_inverse_square_sum (C : ℝ)
    (count : ∀ Y : ℝ, 1 ≤ Y → ((awayIdeals (F:=F) ∅ Y).card:ℝ) ≤ C * Y) :
    Summable (fun a : I => 1 / (N a : ℝ)^2) := by
  let d := fun a : I => Nat.log 2 (N a)
  have hc : 0 ≤ C := by simpa using (Nat.cast_nonneg _).trans (count 1 le_rfl)
  have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_left (2*C)
  apply summable_of_sum_le (fun a => by positivity) (c := ∑' n : ℕ, 2*C * (1/2:ℝ)^n)
  intro s
  rw [← sum_fiberwise_of_maps_to (g:=d) (t:=s.image d)
    (fun _ h => mem_image_of_mem _ h) (fun a : I => 1 / (N a:ℝ)^2)]
  refine le_trans ?_ (hs.sum_le_tsum (s.image d) (fun _ _ => by positivity))
  refine sum_le_sum fun n _ => ?_
  let T := awayIdeals (F:=F) ∅ ((2:ℝ)^(n+1))
  have h : (∑ a ∈ s.filter (fun a => d a = n), 1 / (N a:ℝ)^2) ≤
      ∑ _a ∈ T, 1 / ((2:ℝ)^n)^2 := by
    calc
      _ ≤ ∑ a ∈ s.filter (fun a => d a = n), (if a ∈ T then 1 / ((2:ℝ)^n)^2 else 0) := by
        refine sum_le_sum fun a ha => ?_
        by_cases h0 : N a = 0
        · rw [h0,Nat.cast_zero]; split <;> simp
        have he := (mem_filter.mp ha).2
        have ht : a ∈ T := by
          refine (awayIdeals_mem _).mpr ⟨mt Ideal.absNorm_eq_zero_iff.mpr h0,?_,by simp⟩
          rw [← he]
          exact_mod_cast (Nat.lt_pow_succ_log_self one_lt_two (N a)).le
        rw [if_pos ht]
        refine one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)
        rw [← he]
        exact_mod_cast Nat.pow_log_le_self 2 h0
      _ ≤ _ := by
        rw [← sum_filter]
        exact sum_le_sum_of_subset_of_nonneg (fun a ha => (mem_filter.mp ha).2) (fun _ _ _ => by positivity)
  rw [sum_const,nsmul_eq_mul] at h
  refine h.trans ((mul_le_mul_of_nonneg_right (count _ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))
    (by positivity : 0 ≤ 1 / ((2:ℝ)^n)^2)).trans_eq ?_)
  rw [pow_succ,div_pow,one_pow]
  field_simp
  ring

def adjointSmoothCoeff (K : ℝ) (a : I) : ℂ :=
  ↑(exp (-(N a:ℝ) / K^(1/16:ℝ)) / (N a:ℝ))

def adjointPrimeCoeff (R : ℝ) (a : I) : ℂ :=
  if ∀ p : I, p ≠ ⊥ → p.IsPrime → p ∣ a → (N p:ℝ) ≤ R then ↑(1 / (N a:ℝ)) else 0

def adjointLargePrime (S : Set I) (R : ℝ) (a : I) : ℝ :=
  if a ≠ ⊥ ∧ (∀ p ∈ S, ¬ p ∣ a) ∧ (∃ p : I, p ≠ ⊥ ∧ p.IsPrime ∧ p ∣ a ∧ R < (N p:ℝ))
  then 1 / (N a:ℝ)^2 else 0

theorem adjoint_coeff_bound {K : ℝ} (hk : 0 < K) (R : ℝ) (a : I) :
    ‖adjointSmoothCoeff K a - adjointPrimeCoeff R a‖^2 ≤ 1 / (N a:ℝ)^2 := by
  let e := exp (-(N a:ℝ) / K^(1/16:ℝ))
  have he : e ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity)) (by positivity))
  have hp : 0 ≤ e := (exp_pos _).le
  have hu : e / (N a:ℝ) ≤ 1 / (N a:ℝ) := div_le_div_of_nonneg_right he (by positivity)
  have hl : 0 ≤ e / (N a:ℝ) := by positivity
  rw [← one_pow 2 (M:=ℝ), ← div_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  unfold adjointPrimeCoeff
  unfold adjointSmoothCoeff
  split
  · rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith
  · rw [sub_zero,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl]
    exact hu

variable (S : Set (Ideal (𝓞 F)))

theorem adjoint_coeff_pointwise (R : ℝ) (a : I) :
    Tendsto (fun K : ℝ => if a ∈ awayIdeals S (K^(1/8:ℝ)) then
      ‖adjointSmoothCoeff K a - adjointPrimeCoeff R a‖^2 else 0)
      atTop (𝓝 (adjointLargePrime S R a)) := by
  by_cases h : a ≠ ⊥ ∧ (∀ p ∈ S, ¬ p ∣ a)
  · have ht : Tendsto (fun K : ℝ => adjointSmoothCoeff K a) atTop (𝓝 ((1 / (N a:ℝ) : ℝ) : ℂ)) := by
      have hz := (tendsto_const_nhds (x:= -(N a:ℝ))).div_atTop
        (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16))
      simpa only [exp_zero,adjointSmoothCoeff] using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp (((Real.continuous_exp.tendsto 0).comp hz).div_const (N a:ℝ)))
    have he : adjointLargePrime S R a =
        ‖((1 / (N a:ℝ) : ℝ) : ℂ) - adjointPrimeCoeff R a‖^2 := by
      unfold adjointPrimeCoeff adjointLargePrime
      split
      · next hx =>
        obtain ⟨p,hp,hi,hd,hr⟩ := hx.2.2
        rw [if_neg (fun hh => not_le_of_gt hr (hh p hp hi hd)),sub_zero,Complex.norm_real,
          Real.norm_eq_abs,sq_abs,div_pow,one_pow]
      · next hx =>
        have hh : ∀ p : I, p ≠ ⊥ → p.IsPrime → p ∣ a → (N p:ℝ) ≤ R :=
          fun p hp hi hd => le_of_not_gt fun hr => hx ⟨h.1,h.2,p,hp,hi,hd,hr⟩
        rw [if_pos hh]; simp
    rw [he]
    refine ((ht.sub_const (adjointPrimeCoeff R a)).norm.pow 2).congr' ?_
    filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).eventually
      (eventually_ge_atTop (N a:ℝ))] with K hk
    exact (if_pos ((awayIdeals_mem _).mpr ⟨h.1,hk,h.2⟩)).symm
  · have hn (X : ℝ) : a ∉ awayIdeals S X := fun ha =>
      h ⟨((awayIdeals_mem _).mp ha).1,((awayIdeals_mem _).mp ha).2.2⟩
    have hh : adjointLargePrime S R a = 0 := if_neg fun ha => h ⟨ha.1,ha.2.1⟩
    simp [hn,hh]

variable (C : ℝ) (count : ∀ Y : ℝ, 1 ≤ Y → ((awayIdeals (F:=F) ∅ Y).card:ℝ) ≤ C * Y)
include count

theorem adjoint_coeff_limit (R : ℝ) :
    Tendsto (fun K : ℝ => ∑ a ∈ awayIdeals S (K^(1/8:ℝ)),
      ‖adjointSmoothCoeff K a - adjointPrimeCoeff R a‖^2)
      atTop (𝓝 (∑' a, adjointLargePrime S R a)) := by
  have H := tendsto_tsum_of_dominated_convergence (adjoint_inverse_square_sum C count)
    (adjoint_coeff_pointwise S R)
  refine (H ?_).congr' (Eventually.of_forall fun K => ?_)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with K hk
    intro a
    split
    · rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact adjoint_coeff_bound hk R a
    · rw [norm_zero]; positivity
  · rw [tsum_eq_sum (s:=awayIdeals S (K^(1/8:ℝ))) (fun a ha => if_neg ha)]
    exact sum_congr rfl fun a ha => if_pos ha

theorem adjoint_large_prime_limit :
    Tendsto (fun R : ℝ => ∑' a, adjointLargePrime S R a) atTop (𝓝 0) := by
  suffices Tendsto (fun R : ℝ => ∑' a, adjointLargePrime S R a) atTop
      (𝓝 (∑' _a : I, (0:ℝ))) by simpa using this
  refine tendsto_tsum_of_dominated_convergence (adjoint_inverse_square_sum C count)
    (fun a => ?_) (Eventually.of_forall fun R a => ?_)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (N a:ℝ)] with R hr
    symm
    refine if_neg ?_
    rintro ⟨hn,_,p,_,_,hd,hp⟩
    exact not_le_of_gt hp ((Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero
      (mt Ideal.absNorm_eq_zero_iff.mp hn)) (map_dvd N hd))).trans hr)
  · unfold adjointLargePrime
    split
    · rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    · rw [norm_zero]; positivity

end QuadraticTwists.Hilbert.Hecke
