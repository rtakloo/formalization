import QuadraticTwists.DiffTraceLaurent

/-! All Taylor coefficients of the H multiplier, including the regular
terms that can contribute to the double residue in §21.1. -/
noncomputable section
namespace QuadraticTwists.DiffTrace
open Finset

def gaussian (z : ℂ) := Complex.exp (z^2)

theorem gauss_diff : deriv gaussian = fun z => 2*(z*gaussian z) := by
  funext z
  have h := (((hasDerivAt_id' z).pow 2).cexp).deriv
  unfold gaussian
  rw [h]
  simp; ring

theorem gauss_step (n : ℕ) :
    (((n+2:ℕ):ℂ) * coeff gaussian (n+2)) = 2*coeff gaussian n := by
  have h : AnalyticAt ℂ gaussian 0 := by unfold gaussian; fun_prop
  have h' : AnalyticAt ℂ (fun z => z*gaussian z) 0 := analyticAt_id.mul h
  rw [← shift_coeff gaussian (n+1),gauss_diff,← times_z h n,coeff,
    iteratedDeriv_const_mul h'.contDiffAt, mul_div_assoc]
  rfl

theorem gauss_coeff (n : ℕ) :
    coeff gaussian n = if 2*(n/2)=n then (ec 1 (n/2):ℂ) else 0 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [coeff,gaussian,ec]
  | one =>
    rw [coeff,show 1 = 0+1 from rfl,iteratedDeriv_succ',gauss_diff]
    norm_num
  | more n ih _ =>
    apply mul_left_cancel₀ (show ((n+2:ℕ):ℂ) ≠ 0 by exact_mod_cast Nat.succ_ne_zero (n+1))
    rw [gauss_step,ih,show (n+2)/2 = n/2+1 by omega]
    by_cases h : 2*(n/2)=n
    · rw [if_pos h,if_pos (by omega),show ((n+2:ℕ):ℂ) = 2*((n/2:ℕ)+1:ℂ) by
        exact_mod_cast (show n+2 = 2*(n/2+1) by omega)]
      simp only [ec,one_pow,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
      push_cast
      have h0 : ((n/2:ℕ):ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n/2)
      field_simp; rw [mul_comm (2:ℂ),mul_div_mul_left _ _ h0]
    · rw [if_neg h,if_neg (by omega),mul_zero,mul_zero]

def truncation (j : ℕ) (z : ℂ) :=
  ∑ h ∈ range (j/2+1), (ec (-1) h:ℂ)*z^(2*h)

theorem monomial_coeff (n m : ℕ) :
    coeff (fun z => z^m) n = if m = n then 1 else 0 := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simp [coeff]
    | succ n =>
      have h (i : ℕ) : iteratedDeriv (i+1) (fun _ : ℂ => (1:ℂ)) = fun _ => 0 := by
        induction i with
        | zero => ext; simp [iteratedDeriv_succ]
        | succ i ih => rw [iteratedDeriv_succ,ih]; ext; simp
      simp [coeff,h]
  | succ m ih =>
    cases n with
    | zero => simp [coeff]
    | succ n =>
      simp only [pow_succ']
      rw [times_z (by fun_prop : AnalyticAt ℂ (fun z : ℂ => z^m) 0),ih]
      simp

theorem trunc_analytic (j : ℕ) : AnalyticAt ℂ (truncation j) 0 := by
  unfold truncation
  fun_prop

theorem coeff_sum (N n : ℕ) (f : ℕ → ℂ → ℂ) (hf : ∀ k, AnalyticAt ℂ (f k) 0) :
    coeff (fun z => ∑ k ∈ range N, f k z) n = ∑ k ∈ range N, coeff (f k) n := by
  induction N with
  | zero =>
    have he : iteratedDeriv n (fun _ : ℂ => (0:ℂ)) = fun _ => 0 := by
      induction n with
      | zero => simp
      | succ n ih => rw [iteratedDeriv_succ,ih]; ext; simp
    simp [coeff,he]
  | succ N ih =>
    have hs : AnalyticAt ℂ (fun z => ∑ k ∈ range N, f k z) 0 := by fun_prop
    simp_rw [sum_range_succ]
    rw [← ih]
    unfold coeff
    erw [iteratedDeriv_add (n:=n) hs.contDiffAt (hf N).contDiffAt,add_div]

theorem trunc_coeff (j n : ℕ) : coeff (truncation j) n =
    if 2*(n/2)=n ∧ n ≤ j then (ec (-1) (n/2):ℂ) else 0 := by
  unfold truncation
  rw [coeff_sum (j/2+1) n (fun k z => (ec (-1) k:ℂ)*z^(2*k)) (by intros; fun_prop)]
  have he (k : ℕ) : coeff (fun z => (ec (-1) k:ℂ)*z^(2*k)) n =
      (ec (-1) k:ℂ) * (if 2*k=n then 1 else 0) := by
    rw [← monomial_coeff,coeff,iteratedDeriv_const_mul (by fun_prop : AnalyticAt ℂ (fun z : ℂ => z^(2*k)) 0).contDiffAt,mul_div_assoc]; rfl
  simp only [he]
  split
  · rename_i h
    rw [sum_eq_single_of_mem (n/2) (mem_range.mpr (by omega)),if_pos h.1,mul_one]
    intro b _ hb; rw [if_neg (by omega),mul_zero]
  · rename_i h
    refine sum_eq_zero fun b hb => ?_
    have := mem_range.mp hb
    rw [if_neg (by omega),mul_zero]

theorem restrict_even (n : ℕ) (f : ℕ → ℂ) (hf : ∀ k, 2*(k/2) ≠ k → f k = 0) :
    ∑ k ∈ range (n+1), f k = ∑ h ∈ range (n/2+1), f (2*h) := by
  have h : Set.InjOn (fun x : ℕ => 2*x) ↑(range (n/2+1)) := by
    intro x _ y _ he; dsimp only at he; omega
  rw [← sum_image h]
  symm
  apply sum_subset
  · intro k hk
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hk
    have := mem_range.mp hb; exact mem_range.mpr (by omega)
  · intro k hk hk'
    have := mem_range.mp hk
    exact hf _ (fun he => hk' (mem_image.mpr ⟨k/2,mem_range.mpr (by omega),he⟩))

def normalizedH (T : ℝ) (j : ℕ) (z : ℂ) :=
  (truncation j * gaussian) ((T:ℂ)⁻¹*z)

theorem H_analytic (T : ℝ) (j : ℕ) : AnalyticAt ℂ (normalizedH T j) 0 := by
  unfold normalizedH truncation gaussian; fun_prop

theorem H_coeff (T : ℝ) (j n : ℕ) : coeff (normalizedH T j) n = (wave T j n:ℂ) := by
  have hg : AnalyticAt ℂ gaussian 0 := by unfold gaussian; fun_prop
  have hf := (trunc_analytic j).mul hg
  have he : coeff (normalizedH T j) n =
      ((T:ℂ)⁻¹)^n * coeff (truncation j*gaussian) n := by
    unfold normalizedH; rw [coeff,rescale n _ hf,mul_div_assoc]; rfl
  rw [he,coeff_mul n (trunc_analytic j) hg,restrict_even]
  · by_cases h : 2*(n/2)=n
    · rw [wave,if_pos h,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv,
        Complex.ofReal_sum,mul_comm]
      refine congrArg (· * ((T:ℂ)⁻¹)^n) (sum_congr rfl fun m hm => ?_)
      have := mem_range.mp hm
      rw [trunc_coeff,gauss_coeff,show 2*m/2 = m by omega,if_pos (show 2*((n-2*m)/2) = n-2*m by omega),
        show (n-2*m)/2 = n/2-m by omega]
      by_cases h' : 2*m ≤ j <;> simp [h']
    · rw [wave,if_neg h,Complex.ofReal_zero]
      rw [sum_eq_zero,mul_zero]
      intro m hm
      have := mem_range.mp hm
      rw [gauss_coeff,if_neg (by omega),mul_zero]
  · intro k hk
    simp [trunc_coeff,hk]

end QuadraticTwists.DiffTrace
