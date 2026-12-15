import QuadraticTwists.MixedEntry
import QuadraticTwists.Squarefree

/-! # Theorem 20.3. A signed Cauchy bound for the mixed kernel

The mass-normalized local block has eigenvalues (p-e)/(p-1) and e.
This simultaneous diagonalization works for every real |e| ≤ 1, in
particular at primes dividing either conductor. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve.SmallProduct
open Squarefree Finset Real

def basis (p : ℝ) : Block
  | false,false => 1
  | false,true => 1/(p-1)
  | true,false => 1
  | true,true => -1

def spectralMass (p : ℝ) (b : Bool) : ℝ := if b then 1/p else (p-1)/p

def spectral (p e : ℝ) (b : Bool) : ℝ :=
  (if b then e else (p-e)/(p-1)) * spectralMass p b

theorem change_signed {p : ℝ} (hp : 1 < p) (e : ℝ) :
    join (transpose (basis p)) (join (Squarefree.diag (spectral p e)) (basis p)) = MixedSeries.entry p e := by
  have h := sub_pos.mpr hp
  have hp' := zero_lt_one.trans hp
  funext a b
  cases a <;> cases b <;>
    simp [join,transpose,Squarefree.diag,spectral,spectralMass,basis,MixedSeries.entry,Fintype.sum_bool] <;>
    field_simp <;> ring

theorem change_mass {p : ℝ} (hp : 1 < p) :
    join (transpose (basis p)) (join (Squarefree.diag (spectralMass p)) (basis p)) = Squarefree.diag (mass p) := by
  have h := sub_pos.mpr hp
  have hp' := zero_lt_one.trans hp
  funext a b
  cases a <;> cases b <;>
    simp [join,transpose,Squarefree.diag,spectralMass,basis,mass,Fintype.sum_bool] <;> field_simp; ring

theorem spectral_bound {p e : ℝ} (hp : 1 < p) (he : |e| ≤ 1) (b : Bool) :
    |spectral p e b| ≤ ((p-e)/(p-1)) * spectralMass p b := by
  have h := sub_pos.mpr hp
  have hp' := zero_lt_one.trans hp
  have hr : 1 ≤ (p-e)/(p-1) := (one_le_div h).mpr (by linarith [le_abs_self e])
  have hm : 0 ≤ spectralMass p b := by unfold spectralMass; split <;> positivity
  rw [spectral,abs_mul,abs_of_nonneg hm]
  apply mul_le_mul_of_nonneg_right _ hm
  split
  · exact he.trans hr
  exact le_of_eq (abs_of_nonneg (zero_le_one.trans hr))

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem diagonal_form (d : ι → Bool → ℝ) (u v : Divisor ι → ℝ) :
    form (fun i => Squarefree.diag (d i)) u v = ∑ m, (∏ i, d i (m i)) * u m * v m := by
  unfold form
  refine sum_congr rfl fun m _ => ?_
  have eq : (∑ n, u m * v n * tensor (fun i => Squarefree.diag (d i)) m n) =
      u m * applyTo (fun i => Squarefree.diag (d i)) v m := by
    unfold applyTo
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [eq,diagonal]
  ring

def energy (p : ι → ℝ) (u : Divisor ι → ℝ) := ∑ m, weight p m * u m ^ 2

theorem isometry (p : ι → ℝ) (hp : ∀ i, 1 < p i) (u : Divisor ι → ℝ) :
    ∑ m, (√(∏ i, spectralMass (p i) (m i)) *
      |applyTo (fun i => basis (p i)) u m|)^2 = energy p u := by
  let x := applyTo (fun i => basis (p i)) u
  have h := congruence (fun i => Squarefree.diag (spectralMass (p i))) (fun i => basis (p i)) u u
  simp only [change_mass (hp _),diagonal_form] at h
  calc
    _ = ∑ m, (∏ i, spectralMass (p i) (m i)) * x m * x m := by
      refine sum_congr rfl fun m _ => ?_
      have hm : 0 ≤ ∏ i, spectralMass (p i) (m i) := by
        apply prod_nonneg
        intro i _
        have hi := zero_lt_one.trans (hp i)
        have hs := sub_pos.mpr (hp i)
        unfold spectralMass
        split <;> positivity
      rw [mul_pow,Real.sq_sqrt hm,sq_abs]
      unfold x
      ring
    _ = _ := h.trans (by simp [energy,weight,sq,mul_assoc])

theorem signed_cauchy (p e : ι → ℝ) (hp : ∀ i, 1 < p i) (he : ∀ i, |e i| ≤ 1)
    (u v : Divisor ι → ℝ) :
    |form (fun i => MixedSeries.entry (p i) (e i)) u v| ≤
      (∏ i, (p i-e i)/(p i-1)) * √(energy p u * energy p v) := by
  let B := fun i => basis (p i)
  let A := fun i => Squarefree.diag (spectral (p i) (e i))
  let W (m : Divisor ι) := ∏ i, spectralMass (p i) (m i)
  let vec (w : Divisor ι → ℝ) := fun m => √(W m) * |applyTo B w m|
  have h := congruence A B u v
  unfold A B at h
  simp only [change_signed (hp _),diagonal_form] at h
  have hcs := sum_mul_sq_le_sq_mul_sq univ (vec u) (vec v)
  rw [show ∑ m, vec u m ^ 2 = energy p u from isometry p hp u,
    show ∑ m, vec v m ^ 2 = energy p v from isometry p hp v] at hcs
  have hr (i) : 1 ≤ (p i-e i)/(p i-1) :=
    (one_le_div (sub_pos.mpr (hp i))).mpr (by linarith [le_abs_self (e i),he i])
  have hr' := prod_nonneg (s := (univ : Finset ι)) fun i _ => zero_le_one.trans (hr i)
  rw [← h]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hcs) hr'))
  rw [mul_sum]
  refine sum_le_sum fun m _ => ?_
  have hm : 0 ≤ W m := by
    apply prod_nonneg
    intro i _
    have hi := zero_lt_one.trans (hp i)
    have hs := sub_pos.mpr (hp i)
    unfold spectralMass
    split <;> positivity
  have hb := prod_le_prod (s := (univ : Finset ι)) (fun i _ => abs_nonneg _)
    (fun i _ => spectral_bound (hp i) (he i) (m i))
  rw [prod_mul_distrib] at hb
  rw [abs_mul,abs_mul,Finset.abs_prod]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
    (abs_nonneg _)).trans_eq
  unfold vec B
  rw [mul_mul_mul_comm (√(W m)) _ (√(W m)),Real.mul_self_sqrt hm]
  unfold W
  ring

end QuadraticTwists.Arithmetic.Sieve.SmallProduct
