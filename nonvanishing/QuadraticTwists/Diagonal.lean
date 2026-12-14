import QuadraticTwists.SecondStart
import QuadraticTwists.Complement

/-! # The limiting diagonal of (5.2) and its complementary integral -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Diagonal
open TraceError Sieve SecondStart Functional Real Finset Filter Topology MeasureTheory
open scoped Classical

variable (J : Instance)

def plain (u m : ℕ) := if IsUnit (m : ZMod J.D.q) then V J (u*m)/(m:ℝ) else 0
def term (u v m : ℕ) := if IsUnit (m : ZMod J.D.q)
  then V J (u*m) * V J (v*m) / (m:ℝ) else 0
def missing (u v m : ℕ) := if IsUnit (m : ZMod J.D.q)
  then Complement.G J u v m else 0
def integral (u v : ℕ) := ∫ x in Set.Ioi (0:ℝ), Complement.G J u v x

def prefactor (r : ℕ) := 4*alpha J.D r
def main (r : ℕ) := prefactor J r * ∑ u ∈ r.divisors, ∑' m, term J u (r/u) m
def zero (r : ℕ) := prefactor J r * ∑ u ∈ r.divisors, cq J.D * integral J u (r/u)
def error (r : ℕ) := main J r + zero J r - squareMain J r

/-- An absolute majorant on the defining vertical line suffices. -/
def mass := ∫ t : ℝ, ‖kernel J t‖

theorem mass_nonneg : 0 ≤ mass J := integral_nonneg (fun _ => norm_nonneg _)

theorem v_bound {u m : ℕ} (hu : 0 < u) (hm : 0 < m) :
    |V J (u*m)| ≤ mass J * (1/(m:ℝ)^2) := by
  have hp : 0 < ((u*m:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hu hm
  have ht : (m:ℝ) ≤ ((u*m:ℕ):ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left _ hu
  refine (Complex.abs_re_le_norm _).trans ?_
  unfold weightAt mass
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((MellinBounds.integrable_kernel J).norm.mul_const _)
    (Eventually.of_forall fun t => ?_)
  rw [norm_div,← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hp,s_re,Real.rpow_two,← mul_one_div]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2)) (norm_nonneg _)

theorem summable_plain {u : ℕ} (hu : 0 < u) : Summable (plain J u) := by
  have hs := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left (mass J)
  refine Summable.of_norm_bounded _ hs ?_
  intro m
  rw [Real.norm_eq_abs,plain]
  have h := mass_nonneg J
  by_cases hm : m = 0
  · simp [hm]
  split
  · rw [abs_div,Nat.abs_cast]
    exact (div_le_self (abs_nonneg _) (by exact_mod_cast Nat.pos_of_ne_zero hm)).trans
      (v_bound J hu (Nat.pos_of_ne_zero hm))
  · rw [abs_zero]; positivity

theorem summable_term {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    Summable (term J u v) := by
  refine Summable.of_norm_bounded _ ((summable_plain J hu).abs.mul_right (mass J)) ?_
  intro m
  rw [Real.norm_eq_abs,term,plain]
  by_cases hm : m = 0
  · simp [hm]
  split
  · rw [mul_div_right_comm,abs_mul]
    have h : (1:ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hm
    exact mul_le_mul_of_nonneg_left ((v_bound J hv (Nat.pos_of_ne_zero hm)).trans
      (mul_le_of_le_one_right (mass_nonneg J) ((div_le_one (by positivity)).mpr
        (one_le_pow₀ h)))) (abs_nonneg _)
  · simp

theorem difference (u v m : ℕ) : missing J u v m = plain J u m - term J u v m := by
  unfold missing plain term Complement.G
  rw [← Nat.cast_mul,← Nat.cast_mul,Complement.V_nat,Complement.V_nat]
  split <;> ring

theorem summable_missing {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    Summable (missing J u v) := by
  rw [show missing J u v = fun m => plain J u m - term J u v m from
    funext (difference J u v)]
  exact (summable_plain J hu).sub (summable_term J hu hv)

def window (u v N : ℕ) := (support u N).filter fun m => v*m < N

theorem exhaustive (u v : ℕ) : Tendsto (window u v) atTop atTop := by
  apply tendsto_atTop_finset_of_monotone
  · intro a b h m hm
    simp only [window,support,mem_filter,mem_range] at hm ⊢
    exact ⟨⟨hm.1.1.trans_le h,hm.1.2.trans_le h⟩,hm.2.trans_le h⟩
  · intro x
    refine ⟨x + u*x + v*x + 1,?_⟩
    simp only [window,support,mem_filter,mem_range]
    omega

theorem diagonal_limit (r : ℕ) :
    Tendsto (SecondStart.diag J r) atTop (𝓝 (main J r)) := by
  unfold SecondStart.diag main prefactor
  apply Tendsto.const_mul
  apply tendsto_finset_sum
  intro u hu
  have hp := Nat.pos_of_mem_divisors hu
  have hv := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hu).2)
    (Nat.mem_divisors.mp hu).1) hp
  have he : Tendsto (fun N => ∑ m ∈ window u (r/u) N, term J u (r/u) m)
      atTop (𝓝 (∑' m, term J u (r/u) m)) :=
    (show Tendsto _ _ _ from (summable_term J hp hv).hasSum).comp (exhaustive _ _)
  refine he.congr fun N => ?_
  rw [window,sum_filter]
  exact sum_congr rfl fun m _ => by simp [term,ite_and]

end QuadraticTwists.Arithmetic.Diagonal

namespace QuadraticTwists.Arithmetic.Diagonal
open TraceError Sieve SecondStart Functional Real Finset Filter Topology MeasureTheory

variable (J : Instance)

/-- The off-diagonal limit already exists before opening the sum over moduli. -/
theorem off_limit (H : FirstMoment.External) (hH : Hecke)
    (hs : sign J.F J.D = 1) (r : ℕ) (hr : 0 < r) :
    Tendsto (offSum J r) atTop
      (𝓝 (mean J.F (fun i => eigen J.F i r * (central J i)^2) - main J r)) := by
  have ht := (equation_5_2 J H hH hs r hr).sub (diagonal_limit J r)
  exact ht.congr fun N => by rw [split_trace,add_sub_cancel_left]

def progressionError (u v : ℕ) :=
  (∑' m, missing J u v m) - cq J.D * integral J u v

def residueError (u : ℕ) :=
  (∑' m, plain J u m) - cq J.D * (Cq J - log u)

theorem combine {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    (∑' m, term J u v m) + cq J.D * integral J u v - cq J.D * (Cq J - log u) =
    residueError J u - progressionError J u v := by
  unfold residueError progressionError
  simp_rw [difference]
  rw [(summable_plain J hu).tsum_sub (summable_term J hu hv)]
  ring

theorem error_formula (r : ℕ) :
    error J r = prefactor J r *
      ∑ u ∈ r.divisors, (residueError J u - progressionError J u (r/u)) := by
  have hr : squareMain J r = prefactor J r *
      ∑ u ∈ r.divisors, cq J.D * (Cq J - log u) := by
    rw [← square_residues, Nat.sum_divisorsAntidiagonal (fun u _ => cq J.D * (Cq J - log u))]
    unfold prefactor alpha
    ring
  rw [error,main,zero,hr,← mul_add,← mul_sub,← sum_add_distrib,← sum_sub_distrib]
  refine congrArg (prefactor J r * ·) (sum_congr rfl ?_)
  intro u hu
  have hp := Nat.pos_of_mem_divisors hu
  exact combine J hp (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero
    (Nat.mem_divisors.mp hu).2) (Nat.mem_divisors.mp hu).1) hp)

theorem sizes {r : ℕ} {η : ℝ} (hη : 0 < η)
    (h : (J.D.q:ℝ)^2 * r ≤ K J ^ (1-η)) (hr : 0 < r) :
    (J.D.q:ℝ) ≤ K J ∧ (r:ℝ) ≤ K J ^ (1-η) ∧ (r:ℝ) ≤ K J := by
  have h₁ : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h₂ := conductor_ge J.D
  have h₃ : K J ^ (1-η) ≤ K J :=
    (Real.rpow_le_rpow_of_exponent_le (weight_gt J).le
      (show 1-η ≤ 1 by linarith)).trans_eq (Real.rpow_one _)
  have h₄ : (r:ℝ) ≤ K J ^ (1-η) :=
    (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h₂)).trans h
  exact ⟨(le_self_pow₀ h₂ (by decide : (2:ℕ) ≠ 0)).trans
    ((le_mul_of_one_le_right (sq_nonneg _) h₁).trans (h.trans h₃)),h₄,h₄.trans h₃⟩

theorem finite_error {r : ℕ} {L T : ℝ}
    (hb : ∀ u ∈ r.divisors, |residueError J u| ≤ L)
    (ht : ∀ u ∈ r.divisors, |progressionError J u (r/u)| ≤ T) :
    |error J r| ≤ 4 * (r.divisors.card:ℝ) * (L + T) := by
  rw [error_formula,abs_mul, mul_assoc]
  have he : |prefactor J r| ≤ 4 := by
    rw [prefactor,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact mul_le_of_le_one_right (by norm_num) (FirstMoment.character _ _)
  refine mul_le_mul he ?_ (abs_nonneg _) (by norm_num)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun u hu => (abs_sub _ _).trans (add_le_add (hb u hu) (ht u hu))

end QuadraticTwists.Arithmetic.Diagonal
