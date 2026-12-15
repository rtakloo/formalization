import QuadraticTwists.ResonatorWalk
import QuadraticTwists.Resonance

/-! # The signed squarefree resonator and its coefficient budget -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Large
open Real Finset Sieve HarmonicBox

variable {S : Finset ℕ}

def bit (b : Bool) : ℕ := if b then 1 else 0

abbrev Mask (S : Finset ℕ) := ↥S → Bool
def num (x : Mask S) := encode S fun p => bit (x p)
def short (S : Finset ℕ) (N : ℝ) := univ.filter fun x : Mask S => (num x:ℝ) ≤ N
def scalar (a : ↥S → ℝ) (x : Mask S) := ∏ p, (a p)^(bit (x p))
def cut (N : ℝ) (a : ↥S → ℝ) (x : Mask S) :=
  if (num x:ℝ) ≤ N then scalar a x else 0
def resonator (F : Population) (N : ℝ) (a : ↥S → ℝ) (i : Fin F.d) :=
  ∑ x : Mask S, cut N a x * eigen F i (num x)

theorem num_injective (hp : ∀ p ∈ S, Nat.Prime p) : Function.Injective (@num S) := by
  intro x y h
  funext p
  have he := congrArg (fun n : ℕ => n.factorization p.val) h
  change (num x).factorization p.val = (num y).factorization p.val at he
  rw [num,num,inside hp,inside hp] at he
  cases hx : x p <;> cases hy : y p <;> simp_all [bit]

theorem short_card (hp : ∀ p ∈ S, Nat.Prime p) {N : ℝ} (hN : 0 ≤ N) :
    ((short S N).card:ℝ) ≤ N := by
  have hi : (short S N).image num ⊆ Icc 1 ⌊N⌋₊ := by
    intro n hn
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨positive hp _, Nat.le_floor (mem_filter.mp hx).2⟩
  have h := card_le_card hi
  rw [card_image_of_injective _ (num_injective hp),Nat.card_Icc,Nat.add_sub_cancel] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le hN)

theorem cut_bound (hp : ∀ p ∈ S, Nat.Prime p) {N : ℝ} (hN : 0 ≤ N)
    (a : ↥S → ℝ) :
    (∑ x : Mask S, |cut N a x|)^2 ≤ N * exp (∑ p, (a p)^2) := by
  have he (x : Mask S) : |cut N a x| =
      if (num x:ℝ) ≤ N then (∏ p, if x p then |a p| else 1) else 0 := by
    unfold cut scalar
    split
    · rw [Finset.abs_prod]
      exact prod_congr rfl fun p _ => by cases h : x p <;> simp [bit]
    · exact abs_zero
  simp_rw [he]
  rw [← sum_filter]
  simpa only [sq_abs] using Resonance.coefficient_sum (short S N)
    (fun p => |a p|) (short_card hp hN)

variable {d : ℕ}

def degree (x : Fin d → Mask S) (p : ↥S) := ∑ j, bit (x j p)

theorem encode_degree (x : Fin d → Mask S) :
    encode S (degree x) = ∏ j, num (x j) := by
  unfold degree num encode
  simp_rw [← Finset.prod_pow_eq_pow_sum]
  rw [prod_comm]

theorem expand (hp : ∀ p ∈ S, Nat.Prime p) (hh : SecondStart.Hecke)
    (F : Population) (N : ℝ) (a : ↥S → ℝ) (i : Fin F.d) (d : ℕ) :
    (resonator F N a i)^d = ∑ x : Fin d → Mask S,
      (∏ j, cut N a (x j)) * ∏ p : ↥S, eigen F i p.val ^ (degree x p) := by
  rw [← Fin.prod_const d, resonator, Fintype.prod_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [prod_mul_distrib]
  congr 1
  have he (j : Fin d) : eigen F i (num (x j)) =
      ∏ p : ↥S, eigen F i p.val ^ bit (x j p) := by
    rw [num,encode_eigen hp hh]
    exact prod_congr rfl fun p _ => by cases h : x j p <;> simp [bit,Typical.U]
  simp_rw [he]
  rw [prod_comm]
  exact prod_congr rfl fun _ _ => Finset.prod_pow_eq_pow_sum _ _ _

theorem mask_loss {t N : ℝ} (ht : 0 ≤ t) (hl : ∀ p : ↥S, 2 ≤ (p.val:ℝ)^t)
    (a : ↥S → ℝ) (x : Fin d → Mask S) (hx : (∏ j, cut N a (x j)) ≠ 0) :
    (encode S (degree x):ℝ) ≤ N^d ∧ (2:ℝ)^(∑ p, degree x p) ≤ (N^d)^t := by
  have h (j : Fin d) : (num (x j):ℝ) ≤ N := by
    by_contra h'
    exact hx (prod_eq_zero (mem_univ j) (by simp [cut,h']))
  have hn : (encode S (degree x):ℝ) ≤ N^d := by
    rw [encode_degree,Nat.cast_prod,← Fin.prod_const d N]
    exact prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun j _ => h j
  refine ⟨hn,le_trans ?_ (Real.rpow_le_rpow (Nat.cast_nonneg _) hn ht)⟩
  rw [encode,Nat.cast_prod,← Finset.prod_pow_eq_pow_sum,
    ← Real.finset_prod_rpow _ _ (fun _ _ => Nat.cast_nonneg _)]
  refine prod_le_prod (fun _ _ => by positivity) fun p _ => ?_
  rw [Nat.cast_pow,← Real.rpow_natCast_mul (by positivity),mul_comm,
    Real.rpow_mul_natCast (by positivity)]
  exact pow_le_pow_left₀ (by norm_num) (hl p) _

def diagonal (N : ℝ) (a : ↥S → ℝ) (φ : ℕ → ℝ) (d : ℕ) :=
  ∑ x : Fin d → Mask S, (∏ j, cut N a (x j)) *
    ∏ p : ↥S, walk (fun r => φ (p.val^r)) (degree x p) 0

theorem polynomial_trace (hp : ∀ p ∈ S, Nat.Prime p) (hh : SecondStart.Hecke)
    (F : Population) (w : Fin F.d → ℝ) (N : ℝ) (a : ↥S → ℝ) (d : ℕ)
    (z : ℝ) (φ : ℕ → ℝ) (hφ : Multiplicative φ) {E t : ℝ} (hE : 0 ≤ E)
    (ht : 0 ≤ t) (hl : ∀ p : ↥S, 2 ≤ (p.val:ℝ)^t)
    (h : ∀ m : ℕ, 0 < m → (m:ℝ) ≤ N^d →
      |(∑ i, w i * eigen F i m) - z * φ m| ≤ E) :
    |(∑ i, w i * (resonator F N a i)^d) - z * diagonal N a φ d| ≤
      (∑ x : Mask S, |cut N a x|)^d * ((N^d)^t * E) := by
  simp_rw [expand hp hh F N a, mul_sum]
  rw [sum_comm,diagonal,mul_sum,← sum_sub_distrib,← Fin.prod_const d,
    Fintype.prod_sum, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  simp_rw [mul_left_comm (w _) (∏ j, cut N a (x j)),← mul_sum]
  rw [mul_left_comm z,← mul_sub,abs_mul,← Finset.abs_prod]
  by_cases hx : (∏ j, cut N a (x j)) = 0
  · simp [hx]
  obtain ⟨hn,hb⟩ := mask_loss ht hl a x hx
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (trace_walk hp hh F w (degree x) z φ hφ hE
    (fun m hm hle => h m hm ((Nat.cast_le.mpr hle).trans hn))).trans
  exact mul_le_mul_of_nonneg_right hb hE

end QuadraticTwists.Arithmetic.Large
