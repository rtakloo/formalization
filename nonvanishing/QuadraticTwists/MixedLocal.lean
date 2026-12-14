import QuadraticTwists.MixedCoeff
import QuadraticTwists.LocalExpansion

/-! # Two distinct local corrections in the mixed moment

At a fixed prime, the first correction removes one normalized character
from the convolution, leaving a geometric sequence in the other. The
second correction annihilates every positive exponent. The calculation
also holds when a character vanishes at the prime.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Finset
namespace MixedCorrection

variable (X Y : Twist) {p r : ℕ} {T P : Finset ℕ}

theorem act_cross_pow (hp : p.Prime) (hc : p.Coprime r) (k : ℕ) :
    act X p (crossCoeff X Y) (p^k*r) =
      (1-alpha X p*alpha Y p) * (alpha Y (p^k) * crossCoeff X Y r) := by
  have hi (j : ℕ) : p * (p^j*r) = p^(j+1)*r := by rw [pow_succ',mul_assoc]
  have hm (j : ℕ) := crossCoeff_coprime X Y (hc.pow_left j)
  rw [act,hi k,hm k,hm (k+1),crossCoeff_succ X Y hp k,
    show alpha Y (p^(k+1)) = alpha Y p * alpha Y (p^k) by
      rw [pow_succ',SecondStart.alpha_mul]]
  cases k with
  | zero =>
    rw [pow_zero,one_mul,if_neg (hp.coprime_iff_not_dvd.mp hc),
      alpha_one,crossCoeff_one]
    ring
  | succ k =>
    rw [← hi k,if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hp.pos,hm k,
      crossCoeff_succ X Y hp k]
    ring

theorem act_cross (hp : p.Prime) (hr : 0 < r) :
    act Y p (act X p (crossCoeff X Y)) r =
      if p ∣ r then 0 else (1-alpha X p*alpha Y p) * crossCoeff X Y r := by
  obtain ⟨k,m,hd,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hr.ne' p hp.ne_one
  have ha := act_cross_pow X Y hp (hp.coprime_iff_not_dvd.mpr hd)
  have hi (j : ℕ) : p * (p^j*m) = p^(j+1)*m := by rw [pow_succ',mul_assoc]
  rw [act,ha k,hi k,ha (k+1),
    show alpha Y (p^(k+1)) = alpha Y p * alpha Y (p^k) by
      rw [pow_succ',SecondStart.alpha_mul]]
  cases k with
  | zero =>
    rw [pow_zero,one_mul,if_neg hd,if_neg hd,alpha_one]
    ring
  | succ k =>
    rw [← hi k,if_pos (dvd_mul_right _ _),if_pos (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ hp.pos,ha k,pow_succ' p k,SecondStart.alpha_mul]
    ring

def surviving (P : Finset ℕ) (n : ℕ) :=
  if ∀ q ∈ P, ¬q ∣ n then ∏ q ∈ P, (1-alpha X q*alpha Y q) else 0

theorem main_insert (hp : p.Prime) (ho : p ∉ P) (hP : ∀ q ∈ P, Nat.Prime q)
    {f : ℕ → ℝ} (hf : ∀ n, 0 < n → f n = surviving X Y P n * crossCoeff X Y n)
    (n : ℕ) (hn : 0 < n) :
    act Y p (act X p f) n = surviving X Y (insert p P) n * crossCoeff X Y n := by
  have hc (r : ℕ) : surviving X Y P (p*r) = surviving X Y P r := by
    simp only [surviving,prime_not_in P ho hp hP]
  have hh := Correction.act_transport X hp (u := 1) (g := crossCoeff X Y) hc
    (fun n hn => (one_mul _).trans (hf n hn))
  have he := Correction.act_transport Y hp hc hh n hn
  rw [one_mul,act_cross X Y hp hn] at he
  rw [he]
  simp only [surviving,forall_mem_insert,prod_insert ho]
  by_cases hd : p ∣ n
  · simp [hd]
  · simp only [hd,not_false_eq_true,true_and,if_false]
    split <;> ring

theorem test_insert (R : Pair) (hX : R.D₁ = X) (hY : R.D₂ = Y) (i : Fin R.F.d)
    (H : SecondStart.Hecke) (hp : p.Prime) (ho : p ∉ P) {f : ℕ → ℝ}
    (hf : ∀ n, 0 < n → f n =
      eigen R.F i n * test (Joint.first R) P i * test (Joint.second R) P i)
    (n : ℕ) (hn : 0 < n) :
    act Y p (act X p f) n =
      eigen R.F i n * test (Joint.first R) (insert p P) i * test (Joint.second R) (insert p P) i := by
  have h : ∀ m, 0 < m → 1 * f m =
      (fun _ : ℕ => test (Joint.first R) P i * test (Joint.second R) P i) m * eigen R.F i m := by
    intro m hm
    rw [hf m hm]
    ring
  have ht : ∀ m, 0 < m → 1 * act X p f m =
      (fun _ : ℕ => test (Joint.first R) P i * test (Joint.second R) P i *
        (1 - alpha X p * eigen R.F i p + alpha X p ^ 2)) m * eigen R.F i m := by
    intro m hm
    rw [Correction.act_transport X hp (fun _ => rfl) h m hm,act_eigen X H _ _ hp hm]
    ring
  have he := Correction.act_transport Y hp (fun _ => rfl) ht n hn
  rw [one_mul,act_eigen Y H _ _ hp hn] at he
  rw [he]
  simp only [test,Joint.first,Joint.second,hX,hY,prod_insert ho]
  ring

/-- The coefficients are fixed before specifying either an eigenform or
the diagonal sequence on which the expansion is evaluated. -/
def Fixed (T : Finset ℕ) (A : (ℕ → ℝ) → ℝ) : Prop :=
  ∃ (S : Finset ℕ) (γ : ℕ → ℝ), (∀ s ∈ S, LocalIndex T s) ∧
    ∀ f, A f = ∑ s ∈ S, γ s * f s

variable {A B : (ℕ → ℝ) → ℝ}

theorem Fixed.add (hA : Fixed T A) (hB : Fixed T B) :
    Fixed T (fun f => A f + B f) := by
  obtain ⟨S,u,hs,ha⟩ := hA
  obtain ⟨R,v,hr,hb⟩ := hB
  refine ⟨S ∪ R,fun s => (if s ∈ S then u s else 0) + (if s ∈ R then v s else 0),
    fun s h => (mem_union.mp h).elim (hs s) (hr s),?_⟩
  intro f
  simp only [ha,hb,add_mul,ite_mul,zero_mul,sum_add_distrib,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr (subset_union_left : S ⊆ S ∪ R),
    inter_eq_right.mpr (subset_union_right : R ⊆ S ∪ R)]

theorem Fixed.scale (hA : Fixed T A) (c : ℝ) : Fixed T (fun f => c * A f) := by
  obtain ⟨S,u,hs,ha⟩ := hA
  exact ⟨S,fun s => c * u s,hs,fun f => by simp only [ha,mul_sum,mul_assoc]⟩

theorem fixed_act (D : Twist) (hp : p.Prime) (ht : p ∈ T)
    {F : (ℕ → ℝ) → ℕ → ℝ} (hF : ∀ n, LocalIndex T n → Fixed T (fun f => F f n))
    (n : ℕ) (hn : LocalIndex T n) :
    Fixed T (fun f => act D p (F f) n) := by
  have hdown : Fixed T (fun f => if p ∣ n then F f (n/p) else 0) := by
    by_cases hd : p ∣ n
    · simp only [if_pos hd]
      exact hF _ (Correction.divide_step hp hn hd)
    · simp only [if_neg hd]
      exact ⟨∅,fun _ => 0,by simp,by simp⟩
  have hplus := (hF _ (Correction.prime_step hp ht hn)).add hdown
  simp only [act,sub_eq_add_neg,← neg_mul]
  exact ((hF n hn).scale _).add (hplus.scale _)

theorem simultaneous (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (ht : P ⊆ T)
    (H : SecondStart.Hecke) :
    ∃ F : (ℕ → ℝ) → ℕ → ℝ,
      (∀ n, LocalIndex T n → Fixed T (fun f => F f n)) ∧
      (∀ R : Pair, R.D₁ = X → R.D₂ = Y → ∀ i n, 0 < n → F (eigen R.F i) n =
        eigen R.F i n * test (Joint.first R) P i * test (Joint.second R) P i) ∧
      (∀ n, 0 < n → F (crossCoeff X Y) n = surviving X Y P n * crossCoeff X Y n) := by
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨fun f => f,fun n hn => ⟨{n},fun _ => 1,by simpa using hn,by simp⟩,?_,?_⟩
    · simp [test]
    · simp [surviving]
  | @insert p P ho ih =>
    have hp := hP p (mem_insert_self _ _)
    have hu := ht (mem_insert_self p P)
    have hs : ∀ q ∈ P, Nat.Prime q := fun q hq => hP q (mem_insert_of_mem hq)
    obtain ⟨F,hF,h₁,h₂⟩ := ih hs ((subset_insert p P).trans ht)
    refine ⟨fun f => act Y p (act X p (F f)),?_,?_,?_⟩
    · exact fixed_act Y hp hu (F := fun f => act X p (F f)) (fixed_act X hp hu (F := F) hF)
    · exact fun R hX hY i => test_insert X Y R hX hY i H hp ho (h₁ R hX hY i)
    · exact main_insert X Y hp ho hs h₂

end MixedCorrection

/-- One finite expansion works for every pair with the specified two twists.
The convolution evaluates it to zero at every nonconstant local index. -/
theorem mixed_local_expansion (X Y : Twist) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    {r : ℕ} (hr : LocalIndex P r) (H : SecondStart.Hecke) :
    ∃ (S : Finset ℕ) (γ : ℕ → ℝ), (∀ s ∈ S, LocalIndex P s) ∧
      (∀ R : Pair, R.D₁ = X → R.D₂ = Y → ∀ i,
        eigen R.F i r * test (Joint.first R) P i * test (Joint.second R) P i =
          ∑ s ∈ S, γ s * eigen R.F i s) ∧
      (∑ s ∈ S, γ s * crossCoeff X Y s) =
        if r = 1 then (∏ p ∈ P, (1-alpha X p*alpha Y p)) else 0 := by
  obtain ⟨F,hF,h₁,h₂⟩ := MixedCorrection.simultaneous X Y P hp (Subset.refl P) H
  obtain ⟨S,γ,hs,he⟩ := hF r hr
  refine ⟨S,γ,hs,fun R hX hY i => (h₁ R hX hY i r hr.1).symm.trans (he _),?_⟩
  dsimp only at he
  rw [← he,h₂ r hr.1,MixedCorrection.surviving]
  by_cases ho : r = 1
  · have hc : ∀ q ∈ P, ¬q ∣ 1 := fun q hq h => (hp q hq).ne_one (Nat.dvd_one.mp h)
    rw [ho,if_pos hc,if_pos rfl,crossCoeff_one,mul_one]
  · obtain ⟨p,hp',hd⟩ := Nat.exists_prime_and_dvd ho
    have hn : ¬∀ q ∈ P, ¬q ∣ r := fun hx => hx p (hr.2 _ hp' hd) hd
    simp [hn,ho]

end QuadraticTwists.Arithmetic.Sieve
