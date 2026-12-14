import QuadraticTwists.TestedLinear
import QuadraticTwists.LocalSquare

/-! # A uniform Hecke expansion of the squared local correction

Represent a functional on all integer-indexed sequences by a fixed
finite set of admissible indices and coefficients bounded across all
instances. The eigenvalue expansion and cancellation against the
diagonal sequence then use exactly the same coefficients.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open TraceError Finset

namespace Correction

abbrev Action := Instance → (ℕ → ℝ) → ℝ

def Represented (T : Finset ℕ) (A : Action) : Prop :=
  ∃ (S : Finset ℕ) (γ : Instance → ℕ → ℝ) (G : ℝ), 0 < G ∧
    (∀ s ∈ S, LocalIndex T s) ∧ (∀ J s, |γ J s| ≤ G) ∧
    ∀ J f, A J f = ∑ s ∈ S, γ J s * f s

variable {T P : Finset ℕ} {A B : Action} {r p : ℕ}

theorem evaluation (hr : LocalIndex T r) : Represented T (fun _ f => f r) := by
  refine ⟨{r},fun _ _ => 1,1,one_pos,?_,by simp,by simp⟩
  simpa using hr

theorem zero : Represented T (fun _ _ => 0) :=
  ⟨∅,fun _ _ => 0,1,one_pos,by simp,by simp,by simp⟩

theorem combine (hA : Represented T A) (hB : Represented T B) :
    Represented T (fun J f => A J f + B J f) := by
  obtain ⟨S,u,U,hU,hs,hu,ha⟩ := hA
  obtain ⟨R,v,V,hV,hr,hv,hb⟩ := hB
  refine ⟨S ∪ R,fun J s => (if s ∈ S then u J s else 0) +
    (if s ∈ R then v J s else 0), U + V, by positivity,?_,?_,?_⟩
  · intro s h
    exact (mem_union.mp h).elim (hs s) (hr s)
  · intro J s
    apply (abs_add_le _ _).trans
    exact add_le_add (by split; exact hu J s; simpa using hU.le)
      (by split; exact hv J s; simpa using hV.le)
  intro J f
  simp only [ha,hb,add_mul,ite_mul,zero_mul,sum_add_distrib,← sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr (subset_union_left : S ⊆ S ∪ R),
    inter_eq_right.mpr (subset_union_right : R ⊆ S ∪ R)]

theorem multiply (h : Represented T A) {w : Instance → ℝ} {C : ℝ}
    (hc : 0 < C) (hw : ∀ J, |w J| ≤ C) :
    Represented T (fun J f => w J * A J f) := by
  obtain ⟨S,u,U,hU,hs,hu,ha⟩ := h
  refine ⟨S,fun J s => w J * u J s,C*U,by positivity,hs,?_,?_⟩
  · intro J s
    rw [abs_mul]
    exact mul_le_mul (hw J) (hu J s) (abs_nonneg _) hc.le
  intro J f
  simp only [ha,mul_sum,mul_assoc]

theorem prime_step (hp : Nat.Prime p) (ht : p ∈ T) (hr : LocalIndex T r) :
    LocalIndex T (p*r) := by
  refine ⟨Nat.mul_pos hp.pos hr.1,?_⟩
  intro q hq h
  rcases hq.dvd_mul.mp h with hd | hd
  · rcases (Nat.dvd_prime hp).mp hd with ho | ho
    · exact (hq.ne_one ho).elim
    · exact ho.symm ▸ ht
  · exact hr.2 q hq hd

theorem divide_step (hp : Nat.Prime p) (hr : LocalIndex T r) (hd : p ∣ r) :
    LocalIndex T (r/p) :=
  ⟨Nat.div_pos (Nat.le_of_dvd hr.1 hd) hp.pos, fun q hq h =>
    hr.2 q hq (h.trans (Nat.div_dvd_of_dvd hd))⟩

/-- The support and coefficient bounds are unaffected by the choice of
sequence being evaluated. -/
theorem act_represented (hp : Nat.Prime p) (ht : p ∈ T)
    {F : Instance → (ℕ → ℝ) → ℕ → ℝ}
    (hF : ∀ n, LocalIndex T n → Represented T (fun J f => F J f n))
    (n : ℕ) (hn : LocalIndex T n) :
    Represented T (fun J f => act J.D p (F J f) n) := by
  have hdown : Represented T (fun J f => if p ∣ n then F J f (n/p) else 0) := by
    by_cases hd : p ∣ n
    · simp only [if_pos hd]
      exact hF _ (divide_step hp hn hd)
    · simp only [if_neg hd]
      exact zero
  have hplus := combine (hF _ (prime_step hp ht hn)) hdown
  have hleft : ∀ J : Instance, |1 + alpha J.D p ^ 2| ≤ 2 := by
    intro J
    have h := pow_le_pow_left₀ (abs_nonneg _) (FirstMoment.character J.D p) 2
    rw [sq_abs,one_pow] at h
    rw [abs_of_nonneg (by positivity : 0 ≤ 1 + alpha J.D p ^ 2)]
    linarith
  have hright : ∀ J : Instance, |-alpha J.D p| ≤ 1 := by
    intro J
    rw [abs_neg]
    exact FirstMoment.character _ _
  simp only [act,sub_eq_add_neg,← neg_mul]
  exact combine (multiply (hF n hn) (by norm_num) hleft) (multiply hplus one_pos hright)

/-- Transport a relation through a prime operator when its scalar is
constant along that prime's ray. -/
theorem act_transport (D : Twist) (hp : Nat.Prime p) {f g c : ℕ → ℝ} {u : ℝ}
    (hc : ∀ n, c (p*n) = c n) (h : ∀ n, 0 < n → u * f n = c n * g n)
    (n : ℕ) (hn : 0 < n) :
    u * act D p f n = c n * act D p g n := by
  have hn₁ := h n hn
  have hn₂ := h (p*n) (Nat.mul_pos hp.pos hn)
  rw [hc] at hn₂
  by_cases hd : p ∣ n
  · have hn₃ := h (n/p) (Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos)
    have he := hc (n/p)
    rw [Nat.mul_div_cancel' hd] at he
    rw [← he] at hn₃
    rw [act,act,if_pos hd,if_pos hd]
    linear_combination (1 + alpha D p ^ 2) * hn₁ - (alpha D p) * hn₂ - (alpha D p) * hn₃
  · rw [act,act,if_neg hd,if_neg hd]
    linear_combination (1 + alpha D p ^ 2) * hn₁ - (alpha D p) * hn₂

def surviving (J : Instance) (P : Finset ℕ) (r : ℕ) :=
  if ∀ q ∈ P, ¬q ∣ r then factor J P else 0

theorem test_insert (J : Instance) (i : Fin J.F.d) (H : SecondStart.Hecke)
    (hp : Nat.Prime p) (ho : p ∉ P) {f : ℕ → ℝ}
    (hf : ∀ n, 0 < n → f n = eigen J.F i n * test J P i ^ 2)
    (n : ℕ) (hn : 0 < n) :
    actTwice J.D p f n = eigen J.F i n * test J (insert p P) i ^ 2 := by
  have h : ∀ n, 0 < n → 1 * f n = (fun _ : ℕ => test J P i ^ 2) n * eigen J.F i n :=
    fun n hn => by rw [one_mul,hf n hn,mul_comm]
  have hh := act_transport J.D hp (fun _ => rfl) (act_transport J.D hp (fun _ => rfl) h) n hn
  rw [one_mul,← actTwice,← actTwice,actTwice_eigen J.D H _ _ hp hn] at hh
  rw [hh,test,test,prod_insert ho]
  ring

theorem main_insert (J : Instance) (hp : Nat.Prime p) (ho : p ∉ P)
    (hP : ∀ q ∈ P, Nat.Prime q) {f : ℕ → ℝ}
    (hf : ∀ n, 0 < n → cq J.D * f n = surviving J P n * (alpha J.D n * tau n))
    (n : ℕ) (hn : 0 < n) :
    cq J.D * actTwice J.D p f n =
      surviving J (insert p P) n * (alpha J.D n * tau n) := by
  have hc (r : ℕ) : surviving J P (p*r) = surviving J P r := by
    simp only [surviving,prime_not_in P ho hp hP]
  have hh := act_transport J.D hp (g := fun n => alpha J.D n * tau n) hc hf
  rw [actTwice,act_transport J.D hp hc hh n hn,← actTwice,actTwice_main J.D hp hn]
  simp only [surviving,forall_mem_insert,factor_insert J ho hp]
  by_cases hd : p ∣ n
  · simp [hd]
  · simp only [hd,not_false_eq_true,true_and,if_false]
    split <;> ring

/-- T bounds the allowed support of the initial index. P is the set
of local primes inserted so far. -/
theorem simultaneous (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) (ht : P ⊆ T)
    (H : SecondStart.Hecke) :
    ∃ F : Instance → (ℕ → ℝ) → ℕ → ℝ,
      (∀ n, LocalIndex T n → Represented T (fun J f => F J f n)) ∧
      (∀ J i n, 0 < n → F J (eigen J.F i) n = eigen J.F i n * test J P i ^ 2) ∧
      (∀ J n, 0 < n → cq J.D * F J (fun s => alpha J.D s * tau s) n =
        surviving J P n * (alpha J.D n * tau n)) := by
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨fun _ f => f,fun _ hn => evaluation hn,?_,?_⟩
    · simp [test]
    · simp [surviving,empty_test_factor]
  | @insert p P ho ih =>
    have hp := hP p (mem_insert_self _ _)
    have hu := ht (mem_insert_self p P)
    have hs : ∀ q ∈ P, Nat.Prime q := fun q hq => hP q (mem_insert_of_mem hq)
    obtain ⟨F,hF,h₁,h₂⟩ := ih hs ((subset_insert p P).trans ht)
    refine ⟨fun J f => actTwice J.D p (F J f),?_,?_,?_⟩
    · exact act_represented hp hu (F := fun J f => act J.D p (F J f))
        (act_represented hp hu (F := F) hF)
    · exact fun J i => test_insert J i H hp ho (h₁ J i)
    · exact fun J => main_insert J hp ho hs (h₂ J)

end Correction

/-- Uniform expansion of λ(r) times the squared correction. The same
bounded coefficients produce exact diagonal cancellation for every
nonconstant local Hecke index, including ramified primes. -/
theorem local_expansion (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) {r : ℕ}
    (hr : LocalIndex P r) (H : SecondStart.Hecke) :
    ∃ (S : Finset ℕ) (γ : Instance → ℕ → ℝ) (G : ℝ), 0 < G ∧
      (∀ s ∈ S, LocalIndex P s) ∧ (∀ J s, |γ J s| ≤ G) ∧
      (∀ J i, eigen J.F i r * test J P i ^ 2 = ∑ s ∈ S, γ J s * eigen J.F i s) ∧
      (∀ J, cq J.D * (∑ s ∈ S, γ J s * alpha J.D s * tau s) =
        if r = 1 then factor J P else 0) := by
  obtain ⟨F,hF,h₁,h₂⟩ := Correction.simultaneous P hp (Subset.refl P) H
  obtain ⟨S,γ,G,hG,hs,hγ,he⟩ := hF r hr
  refine ⟨S,γ,G,hG,hs,hγ,fun J i => (h₁ J i r hr.1).symm.trans (he J _),?_⟩
  intro J
  have h := h₂ J r hr.1
  dsimp only at he
  rw [he] at h
  simp only [mul_assoc] at h ⊢
  rw [h,Correction.surviving]
  by_cases ho : r = 1
  · have hc : ∀ q ∈ P, ¬q ∣ 1 := fun q hq h => (hp q hq).ne_one (Nat.dvd_one.mp h)
    rw [ho,if_pos hc,if_pos rfl,alpha_one]
    simp [tau]
  · obtain ⟨p,hp',hd⟩ := Nat.exists_prime_and_dvd ho
    have hn : ¬∀ q ∈ P, ¬q ∣ r := fun hx => hx p (hr.2 _ hp' hd) hd
    simp [hn,ho]

end QuadraticTwists.Arithmetic.Sieve
