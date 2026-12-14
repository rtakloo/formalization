import QuadraticTwists.ShortGaussian

/-! # Cancellation at marked short primes in the linear moment of §16 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.LinearGaussian
open Sieve Finset Real Filter Topology Squarefree Detection HarmonicBox PrimeMoment
open scoped Classical

variable (A : Box)

def marked (T : Finset A.Place) (g : Divisor A.Place → ℝ) (x : ℝ) :=
  S A.p x (fun d => (∏ i ∈ T, (1-bit A.p i d)) * g d)

def omitAt (i : A.Place) (g : Divisor A.Place → ℝ) (d : Divisor A.Place) :=
  if d i then 0 else g d

theorem peel (T : Finset A.Place) (g : Divisor A.Place → ℝ) (x : ℝ)
    {i : A.Place} (hi : i ∉ T) (hg : ∀ d, g (flipAt i d) = g d) :
    marked A (insert i T) g x =
    marked A T (omitAt A i g) x - marked A T (omitAt A i g) (x/A.p i) := by
  let f := fun d => (∏ j ∈ T, (1-bit A.p j d)) * g d
  have hf (d) : f (flipAt i d) = f d := by
    unfold f
    rw [hg]
    congr 1
    exact prod_congr rfl fun j hj => by
      simp [bit,flipAt,show j ≠ i from fun e => hi (e ▸ hj)]
  have ho (u : ℝ) : marked A T (omitAt A i g) u = S A.p u f - included A.p i u f := by
    unfold marked included S
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun d _ => by cases h : d i <;> simp [omitAt,h,f]
  rw [ho,ho,← remove A.p i (A.prime_gt i) x f hf]
  unfold marked included S
  rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun d _ => by
    dsimp only
    rw [prod_insert hi]
    cases h : d i <;> simp [f,bit,h]; ring

theorem band (g : Divisor A.Place → ℝ) (hg : ∀ d, 0 ≤ g d ∧ g d ≤ 1)
    {x y : ℝ} (h : y ≤ x) :
    |S A.p x g - S A.p y g| ≤ H A.p (cut A.p x) - H A.p (cut A.p y) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (order_sum _ A.prime_gt h g g
    (fun d => (hg d).1) (fun _ => le_rfl))),S,S,H,H,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_le_sum fun d _ => ?_
  have hw : 0 ≤ weight A.p d := by
    refine prod_nonneg fun i _ => ?_
    unfold mass
    split
    · exact div_nonneg zero_le_one (sub_nonneg.mpr (A.prime_gt i).le)
    · norm_num
  have hc : cut A.p y d ≤ cut A.p x d := by
    unfold cut
    split
    · rename_i hy; rw [if_pos (hy.trans h)]
    · split <;> norm_num
  rw [← sub_mul]
  exact mul_le_of_le_one_right (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hc hw)) (hg d).2

theorem marked_bound {E Y : ℝ} (hh : PrimeSum.Harmonic A E)
    (hc : 0 ≤ A.c) (he : 0 ≤ E) (hy : 1 ≤ Y)
    (T : Finset A.Place) (ht : T.Nonempty) (hp : ∀ i ∈ T, A.p i ≤ Y)
    (g : Divisor A.Place → ℝ) (hg : ∀ d, 0 ≤ g d ∧ g d ≤ 1)
    (hf : ∀ i ∈ T, ∀ d, g (flipAt i d) = g d)
    {x : ℝ} (hx : Y^T.card ≤ x) (hu : x ≤ A.X) :
    |marked A T g x| ≤ 2^T.card * (A.c * log Y + 2*E) := by
  induction T using Finset.induction_on generalizing x g with
  | empty => simp at ht
  | @insert i T hi ih =>
    have hpi := hp i (mem_insert_self _ _)
    have h1 := A.prime_gt i
    have h0 := zero_lt_one.trans h1
    rw [card_insert_of_not_mem hi,pow_succ] at hx
    have hy' : 0 < Y := zero_lt_one.trans_le hy
    have hx' : Y^T.card ≤ x/A.p i := (le_div_iff₀ h0).mpr
      ((mul_le_mul_of_nonneg_left hpi (by positivity)).trans hx)
    have hi' : 1 ≤ x/A.p i := (one_le_pow₀ hy).trans hx'
    have hle := div_le_self (show 0 ≤ x by exact le_trans (by positivity) hx) h1.le
    have hg' (d) : 0 ≤ omitAt A i g d ∧ omitAt A i g d ≤ 1 := by
      unfold omitAt; split; norm_num; exact hg d
    rw [peel A T g x hi (hf i (mem_insert_self _ _)),card_insert_of_not_mem hi]
    rcases T.eq_empty_or_nonempty with rfl|ht'
    · simp only [marked,prod_empty,one_mul,card_empty,pow_one]
      apply (band A _ hg' hle).trans
      have hv := (abs_le.mp (hh _ (hi'.trans hle) hu)).2
      have hw := (abs_le.mp (hh _ hi' (hle.trans hu))).1
      rw [log_div (zero_lt_one.trans_le (hi'.trans hle)).ne' h0.ne'] at hw
      have hm := mul_le_mul_of_nonneg_left (log_le_log h0 hpi) hc
      linarith [mul_nonneg hc (log_nonneg hy)]
    · have hp' := fun j hj => hp j (mem_insert_of_mem hj)
      have hf' (j : A.Place) (hj : j ∈ T) (d : Divisor A.Place) :
          omitAt A i g (flipAt j d) = omitAt A i g d := by
        have hne : i ≠ j := fun e => hi (e.symm ▸ hj)
        unfold omitAt
        rw [hf j (mem_insert_of_mem hj)]
        simp [flipAt,hne]
      exact (abs_sub _ _).trans ((add_le_add
        (ih ht' hp' _ hg' hf' (hx'.trans hle) hu)
        (ih ht' hp' _ hg' hf' hx' (hle.trans hu))).trans_eq (by rw [pow_succ]; ring))


def markedSet (n : ℕ) := univ.filter fun i : A.Place => i.val ∣ n

def Smooth (T : Finset ℕ) (n : ℕ) := ∀ p : ℕ, p.Prime → p ∣ n → p ∈ T

theorem marked_card {T : Finset ℕ} {n : ℕ} (hn : Smooth T n) :
    ((markedSet A n).card : ℝ) ≤ load T n := by
  have h : (markedSet A n).card ≤ (T.filter fun p => p ∣ n).card := by
    refine card_le_card_of_injOn (fun i => i.val) ?_ ?_
    · intro i hi
      have hd := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨hn _ (in_support A _ i.property) hd,hd⟩
    · exact fun _ _ _ _ he => Subtype.ext he
  simpa only [load,← sum_filter,sum_const,nsmul_eq_mul,mul_one] using
    (Nat.cast_le.mpr h : ((markedSet A n).card:ℝ) ≤ _)

theorem detector_bound {E Y : ℝ} (hh : PrimeSum.Harmonic A E)
    (hc : 0 ≤ A.c) (he : 0 ≤ E) (hy : 1 ≤ Y)
    {T : Finset ℕ} (ht : T ⊆ A.support) (hp : ∀ p ∈ T, (p:ℝ) ≤ Y)
    {d n : ℕ} (hx : Y^d ≤ A.X) (hn : Smooth T n) (hl : load T n ≤ d) (hne : n ≠ 1) :
    |detector A.p A.X (marks A n)| ≤ 2^d * (A.c * log Y + 2*E) := by
  obtain ⟨p,hpr,hpd⟩ := Nat.exists_prime_and_dvd hne
  have hne' : (markedSet A n).Nonempty :=
    ⟨⟨p,ht (hn _ hpr hpd)⟩,mem_filter.mpr ⟨mem_univ _,hpd⟩⟩
  have hl' := Nat.cast_le (α := ℝ) |>.mp ((marked_card A hn).trans hl)
  have eq : detector A.p A.X (marks A n) = marked A (markedSet A n) (fun _ => 1) A.X := by
    rw [transform _ A.prime_gt]
    simp only [marked,markedSet,prod_filter,mul_one,response,marks,decide_eq_true_eq]
  rw [eq]
  have hpp : ∀ i ∈ markedSet A n, A.p i ≤ Y :=
    fun i hi => hp _ (hn _ (in_support A _ i.property) (mem_filter.mp hi).2)
  refine (marked_bound A hh hc he hy _ hne' hpp _ (fun _ => by simp)
    (fun _ _ _ => rfl) ((pow_le_pow_right₀ hy hl').trans hx) le_rfl).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hl')
    (add_nonneg (mul_nonneg hc (log_nonneg hy)) (by positivity))


structure Reach (T : Finset ℕ) (Y : ℝ) (d k n : ℕ) : Prop where
  pos : 0 < n
  smooth : Smooth T n
  count : load T n + k ≤ d
  size : (n:ℝ) * Y^k ≤ Y^d

variable {T : Finset ℕ} {Y : ℝ} {d k n : ℕ}

theorem Reach.up (h : Reach T Y d (k+1) n) (hp : ∀ p ∈ T, Nat.Prime p)
    (hy : 1 ≤ Y) {p : ℕ} (hpt : p ∈ T) (hpy : (p:ℝ) ≤ Y) :
    Reach T Y d k (p*n) := by
  have hl := h.count
  push_cast at hl
  refine ⟨Nat.mul_pos (hp _ hpt).pos h.pos,?_,by linarith [load_mul T hp hpt n],?_⟩
  · intro q hq hd
    rcases hq.dvd_mul.mp hd with hv|hv
    · rwa [(Nat.prime_dvd_prime_iff_eq hq (hp p hpt)).mp hv]
    exact h.smooth _ hq hv
  rw [Nat.cast_mul]
  have hy' := zero_lt_one.trans_le hy
  apply le_trans _ h.size
  rw [pow_succ]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpy
    (Nat.cast_nonneg n)) (by positivity : 0 ≤ Y^k)).trans_eq (by ring)

theorem Reach.down (h : Reach T Y d (k+1) n) (hy : 1 ≤ Y) {p : ℕ}
    (hp : p.Prime) (hd : p ∣ n) : Reach T Y d k (n/p) := by
  have hl := h.count
  push_cast at hl
  refine ⟨Nat.div_pos (Nat.le_of_dvd h.pos hd) hp.pos,fun q hq hq' =>
    h.smooth q hq (hq'.trans (Nat.div_dvd_of_dvd hd)),by linarith [load_div T hd],?_⟩
  have hy' := zero_lt_one.trans_le hy
  exact (mul_le_mul (Nat.cast_le.mpr (Nat.div_le_self n p))
    (pow_le_pow_right₀ hy (Nat.le_succ k)) (by positivity) (by positivity)).trans h.size

theorem weighted_step (hp : ∀ p ∈ T, Nat.Prime p) (hy : 1 ≤ Y)
    (ht : ∀ p ∈ T, (p:ℝ) ≤ Y) (h : Reach T Y d (k+1) n)
    {a f g : ℕ → ℝ} (ha : ∀ p ∈ T, |a p| ≤ 1/√(p:ℝ))
    {e : ℝ} (he : 0 ≤ e) (hf : ∀ m, Reach T Y d k m → |f m - g m| ≤ e / √(m:ℝ)) :
    |step T a f n - step T a g n| ≤
      ((∑ p ∈ T, 1/(p:ℝ)) + d) * e / √(n:ℝ) := by
  have hn := h.pos
  rw [step,step,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ p ∈ T, (1/(p:ℝ) + if p ∣ n then 1 else 0) * (e / √(n:ℝ)) := by
      refine sum_le_sum fun p hpt => ?_
      have hpp := (hp _ hpt).pos
      have hq : (0:ℝ) < p := by positivity
      rw [← mul_sub,abs_mul,add_sub_add_comm,add_mul]
      apply (mul_le_mul (ha p hpt) (abs_add_le _ _) (abs_nonneg _) (by positivity)).trans
      rw [mul_add]
      apply add_le_add
      · apply (mul_le_mul_of_nonneg_left (hf _ (h.up hp hy hpt (ht p hpt))) (by positivity : 0 ≤ 1/√(p:ℝ))).trans_eq
        rw [Nat.cast_mul,sqrt_mul hq.le,div_mul_div_comm,div_mul_div_comm,← mul_assoc, mul_self_sqrt hq.le]
      · split
        · rename_i hd
          apply (mul_le_mul_of_nonneg_left (hf _ (h.down hy (hp _ hpt) hd)) (by positivity : 0 ≤ 1/√(p:ℝ))).trans_eq
          rw [one_mul,div_mul_div_comm,one_mul,← sqrt_mul hq.le,← Nat.cast_mul,Nat.mul_div_cancel' hd]
        · simp
    _ ≤ _ := by
      rw [← sum_mul,sum_add_distrib,mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
        ((le_add_of_nonneg_right (Nat.cast_nonneg (k+1))).trans h.count)) (by positivity)

def agree (T : Finset ℕ) (Y : ℝ) (d : ℕ) (e : ℝ) (k : ℕ) (f g : ℕ → ℝ) :=
  ∀ n, Reach T Y d k n → |f n - g n| ≤
    ((∑ p ∈ T, 1/(p:ℝ)) + d)^k * e / √(n:ℝ)

theorem raise_power (hp : ∀ p ∈ T, Nat.Prime p) (hy : 1 ≤ Y)
    (ht : ∀ p ∈ T, (p:ℝ) ≤ Y) (H : SecondStart.Hecke)
    {a : ℕ → ℝ} (ha : ∀ p ∈ T, |a p| ≤ 1/√(p:ℝ))
    {e : ℝ} (he : 0 ≤ e) (F : Population) (g : Fin F.d → ℝ)
    (z : ℝ) (f : ℕ → ℕ → ℝ) (hf : ∀ j, f (j+1) = step T a (f j))
    (j : ℕ) (hb : agree T Y d e j (fun n => TraceError.mean F (fun i => g i * eigen F i n))
      (fun n => z * f 0 n)) (i : ℕ) :
    agree T Y d e (i+j) (moment T a F g i) (fun n => z * f i n) := by
  induction i with
  | zero => rw [Nat.zero_add]; intro n hn; simpa only [moment,pow_zero,mul_one] using hb n hn
  | succ i ih =>
    rw [Nat.succ_add]
    intro n hn
    have hz : step T a (fun m => z*f i m) n = z*step T a (f i) n := step_scale T a _ _ _
    dsimp only
    rw [advance T a hp H F g i n hn.pos,hf,← hz,pow_succ']
    rw [mul_assoc]
    exact weighted_step hp hy ht hn ha (by positivity) ih


open TraceError

theorem expansion (hp : ∀ p ∈ T, Nat.Prime p) (hy : 1 ≤ Y)
    (ht : ∀ p ∈ T, (p:ℝ) ≤ Y) (H : SecondStart.Hecke)
    {a b : ℕ → ℝ} (ha : ∀ p ∈ T, |a p| ≤ 1/√(p:ℝ)) (hb : ∀ p ∈ T, |b p| ≤ 1/√(p:ℝ))
    {e : ℝ} (he : 0 ≤ e) (F : Population) (g : Fin F.d → ℝ)
    (z : ℝ) (i j : ℕ) (h : ∀ n, Reach T Y (i+j) 0 n →
      |mean F (fun t => g t * eigen F t n) - (if n = 1 then z else 0)| ≤ e / √(n:ℝ)) :
    |mean F (fun t => g t * (poly T a F t ^ i * poly T b F t ^ j)) -
      z * mixed T a b i j 1| ≤ ((∑ p ∈ T, 1/(p:ℝ)) + (i+j:ℕ))^(i+j) * e := by
  have h₀ : agree T Y (i+j) e 0 (fun n => mean F (fun t => g t * eigen F t n))
      (fun n => z * walk T b 0 n) := by
    intro n hn; simpa only [walk,mul_ite,mul_one,mul_zero,pow_zero,one_mul] using h n hn
  have h₁ := raise_power hp hy ht H hb he F g z (walk T b) (fun _ => by funext; rw [walk]) 0 h₀ j
  rw [Nat.add_zero] at h₁
  have h₂ := raise_power hp hy ht H ha he F (fun t => g t * poly T b F t ^ j)
    z (fun k => mixed T a b k j) (fun _ => by simp only [mixed]) j (d := i+j) (by
      intro n hn
      simpa only [moment,mixed,mul_assoc,mul_left_comm,mul_comm] using h₁ n hn) i
  have hl : load T 1 = 0 := sum_eq_zero fun p h => if_neg (hp p h).not_dvd_one
  have hr : Reach T Y (i+j) (i+j) 1 :=
    ⟨one_pos,fun p h hd => (h.not_dvd_one hd).elim,by simp [hl],by simp⟩
  simpa only [moment,eigen_one,one_mul,Nat.cast_one,sqrt_one,div_one,mul_assoc,
    mul_comm,mul_left_comm] using h₂ 1 hr

def principal (s n : ℕ) := shiftedLinear A s n (testedMain A.J.D A.P) / (2*A.normalizer)

theorem principal_bound (hp : ∀ p ∈ A.P, Nat.Prime p) {s : ℕ} (hs : LocalIndex A.P s)
    {E : ℝ} (hh : PrimeSum.Harmonic A E) (hc : 0 ≤ A.c) (he : 0 ≤ E)
    (hy : 1 ≤ Y) (ht : T ⊆ A.support) (hq : ∀ p ∈ T, (p:ℝ) ≤ Y)
    (hx : Y^d ≤ A.X) (hn : Reach T Y d 0 n) :
    |principal A s n - (if n = 1 then (if s = 1 then 1 else 0) else 0)| ≤
      (2^d * (A.c*log Y+2*E) / A.normalizer) / √(n:ℝ) := by
  have hz := A.normalizer_pos ((one_le_pow₀ hy).trans hx)
  have hu := add_nonneg (mul_nonneg hc (log_nonneg hy)) (by positivity : 0 ≤ 2*E)
  have hq' (p : ℕ) (h : p ∈ A.P) : ¬p ∣ n := fun hd =>
    (mem_sdiff.mp (ht (hn.smooth p (hp p h) hd))).2 (mem_union_left _ h)
  by_cases h : s = 1
  · subst s
    rw [principal,box_coefficient A hp hq',if_pos rfl]
    by_cases h1 : n = 1
    · subst n
      have hdet : detector A.p A.X (marks A 1) = A.normalizer := by
        have hne (i : A.Place) := (in_support A _ i.property).not_dvd_one
        rw [transform _ A.prime_gt,← mass_eq]
        simp [response,Detection.Z,marks,hne]
      rw [hdet,alpha_one,one_mul,div_self hz.ne',if_pos rfl,sub_self,abs_zero]
      positivity
    rw [if_neg h1,sub_zero,abs_div,abs_mul,abs_of_pos hz]
    have ha : |alpha A.J.D n| ≤ 1 / √(n:ℝ) := by
      rw [alpha,abs_div,abs_of_nonneg (sqrt_nonneg _)]
      exact div_le_div_of_nonneg_right
        ((Complex.abs_re_le_norm _).trans (A.J.D.χ.norm_le_one _)) (sqrt_nonneg _)
    have hd := detector_bound A hh hc he hy ht hq hx hn.smooth
      (by simpa using hn.count) h1
    exact (div_le_div_of_nonneg_right (mul_le_mul ha hd (abs_nonneg _) (by positivity))
      hz.le).trans_eq (by ring)
  obtain ⟨p,hp',hd⟩ := Nat.exists_prime_and_dvd h
  have hu' (r : ℕ) : testedMain A.J.D A.P (s*r) = 0 := by
    rw [testedMain,if_neg]
    exact fun hv => hv p (hs.2 p hp' hd) (dvd_mul_of_dvd_left hd _)
  simp only [principal,shiftedLinear,hu',sum_const_zero,mul_zero,zero_div,if_neg h,
    ite_self,sub_zero,abs_zero]
  positivity

end QuadraticTwists.Arithmetic.Joint.LinearGaussian
