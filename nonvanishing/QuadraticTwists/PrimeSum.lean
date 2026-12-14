import QuadraticTwists.Mollifier
import QuadraticTwists.Aggregate

/-!
# The logarithmic form in §§10 and 12
A discrete summation argument via pairs of primes gives the leading
constant and explicit errors, including the excluded primes.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.PrimeSum
open Real Finset Sieve Squarefree

def a (p : ℕ) := log p / (p:ℝ)
def A (X : ℝ) := ∑ p ∈ primes X, a p
def L (X : ℝ) (p : ℕ) := a p * log (X/p)
def Mertens (M : ℝ) : Prop := 0 ≤ M ∧ ∀ X : ℝ, 1 ≤ X → |A X - log X| ≤ M

variable {p : ℕ} {X M : ℝ}

theorem prime_bounds (hp : p ∈ primes X) : 2 ≤ (p:ℝ) ∧ (p:ℝ) ≤ X := by
  obtain ⟨hp,hq⟩ := mem_filter.mp hp
  have hl : p ≤ ⌊X⌋₊ := Nat.le_of_lt_succ (mem_range.mp hp)
  have hX : 0 < X := zero_lt_one.trans_le (Nat.floor_pos.mp (hq.one_lt.le.trans hl))
  exact ⟨by exact_mod_cast hq.two_le, (Nat.cast_le.mpr hl).trans (Nat.floor_le hX.le)⟩

theorem a_bounds (hp : p ∈ primes X) : 0 ≤ a p ∧ a p ≤ 1 := by
  have h₂ := (prime_bounds hp).1
  have h : 0 < (p:ℝ) := by linarith
  exact ⟨div_nonneg (log_nonneg (by linarith)) h.le,
    (div_le_one h).mpr ((log_le_sub_one_of_pos h).trans (by linarith))⟩

theorem prime_prefix (hp : p ∈ primes X) :
    A p = ∑ q ∈ primes X, if q ≤ p then a q else 0 := by
  have h := (mem_filter.mp hp).1
  rw [← sum_filter,A]
  congr 1
  unfold primes at *
  ext n
  simp only [mem_filter,mem_range,Nat.floor_natCast,Nat.lt_succ_iff] at *
  exact ⟨fun hn => ⟨⟨hn.1.trans h,hn.2⟩,hn.1⟩,fun hn => ⟨hn.2,hn.1.2⟩⟩

/-- Count ordered pairs twice, correcting the diagonal once. -/
theorem pairs (X : ℝ) :
    2 * (∑ p ∈ primes X, a p * A p) =
      A X ^ 2 + ∑ p ∈ primes X, (a p)^2 := by
  let S := primes X
  let F := fun p q : ℕ => a p * (if q ≤ p then a q else 0)
  have h : (∑ p ∈ primes X, a p * A p) = ∑ p ∈ S, ∑ q ∈ S, F p q := by
    apply sum_congr rfl
    intro p hp
    rw [prime_prefix hp,Finset.mul_sum]
  rw [h,two_mul]
  conv_lhs => lhs; rw [sum_comm]
  rw [← sum_add_distrib,A,sq,sum_mul]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  have hd := (sum_ite_eq' S p (fun _ => a p ^ 2)).trans (if_pos hp)
  rw [← sum_add_distrib,mul_sum,← hd,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  rcases lt_trichotomy p q with h|h|h
  · simp [F,h.le,not_le_of_gt h,h.ne']; ring
  · subst q; simp [F]; ring
  · simp [F,h.le,not_le_of_gt h,h.ne]


def remainder (M X : ℝ) := M^2 + (2*M+1)*(log X+M)

theorem mertens_sum (hm : Mertens M) (hx : 1 ≤ X) :
    |2 * (∑ p ∈ primes X, L X p) - (log X)^2| ≤ remainder M X := by
  have hx' : 0 < X := by linarith
  have err (p : ℕ) (hp : p ∈ primes X) :
      |2*a p*(A p - log p)-(a p)^2| ≤ (2*M+1)*a p := by
    have hp1 : (1:ℝ) ≤ p := by linarith [(prime_bounds hp).1]
    obtain ⟨ha,hb⟩ := a_bounds hp
    have hw := hm.2 p hp1
    have hw' := (mul_le_mul_of_nonneg_left hw ha)
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*a p),abs_of_nonneg (sq_nonneg (a p))]
    nlinarith only [ha,hb,hw']
  have he := (abs_sum_le_sum_abs _ _).trans (sum_le_sum err)
  rw [← Finset.mul_sum] at he
  have hh : |A X - log X| ≤ M := hm.2 X hx
  have hz : |(A X - log X)^2| ≤ M^2 :=
    (abs_pow _ _).trans_le (pow_le_pow_left₀ (abs_nonneg _) hh _)
  have hid : (∑ p ∈ primes X, L X p) =
      A X * log X - ∑ p ∈ primes X, a p * log p := by
    unfold A
    rw [Finset.sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro p hp
    have hpp : 0 < (p:ℝ) := by linarith [(prime_bounds hp).1]
    rw [L, Real.log_div hx'.ne' hpp.ne',mul_sub]
  have heq : 2 * (∑ p ∈ primes X, L X p) - (log X)^2 =
      (∑ p ∈ primes X, (2*a p*(A p-log p) - (a p)^2)) - (A X - log X)^2 := by
    simp_rw [hid,mul_sub, sum_sub_distrib, mul_assoc,← Finset.mul_sum]
    linarith only [pairs X]
  rw [heq]
  apply (abs_sub _ _).trans
  apply (add_le_add he hz).trans
  rw [remainder,add_comm (M^2)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp hh).2] :
    A X ≤ log X+M) (by linarith [hm.1] : 0 ≤ 2*M+1)) _

def excluded (S : Finset ℕ) (X : ℝ) := ∑ p ∈ primes X \ S, a p

theorem restriction (hm : Mertens M) (hx : 1 ≤ X)
    {S : Finset ℕ} (hs : S ⊆ primes X) :
    |2 * (∑ p ∈ S, L X p) - (log X)^2| ≤
      remainder M X + 2*excluded S X*log X := by
  have he : |∑ p ∈ primes X \ S, L X p| ≤ excluded S X*log X := by
    rw [excluded,Finset.sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro p hp
    have h := (mem_sdiff.mp hp).1
    obtain ⟨h₂,hpX⟩ := prime_bounds h
    have hpp : 0 < (p:ℝ) := by linarith
    have h₁ := (a_bounds h).1
    have hl := Real.log_nonneg ((le_div_iff₀ hpp).mpr (by linarith : 1*(p:ℝ) ≤ X))
    rw [L,abs_of_nonneg (mul_nonneg h₁ hl), log_div (by linarith) hpp.ne']
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.log_nonneg (by linarith))) h₁
  have hf := mertens_sum hm hx
  rw [← Finset.sum_sdiff hs] at hf
  rw [show 2 * (∑ p ∈ S, L X p) - (log X)^2 =
      (2*((∑ p ∈ primes X \ S, L X p) + ∑ p ∈ S, L X p)-(log X)^2) -
      2*(∑ p ∈ primes X \ S, L X p) by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_assoc 2]
  exact add_le_add hf (mul_le_mul_of_nonneg_left he (by norm_num))


variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Exact removal of multiples of the distinguished prime. -/
theorem remove (P : ι → ℝ) (hp : ∀ j, 1 < P j) (j : ι) (X : ℝ) :
    H P (cut P (X / P j)) = slice P j X + (1/(P j-1))*slice P j (X/P j) := by
  let f := fun m : Divisor ι => if m j then cut P X m * rest P j m else 0
  have ht : 0 < P j := by linarith [hp j]
  change H P (cut P (X / P j)) = (∑ m, f m) + _
  rw [← flip_sum j f,slice,mul_sum,← sum_add_distrib,H]
  apply sum_congr rfl
  intro m _
  have hw : weight P m = mass (P j) (m j)*rest P j m :=
    (mul_prod_erase _ _ (mem_univ j)).symm
  have hr : rest P j (flipAt j m) = rest P j m := by
    unfold rest
    apply prod_congr rfl
    intro i hi
    simp [flipAt,(mem_erase.mp hi).1]
  rw [hw]
  dsimp only [f]
  rw [hr]
  cases h : m j
  · have he : index P (flipAt j m) = P j * index P m := by
      unfold index
      rw [← mul_prod_erase _ _ (mem_univ j),← mul_prod_erase _ (fun i => if m i then P i else 1) (mem_univ j)]
      simp only [flipAt,h, Bool.not_false,ite_true,Bool.false_eq_true,ite_false,one_mul]
      congr 1
      apply prod_congr rfl
      intro i hi
      simp [(mem_erase.mp hi).1]
    have hc : cut P X (flipAt j m) = cut P (X/P j) m := by
      simp only [cut,he,mul_comm (P j),le_div_iff₀ ht]
    rw [hc]
    simp [mass,flipAt,h]
    ring
  · simp [mass,flipAt,h]
    ring

theorem slice_nonneg (P : ι → ℝ) (hp : ∀ j, 1 < P j) (j : ι) (X : ℝ) :
    0 ≤ slice P j X := by
  apply sum_nonneg
  intro m _
  split
  · apply mul_nonneg
    · unfold cut; split <;> norm_num
    apply prod_nonneg
    intro i _
    unfold mass
    split
    · exact (one_div_pos.mpr (sub_pos.mpr (hp i))).le
    · exact zero_le_one
  · exact le_rfl

theorem slice_mono (P : ι → ℝ) (hp : ∀ j, 1 < P j) (j : ι) {X Y : ℝ} (h : X ≤ Y) :
    slice P j X ≤ slice P j Y := by
  apply sum_le_sum
  intro m _
  split
  · apply mul_le_mul_of_nonneg_right
    · unfold cut; split_ifs <;> first | norm_num1; done | linarith
    apply prod_nonneg
    intro i _
    unfold mass
    split
    · exact (one_div_pos.mpr (sub_pos.mpr (hp i))).le
    · exact zero_le_one
  · exact le_rfl


theorem local_bound {u v p H : ℝ} (h : 2 ≤ p) (hv : 0 ≤ v) (hu : v ≤ u)
    (he : H = u + 1/(p-1)*v) :
    |(2/(p-1)+1/(p-1)^2)*u - (2/p)*H| ≤ 8/p^2 * H := by
  have hp : 0 < p := by linarith
  have hd : 0 < p-1 := by linarith
  have h0 : 0 ≤ u := hv.trans hu
  have hH : u ≤ H := by rw [he]; exact le_add_of_nonneg_right (by positivity)
  have hs : 1/(p-1) ≤ 2/p := (div_le_div_iff₀ hd hp).mpr (by linarith)
  have h₁ : 2/(p*(p-1)) ≤ 4/p^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h₂ : 1/(p-1)^2 ≤ 4/p^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ p-2 by linarith) (show 0 ≤ 3*p-2 by linarith)]
  rw [show (2/(p-1)+1/(p-1)^2)*u - (2/p)*H =
    2/(p*(p-1))*(u-v) + 1/(p-1)^2*u by rw [he]; field_simp; ring]
  have h₃ : 0 ≤ u-v := sub_nonneg.mpr hu
  rw [abs_of_nonneg (by positivity : 0 ≤ 2/(p*(p-1))*(u-v) + 1/(p-1)^2*u)]
  apply (add_le_add (mul_le_mul h₁ (show u-v ≤ H by linarith) h₃ (by positivity))
      (mul_le_mul h₂ hH h0 (by positivity))).trans_eq
  ring

/-- A single harmonic estimate at all shorter arguments is enough. -/
def Harmonic (B : Box) (E : ℝ) := ∀ Y : ℝ, 1 ≤ Y → Y ≤ B.X →
  |H B.p (cut B.p Y) - B.c*log Y| ≤ E

variable {B : Box} {E : ℝ}

def loss (B : Box) (E : ℝ) (p : ℕ) :=
  16 * (B.c * log B.X + E) * Aggregate.decay p + 2*E*a p

theorem single_prime (hc : 0 ≤ B.c) (hE : Harmonic B E) (j : B.Place) :
    |log (B.p j)*((2/(B.p j-1)+1/(B.p j-1)^2)*slice B.p j B.X) -
      2*B.c*L B.X j.val| ≤ loss B E j.val := by
  have hmem := (mem_sdiff.mp j.property).1
  obtain ⟨h2,hX⟩ := prime_bounds hmem
  change 2 ≤ B.p j at h2
  change B.p j ≤ B.X at hX
  have hp : 0 < B.p j := by linarith
  have hx : 0 < B.X := by linarith
  have hy : 1 ≤ B.X/B.p j := (le_div_iff₀ hp).mpr (by simpa)
  have hy' : B.X/B.p j ≤ B.X := div_le_self hx.le (B.prime_gt j).le
  have h := hE _ hy hy'
  let W := H B.p (cut B.p (B.X/B.p j))
  have hw : |W - B.c*log (B.X/B.p j)| ≤ E := h
  have hw' : W ≤ B.c * log B.X + E := by
    have he := mul_le_mul_of_nonneg_left (log_le_log (by linarith) hy') hc
    linarith only [he,(abs_le.mp hw).2]
  have hi := local_bound h2 (slice_nonneg B.p B.prime_gt j _)
    (slice_mono B.p B.prime_gt j hy') (remove B.p B.prime_gt j B.X)
  have hw0 : 0 ≤ W := by
    unfold W
    rw [remove _ B.prime_gt]
    exact add_nonneg (slice_nonneg _ B.prime_gt _ _)
                            (mul_nonneg (one_div_pos.mpr (sub_pos.mpr (B.prime_gt _))).le
                              (slice_nonneg _ B.prime_gt _ _))
  have hl := log_nonneg (B.prime_gt j).le
  have hlog : log (B.p j) ≤ 2*√(B.p j) := by
    have hr := log_le_sub_one_of_pos (sqrt_pos_of_pos hp)
    rw [log_sqrt hp.le] at hr
    linarith
  have hloss : log (B.p j)*(8/(B.p j)^2) ≤ 16*Aggregate.decay j.val := by
    apply (mul_le_mul_of_nonneg_right hlog (by positivity : 0 ≤ 8/(B.p j)^2)).trans_eq
    change 2*√(B.p j)*(8/(B.p j)^2) = 16*(1/(B.p j*√(B.p j)))
    have hsq := sqrt_pos_of_pos hp
    field_simp
    ring_nf
    rw [sq_sqrt hp.le]
    ring
  apply (abs_sub_le _ (log (B.p j)*((2/B.p j)*W)) _).trans
  unfold loss
  apply add_le_add
  · rw [← mul_sub,abs_mul,abs_of_nonneg hl]
    apply (mul_le_mul_of_nonneg_left hi hl).trans
    rw [← mul_assoc]
    exact (mul_le_mul hloss hw' hw0 (mul_nonneg (by norm_num) (Aggregate.decay_nonneg _))).trans_eq
      (by ring)
  · have h₀ := (a_bounds hmem).1
    rw [show log (B.p j)*(2/B.p j*W) - 2*B.c*L B.X j.val =
       (2*a j.val)*(W-B.c*log (B.X/B.p j)) by unfold L a Box.p; ring,
       abs_mul,abs_of_nonneg (show 0 ≤ 2*a j.val by positivity)]
    exact (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*a j.val)).trans_eq (by ring)


def budget (B : Box) (M E : ℝ) :=
  (16*(B.c*log B.X+E)*Aggregate.Z + 2*E*(log B.X+M)) +
    B.c*(remainder M B.X + 2*excluded B.support B.X*log B.X)

theorem logarithmic_form (hm : Mertens M) (hx : 1 ≤ B.X) (hc : 0 ≤ B.c)
    (hE : Harmonic B E) :
    |logTerm B.p B.X - B.c * (log B.X)^2| ≤ budget B M E := by
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE 1 le_rfl hx)
  have hs : B.support ⊆ primes B.X := sdiff_subset
  have he := restriction hm hx hs
  have hp := log_nonneg hx
  apply (abs_sub_le _ (B.c * (2*∑ p ∈ B.support, L B.X p)) _).trans
  unfold budget
  apply add_le_add
  · have h := (abs_sum_le_sum_abs _ _).trans (sum_le_sum
      (s := (univ : Finset B.Place)) fun j _ => single_prime hc hE j)
    rw [sum_sub_distrib,← Finset.mul_sum,Finset.sum_coe_sort,
      Finset.sum_coe_sort B.support (loss B E),mul_comm 2 B.c,mul_assoc B.c] at h
    apply h.trans
    simp only [loss,sum_add_distrib,← Finset.mul_sum]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (Aggregate.decay_sum B.support) (by positivity)
    · have ha : A B.X ≤ log B.X + M := by linarith [(abs_le.mp (hm.2 B.X hx)).2]
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum_of_subset_of_nonneg hs (fun _ h _ => (a_bounds h).1)).trans ha)
        (by positivity)
  · rw [← mul_sub, abs_mul,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left he hc


/-- log of the product of excluded primes at most X. -/
def logQ (S : Finset ℕ) (X : ℝ) := ∑ p ∈ primes X \ S, Real.log p

theorem exclusion_cost (hm : Mertens M) (S : Finset ℕ) (X : ℝ) :
    excluded S X ≤ log (1 + logQ S X) + M + 1 := by
  let Y := 1 + logQ S X
  let T := primes X \ S
  have hp (p : ℕ) (h : p ∈ T) : 2 ≤ (p:ℝ) :=
    (prime_bounds (mem_sdiff.mp h).1).1
  have hl (p : ℕ) (h : p ∈ T) : 0 ≤ log p := log_nonneg (by linarith [hp p h])
  have hY : 1 ≤ Y := le_add_of_nonneg_right (sum_nonneg hl)
  have hY' : 0 < Y := by linarith
  let U := T.filter fun p : ℕ => (p:ℝ) ≤ Y
  have hu : U ⊆ primes Y := by
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hp')),
      (mem_filter.mp (mem_sdiff.mp hp).1).2⟩
  have hv : ∑ p ∈ U, a p ≤ log Y + M := by
    have hb : A Y ≤ log Y + M := by linarith [(abs_le.mp (hm.2 Y hY)).2]
    exact (sum_le_sum_of_subset_of_nonneg hu (fun _ h _ => (a_bounds h).1)).trans hb
  have ht : ∑ p ∈ T \ U, a p ≤ 1 := by
    calc
      _ ≤ ∑ p ∈ T \ U, log p / Y := by
        apply sum_le_sum
        intro p h
        obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
        have hv' : Y ≤ p := le_of_not_ge (fun hn => h₂ (mem_filter.mpr ⟨h₁,hn⟩))
        exact div_le_div_of_nonneg_left (hl p h₁) hY' hv'
      _ ≤ ∑ p ∈ T, log p / Y := sum_le_sum_of_subset_of_nonneg sdiff_subset
        (fun p h _ => div_nonneg (hl p h) hY'.le)
      _ ≤ 1 := by
        rw [← sum_div,div_le_one hY']
        change logQ S X ≤ 1 + logQ S X
        linarith
  change (∑ p ∈ T, a p) ≤ _
  rw [← Finset.sum_sdiff (show U ⊆ T from filter_subset _ _),add_comm (∑ p ∈ T \ U, a p)]
  exact add_le_add hv ht


def errorFactor (B : Box) (M E : ℝ) :=
  16*(1+E)*Aggregate.Z + 2*E*(1+M) + M^2 + (2*M+1)*(1+M) +
    2*(log (1+logQ B.support B.X) + M + 1)

/-- The error factor grows at most linearly in the harmonic error
and the iterated logarithm of the excluded product. -/
theorem error_bound (hm : Mertens M) (hx : 1 ≤ B.X) (hx' : 1 ≤ log B.X)
    (hc : 0 ≤ B.c) (hc' : B.c ≤ 1) (hE : Harmonic B E) :
    |logTerm B.p B.X - B.c * (log B.X)^2| ≤ errorFactor B M E * log B.X := by
  apply (logarithmic_form hm hx hc hE).trans
  have he : 0 ≤ E := (abs_nonneg _).trans (hE 1 le_rfl hx)
  have hz := Aggregate.Z_nonneg
  have hm' := hm.1
  have hl : 0 ≤ log B.X := by linarith
  have hexc : 0 ≤ excluded B.support B.X :=
    sum_nonneg fun _ h => (a_bounds (mem_sdiff.mp h).1).1
  have h₁ : B.c*log B.X + E ≤ (1+E)*log B.X := by nlinarith
  have h₂ : log B.X+M ≤ (1+M)*log B.X := by nlinarith
  have h₃ : M^2 ≤ M^2*log B.X := le_mul_of_one_le_right (sq_nonneg _) hx'
  have h₄ := mul_le_of_le_one_left (show 0 ≤ remainder M B.X +
    2*excluded B.support B.X*log B.X by unfold remainder; positivity) hc'
  have h₅ := exclusion_cost hm B.support B.X
  unfold budget errorFactor remainder at *
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_right h₁ hz,
    mul_le_mul_of_nonneg_left h₂ he,mul_le_mul_of_nonneg_left h₂ (by positivity :
      0 ≤ 2*M+1),mul_le_mul_of_nonneg_right h₅ hl]


open Filter Topology

def ratio (B : Box) := B.c * log B.X / B.normalizer

theorem ratio_error (hx : 1 ≤ B.X) (hE : Harmonic B E) :
    |ratio B - 1| ≤ E / B.normalizer := by
  have hn := B.normalizer_pos hx
  have hb : |B.normalizer - B.c * log B.X| ≤ E := hE B.X hx le_rfl
  unfold ratio
  rw [div_sub_one hn.ne',abs_div,abs_of_pos hn,abs_sub_comm]
  exact div_le_div_of_nonneg_right hb hn.le

theorem logRatio_error (hm : Mertens M) (hx : 1 ≤ B.X) (hx' : 1 ≤ log B.X)
    (hc : 0 ≤ B.c) (hc' : B.c ≤ 1) (hE : Harmonic B E) :
    |B.logRatio - (ratio B)^2| ≤ errorFactor B M E / B.normalizer * ratio B := by
  have hn := B.normalizer_pos hx
  have he := error_bound hm hx hx' hc hc' hE
  have hh : B.logRatio - (ratio B)^2 =
      (B.c/B.normalizer^2) * (logTerm B.p B.X - B.c * (log B.X)^2) := by
    unfold Box.logRatio ratio
    ring
  rw [hh,abs_mul,abs_of_nonneg (by positivity : 0 ≤ B.c / B.normalizer^2)]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ B.c / B.normalizer^2)).trans_eq
    (by unfold ratio; ring)

/-- The two relative errors suffice even when the conductor varies. -/
theorem limits (hm : Mertens M) (F : ℕ → Box) (e : ℕ → ℝ)
    (h : ∀ᶠ k in atTop, 1 ≤ (F k).X ∧ 1 ≤ log (F k).X ∧
      0 ≤ (F k).c ∧ (F k).c ≤ 1 ∧ Harmonic (F k) (e k))
    (he : Tendsto (fun k => e k / (F k).normalizer) atTop (𝓝 0))
    (hd : Tendsto (fun k => errorFactor (F k) M (e k) / (F k).normalizer) atTop (𝓝 0)) :
    Tendsto (fun k => ratio (F k)) atTop (𝓝 1) ∧
    Tendsto (fun k => (F k).logRatio) atTop (𝓝 1) := by
  have hr : Tendsto (fun k => ratio (F k) - 1) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ he
    filter_upwards [h] with k hk
    rw [Real.norm_eq_abs]
    exact ratio_error hk.1 hk.2.2.2.2
  have hr' : Tendsto (fun k => ratio (F k)) atTop (𝓝 1) := by
    simpa only [sub_add_cancel, zero_add] using hr.add_const 1
  refine ⟨hr',?_⟩
  have hh : Tendsto (fun k => (F k).logRatio - (ratio (F k))^2) atTop (𝓝 0) := by
    have hq := hd.mul hr'
    rw [zero_mul] at hq
    apply squeeze_zero_norm' _ hq
    filter_upwards [h] with k hk
    rw [Real.norm_eq_abs]
    exact logRatio_error hm hk.1 hk.2.1 hk.2.2.1 hk.2.2.2.1 hk.2.2.2.2
  simpa only [sub_add_cancel, zero_add, one_pow] using hh.add (hr'.pow 2)

theorem size_limit (hm : Mertens M) (J : ℕ → Instance) (P : Finset ℕ)
    {a : ℝ} (ha : 0 < a) (e : ℕ → ℝ)
    (h : ∀ᶠ k in atTop, 1 ≤ (box (J k) P a).X ∧ 1 ≤ log (box (J k) P a).X ∧
      0 ≤ (box (J k) P a).c ∧ (box (J k) P a).c ≤ 1 ∧ Harmonic (box (J k) P a) (e k))
    (he : Tendsto (fun k => e k / (box (J k) P a).normalizer) atTop (𝓝 0))
    (hd : Tendsto (fun k => errorFactor (box (J k) P a) M (e k) /
      (box (J k) P a).normalizer) atTop (𝓝 0)) :
    Tendsto (fun k => (box (J k) P a).sizeRatio) atTop (𝓝 (1/a)) ∧
    Tendsto (fun k => (box (J k) P a).logRatio) atTop (𝓝 1) := by
  obtain ⟨h₁,h₂⟩ := limits hm (fun k => box (J k) P a) e h he hd
  refine ⟨(h₁.div_const a).congr' (Eventually.of_forall ?_),h₂⟩
  intro k
  have hk : 0 < K (J k) := zero_lt_one.trans (weight_gt _)
  unfold ratio Box.sizeRatio
  rw [show (box (J k) P a).X = K (J k) ^ a by rfl,Real.log_rpow hk]
  rw [show ∀ u v w : ℝ, u * (a*v) / w / a = u*v/w by
    intro u v w
    rw [div_right_comm]
    congr 1
    field_simp
    ring]
  rfl



theorem c_bounds (B : Box) : 0 ≤ B.c ∧ B.c ≤ 1 := by
  have h (p : ℕ) : 0 ≤ 1-1/(p:ℝ) := by
    by_cases hp : p = 0
    · simp [hp]
    have hp' : (1:ℝ) ≤ p := by exact_mod_cast Nat.pos_of_ne_zero hp
    exact sub_nonneg.mpr ((one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hp').trans
      (by norm_num))
  exact ⟨prod_nonneg (fun p _ => h p),prod_le_one (fun p _ => h p)
    (fun p _ => sub_le_self _ (by positivity))⟩

/-- The two size limits along admissible sequences. -/
theorem on_sequence (hm : Mertens M) (J : ℕ → Instance) (P : Finset ℕ)
    {a : ℝ} (ha : 0 < a) (e : ℕ → ℝ)
    (hk : Tendsto (fun j => K (J j)) atTop atTop)
    (h : ∀ᶠ k in atTop, Harmonic (box (J k) P a) (e k))
    (he : Tendsto (fun k => e k / (box (J k) P a).normalizer) atTop (𝓝 0))
    (hd : Tendsto (fun k => errorFactor (box (J k) P a) M (e k) /
      (box (J k) P a).normalizer) atTop (𝓝 0)) :
    Tendsto (fun k => (box (J k) P a).sizeRatio) atTop (𝓝 (1/a)) ∧
    Tendsto (fun k => (box (J k) P a).logRatio) atTop (𝓝 1) := by
  refine size_limit hm J P ha e ?_ he hd
  have hw := Real.tendsto_log_atTop.comp ((tendsto_rpow_atTop ha).comp hk)
  filter_upwards [h,hw.eventually (eventually_ge_atTop 1)] with k hk' hl
  exact ⟨valid (J k) P ha,hl,(c_bounds _).1,(c_bounds _).2,hk'⟩

end QuadraticTwists.Arithmetic.PrimeSum

