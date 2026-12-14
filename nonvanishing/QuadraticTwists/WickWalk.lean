import QuadraticTwists.PrimePowers
import QuadraticTwists.GaussTilt

/-! # Mixed Hecke walks and Gaussian moments in §16 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.PrimeMoment
open Finset Real Filter Topology Gaussian

variable (S : Finset ℕ) (a b c w : ℕ → ℝ)

def up (f : ℕ → ℝ) (n : ℕ) := ∑ p ∈ S, a p * f (p*n)
def cov := ∑ p ∈ S, a p * b p
def blocked (n : ℕ) := ∑ p ∈ S, if p ∣ n then a p * b p else 0
def load (n : ℕ) := ∑ p ∈ S, if p ∣ n then (1:ℝ) else 0

theorem load_mul (hp : ∀ p ∈ S, Nat.Prime p) {q : ℕ} (hq : q ∈ S) (n : ℕ) :
    load S (q*n) ≤ load S n + 1 := by
  have h (p : ℕ) (h : p ∈ S) : (if p ∣ q*n then (1:ℝ) else 0) ≤
      (if p ∣ n then 1 else 0) + (if p = q then 1 else 0) := by
    simp only [(hp p h).dvd_mul,Nat.prime_dvd_prime_iff_eq (hp p h) (hp q hq)]
    split_ifs <;> first | norm_num; done | tauto
  simpa [load,sum_add_distrib,hq] using sum_le_sum h

theorem load_div {n q : ℕ} (h : q ∣ n) : load S (n/q) ≤ load S n := by
  refine sum_le_sum fun p _ => ?_
  by_cases hd : p ∣ n/q
  · rw [if_pos hd,if_pos (hd.trans (Nat.div_dvd_of_dvd h))]
  · rw [if_neg hd]; split <;> norm_num

/-- The commutator equals covariance minus the contribution of the
marked primes already dividing the live index. -/
theorem commute (hp : ∀ p ∈ S, Nat.Prime p) (f : ℕ → ℝ) (n : ℕ) :
    up S c (step S a f) n =
      step S a (up S c f) n + (cov S c a - blocked S c a n)*f n := by
  have ht (p : ℕ) (h : p ∈ S) :
      step S a f (p*n) =
      step S a (fun m => f (p*m)) n + if p ∣ n then 0 else a p * f n := by
    have he (q : ℕ) (hq : q ∈ S) :
        a q * (f (q*(p*n)) + if q ∣ p*n then f (p*n/q) else 0) =
        a q * (f (p*(q*n)) + if q ∣ n then f (p*(n/q)) else 0) +
          if q = p then (if p ∣ n then 0 else a p * f n) else 0 := by
      rw [mul_left_comm q p]
      by_cases hd : q ∣ n
      · rw [if_pos hd,if_pos (dvd_mul_of_dvd_right hd p),Nat.mul_div_assoc p hd]
        by_cases e : q = p
        · subst q; simp [hd]
        simp [e]
      rw [if_neg hd,add_zero]
      by_cases e : q = p
      · subst q
        rw [if_pos rfl,if_neg hd,if_pos (dvd_mul_right p n),Nat.mul_div_cancel_left _ (hp p h).pos,mul_add]
      simp [(hp q hq).dvd_mul,Nat.prime_dvd_prime_iff_eq (hp q hq) (hp p h),e,hd]
    unfold step
    rw [sum_congr rfl he,sum_add_distrib,sum_ite_eq',if_pos h]
  unfold up
  rw [sum_congr rfl (fun p h => congrArg (c p * ·) (ht p h))]
  simp only [mul_add,sum_add_distrib]
  congr 1
  · unfold step
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    split_ifs <;> simp only [add_zero,mul_sum,← sum_add_distrib] <;>
      exact sum_congr rfl fun p _ => by ring
  · rw [cov,blocked,← sum_sub_distrib,sum_mul]
    exact sum_congr rfl fun p _ => by split <;> ring

theorem step_linear (f g : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    step S a (fun i => f i + t * g i) n = step S a f n + t*step S a g n := by
  unfold step
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun p _ => by split <;> ring

theorem step_bound (hw : ∀ p ∈ S, |a p| ≤ w p) (f g : ℕ → ℝ) (C : ℝ) (n : ℕ)
    (hf : ∀ p ∈ S, |f (p*n)| ≤ C*g (p*n))
    (hd : ∀ p ∈ S, p ∣ n → |f (n/p)| ≤ C*g (n/p)) :
    |step S a f n| ≤ C*step S w g n := by
  unfold step
  rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun p hp => ?_
  rw [abs_mul,mul_left_comm C,mul_add C]
  apply mul_le_mul (hw p hp) _ (abs_nonneg _) ((abs_nonneg _).trans (hw p hp))
  exact (abs_add_le _ _).trans (add_le_add (hf p hp) (by split; exact hd p hp ‹_›; simp))


structure Control (e : ℝ) (k : ℕ) (f g : ℕ → ℝ) : Prop where
  size : ∀ n, |f n| ≤ walk S w k n
  error : ∀ (D : ℝ) (n : ℕ), load S n + k ≤ D →
    |up S c f n - g n| ≤ k*D*e*walk S w (k-1) n

theorem start (hp : ∀ p ∈ S, Nat.Prime p) (e : ℝ) :
    Control S c w e 0 (walk S a 0) (fun _ => 0) := by
  constructor
  · intro n; simp only [walk]; split <;> simp
  intro D n _
  have hz (p : ℕ) (h : p ∈ S) : p*n ≠ 1 :=
    fun he => (hp p h).ne_one (Nat.eq_one_of_dvd_one (he ▸ dvd_mul_right p n))
  have ht : up S c (walk S a 0) n = 0 :=
    sum_eq_zero fun p h => by simp [walk,hz _ h]
  simp [ht]

theorem next_control (hp : ∀ p ∈ S, Nat.Prime p) (ha : ∀ p ∈ S, |a p| ≤ w p)
    {e : ℝ} (he : 0 ≤ e) (hb : ∀ p ∈ S, |c p * a p| ≤ e)
    {k : ℕ} {f g : ℕ → ℝ} (h : Control S c w e k f g) :
    Control S c w e (k+1) (step S a f)
      (fun n => step S a g n + cov S c a * f n) := by
  constructor
  · intro n
    rw [walk]
    simpa only [one_mul] using step_bound S a w ha f (walk S w k) 1 n
      (fun _ _ => by simpa using h.size _) (fun _ _ _ => by simpa using h.size _)
  intro D n hn
  have hd : load S n ≤ D := by exact le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) hn
  have hb' : |blocked S c a n| ≤ D*e := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hd he)
    rw [load,sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    exact sum_le_sum fun p h => by split <;> simp [hb _ h]
  have hx := step_bound S a w ha (fun m => up S c f m - g m)
    (walk S w (k-1)) (k*D*e) n
    (fun p hp' => h.error D _ (by push_cast at hn; linarith [load_mul S hp hp' n]))
    (fun p _ hd' => h.error D _ (by push_cast at hn; linarith [load_div S hd']))
  have hsub : step S a (fun m => up S c f m - g m) n =
      step S a (up S c f) n - step S a g n := by
    simpa only [neg_one_mul,sub_eq_add_neg] using step_linear S a (up S c f) g (-1) n
  rw [hsub] at hx
  have hx' : |step S a (up S c f) n - step S a g n| ≤ k*D*e*walk S w k n := by
    cases k with
    | zero => simpa using hx
    | succ j => simpa only [Nat.succ_sub_one,walk] using hx
  rw [commute S a c hp,show step S a (up S c f) n + (cov S c a - blocked S c a n)*f n -
      (step S a g n + cov S c a * f n) =
      (step S a (up S c f) n - step S a g n) - blocked S c a n * f n by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,Nat.succ_sub_one]
  apply (add_le_add hx' (mul_le_mul hb' (h.size n) (abs_nonneg _) ((abs_nonneg _).trans hb'))).trans_eq
  push_cast
  ring

def mixed : ℕ → ℕ → ℕ → ℝ
  | 0, j => walk S b j
  | i+1, j => step S a (mixed i j)

def contraction (i j n : ℕ) :=
  (i:ℝ)*cov S c a*mixed S a b (i-1) j n +
  (j:ℝ)*cov S c b*mixed S a b i (j-1) n

theorem step_scale (f : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    step S a (fun i => t * f i) n = t * step S a f n := by
  unfold step
  rw [mul_sum]
  exact sum_congr rfl fun p _ => by split <;> ring

theorem mixed_control (hp : ∀ p ∈ S, Nat.Prime p)
    (ha : ∀ p ∈ S, |a p| ≤ w p) (hb : ∀ p ∈ S, |b p| ≤ w p)
    {e : ℝ} (he : 0 ≤ e) (hx : ∀ p ∈ S, |c p * a p| ≤ e)
    (hy : ∀ p ∈ S, |c p * b p| ≤ e) (i j : ℕ) :
    Control S c w e (i+j) (mixed S a b i j) (contraction S a b c i j) := by
  induction i with
  | zero =>
    induction j with
    | zero =>
      unfold contraction; simpa [mixed] using start S b c w hp e
    | succ j ih =>
      have h := next_control S b c w hp hb he hy ih
      rw [Nat.add_succ]
      change Control S c w e _ (step S b (walk S b j)) _
      rw [mixed] at h
      convert h using 1
      funext n
      unfold contraction
      simp only [mixed,Nat.cast_zero,zero_mul,zero_add,Nat.succ_sub_one,step_scale]
      cases j <;> simp only [walk,Nat.cast_zero,Nat.cast_succ,Nat.succ_sub_one] <;> ring
  | succ i ih =>
    rw [Nat.succ_add,mixed]
    have h := next_control S a c w hp ha he hx ih
    convert h using 1
    funext n
    unfold contraction
    rw [step_linear,step_scale]
    cases i <;> simp only [mixed,Nat.cast_zero,Nat.cast_succ,Nat.succ_sub_one] <;> ring

theorem unit_error (hp : ∀ p ∈ S, Nat.Prime p)
    (ha : ∀ p ∈ S, |a p| ≤ w p) (hb : ∀ p ∈ S, |b p| ≤ w p)
    {e : ℝ} (he : 0 ≤ e) (hx : ∀ p ∈ S, |c p * a p| ≤ e)
    (hy : ∀ p ∈ S, |c p * b p| ≤ e) (i j : ℕ) :
    |step S c (mixed S a b i j) 1 - contraction S a b c i j 1| ≤
      (i+j:ℕ)*(i+j:ℕ)*e*walk S w (i+j-1) 1 := by
  have hl : load S 1 = 0 := sum_eq_zero fun p h => if_neg (hp p h).not_dvd_one
  have h := (mixed_control S a b c w hp ha hb he hx hy i j).error (↑(i+j:ℕ)) 1
    (by rw [hl,zero_add])
  have hs (f : ℕ → ℝ) : step S c f 1 = up S c f 1 :=
    sum_congr rfl fun p h => by rw [if_neg (hp p h).not_dvd_one,add_zero]
  rw [hs]
  exact h

def cap (V : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | k+2 => ((k:ℝ)+1) * V * cap V k

theorem cap_bound (hp : ∀ p ∈ S, Nat.Prime p) (hw : ∀ p ∈ S, 0 ≤ w p)
    {V : ℝ} (hv : variance S w ≤ V) (k : ℕ) : walk S w k 1 ≤ cap V k := by
  have hv' : 0 ≤ V := (sum_nonneg fun p _ => sq_nonneg (w p)).trans hv
  induction k using Nat.twoStepInduction with
  | zero => simp [walk,cap]
  | one =>
    rw [cap,walk,step]
    apply le_of_eq
    refine sum_eq_zero fun p h => ?_
    simp [walk,(hp p h).ne_one,(hp p h).not_dvd_one]
  | more k ih _ =>
    rw [walk,step,cap]
    calc
      _ ≤ ∑ p ∈ S, (w p)^2 * (((k:ℝ)+1)*walk S w k 1) := by
        refine sum_le_sum fun p h => ?_
        rw [if_neg (hp p h).not_dvd_one,add_zero]
        exact (mul_le_mul_of_nonneg_left (insert_bound S w hp hw h k 1) (hw p h)).trans_eq
          (by ring)
      _ = ((k:ℝ)+1)*variance S w*walk S w k 1 := by rw [← sum_mul,variance]; ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hv (by positivity)) ih
        (positive S w hw _ _) (by positivity)

variable {T : ℕ → Finset ℕ} {x y z u : ℕ → ℕ → ℝ}

/-- A uniform square-summable envelope with infinitesimal entries. -/
structure Diffuse (T : ℕ → Finset ℕ) (x y : ℕ → ℕ → ℝ) : Prop where
  prime : ∀ k p, p ∈ T k → Nat.Prime p
  envelope : ∃ (u : ℕ → ℕ → ℝ) (e : ℕ → ℝ) (V : ℝ), Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ k in atTop, 0 ≤ e k ∧ variance (T k) (u k) ≤ V ∧
      ∀ p ∈ T k, |x k p| ≤ u k p ∧ |y k p| ≤ u k p ∧ u k p ^ 2 ≤ e k

theorem contraction_limit (h : Diffuse T x y) (hz : z = x ∨ z = y) (i j : ℕ) :
    Tendsto (fun k => step (T k) (z k) (mixed (T k) (x k) (y k) i j) 1 -
      contraction (T k) (x k) (y k) (z k) i j 1) atTop (𝓝 0) := by
  obtain ⟨u,e,V,he,hb⟩ := h.envelope
  have ht := (he.const_mul ((↑(i+j:ℕ):ℝ)*↑(i+j:ℕ))).mul_const (cap V (i+j-1))
  rw [mul_zero,zero_mul] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [hb] with k hk
  obtain ⟨he',hv,hc⟩ := hk
  have ha := fun p h => (hc p h).1
  have hb' := fun p h => (hc p h).2.1
  have hu := fun p h => (abs_nonneg _).trans (ha p h)
  have hprod (f : ℕ → ℝ) (hf : ∀ p ∈ T k, |f p| ≤ u k p) (p : ℕ) (hp : p ∈ T k) :
      |z k p * f p| ≤ e k := by
    have hz' : |z k p| ≤ u k p := by rcases hz with rfl|rfl; exact ha p hp; exact hb' p hp
    rw [abs_mul]
    exact (mul_le_mul hz' (hf p hp) (abs_nonneg _) (hu p hp)).trans
      (by rw [← sq]; exact (hc p hp).2.2)
  rw [Real.norm_eq_abs]
  exact (unit_error _ _ _ _ _ (h.prime k) ha hb' he' (hprod _ ha) (hprod _ hb') i j).trans
    (mul_le_mul_of_nonneg_left (cap_bound _ _ (h.prime k) hu hv _) (by positivity))

theorem wick_next (i : ℕ) : wick (i+1) = (i:ℝ)*wick (i-1) := by
  cases i <;> simp [wick]

/-- Mixed moments of the return coefficient. Orthogonality is needed
only in the limit, with no quantitative decorrelation rate. -/
theorem wick_limit (h : Diffuse T x y)
    (hx : Tendsto (fun k => cov (T k) (x k) (x k)) atTop (𝓝 1))
    (hy : Tendsto (fun k => cov (T k) (y k) (y k)) atTop (𝓝 1))
    (hxy : Tendsto (fun k => cov (T k) (x k) (y k)) atTop (𝓝 0))
    (i j : ℕ) :
    Tendsto (fun k => mixed (T k) (x k) (y k) i j 1) atTop (𝓝 (wick i * wick j)) := by
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    cases i with
    | zero =>
      induction j using Nat.strong_induction_on with
      | h j hj =>
        cases j with
        | zero => simp [mixed,walk,wick,tendsto_const_nhds]
        | succ j =>
          have ht := contraction_limit h (Or.inr rfl) 0 j
          have hm := (hy.const_mul (j:ℝ)).mul (hj (j-1) (by omega))
          simp only [contraction,Nat.cast_zero,zero_mul,zero_add] at ht
          have hv := ht.add hm
          rw [wick_next j]
          simpa only [sub_add_cancel,mixed,walk,wick,one_mul,mul_one,zero_add] using hv
    | succ i =>
      have ht := contraction_limit h (Or.inl rfl) i j
      have hl := (hx.const_mul (i:ℝ)).mul (ih (i-1) (by omega) j)
      have hr := (hxy.const_mul (j:ℝ)).mul (ih i (by omega) (j-1))
      have hv := ht.add (hl.add hr)
      simp only [contraction,sub_add_cancel,mul_zero,zero_mul,add_zero,zero_add,mul_one] at hv
      rw [wick_next i,mul_assoc]
      simp only [mixed]
      simpa only [mixed] using hv

open Sieve TraceError Transfer

/-- The absolute coefficient cost and index range are charged at total degree. -/
theorem propagate_pair (hp : ∀ q ∈ S, Nat.Prime q) (H : SecondStart.Hecke)
    (F : Population) (g : Fin F.d → ℝ) {s : ℕ} (hc : ∀ q ∈ S, s.Coprime q)
    {Y L E : ℝ} (hy : 1 ≤ Y) (hs : ∀ q ∈ S, (q:ℝ) ≤ Y)
    (hl : 2 * (∑ q ∈ S, |a q|) ≤ L) (hlb : 2 * (∑ q ∈ S, |b q|) ≤ L) (he : 0 ≤ E)
    (z : ℝ) (k j n : ℕ) (hn : 0 < n) (hn' : s.Coprime n)
    (h : ∀ m : ℕ, 0 < m → s.Coprime m → (m:ℝ) ≤ n * Y ^ (k+j) →
      |mean F (fun i => g i * eigen F i m) - (if m = 1 then z else 0)| ≤ E) :
    |moment S a F (fun i => g i * poly S b F i ^ j) k n - z * mixed S a b k j n| ≤ L^(k+j) * E := by
  have hL : 0 ≤ L := le_trans (by positivity) hl
  induction k generalizing n with
  | zero =>
    rw [Nat.zero_add] at h ⊢
    rw [mixed]
    have ht := propagation S b hp H F g hc hy hs hlb he z j n hn hn' h
    simpa only [moment,pow_zero,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using ht
  | succ k ih =>
    have hy' := zero_lt_one.trans_le hy
    rw [Nat.succ_add] at h
    rw [advance S a hp H F _ k n hn,Nat.succ_add,mixed,step,step,mul_sum,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ q ∈ S, |a q| * (2 * (L^(k+j)*E)) := by
        refine sum_le_sum fun q hq => ?_
        rw [mul_left_comm z,← mul_sub,abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        rw [mul_add,add_sub_add_comm,two_mul]
        apply (abs_add_le _ _).trans
        apply add_le_add
        · apply ih _ (Nat.mul_pos (hp q hq).pos hn) ((hc q hq).mul_right hn')
          intro m hm hm' hb
          apply h m hm hm'
          rw [Nat.cast_mul] at hb
          exact hb.trans ((mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hs q hq) (Nat.cast_nonneg _)) (by positivity)).trans_eq
            (by rw [pow_succ]; ring))
        · split
          · rename_i hd
            apply ih _ (Nat.div_pos (Nat.le_of_dvd hn hd) (hp q hq).pos)
              (hn'.of_dvd_right (Nat.div_dvd_of_dvd hd))
            intro m hm hm' hb
            apply h m hm hm'
            exact hb.trans (mul_le_mul (by exact_mod_cast Nat.div_le_self n q)
              (pow_le_pow_right₀ hy (Nat.le_succ _)) (by positivity) (by positivity))
          · simp; positivity
      _ = (2 * ∑ q ∈ S, |a q|) * (L^(k+j)*E) := by rw [← sum_mul]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ L^(k+j)*E)).trans_eq
        (by rw [pow_succ]; ring)


variable {J : ℕ → Instance}

theorem pair_tested (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop) (i j : ℕ)
    (h : Diffuse T x y)
    (hc₁ : ∀ᶠ k in atTop, 2 * (∑ p ∈ T k, |x k p|) ≤ K (J k)^2)
    (hc₂ : ∀ᶠ k in atTop, 2 * (∑ p ∈ T k, |y k p|) ≤ K (J k)^2)
    (hlen : ∃ b : ℝ, 0 < b ∧ b*(i+j:ℕ) < 2 ∧
      ∀ᶠ k in atTop, ∀ p ∈ T k, (p:ℝ) ≤ K (J k)^b)
    (s : ℕ) (hs : 0 < s) (hsu : ∀ᶠ k in atTop, ∀ p ∈ T k, s.Coprime p) :
    Tendsto (fun k => moment (T k) (x k) (J k).F
      (fun t => eigen (J k).F t s * poly (T k) (y k) (J k).F t ^ j) i 1 -
      mean (J k).F (fun i => eigen (J k).F i s) * mixed (T k) (x k) (y k) i j 1) atTop (𝓝 0) := by
  let d := i+j
  obtain ⟨b,hb,hd,ht⟩ := hlen
  let δ := (2-b*d)/2
  have hδ : 0 < δ := by unfold δ d; linarith
  let A : ℝ := 2*d+1
  obtain ⟨K₀,hg⟩ := detector_gram_range H hh δ A hδ (by unfold A; positivity)
  have hu := ((tendsto_rpow_neg_atTop (show (0:ℝ)<1 by norm_num)).comp hw).const_mul 2
  rw [mul_zero] at hu
  apply squeeze_zero_norm' _ hu
  filter_upwards [hc₁,hc₂,ht,hsu,hw.eventually (eventually_ge_atTop K₀),
    ((tendsto_rpow_atTop hδ).comp hw).eventually (eventually_ge_atTop (s:ℝ))]
    with k hc hc' ht' hcop hk hsmall
  let I := J k
  have hk' : 1 < K I := weight_gt I
  have hK := zero_lt_one.trans hk'
  have hy := Real.one_le_rpow hk'.le hb.le
  have he (m : ℕ) (hm : 0 < m) (hc' : s.Coprime m) (hm' : (m:ℝ) ≤ (K I^b)^d) :
      |trace I s m - (if s = 1 ∧ 1 = m then 1 else 0)| ≤ K I ^ (-A) := by
    have hx : (s:ℝ)*1*m ≤ K I ^ (2-δ) := by
      rw [mul_one]
      apply (mul_le_mul hsmall hm' (Nat.cast_nonneg _) (by change 0 ≤ K I ^ δ; positivity)).trans_eq
      change K I ^ δ * (K I^b)^d = _
      rw [← Real.rpow_mul_natCast hK.le,← Real.rpow_add hK]
      congr 1
      unfold δ d
      ring
    have hg' := hg I hk s 1 m hs one_pos hm (by simpa using hx) (Nat.coprime_one_right _) hc'
    simpa only [trace,eigen_one,one_mul] using hg'
  rw [Real.norm_eq_abs]
  refine (propagate_pair (T k) (x k) (y k) (h.prime k) hh I.F (fun i => eigen I.F i s) hcop hy ht'
    hc hc' (show 0 ≤ 2*K I^(-A) by positivity) (mean I.F (fun i => eigen I.F i s)) i j 1 one_pos (Nat.coprime_one_right _) ?_).trans_eq ?_
  · intro m hm hcm hb'
    rw [Nat.cast_one,one_mul] at hb'
    have hm' := he m hm hcm hb'
    by_cases h1 : m = 1
    · subst m
      change |mean I.F (fun i => eigen I.F i s * eigen I.F i 1) - _| ≤ _
      simp only [eigen_one,mul_one,if_true,sub_self,abs_zero]
      positivity
    · rw [if_neg h1]
      rw [if_neg (fun h' => h1 h'.2.symm)] at hm'
      exact hm'.trans (by linarith [abs_nonneg (trace I s m - 0)])
  · change (K I ^ 2)^d * (2*K I^(-A)) = 2*K I^(-(1:ℝ))
    rw [← pow_mul,← Real.rpow_natCast,mul_left_comm,← Real.rpow_add hK]
    unfold A
    push_cast
    ring_nf


def monomial (J : ℕ → Instance) (T : ℕ → Finset ℕ) (x y : ℕ → ℕ → ℝ)
    (i j k : ℕ) (t : Fin (J k).F.d) :=
  poly (T k) (x k) (J k).F t ^ i * poly (T k) (y k) (J k).F t ^ j

structure WickRows (J : ℕ → Instance) (P : Finset ℕ) (T : ℕ → Finset ℕ)
    (x y : ℕ → ℕ → ℝ) : Prop extends Diffuse T x y where
  cost₁ : ∀ᶠ k in atTop, 2 * (∑ p ∈ T k, |x k p|) ≤ K (J k)^2
  cost₂ : ∀ᶠ k in atTop, 2 * (∑ p ∈ T k, |y k p|) ≤ K (J k)^2
  short : ∀ d : ℕ, ∃ b : ℝ, 0 < b ∧ b*d < 2 ∧
    ∀ᶠ k in atTop, ∀ p ∈ T k, (p:ℝ) ≤ K (J k)^b
  outside : ∀ s, LocalIndex P s → ∀ᶠ k in atTop, ∀ p ∈ T k, s.Coprime p
  self₁ : Tendsto (fun k => cov (T k) (x k) (x k)) atTop (𝓝 1)
  self₂ : Tendsto (fun k => cov (T k) (y k) (y k)) atTop (𝓝 1)
  cross : Tendsto (fun k => cov (T k) (x k) (y k)) atTop (𝓝 0)

variable {P : Finset ℕ}

theorem local_wick (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop) (h : WickRows J P T x y)
    (i j s : ℕ) (hs : LocalIndex P s) :
    Tendsto (fun k => mean (J k).F (fun t => eigen (J k).F t s *
      monomial J T x y i j k t)) atTop (𝓝 (if s = 1 then wick i * wick j else 0)) := by
  have ha := pair_tested H hh hw i j h.toDiffuse h.cost₁ h.cost₂ (h.short (i+j)) s hs.1 (h.outside s hs)
  have hl := wick_limit h.toDiffuse h.self₁ h.self₂ h.cross i j
  have ht := ha.add ((center_trace J H hw hs.1).mul hl)
  simp only [sub_add_cancel,zero_add,ite_mul,one_mul,zero_mul] at ht
  apply ht.congr
  intro k
  simp only [moment,mean,monomial,eigen_one,one_mul,mul_assoc,mul_left_comm,mul_comm]

theorem continuous_wick (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop) (h : WickRows J P T x y)
    (hω : ∀ k t, 0 < weight (J k).F t) (D : Ramanujan) (hp : ∀ p ∈ P, Nat.Prime p)
    (i j : ℕ) (G : Cube P → ℝ) (hg : Continuous G) :
    Tendsto (fun k => mean (J k).F (fun t => G (coords P hp D (J k).F t) *
      monomial J T x y i j k t)) atTop
        (𝓝 ((wick i * wick j) * (∫ z, G z ∂(MeasureTheory.Measure.pi fun _ : ↥P => satoTate)))) := by
  have hs : LocalIndex P 1 := ⟨one_pos,fun p hp hd => (hp.not_dvd_one hd).elim⟩
  have hb := local_wick H hh hw h (i*2) (j*2) 1 hs
  simp only [eigen_one,one_mul,if_true,monomial,pow_mul,← mul_pow] at hb
  have ht := square_bounded J (monomial J T x y i j) hb
  exact test_continuous J H hw hω hh D P hp _ _ (first_bounded J _ hω H hw ht)
    (local_wick H hh hw h i j) G hg

end QuadraticTwists.Arithmetic.Joint.PrimeMoment

