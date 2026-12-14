import QuadraticTwists.LinearWick

/-! # Weighted trace estimates after short prime insertions in §16 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.WalkTrace
open Finset Real Filter Topology Sieve TraceError Aggregate PrimeMoment ShortGaussian

variable (E : ℕ → ℝ) {R Y₀ : ℝ}

theorem weighted_mono {L : ℝ} (h : R ≤ L) : weighted R E ≤ weighted L E := by
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  exact Icc_subset_Icc (le_refl _) (Nat.floor_mono h)

theorem expand_up (hr : 0 ≤ R) {p : ℕ} (hp : Nat.Prime p) (hy : (p:ℝ) ≤ Y₀)
    {a : ℝ} (ha : |a| ≤ 1 / √(p:ℝ)) :
    (∑ n ∈ indices R, |a * E (p*n)| / √(n:ℝ)) ≤ weighted (Y₀*R) E := by
  have hi : (indices R).image (p*·) ⊆ indices (Y₀*R) := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    refine mem_Icc.mpr ⟨Nat.mul_pos hp.pos (mem_Icc.mp hn).1,Nat.le_floor ?_⟩
    rw [Nat.cast_mul]
    exact mul_le_mul hy (le_index hn hr) (by positivity) ((Nat.cast_nonneg p).trans hy)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => by positivity :
    ∀ i ∈ indices (Y₀*R), i ∉ (indices R).image (p*·) → 0 ≤ |E i| / √(i:ℝ)))
  rw [sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp.pos he)]
  refine sum_le_sum fun n hn => ?_
  rw [abs_mul,Nat.cast_mul,sqrt_mul (by positivity)]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
    (sqrt_nonneg _)).trans_eq (by ring)

theorem expand_down (hr : 0 ≤ R) {p : ℕ} (hp : Nat.Prime p) (hy : 1 ≤ Y₀)
    {a : ℝ} (ha : |a| ≤ 1 / √(p:ℝ)) :
    (∑ n ∈ indices R, (if p ∣ n then |a * E (n/p)| / √(n:ℝ) else 0)) ≤
      weighted (Y₀*R) E := by
  let U := (indices R).filter fun n => p ∣ n
  have hi : U.image (·/p) ⊆ indices (Y₀*R) := by
    intro m hm
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    obtain ⟨hr',hd⟩ := mem_filter.mp hn
    have hn' : 0 < n := (mem_Icc.mp hr').1
    refine mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn' hd) hp.pos,Nat.le_floor ?_⟩
    exact (Nat.cast_le.mpr (Nat.div_le_self n p)).trans
      ((le_index hr' hr).trans (le_mul_of_one_le_left hr hy))
  have hin : Set.InjOn (fun n => n/p) ↑U := by
    intro n hn m hm eq
    simpa only [Nat.mul_div_cancel' (mem_filter.mp hn).2,Nat.mul_div_cancel' (mem_filter.mp hm).2]
      using congrArg (p*·) eq
  rw [← sum_filter]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => by positivity :
    ∀ i ∈ indices (Y₀*R), i ∉ U.image (·/p) → 0 ≤ |E i| / √(i:ℝ)))
  rw [sum_image hin]
  refine sum_le_sum fun n hn => ?_
  have hd := (mem_filter.mp hn).2
  have hl : 1 ≤ √(p:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hp.pos)
  rw [abs_mul]
  apply (div_le_div_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) (ha.trans (div_le_self zero_le_one hl))) (sqrt_nonneg _)).trans
  exact div_le_div_of_nonneg_left (abs_nonneg _) (sqrt_pos_of_pos (Nat.cast_pos.mpr
      (Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp (mem_filter.mp hn).1).1 hd) hp.pos)))
    (sqrt_le_sqrt (Nat.cast_le.mpr (Nat.div_le_self _ _)))

variable {T : Finset ℕ} {a b : ℕ → ℝ}

theorem step_weight (hr : 0 ≤ R) (hy : 1 ≤ Y₀) (ht : T ⊆ primes Y₀)
    (ha : ∀ p ∈ T, |a p| ≤ 1/√(p:ℝ)) :
    weighted R (step T a E) ≤ 4*Y₀ * weighted (Y₀*R) E := by
  have hc : (T.card:ℝ) ≤ 2*Y₀ := by
    have h := card_le_card (ht.trans (filter_subset _ _))
    rw [card_range] at h
    refine (Nat.cast_le.mpr h).trans ?_
    rw [Nat.cast_add,Nat.cast_one]
    linarith [Nat.floor_le (zero_le_one.trans hy)]
  have hn : 0 ≤ weighted (Y₀*R) E := sum_nonneg fun _ _ => by positivity
  unfold Aggregate.weighted step
  calc
    _ ≤ ∑ n ∈ indices R, ∑ p ∈ T, (|a p * E (p*n)| / √(n:ℝ) +
        if p ∣ n then |a p * E (n/p)| / √(n:ℝ) else 0) := by
      refine sum_le_sum fun n hn => ?_
      apply (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (sqrt_nonneg _)).trans
      rw [sum_div]
      refine sum_le_sum fun p _ => ?_
      split
      · rw [mul_add,← add_div]
        exact div_le_div_of_nonneg_right (abs_add_le _ _) (sqrt_nonneg _)
      · simp
    _ ≤ _ := by
      rw [sum_comm]
      apply le_trans (b := ∑ _p ∈ T, (weighted (Y₀*R) E + weighted (Y₀*R) E))
      · refine sum_le_sum fun p h => ?_
        rw [sum_add_distrib]
        have hp := (mem_filter.mp (ht h)).2
        exact add_le_add (expand_up E hr hp (PrimeSum.prime_bounds (ht h)).2 (ha p h))
          (expand_down E hr hp hy (ha p h))
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hc (add_nonneg hn hn)).trans_eq (by unfold Aggregate.weighted; ring)

def act (T : Finset ℕ) (a : ℕ → ℝ) : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, f => f
  | j+1, f => step T a (act T a j f)

theorem act_weight (hr : 0 ≤ R) (hy : 1 ≤ Y₀) (ht : T ⊆ primes Y₀)
    (ha : ∀ p ∈ T, |a p| ≤ 1/√(p:ℝ)) (i : ℕ) :
    weighted R (act T a i E) ≤ (4*Y₀)^i * weighted (Y₀^i*R) E := by
  have hy' := zero_lt_one.trans_le hy
  induction i generalizing R with
  | zero => simp [act]
  | succ i ih =>
    rw [act]
    apply (step_weight _ hr hy ht ha).trans
    apply (mul_le_mul_of_nonneg_left (ih (R := Y₀*R) (by positivity)) (by positivity :
      0 ≤ 4*Y₀)).trans_eq
    rw [pow_succ' (4*Y₀),pow_succ Y₀,← mul_assoc (Y₀^i)]; ring

def insertPair (T : Finset ℕ) (a b : ℕ → ℝ) (i j : ℕ) (f : ℕ → ℝ) :=
  act T a i (act T b j f)

theorem pair_weight (hr : 0 ≤ R) (hy : 1 ≤ Y₀) (ht : T ⊆ primes Y₀)
    (ha : ∀ p ∈ T, |a p| ≤ 1/√(p:ℝ)) (hb : ∀ p ∈ T, |b p| ≤ 1/√(p:ℝ)) (i j : ℕ) :
    weighted R (insertPair T a b i j E) ≤ (4*Y₀)^(i+j)*weighted (Y₀^(i+j)*R) E := by
  have hy' := zero_lt_one.trans_le hy
  apply (act_weight _ hr hy ht ha i).trans
  apply (mul_le_mul_of_nonneg_left (act_weight E (R := Y₀^i*R) (by positivity) hy ht hb j)
    (by positivity : 0 ≤ (4*Y₀)^i)).trans_eq
  rw [pow_add,pow_add,← mul_assoc,← mul_assoc, mul_comm (Y₀^j)]


theorem act_sub (T : Finset ℕ) (a : ℕ → ℝ) (i : ℕ) (f g : ℕ → ℝ) :
    act T a i (fun n => f n - g n) = fun n => act T a i f n - act T a i g n := by
  induction i with
  | zero => rfl
  | succ i ih =>
    funext n
    simp only [act,ih,step,← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by split <;> ring

theorem act_congr (hp : ∀ p ∈ T, Nat.Prime p) (a : ℕ → ℝ) (i : ℕ)
    {f g : ℕ → ℝ} (h : ∀ n, 0 < n → f n = g n) (n : ℕ) (hn : 0 < n) :
    act T a i f n = act T a i g n := by
  induction i generalizing n with
  | zero => exact h _ hn
  | succ i ih =>
    simp only [act,step]
    refine sum_congr rfl fun p ht => ?_
    rw [ih _ (Nat.mul_pos (hp p ht).pos hn)]
    split
    · rename_i hd; rw [ih _ (Nat.div_pos (Nat.le_of_dvd hn hd) (hp p ht).pos)]
    · rfl

def base (F : Population) (g : Fin F.d → ℝ) (n : ℕ) :=
  mean F (fun t => g t * eigen F t n)

theorem act_mean (hp : ∀ p ∈ T, Nat.Prime p) (a : ℕ → ℝ) (H : SecondStart.Hecke)
    (F : Population) (g : Fin F.d → ℝ) (i n : ℕ) (hn : 0 < n) :
    act T a i (base F g) n = moment T a F g i n := by
  induction i generalizing n with
  | zero => simp [act,base,moment]
  | succ i ih =>
    rw [act,advance T a hp H F g i n hn]
    unfold step
    refine sum_congr rfl fun p ht => ?_
    rw [ih _ (Nat.mul_pos (hp p ht).pos hn)]
    split
    · rename_i hd; rw [ih _ (Nat.div_pos (Nat.le_of_dvd hn hd) (hp p ht).pos)]
    · rfl

theorem insert_mean (hp : ∀ p ∈ T, Nat.Prime p) (a b : ℕ → ℝ) (H : SecondStart.Hecke)
    (F : Population) (g : Fin F.d → ℝ) (i j n : ℕ) (hn : 0 < n) :
    insertPair T a b i j (base F g) n =
      mean F (fun t => eigen F t n * g t * (poly T a F t ^ i * poly T b F t ^ j)) := by
  have h (m : ℕ) (hm : 0 < m) : act T b j (base F g) m =
      base F (fun t => g t * poly T b F t ^ j) m := by
    rw [act_mean hp b H _ _ _ _ hm]
    simp only [base,moment,mul_comm,mul_left_comm,mul_assoc]
  rw [insertPair,act_congr hp a i h n hn,act_mean hp a H _ _ _ _ hn]
  simp only [moment,mul_comm,mul_left_comm,mul_assoc]


def applied (I : Instance) (P : Finset ℕ) (D₁ D₂ : Twist) (i j : ℕ) :=
  insertPair (supportSet P (K I)) (ShortGaussian.coeff D₁ (K I))
    (ShortGaussian.coeff D₂ (K I)) i j

theorem applied_bound (I : Instance) (P : Finset ℕ) (D₁ D₂ : Twist) (i j : ℕ)
    (hr : 0 ≤ R) (hy : 1 ≤ Y (K I)) (hb : 1 ≤ B (K I)) :
    Aggregate.weighted R (applied I P D₁ D₂ i j E) ≤
      (4*Y (K I))^(i+j)*Aggregate.weighted (Y (K I)^(i+j)*R) E := by
  have h (D : Twist) (p : ℕ) (_ : p ∈ supportSet P (K I)) :
      |ShortGaussian.coeff D (K I) p| ≤ 1/√(p:ℝ) :=
    (scale_bound D _ p).trans (div_le_self (by positivity) (one_le_sqrt.mpr hb))
  exact pair_weight E hr hy sdiff_subset (h D₁) (h D₂) i j

variable (J : ℕ → Instance) (P : Finset ℕ) (D₁ D₂ : Twist) (i j : ℕ)
    {θ t L : ℝ}

theorem radius_le {k : ℝ} (hk : 1 ≤ k) (hl : 1 ≤ L) (ht : 0 < t)
    (hy : Y k ^ (i+j) ≤ k^t) :
    Y k ^ (i+j)*Cost.radius L θ k ≤ Cost.radius L (θ+t) k := by
  have hk' := zero_lt_one.trans_le hk
  have hl' := zero_lt_one.trans_le hl
  rw [Cost.radius,Cost.radius,rpow_add hk',mul_pow]
  apply (mul_le_mul_of_nonneg_right (hy.trans (le_self_pow₀
    (one_le_rpow hk ht.le) (by decide : (2:ℕ) ≠ 0))) (by positivity : 0 ≤ L*(k^θ)^2)).trans_eq
  ring

/-- Summed square-trace error after both short sums. The spare exponent
can be chosen independently of the two fixed moment orders. -/
theorem applied_square (H : SquareTrace.External) (F : Active.Fourier)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ k, sign (J k).F (J k).D = 1) (hd : ∀ k, (J k).D = (J 0).D)
    (ha : 0 < θ) (ht : 0 < t) (hat : θ+t < 1/3) (hl : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
      Aggregate.weighted (Cost.radius L θ (K (J k)))
        (applied (J k) P D₁ D₂ i j (squareError (J k))) ≤
          C * K (J k)^(-(1/3:ℝ) + θ + 3*t) := by
  have ha' : θ+t < (1-2*(0:ℝ))/3 := by linarith
  have hq : 0 < ((J 0).D.q:ℝ) := by exact_mod_cast (J 0).D.positive
  have hl' := zero_lt_one.trans_le hl
  obtain ⟨W,K₀,hW,he⟩ := TraceBounds.equation_2_1
    (Cost.margin_pos (by positivity) ha') ht H F
  refine ⟨4^(i+j)*W*((J 0).D.q:ℝ)^(2/3:ℝ)*√L,by positivity,?_⟩
  filter_upwards [hw.eventually (eventually_ge_atTop K₀),
    hw.eventually (Cost.ranges hq hl (le_refl 0) (by positivity) ha'),
    LinearGaussian.short_lengths J hw ht (i+j),
    hw.eventually (B_top.eventually (eventually_ge_atTop 1))] with k hk hr hy hb
  have hh := weight_gt (J k)
  have hpos := zero_lt_one.trans hh
  obtain ⟨hr₁,_,_,hr₂,hr₃⟩ := hr _ (conductor_ge (J k).D) (by rw [hd k,rpow_zero,mul_one])
  have hv := he _ hk _ ⟨hs k,hr₁,hr₂,hr₃⟩
  have hY := zero_lt_one.trans_le hy.1
  have hc := radius_le i j (θ := θ) hh.le hl ht hy.2.2.1
  have hwt := (weighted_mono (squareError (J k)) hc).trans hv
  have hr' : 0 ≤ Cost.radius L θ (K (J k)) := by unfold Cost.radius; positivity
  refine (applied_bound _ _ _ _ _ _ _ hr' hy.1 hb).trans ?_
  rw [mul_pow]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hy.2.2.1 (by positivity : 0 ≤ (4:ℝ)^(i+j)))
    hwt (sum_nonneg fun _ _ => by positivity) (by positivity)).trans_eq
  rw [hd k,Cost.radius,Real.sqrt_mul hl'.le,sqrt_sq (by positivity)]
  have hpow : K (J k)^(-(1/3:ℝ) + θ + 3*t) =
      K (J k)^t * K (J k)^(-(1/3:ℝ)+t) * K (J k)^(θ+t) := by
    rw [← rpow_add hpos,← rpow_add hpos]
    ring_nf
  rw [hpow]
  ring

theorem applied_mixed (U : ℕ → Pair) (H : MixedReduction.External) (F : Active.Fourier)
    (hw : Tendsto (fun k => K (Joint.first (U k))) atTop atTop)
    (h₁ : ∀ k, (U k).D₁ = (U 0).D₁) (h₂ : ∀ k, (U k).D₂ = (U 0).D₂)
    (ha : 0 < θ) (ht : 0 < t) (hat : θ+t < 1/3) (hl : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
      Aggregate.weighted (Cost.radius L θ (K (Joint.first (U k))))
        (applied (Joint.first (U k)) P D₁ D₂ i j (mixedError (U k))) ≤
          C * K (Joint.first (U k))^(-(1/3:ℝ) + θ + 3*t) := by
  have ha' : θ+t < (1-2*(0:ℝ))/3 := by linarith
  have hq := zero_lt_one.trans_le (period_ge (U 0))
  have hl' := zero_lt_one.trans_le hl
  obtain ⟨W,K₀,hW,he⟩ := TraceBounds.equation_2_4 (U 0) ht H F
  refine ⟨4^(i+j)*W*√L,by positivity,?_⟩
  filter_upwards [hw.eventually (eventually_ge_atTop K₀),
    hw.eventually (Cost.ranges hq hl (le_refl 0) (by positivity) ha'),
    LinearGaussian.short_lengths (fun k => Joint.first (U k)) hw ht (i+j),
    hw.eventually (B_top.eventually (eventually_ge_atTop 1))] with k hk hr hy hb
  have hh := weight_gt (Joint.first (U k))
  have hpos := zero_lt_one.trans hh
  obtain ⟨hr₁,_,_,_,hr₃⟩ := hr _ (period_ge (U k)) (by simp [period,h₁ k,h₂ k])
  have hv := he (U k) (h₁ k) (h₂ k) hk _ hr₁ (by
    have hq' := zero_lt_one.trans_le (period_ge (U k))
    rw [Real.rpow_neg hq'.le,← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
    exact hr₃)
  have hY := zero_lt_one.trans_le hy.1
  have hc := radius_le i j (θ := θ) hh.le hl ht hy.2.2.1
  have hwt := (weighted_mono (mixedError (U k)) hc).trans hv
  have hr' : 0 ≤ Cost.radius L θ (K (Joint.first (U k))) := by unfold Cost.radius; positivity
  refine (applied_bound _ _ _ _ _ _ _ hr' hy.1 hb).trans ?_
  rw [mul_pow]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hy.2.2.1 (by positivity : 0 ≤ (4:ℝ)^(i+j)))
    hwt (sum_nonneg fun _ _ => by positivity) (by positivity)).trans_eq
  rw [Cost.radius,Real.sqrt_mul hl'.le,sqrt_sq (by positivity)]
  have hpow : K (Joint.first (U k))^(-(1/3:ℝ) + θ + 3*t) =
      K (Joint.first (U k))^t * K (Joint.first (U k))^(-(1/3:ℝ)+t) * K (Joint.first (U k))^(θ+t) := by
    rw [← rpow_add hpos,← rpow_add hpos]
    ring_nf
  rw [hpow]
  rw [show TraceError.left (U k) = Joint.first (U k) from rfl]
  ring


end QuadraticTwists.Arithmetic.Joint.WalkTrace
