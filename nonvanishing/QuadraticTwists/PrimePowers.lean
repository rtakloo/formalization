import QuadraticTwists.UnitProfile

/-! # Even prime moments for the detector in §14

The Hecke recursion is a walk on positive indices. Deleting one step
at a marked prime bounds its return coefficients by Gaussian moments.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.PrimeMoment
open Sieve Filter Topology Finset Real TraceError Transfer Projection

variable (S : Finset ℕ) (a : ℕ → ℝ)

def step (f : ℕ → ℝ) (n : ℕ) :=
  ∑ q ∈ S, a q * (f (q*n) + if q ∣ n then f (n/q) else 0)

def walk : ℕ → ℕ → ℝ
  | 0, n => if n = 1 then 1 else 0
  | k+1, n => step S a (walk k) n

def variance := ∑ p ∈ S, a p ^ 2

def gaussian : ℕ → ℝ
  | 0 => 1
  | k+1 => (2*k+1:ℝ) * gaussian k

theorem positive (ha : ∀ p ∈ S, 0 ≤ a p) (k n : ℕ) : 0 ≤ walk S a k n := by
  induction k generalizing n with
  | zero => simp only [walk]; split <;> simp
  | succ k ih =>
    rw [walk,step]
    exact sum_nonneg fun q hq => mul_nonneg (ha q hq)
      (add_nonneg (ih _) (by split <;> simp [ih]))

theorem majorize (k n : ℕ) : |walk S a k n| ≤ walk S (fun p => |a p|) k n := by
  induction k generalizing n with
  | zero => simp [walk]; split <;> simp
  | succ k ih =>
    rw [walk,walk,step,step]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (abs_add_le _ _).trans
    exact add_le_add (ih _) (by split <;> simp [ih])

theorem insert_bound (hp : ∀ q ∈ S, Nat.Prime q) (ha : ∀ q ∈ S, 0 ≤ a q)
    {p : ℕ} (h : p ∈ S) (k n : ℕ) :
    walk S a (k+1) (p*n) ≤ (k+1:ℝ)*a p*walk S a k n := by
  induction k generalizing n with
  | zero =>
    change step S a (walk S a 0) (p*n) ≤ _
    unfold step
    have hh (q : ℕ) (hq : q ∈ S) :
        a q * (walk S a 0 (q*(p*n)) + if q ∣ p*n then walk S a 0 (p*n/q) else 0) ≤
        if q = p then a p * walk S a 0 n else 0 := by
      have hn : q*(p*n) ≠ 1 := fun e => (hp q hq).ne_one (Nat.eq_one_of_dvd_one
        (e ▸ dvd_mul_right q (p*n)))
      rw [show walk S a 0 (q*(p*n)) = 0 by simp [walk,hn],zero_add]
      split_ifs with hd he he
      · subst q
        rw [Nat.mul_div_cancel_left _ (hp p h).pos]
      · have hx : p*n/q ≠ 1 := by
          intro e
          have eq := Nat.mul_div_cancel' hd
          rw [e,mul_one] at eq
          exact he ((Nat.prime_dvd_prime_iff_eq (hp p h) (hp q hq)).mp
            (eq.symm ▸ dvd_mul_right p n)).symm
        simp [walk,hx]
      · exact (hd (he.symm ▸ dvd_mul_right p n)).elim
      · simp
    exact (sum_le_sum hh).trans_eq (by simp [h])
  | succ k ih =>
    change step S a (walk S a (k+1)) (p*n) ≤ _
    unfold step
    let f := walk S a (k+1)
    have hh (q : ℕ) (hq : q ∈ S) :
        a q * (f (q*(p*n)) + if q ∣ p*n then f (p*n/q) else 0) ≤
        (k+1:ℝ)*a p * (a q * (walk S a k (q*n) + if q ∣ n then walk S a k (n/q) else 0)) +
          if q = p then a p * f n else 0 := by
      have hi : f (q*(p*n)) ≤ (k+1:ℝ)*a p*walk S a k (q*n) := by
        rw [mul_left_comm]; exact ih _
      by_cases hd : q ∣ n
      · have hj := ih (n/q)
        rw [if_pos (dvd_mul_of_dvd_right hd p),Nat.mul_div_assoc p hd,if_pos hd]
        apply le_trans (mul_le_mul_of_nonneg_left (add_le_add hi hj) (ha q hq))
        rw [← mul_add,mul_left_comm]
        exact le_add_of_nonneg_right (ite_nonneg (mul_nonneg (ha p h) (positive S a ha _ _)) le_rfl)
      rw [if_neg hd,add_zero]
      by_cases he : q = p
      · subst q
        rw [if_pos (dvd_mul_right p n),Nat.mul_div_cancel_left _ (hp p h).pos,if_pos rfl,
          mul_add,mul_left_comm (((k:ℝ)+1)*a p)]
        exact add_le_add (mul_le_mul_of_nonneg_left hi (ha p h)) le_rfl
      have hne : ¬q ∣ p*n := fun hv => he ((Nat.prime_dvd_prime_iff_eq (hp q hq)
        (hp p h)).mp (((hp q hq).dvd_mul.mp hv).resolve_right hd))
      rw [if_neg hne,if_neg he,add_zero,add_zero,mul_left_comm (((k:ℝ)+1)*a p)]
      exact mul_le_mul_of_nonneg_left hi (ha q hq)
    refine (sum_le_sum hh).trans_eq ?_
    rw [sum_add_distrib,← mul_sum,sum_ite_eq',if_pos h]
    change _ * _ * step S a (walk S a k) n + a p * f n = _
    rw [← walk]
    unfold f
    push_cast
    ring

theorem return_bound (hp : ∀ q ∈ S, Nat.Prime q) (k : ℕ) :
    |walk S a (2*k) 1| ≤ gaussian k * variance S a ^ k := by
  let b := fun p => |a p|
  have ha : ∀ p ∈ S, 0 ≤ b p := fun p _ => abs_nonneg _
  refine (majorize S a _ _).trans ?_
  change walk S b (2*k) 1 ≤ _
  induction k with
  | zero => simp [walk,gaussian]
  | succ k ih =>
    rw [Nat.mul_succ,walk,step]
    have hv : 0 ≤ variance S a := sum_nonneg fun _ _ => sq_nonneg _
    calc
      _ ≤ ∑ p ∈ S, (a p)^2 * ((2*(k:ℝ)+1) * walk S b (2*k) 1) := by
        refine sum_le_sum fun p h => ?_
        rw [if_neg (hp p h).not_dvd_one,add_zero]
        apply (mul_le_mul_of_nonneg_left (insert_bound S b hp ha h (2*k) 1) (ha p h)).trans_eq
        push_cast
        rw [show a p ^ 2 = b p ^ 2 from (sq_abs _).symm]
        ring
      _ = ((2*(k:ℝ)+1)*variance S a) * walk S b (2*k) 1 := by
        rw [← sum_mul,variance]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ (2*(k:ℝ)+1)*variance S a)).trans_eq
        (by rw [gaussian,pow_succ]; ring)


def poly (F : Population) (i : Fin F.d) := ∑ q ∈ S, a q * eigen F i q

def moment (F : Population) (g : Fin F.d → ℝ) (k n : ℕ) :=
  mean F (fun i => g i * (eigen F i n * poly S a F i ^ k))

theorem advance (hp : ∀ q ∈ S, Nat.Prime q) (H : SecondStart.Hecke)
    (F : Population) (g : Fin F.d → ℝ) (k n : ℕ) (hn : 0 < n) :
    moment S a F g (k+1) n = step S a (moment S a F g k) n := by
  have h (q : ℕ) (hq : q ∈ S) (i : Fin F.d) :
      eigen F i q * eigen F i n = eigen F i (q*n) + if q ∣ n then eigen F i (n/q) else 0 := by
    rw [H _ _ q n (hp q hq).pos hn,(hp q hq).divisors,sum_insert (by simp [(hp q hq).ne_one.symm])]
    simp [Nat.div_self (hp q hq).pos]
  unfold moment step mean
  simp only [pow_succ,poly,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  split_ifs with hd
  · rw [← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hi := h q hq i
    rw [if_pos hd] at hi
    linear_combination weight F i * g i * a q * (∑ j ∈ S, a j * eigen F i j)^k * hi
  · rw [add_zero,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hi := h q hq i
    rw [if_neg hd,add_zero] at hi
    linear_combination weight F i * g i * a q * (∑ j ∈ S, a j * eigen F i j)^k * hi

theorem propagation (hp : ∀ q ∈ S, Nat.Prime q) (H : SecondStart.Hecke)
    (F : Population) (g : Fin F.d → ℝ) {s : ℕ} (hc : ∀ q ∈ S, s.Coprime q)
    {Y L E : ℝ} (hy : 1 ≤ Y) (hs : ∀ q ∈ S, (q:ℝ) ≤ Y)
    (hl : 2 * (∑ q ∈ S, |a q|) ≤ L) (he : 0 ≤ E)
    (z : ℝ) (k n : ℕ) (hn : 0 < n) (hn' : s.Coprime n)
    (h : ∀ m : ℕ, 0 < m → s.Coprime m → (m:ℝ) ≤ n * Y ^ k →
      |mean F (fun i => g i * eigen F i m) - (if m = 1 then z else 0)| ≤ E) :
    |moment S a F g k n - z * walk S a k n| ≤ L^k * E := by
  have hL : 0 ≤ L := le_trans (by positivity) hl
  induction k generalizing n with
  | zero =>
    simpa [moment,walk,mul_ite] using h n hn hn' (by simp)
  | succ k ih =>
    have hy' := zero_lt_one.trans_le hy
    rw [advance S a hp H F g k n hn,walk,step,step,mul_sum,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ q ∈ S, |a q| * (2 * (L^k*E)) := by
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
      _ = (2 * ∑ q ∈ S, |a q|) * (L^k*E) := by rw [← sum_mul]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ L^k*E)).trans_eq
        (by rw [pow_succ]; ring)


/-- A moving prime sum with support escaping every fixed prime.
The length condition is imposed separately for each moment. -/
structure Short (J : ℕ → Instance) (T : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (d : ℕ) : Prop where
  prime : ∀ k p, p ∈ T k → Nat.Prime p
  escape : ∀ s : ℕ, 0 < s → ∀ᶠ k in atTop, ∀ p ∈ T k, s.Coprime p
  cost : ∀ᶠ k in atTop, 2 * (∑ p ∈ T k, |w k p|) ≤ K (J k)^2
  length : ∃ b : ℝ, 0 < b ∧ b*d < 2 ∧
    ∀ᶠ k in atTop, ∀ p ∈ T k, (p:ℝ) ≤ K (J k)^b

variable {J : ℕ → Instance} {T : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ} {d : ℕ}

theorem tested (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop) (h : Short J T w d)
    (s : ℕ) (hs : 0 < s) :
    Tendsto (fun k => moment (T k) (w k) (J k).F (fun i => eigen (J k).F i s) d 1 -
      mean (J k).F (fun i => eigen (J k).F i s) * walk (T k) (w k) d 1) atTop (𝓝 0) := by
  obtain ⟨b,hb,hd,ht⟩ := h.length
  let δ := (2-b*d)/2
  have hδ : 0 < δ := by unfold δ; linarith
  let A : ℝ := 2*d+1
  obtain ⟨K₀,hg⟩ := detector_gram_range H hh δ A hδ (by unfold A; positivity)
  have hu := ((tendsto_rpow_neg_atTop (show (0:ℝ)<1 by norm_num)).comp hw).const_mul 2
  rw [mul_zero] at hu
  apply squeeze_zero_norm' _ hu
  filter_upwards [h.cost,ht,h.escape s hs,hw.eventually (eventually_ge_atTop K₀),
    ((tendsto_rpow_atTop hδ).comp hw).eventually (eventually_ge_atTop (s:ℝ))]
    with k hc ht' hcop hk hsmall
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
      unfold δ
      ring
    have hg' := hg I hk s 1 m hs one_pos hm (by simpa using hx) (Nat.coprime_one_right _) hc'
    simpa only [trace,eigen_one,one_mul] using hg'
  rw [Real.norm_eq_abs]
  refine (propagation (T k) (w k) (h.prime k) hh I.F (fun i => eigen I.F i s) hcop hy ht'
    hc (show 0 ≤ 2*K I^(-A) by positivity) (mean I.F (fun i => eigen I.F i s)) d 1 one_pos (Nat.coprime_one_right _) ?_).trans_eq ?_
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

theorem span_limit (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop) (h : Short J T w d)
    {P : Finset ℕ} {f : ∀ F : Population, Fin F.d → ℝ} (hf : HeckeSpan P f) :
    Tendsto (fun k => mean (J k).F (fun i => f (J k).F i * poly (T k) (w k) (J k).F i ^ d) -
      mean (J k).F (f (J k).F) * walk (T k) (w k) d 1) atTop (𝓝 0) := by
  obtain ⟨U,c,hU,hf⟩ := hf
  have ht := tendsto_finset_sum U (fun s hs => (tested H hh hw h s (hU s hs).1).const_mul (c s))
  simp only [mul_zero,sum_const_zero] at ht
  apply ht.congr
  intro k
  simp only [moment,eigen_one,one_mul,mean,hf,sum_mul,mul_sum,mul_sub,← sum_sub_distrib]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun s _ => by ring


theorem even_high (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hω : ∀ k i, 0 < weight (J k).F i)
    (P : Finset ℕ) (r : ℕ) (h : Short J T w (2*r))
    {V : ℝ} (hv : ∀ᶠ k in atTop, variance (T k) (w k) ≤ V) :
    HighOn J P (fun k i => |poly (T k) (w k) (J k).F i| ^ (2*r)) (gaussian r * V^r) := by
  intro f hf hn η hη
  have ht := span_limit H hh hw h hf
  filter_upwards [hv,ht.eventually (gt_mem_nhds hη)] with k hk h'
  have hm : 0 ≤ mean (J k).F (f (J k).F) :=
    sum_nonneg fun i _ => mul_nonneg (hω k i).le (hn _ _)
  have hg (j : ℕ) : 0 ≤ gaussian j := by
    induction j with
    | zero => simp [gaussian]
    | succ j ih => rw [gaussian]; positivity
  have hb := (le_abs_self _).trans ((return_bound (T k) (w k) (h.prime k) r).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) hk r) (hg r)))
  have he := mul_le_mul_of_nonneg_left hb hm
  simp only [Even.pow_abs (even_two_mul r)]
  linarith only [h',he]

variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

def X (I : Instance) := K I ^ dl.a

theorem short_window (hw : Tendsto (fun k => K (J k)) atTop atTop)
    {l u : ℝ} (hl : 1/100 ≤ l) (hu : 0 < u) (hu' : u ≤ 2)
    (hd : dl.a*u*d < 2) (closed : Bool)
    (ha : ∀ k p, p ∈ window (X (J k)) l u closed → |w k p| ≤ 1) :
    Short J (fun k => window (X (J k)) l u closed) w d := by
  have hx (k : ℕ) : 1 < X (J k) := one_lt_rpow (weight_gt _) (by linarith only [dl.pos,dl.lt])
  have hp (k p : ℕ) (h : p ∈ window (X (J k)) l u closed) : p.Prime :=
    (mem_filter.mp (mem_filter.mp h).1).2
  constructor
  · exact hp
  · intro s hs
    have ht := (tendsto_rpow_atTop (show (0:ℝ)<1/100 by norm_num)).comp
      ((tendsto_rpow_atTop (show 0 < dl.a by linarith only [dl.pos,dl.lt])).comp hw)
    filter_upwards [ht.eventually (eventually_gt_atTop (s:ℝ))] with k hk
    intro p h
    have ht' := (mem_filter.mp h).2
    have hmin : 1/100 ≤ time (X (J k)) p := by
      split at ht' <;> exact hl.trans (by linarith)
    have hs' : (s:ℝ) < p := lt_of_lt_of_le hk
      (time_range (hx k) (hp k p h).pos hmin (ht'.2.trans hu')).1
    exact ((hp k p h).coprime_iff_not_dvd.mpr fun hd =>
      (not_le.mpr (by exact_mod_cast hs' : s < p)) (Nat.le_of_dvd hs hd)).symm
  · filter_upwards [hw.eventually (eventually_ge_atTop 4)] with k hk
    let U := window (X (J k)) l u closed
    have hsum : (∑ p ∈ U, |w k p|) ≤ (U.card:ℝ) := by
      simpa using sum_le_card_nsmul U (fun p => |w k p|) 1 (ha k)
    have hc : (U.card:ℝ) ≤ X (J k)^2 + 1 := by
      have hb : U.card ≤ (range (⌊X (J k)^2⌋₊ + 1)).card :=
        (card_filter_le _ _).trans (card_filter_le _ _)
      refine (Nat.cast_le.mpr hb).trans ?_
      rw [card_range,Nat.cast_add,Nat.cast_one]
      exact add_le_add (Nat.floor_le (sq_nonneg _)) le_rfl
    have hh : X (J k)^2 ≤ K (J k) := by
      unfold X
      rw [← Real.rpow_mul_natCast (zero_lt_one.trans (weight_gt _)).le]
      exact Real.rpow_le_self_of_one_le (weight_gt _).le (by norm_num; linarith only [dl.pos,dl.lt])
    change 2 * (∑ p ∈ U, |w k p|) ≤ _
    nlinarith
  · refine ⟨dl.a*u,mul_pos (by linarith only [dl.pos,dl.lt]) hu,hd,Eventually.of_forall fun k p h => ?_⟩
    have hpos := zero_lt_one.trans (weight_gt (J k))
    have ht := (div_le_iff₀ (log_pos (hx k))).mp (mem_filter.mp h).2.2
    rw [← log_le_log_iff (Nat.cast_pos.mpr (hp k p h).pos) (by positivity),
      log_rpow hpos,mul_comm dl.a,mul_assoc]
    unfold X at ht
    rwa [log_rpow hpos] at ht


def full (I : Instance) := window (X I) (1/100) (3/2) true
def coeffs (I : Instance) (p : ℕ) := alpha I.D p * b₁ (time (X I) p)

theorem prime_poly (I : Instance) (i : Fin I.F.d) :
    poly (full I) (coeffs I) I.F i = primesPart I i := by
  simp only [poly,full,window,sum_filter,if_true,coeffs,X,primesPart]

theorem prime_variance (I : Instance) :
    variance (full I) (coeffs I) =
    wm (X I) I.D I.D (I01 (X I)) 2 + wm (X I) I.D I.D (I2 (X I)) 0 := by
  rw [← DetectorSplit.prime_part]
  simp only [variance,full,window,sum_filter,if_true,coeffs,mul_pow,← sq]

theorem prime_fourth (E : PrimeEstimates) (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hω : ∀ k i, 0 < weight (J k).F i) (hd : ∀ k, (J k).D = (J 0).D)
    (P : Finset ℕ) :
    HighOn J P (fun k i => |primesPart (J k) i| ^ 4) (3 * (0.91:ℝ)^2) := by
  have h : Short J (fun k => full (J k)) (fun k => coeffs (J k)) (2*2) := by
    apply short_window hw (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith only [dl.pos,dl.lt])
    intro k p hp
    have hl : 1/100 ≤ time (X (J k)) p := by simpa using (mem_filter.mp hp).2.1
    rw [coeffs,abs_mul]
    apply mul_le_one₀ (FirstMoment.character _ _) (abs_nonneg _)
    rw [b₁,abs_of_nonneg (le_min (by linarith) zero_le_one)]
    exact min_le_right _ _
  have hv : ∀ᶠ k in atTop, variance (full (J k)) (coeffs (J k)) ≤ 0.91 := by
    have hm := self_windows (J 0).D E
    have h₁ := hm.two (1/100) 1 (by norm_num) (by norm_num) (by norm_num) true
    have h₂ := hm.zero 1 (3/2) (by norm_num) (by norm_num) (by norm_num) false
    have ht := (h₁.add h₂).comp ((tendsto_rpow_atTop (by linarith only [dl.pos,dl.lt] : 0 < dl.a)).comp hw)
    have hl := ht.eventually (gt_mem_nhds (show 1 * (((1:ℝ)^2-(1/100)^2)/2) + 1 * log (3/2/1) < 0.91 by
      rw [div_one]; linarith [log_three_halves_bounds.2]))
    filter_upwards [hl] with k hk
    rw [prime_variance,hd k]
    exact le_of_lt hk
  have ht := even_high H hh hw hω P 2 h hv
  norm_num [prime_poly,gaussian] at ht
  norm_num
  exact ht

omit dl in
theorem constants : gaussian 2 = 3 ∧ gaussian 3 = 15 ∧ gaussian 6 = 10395 := by
  norm_num [gaussian]

/-- The two types of weights in the factorization of the three regions
are affine functions of log p / log X. -/
def affine (I : Instance) (a b : ℝ) (p : ℕ) :=
  alpha I.D p * (a * time (X I) p + b)

theorem affine_variance (I : Instance) (a b : ℝ) (U : Finset ℕ) :
    variance U (affine I a b) =
      a^2 * wm (X I) I.D I.D U 2 + 2*a*b * wm (X I) I.D I.D U 1 +
        b^2 * wm (X I) I.D I.D U 0 := by
  simp only [variance,wm,wt,affine,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

def integral (l u a b : ℝ) := a^2*((u^2-l^2)/2) + 2*a*b*(u-l) + b^2*log (u/l)

theorem affine_high (E : PrimeEstimates) (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hω : ∀ k i, 0 < weight (J k).F i) (hd : ∀ k, (J k).D = (J 0).D)
    (P : Finset ℕ) (r : ℕ) (l u a b V : ℝ) (closed : Bool)
    (hl : 1/100 ≤ l) (hu : l < u) (hu' : u ≤ 2) (hlen : dl.a*u*(2*r:ℕ) < 2)
    (ha : ∀ t : ℝ, l ≤ t → t ≤ u → |a*t+b| ≤ 1)
    (hv : integral l u a b < V) :
    HighOn J P (fun k i => |poly (window (X (J k)) l u closed)
      (affine (J k) a b) (J k).F i| ^ (2*r)) (gaussian r * V^r) := by
  have hl' : 0 < l := by linarith
  have hs : Short J (fun k => window (X (J k)) l u closed)
      (fun k => affine (J k) a b) (2*r) := by
    apply short_window hw hl (hl'.trans hu) hu' hlen
    intro k p hp
    obtain ⟨ht,ht'⟩ := (mem_filter.mp hp).2
    rw [affine,abs_mul]
    exact mul_le_one₀ (FirstMoment.character _ _) (abs_nonneg _)
      (ha _ (by split at ht <;> linarith) ht')
  apply even_high H hh hw hω P r hs
  have hm := self_windows (J 0).D E
  have h₁ := (hm.two l u hl' hu hu' closed).const_mul (a^2)
  have h₂ := (hm.one l u hl' hu hu' closed).const_mul (2*a*b)
  have h₃ := (hm.zero l u hl' hu hu' closed).const_mul (b^2)
  have ht := ((h₁.add h₂).add h₃).comp ((tendsto_rpow_atTop (by linarith only [dl.pos,dl.lt] : 0 < dl.a)).comp hw)
  simp only [one_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hv)] with k hk
  rw [affine_variance,hd k]
  exact le_of_lt hk


end QuadraticTwists.Arithmetic.Joint.PrimeMoment

namespace QuadraticTwists.Arithmetic.Joint
open Sieve Transfer TraceError Projection Filter Topology Finset

section
variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

def SemiThird (J : ℕ → Instance) (P : Finset ℕ) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ B < 2.29^3 ∧ HighOn J P (fun k i => |semi (J k) i| ^ 3) B

theorem powers_of_third (J : ℕ → Instance) (E : PrimeEstimates)
    (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hω : ∀ k i, 0 < weight (J k).F i) (hd : ∀ k, (J k).D = (J 0).D)
    (P : Finset ℕ) (h : SemiThird J P) : DetectorPowers J P :=
  ⟨⟨3 * 0.91^2, by norm_num, by norm_num, PrimeMoment.prime_fourth E H hh hw hω hd P⟩, h⟩

end

theorem pair_of_third (R : ℕ → Pair) (E : PrimeEstimates)
    (H : SquareTrace.External) (F : Active.Fourier)
    (T : Inputs (fun k => (R k).F)) (D : Ramanujan)
    (hw : Tendsto (fun k => K (left R k)) atTop atTop)
    (h₁ : ∀ k, (R k).D₁ = (R 0).D₁) (h₂ : ∀ k, (R k).D₂ = (R 0).D₂)
    (d : MixedInput.AdditiveDavenport)
    (hp : ∀ j : ℕ, 0 < j → SemiThird (left R) (jointPlaces (R 0) j) ∧
      SemiThird (right R) (jointPlaces (R 0) j)) :
    BothProbabilities R (fun k => (R k).simultaneous) ∧
      ∀ ε : ℝ, 0 < ε → BothProbabilities R (fun k => pairSize (R k) ε) := by
  apply pair_of_powers R E H F T D hw h₁ h₂ d
  intro j hj
  exact ⟨powers_of_third (left R) E H.first.petersson H.hecke hw T.pos h₁ _ (hp j hj).1,
    powers_of_third (right R) E H.first.petersson H.hecke hw T.pos h₂ _ (hp j hj).2⟩

end QuadraticTwists.Arithmetic.Joint
