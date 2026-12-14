import QuadraticTwists.EvenWick

/-! # Majorants for the prime component and the eight linear factors in §16 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.Majorant
open Sieve TraceError Transfer Finset Filter Topology Real Gaussian Projection PrimeMoment

variable {J : ℕ → Instance} {x y ρ : Vector (fun k => (J k).F.d)} {m : ℝ}

variable [dl : QuadraticTwists.Arithmetic.Joint.DetectorLength]

theorem even_window (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop) (h : TransferRows J x y ρ m)
    {w : ℕ → ℕ → ℝ} {r : ℕ} {l u : ℝ} {closed : Bool}
    (hl : 1/100 ≤ l) (hu : 0 < u) (hu' : u ≤ 2) (hd : dl.a*u*(2*r:ℕ) ≤ 2-2*dl.pad)
    (ha : ∀ k p, p ∈ window (X (J k)) l u closed → |w k p| ≤ 1)
    {V : ℝ} (hv : ∀ᶠ k in atTop, variance (window (X (J k)) l u closed) (w k) ≤ V) :
    Upper x y ρ m (fun k i => |poly (window (X (J k)) l u closed) (w k) (J k).F i| ^ (2*r))
      (gaussian r * V^r) := by
  let T := fun k => window (X (J k)) l u closed
  have hs : Short J T w (2*r) := short_window hw hl hu hu' (by linarith [dl.pad_pos]) closed ha
  have hx (k : ℕ) : 1 < X (J k) := one_lt_rpow (weight_gt _) (by linarith only [dl.pos,dl.lt,dl.low,dl.high,dl.pad_pos])
  have hmin : ∀ᶠ k in atTop, ∀ p ∈ T k, K (J k)^(dl.pad:ℝ) ≤ p := by
    refine Eventually.of_forall fun k p hkp => ?_
    have ht := (mem_filter.mp hkp).2
    have hp : 1/100 ≤ time (X (J k)) p := by
      split at ht <;> exact hl.trans (by linarith)
    refine le_trans ?_ (time_range (hx k) (hs.prime k p hkp).pos hp (ht.2.trans hu')).1
    rw [X,← Real.rpow_mul (zero_lt_one.trans (weight_gt _)).le]
    exact rpow_le_rpow_of_exponent_le (weight_gt _).le (by norm_num; linarith only [dl.pos,dl.lt,dl.low,dl.high,dl.pad_pos])
  have hmax : ∀ᶠ k in atTop, ∀ p ∈ T k, (p:ℝ) ≤ K (J k)^(dl.a*u) := by
    refine Eventually.of_forall fun k p hkp => ?_
    have hpos := zero_lt_one.trans (weight_gt (J k))
    have ht := (div_le_iff₀ (log_pos (hx k))).mp (mem_filter.mp hkp).2.2
    rw [← log_le_log_iff (Nat.cast_pos.mpr (hs.prime k p hkp).pos) (by positivity),
      log_rpow hpos,mul_comm dl.a,mul_assoc]
    unfold X at ht
    rwa [log_rpow hpos] at ht
  let C := gaussian r * V^r
  have hc : ∀ᶠ k in atTop, |walk (T k) (w k) (2*r) 1| ≤ C := by
    have hg (j : ℕ) : 0 ≤ gaussian j := by
      induction j with
      | zero => simp [gaussian]
      | succ j ih => rw [gaussian]; positivity
    filter_upwards [hv] with k hk
    exact (return_bound (T k) (w k) (hs.prime k) r).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) hk r) (hg r))
  let f := corrected J T w (2*r) C
  have hf : ∀ᶠ k in atTop, ∀ i, |poly (T k) (w k) (J k).F i|^(2*r) ≤ f k i := by
    filter_upwards [hc] with k hk
    intro i
    rw [Even.pow_abs (even_two_mul r)]
    exact le_add_of_nonneg_right (sub_nonneg.mpr ((le_abs_self _).trans hk))
  have he := corrected_trace H hh hw hs
    ⟨dl.a*u,mul_pos (by linarith only [dl.pos,dl.lt,dl.low,dl.high,dl.pad_pos]) hu,hd,hmax⟩ hmin hc
  exact ⟨f,C,le_rfl,h.positive f C he (hf.mono fun k hk i =>
    (pow_nonneg (abs_nonneg _) _).trans (hk i)),hf⟩

theorem prime_fourth (E : PrimeEstimates) (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (h : TransferRows J x y ρ m) (hd : ∀ k, (J k).D = (J 0).D)
    :
    Upper x y ρ m (fun k i => |primesPart (J k) i| ^ 4) (3 * (0.91:ℝ)^2) := by
  have hw' : ∀ k p, p ∈ full (J k) → |coeffs (J k) p| ≤ 1 := by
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
    have ht := (h₁.add h₂).comp ((tendsto_rpow_atTop (by linarith only [dl.pos,dl.lt,dl.low,dl.high,dl.pad_pos] : 0 < dl.a)).comp hw)
    have hl := ht.eventually (gt_mem_nhds (show 1 * (((1:ℝ)^2-(1/100)^2)/2) + 1 * log (3/2/1) < 0.91 by
      rw [div_one]; linarith [log_three_halves_bounds.2]))
    filter_upwards [hl] with k hk
    rw [prime_variance,hd k]
    exact le_of_lt hk
  have ht := even_window H hh hw h (r := 2) (l := 1/100) (u := 3/2) (closed := true)
    (w := fun k => coeffs (J k)) (by norm_num) (by norm_num) (by norm_num) (by norm_num; linarith only [dl.pos,dl.lt,dl.low,dl.high,dl.pad_pos]) hw' hv
  change Upper x y ρ m (fun k i => |poly (full (J k)) (coeffs (J k)) (J k).F i|^(2*2)) (gaussian 2 * (0.91:ℝ)^2) at ht
  norm_num [prime_poly,gaussian] at ht
  norm_num
  exact ht

theorem affine_high (E : PrimeEstimates) (H : Petersson.Inputs) (hh : SecondStart.Hecke)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (h : TransferRows J x y ρ m) (hd : ∀ k, (J k).D = (J 0).D)
    (r : ℕ) (l u a b V : ℝ) (closed : Bool)
    (hl : 1/100 ≤ l) (hu : l < u) (hu' : u ≤ 2) (hlen : dl.a*u*(2*r:ℕ) ≤ 2-2*dl.pad)
    (ha : ∀ t : ℝ, l ≤ t → t ≤ u → |a*t+b| ≤ 1)
    (hv : integral l u a b < V) :
    Upper x y ρ m (fun k i => |poly (window (X (J k)) l u closed)
      (affine (J k) a b) (J k).F i| ^ (2*r)) (gaussian r * V^r) := by
  have hl' : 0 < l := by linarith
  apply even_window H hh hw h hl (hl'.trans hu) hu' hlen
  · intro k p hp
    obtain ⟨ht,ht'⟩ := (mem_filter.mp hp).2
    rw [affine,abs_mul]
    exact mul_le_one₀ (FirstMoment.character _ _) (abs_nonneg _)
      (ha _ (by split at ht <;> linarith) ht')
  have hm := self_windows (J 0).D E
  have h₁ := (hm.two l u hl' hu hu' closed).const_mul (a^2)
  have h₂ := (hm.one l u hl' hu hu' closed).const_mul (2*a*b)
  have h₃ := (hm.zero l u hl' hu hu' closed).const_mul (b^2)
  have ht := ((h₁.add h₂).add h₃).comp ((tendsto_rpow_atTop (by linarith only [dl.pos,dl.lt,dl.low,dl.high,dl.pad_pos] : 0 < dl.a)).comp hw)
  simp only [one_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hv)] with k hk
  rw [affine_variance,hd k]
  exact le_of_lt hk


end QuadraticTwists.Arithmetic.Joint.Majorant
