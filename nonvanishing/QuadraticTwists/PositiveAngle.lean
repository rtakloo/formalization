import QuadraticTwists.AngleDecay

/-! # The positive-cosine cutoff and decay of the complementary integral in §6 -/
noncomputable section
namespace QuadraticTwists.Frequency
open Real Filter Topology MeasureTheory Periodic
open scoped ContDiff

def positiveCut (x : ℝ) := smoothTransition (8*x-1)

theorem positiveCut_zero {x : ℝ} (h : x ≤ 1/8) : positiveCut x = 0 :=
  smoothTransition.zero_of_nonpos (by linarith : 8*x-1 ≤ 0)

theorem positiveCut_nonpos {x : ℝ} (hx : x ≤ 0) : positiveCut x = 0 :=
  positiveCut_zero (by linarith)

theorem positiveCut_high {x : ℝ} (h : 1/4 ≤ x) : positiveCut x = 1 :=
  smoothTransition.one_of_one_le (by linarith : 1 ≤ 8*x-1)

theorem positiveCut_one {x : ℝ} (hl : 1/2 ≤ x) (_hu : x ≤ 2) : positiveCut x = 1 :=
  positiveCut_high (by linarith)

theorem positiveCut_bounds (x : ℝ) : 0 ≤ positiveCut x ∧ positiveCut x ≤ 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem positiveCut_smooth : ContDiff ℝ ∞ positiveCut :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem positiveCut_continuous : Continuous positiveCut := positiveCut_smooth.continuous

namespace LowerArc

def A (x : ℝ) := 1-positiveCut x
def B (x : ℝ) := smoothTransition (-8*x-1)/x

theorem smooth_A : ContDiff ℝ ∞ A := contDiff_const.sub positiveCut_smooth

theorem smooth_B : ContDiff ℝ ∞ B := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (by norm_num : (-1:ℝ)/8 < 0)] with y hy
    rw [B,smoothTransition.zero_of_nonpos (show -8*y-1 ≤ 0 by linarith),zero_div]
  · have h : ContDiff ℝ ∞ (fun y : ℝ => smoothTransition (-8*y-1)) :=
      smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    exact h.contDiffAt.div contDiffAt_id hx

theorem reciprocal {x : ℝ} (hy : x ≤ -1/4) : B x * x = 1 := by
  rw [B,smoothTransition.one_of_one_le (show 1 ≤ -8*x-1 by linarith),
    div_mul_cancel₀ _ (by linarith)]

theorem asymptote (n : ℕ) : ∃ c : ℝ, ∀ x : ℝ, x < -1 → iteratedDeriv n B x = c/x^(n+1) := by
  induction n with
  | zero =>
    refine ⟨1,fun x hx => ?_⟩
    rw [iteratedDeriv_zero,B,smoothTransition.one_of_one_le (show 1 ≤ -8*x-1 by linarith),
      zero_add,pow_one]
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨-c*((n:ℝ)+1),?_⟩
    intro x hx
    have hz : x ≠ 0 := by linarith
    have he : iteratedDeriv n B =ᶠ[𝓝 x] fun y => c/y^(n+1) := by
      filter_upwards [gt_mem_nhds hx] with y hy
      exact hc y hy
    have hd := (hasDerivAt_const x c).div ((hasDerivAt_id' x).pow (n+1)) (pow_ne_zero _ hz)
    rw [iteratedDeriv_succ,he.deriv_eq,hd.deriv]
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,zero_mul,zero_sub]
    rw [pow_succ _ (n+1),pow_succ]
    field_simp
    ring


theorem bounds {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hl : ∀ i : ℕ, ∃ L : ℝ, ∀ x : ℝ, x < -1 → ‖iteratedDeriv i f x‖ ≤ L)
    (hr : ∀ x : ℝ, 1 < x → f x = 0) (i : ℕ) :
    ∃ L : ℝ, ∀ x : ℝ, ‖iteratedDeriv i f x‖ ≤ L := by
  obtain ⟨L,hL⟩ := hl i
  obtain ⟨R,hR⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=1)).exists_bound_of_continuousOn
    ((contDiff_infty.mp hf i).continuous_iteratedDeriv i le_rfl).continuousOn
  have hz : ∀ n : ℕ, ∀ x : ℝ, 1 < x → iteratedDeriv n f x = 0 := by
    intro n
    induction n with
    | zero => simpa using hr
    | succ n ih =>
      intro x hx
      have he : iteratedDeriv n f =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
        filter_upwards [lt_mem_nhds hx] with y hy
        exact ih _ hy
      rw [iteratedDeriv_succ,he.deriv_eq,deriv_const']
  refine ⟨max L (max R 0),?_⟩
  intro x
  rcases lt_or_ge x (-1) with h|h
  · exact (hL _ h).trans (le_max_left _ _)
  rcases lt_or_ge 1 x with g|g
  · rw [hz i _ g,norm_zero]
    exact (le_max_right _ _).trans (le_max_right _ _)
  exact (hR x ⟨h,g⟩).trans ((le_max_left _ _).trans (le_max_right _ _))

theorem bound_A (i : ℕ) : ∃ L : ℝ, ∀ x : ℝ, ‖iteratedDeriv i A x‖ ≤ L := by
  refine bounds smooth_A ?_ (fun x hx => by rw [A,positiveCut_high (by linarith),sub_self]) i
  intro n
  have hx : ∀ j : ℕ, ∀ x : ℝ, x < -1 → iteratedDeriv j A x = if j=0 then 1 else 0 := by
    intro j
    induction j with
    | zero =>
      intro x h
      rw [iteratedDeriv_zero,A,positiveCut_nonpos (by linarith),sub_zero,if_pos rfl]
    | succ j ih =>
      intro x h
      have he : iteratedDeriv j A =ᶠ[𝓝 x] fun _ => (if j=0 then (1:ℝ) else 0) := by
        filter_upwards [gt_mem_nhds h] with y hy
        exact ih _ hy
      rw [iteratedDeriv_succ,he.deriv_eq,deriv_const',if_neg (Nat.succ_ne_zero _)]
  refine ⟨1,fun x h => ?_⟩
  rw [hx n _ h]
  split <;> simp

theorem bound_B (i : ℕ) : ∃ L : ℝ, ∀ x : ℝ, ‖iteratedDeriv i B x‖ ≤ L := by
  refine bounds smooth_B ?_ (fun x hx => by
    rw [B,smoothTransition.zero_of_nonpos (show -8*x-1 ≤ 0 by linarith),zero_div]) i
  intro n
  obtain ⟨c,hc⟩ := asymptote n
  refine ⟨|c|,fun x hx => ?_⟩
  rw [hc x hx,Real.norm_eq_abs,abs_div,abs_pow]
  exact div_le_self (abs_nonneg _) (one_le_pow₀ (by linarith [neg_abs_le x]))


theorem pull (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (ht : ∀ i, ∃ L : ℝ, ∀ x, ‖iteratedDeriv i f x‖ ≤ L) :
    ∃ D : ℕ → ℝ, ∀ (g : ℝ → ℝ) (X : ℝ), ContDiff ℝ ∞ g →
    (∀ i : ℕ, 1 ≤ i → ∀ x, |iteratedDeriv i g x| ≤ X^i) → Norms (f ∘ g) D X := by
  choose L hL using ht
  refine ⟨fun n => n.factorial * ∑ i ∈ Finset.range (n+1), L i,?_⟩
  intro g X hg hn n x
  have hv : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f (g x)‖ ≤ ∑ j ∈ Finset.range (n+1), L j := by
    intro i hi
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact (hL i _).trans (Finset.single_le_sum (f:=L)
      (fun j _ => (norm_nonneg _).trans (hL j 0)) (Finset.mem_range.mpr (by omega)))
  have hw : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i g x‖ ≤ X^i := by
    intro i hi _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
    exact hn i hi x
  rw [← Real.norm_eq_abs,← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact norm_iteratedFDeriv_comp_le (contDiff_infty.mp hf n) (contDiff_infty.mp hg n) le_rfl x hv hw

theorem support {K C w : ℝ} {n : ℕ} (hk : 0 < K) (hl : K/2 ≤ n)
    (hw : 0 ≤ w) (hu : w ≤ 2) :
    ∀ t ∈ tsupport (A ∘ trig (C/n) 0),
      let g := trig (C/K*w) (-(n:ℝ)/K) t
      B g * g = 1 := by
  have ht : tsupport (A ∘ trig (C/n) 0) ⊆ {t | trig (C/n) 0 t ≤ 1/4} := by
    refine closure_minimal ?_ (isClosed_le (smooth_trig _ _).continuous continuous_const)
    intro t h
    show trig (C/n) 0 t ≤ 1/4
    by_contra! h'
    exact h (by rw [Function.comp_apply,A,positiveCut_high h'.le,sub_self])
  intro t ht'
  have hr : trig (C/n) 0 t ≤ 1/4 := ht ht'
  have hn : 0 < (n:ℝ) := by linarith
  rw [trig,zero_add,div_mul_eq_mul_div,div_le_iff₀ hn] at hr
  have h₁ := mul_le_mul_of_nonneg_right hr hw
  have h₂ := mul_le_mul_of_nonneg_left hu hn.le
  apply reciprocal
  rw [trig,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_le_iff₀ hk]
  linarith

def F (w C T : ℝ) (n : ℕ) (r : ℝ) := Saddle.wave (w*(C*sin r-T) - (n:ℝ)*r)

theorem periodic (w C T : ℝ) (n : ℕ) : Function.Periodic (F w C T n) (2*π) := by
  intro t
  rw [F,F,Real.sin_add_two_pi,show w*(C*sin t-T) - (n:ℝ)*(t+2*π) =
    w*(C*sin t-T) - (n:ℝ)*t + -(n*(2*π)) by ring,Saddle.wave_add]
  have hz : Saddle.wave (-(n*(2*π))) = 1 := by
    rw [Saddle.wave]
    push_cast
    rw [neg_mul,mul_assoc,Complex.exp_neg,Complex.exp_nat_mul_two_pi_mul_I,inv_one]
  rw [hz,mul_one]

theorem derivative (w C T K : ℝ) (n : ℕ) (hk : 0 < K) (x : ℝ) :
    HasDerivAt (F w C T n)
      (((K:ℂ)*Complex.I) * ((trig (C/K*w) (-(n:ℝ)/K) x : ℝ):ℂ) * F w C T n x) x := by
  have hd := ((((Real.hasDerivAt_sin x).const_mul C).sub_const T).const_mul w).sub
    ((hasDerivAt_id' x).const_mul (n:ℝ))
  have hd' := (hd.ofReal_comp.mul_const Complex.I).cexp
  have hn : (K:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  unfold F Saddle.wave trig
  convert hd' using 1
  push_cast
  field_simp
  ring

end LowerArc

theorem positiveCut_lip : ∃ L : ℝ, 0 < L ∧ ∀ x y,
    |positiveCut x-positiveCut y| ≤ L*|x-y| := by
  obtain ⟨c,hc⟩ := LowerArc.bound_A 1
  refine ⟨1+|c|,by positivity,?_⟩
  intro x y
  have hd := (contDiff_infty_iff_deriv.mp LowerArc.smooth_A).1
  have h₁ (z : ℝ) (_ : z ∈ Set.univ) : ‖deriv LowerArc.A z‖ ≤ 1+|c| :=
    (by simpa using hc z : ‖deriv LowerArc.A z‖ ≤ c).trans (by linarith [le_abs_self c])
  have he := (convex_univ (𝕜:=ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => hd z) h₁ (Set.mem_univ y) (Set.mem_univ x)
  simpa only [LowerArc.A,Real.norm_eq_abs,sub_sub_sub_cancel_left,abs_sub_comm (positiveCut y)] using he


open LowerArc

set_option maxHeartbeats 800000 in
/-- The error from removing the angular region where the cosine is
negative or too small. The estimate is independent of the radial
phase offset T, and the cutoff is scaled by the integer order n. -/
theorem positive_decay {s : ℝ} (_hs : 0 < s) :
    ∃ D : ℝ, 0 < D ∧ ∀ K C : ℝ, ∀ n : ℕ, ∀ w T : ℝ,
      4 ≤ K → K/2 ≤ (n:ℝ) → (n:ℝ) ≤ K → 0 < C → C ≤ 4*π*K^(3/2:ℝ) →
      1/2 ≤ w → w ≤ 2 →
      ‖∫ r in -π..π, ((1-positiveCut (C*cos r/n):ℝ):ℂ) *
        Saddle.wave (w*(C*sin r-T) - (n:ℝ)*r)‖ ≤ D*K^(-s) := by
  obtain ⟨D,hD⟩ := pull A smooth_A bound_A
  obtain ⟨E,hE⟩ := pull B smooth_B bound_B
  obtain ⟨m,hm⟩ := exists_nat_gt (2*s)
  obtain ⟨L,hL,h⟩ := repeated m D E
  refine ⟨L*(8*π)^m,by positivity,?_⟩
  intro K C n w T hk hl _hu hc hC hw hw'
  have hk' : 0 < K := by linarith
  have hn : 0 < (n:ℝ) := by linarith
  have hw0 : 0 < w := by linarith
  let X := 8*π*K^(1/2:ℝ)
  let a := A ∘ trig (C/n) 0
  let g := trig (C/K*w) (-(n:ℝ)/K)
  obtain ⟨hx,hcx⟩ := angle_ibp_scale hk hC
  have hf : |C/n| ≤ X := by
    rw [abs_of_pos (by positivity)]
    apply le_trans _ hcx
    rw [← mul_div_assoc, div_le_div_iff₀ hn hk']
    linarith [mul_le_mul_of_nonneg_left hl hc.le]
  have hg : |C/K*w| ≤ X := by
    rw [abs_of_pos (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_right hw' (by positivity : 0 ≤ C/K)).trans hcx
  have ht := h K X a (B ∘ g) g (F w C T n)
    hk' (zero_lt_one.trans_le hx)
    (smooth_A.comp (smooth_trig _ _)) (smooth_B.comp (smooth_trig _ _))
    (fun x => congrArg A (per_trig _ _ x)) (fun x => congrArg B (per_trig _ _ x))
    (periodic w C T n) (smooth_trig _ _).continuous
    (LowerArc.derivative w C T K n hk') (fun _ => Saddle.wave_norm _)
    (LowerArc.support hk' hl hw0.le hw')
    (hD _ X (smooth_trig _ _) (trig_deriv _ _ _ hx hf))
    (hE _ X (smooth_trig _ _) (trig_deriv _ _ _ hx hg))
  have he (r : ℝ) : a r = 1 - positiveCut (C*cos r/n) := by
    simp only [a,Function.comp_apply,A,trig,zero_add,div_mul_eq_mul_div]
  rw [mul_assoc L]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (angle_ibp_exponent K s m hk hm.le) hL.le)
  simpa only [osc,he,F] using ht

end QuadraticTwists.Frequency
