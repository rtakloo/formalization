import QuadraticTwists.CrossCancel

/-! # Deleting a moving set of primes from the signed rectangle in §16 -/
noncomputable section
namespace QuadraticTwists.MixedSeries
open Real Finset Arithmetic Arithmetic.MixedCharacter

variable {p e X A c : ℝ} {f g : Plane}

theorem uniform_shift (hp : 2 ≤ p) (he : |e| ≤ 1) (hA : 0 ≤ A)
    (hf : Controlled X A f) {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hu' : u ≤ p) (hv' : v ≤ p) :
    Controlled X (4*A) (fun x y => f x y - e/p * f (x/u) (y/v)) := by
  intro a b ha hb
  dsimp only
  rw [div_div,div_div]
  have hp' : 0 < p := by linarith
  have hl := log_nonneg ha
  have hr := log_nonneg hb
  have ht := hf (a*u) (b*v) (ha.trans (le_mul_of_one_le_right (by linarith) hu)) (hb.trans (le_mul_of_one_le_right (by linarith) hv))
  have ha' := zero_lt_one.trans_le ha
  have hb' := zero_lt_one.trans_le hb
  have hx := zero_lt_one.trans_le hu
  have hy := zero_lt_one.trans_le hv
  rw [log_mul ha'.ne' hx.ne',log_mul hb'.ne' hy.ne'] at ht
  have hw : 1+(log a+log u)+(log b+log v) ≤ 3*p*(1+log a+log b) := by
    nlinarith [log_le_sub_one_of_pos hx,log_le_sub_one_of_pos hy]
  refine (abs_sub _ _).trans (add_le_add (hf a b ha hb) ?_ |>.trans_eq
    (show A*(1+log a+log b) + 3*A*(1+log a+log b) = _ by ring))
  rw [abs_mul,abs_div,abs_of_pos hp']
  apply (mul_le_mul (div_le_div_of_nonneg_right he hp'.le)
    (ht.trans (mul_le_mul_of_nonneg_left hw hA)) (abs_nonneg _) (by positivity)).trans_eq
  field_simp
  ring

theorem uniform_u (hp : 2 ≤ p) (he : |e| ≤ 1) (hA : 0 ≤ A)
    (hf : Controlled X A f) : Controlled X (4*A) (du p (e/p) f) := by
  simpa only [div_one,du] using uniform_shift hp he hA hf (u := p) (v := 1)
    (by linarith) le_rfl le_rfl (by linarith)

theorem uniform_v (hp : 2 ≤ p) (he : |e| ≤ 1) (hA : 0 ≤ A)
    (hf : Controlled X A f) : Controlled X (4*A) (dv p (e/p) f) := by
  simpa only [div_one,dv] using uniform_shift hp he hA hf (u := 1) (v := p)
    le_rfl (by linarith) (by linarith) le_rfl

theorem uniform_defect (hp : 2 ≤ p) (he : |e| ≤ 1) (hA : 0 ≤ A)
    (hf : Controlled X A f) :
    Controlled X ((64+16*|scale p e|)*A) (num p e f - scale p e • den p e f) := by
  have hw : Controlled X (4*A) (dw p (e/p) f) :=
    uniform_shift hp he hA hf (u := p) (v := p) (by linarith) (by linarith) le_rfl le_rfl
  have hn : Controlled X (4*(4*(4*A))) (num p e f) :=
    uniform_u hp (by norm_num : |(1:ℝ)| ≤ 1) (by positivity)
      (uniform_v hp (by norm_num : |(1:ℝ)| ≤ 1) (by positivity) hw)
  have hd : Controlled X (4*(4*A)) (den p e f) :=
    uniform_u hp he (by positivity) (uniform_v hp he hA hf)
  intro a b ha hb
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact (add_le_add (hn a b ha hb) (mul_le_mul_of_nonneg_left (hd a b ha hb)
    (abs_nonneg _))).trans_eq (by ring)

theorem moving_omit (hp : 2 ≤ p) (he : |e| ≤ 1) (hA : 0 ≤ A)
    (hf : Vanishes f) (hg : Vanishes g) (h : num p e f = den p e g)
    (hc : Controlled X A (f - fun _ _ => c)) :
    Controlled X (15000*A) (g - fun _ _ => scale p e*c) := by
  have ht := uniform_defect hp he hA hc
  rw [num_sub,den_sub,smul_sub,exclude_constant hp he,h,
    sub_sub_sub_cancel_right,← den_scale,← den_sub] at ht
  have hu := undo_den hp he (by positivity) (hg.sub (hf.smul _)) ht
  have hr := controlled_add hu (controlled_smul (scale p e) hc)
  rw [smul_sub,sub_add_sub_cancel] at hr
  have h0 : 0 < p := by linarith
  have h1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hp
  have h2 := (div_le_div_of_nonneg_right ((le_abs_self _).trans he) h0.le).trans h1
  have hs : |scale p e| ≤ 2 := by
    rw [scale,abs_div,abs_of_nonneg (sq_nonneg _),abs_of_pos (by linarith : 0 < 1-e/p),
      div_le_iff₀ (by linarith : 0 < 1-e/p)]
    nlinarith [show 0 ≤ 1/p by positivity]
  exact controlled_mono hr (by nlinarith)

theorem moving_delete (R : Pair) (P : Finset ℕ) (hp : ∀ q ∈ P, Nat.Prime q)
    (hA : 0 ≤ A) (h : Controlled X A
      (rect (signed R) (MixedDiagonal.ψ R) P - fun _ _ => baseTerm R P X))
    (T : Finset ℕ) (ht : ∀ q ∈ T, Nat.Prime q) (hd : Disjoint T P) :
    Controlled X (15000^T.card*A)
      (rect (signed R) (MixedDiagonal.ψ R) (T ∪ P) - fun _ _ => baseTerm R (T ∪ P) X) := by
  induction T using Finset.induction_on with
  | empty => simpa using h
  | @insert q T ho ih =>
    obtain ⟨hn,hd'⟩ := disjoint_insert_left.mp hd
    have hq := ht q (mem_insert_self _ _)
    have hT (r) (hr : r ∈ T) := ht r (mem_insert_of_mem hr)
    have hU (r) (hr : r ∈ T ∪ P) := (mem_union.mp hr).elim (hT r) (hp r)
    have hout : q ∉ T ∪ P := by simp [ho,hn]
    have hh := moving_omit (by exact_mod_cast hq.two_le : (2:ℝ) ≤ q) (point_bound R q)
      (by positivity) (vanish_rect _ _ _) (vanish_rect _ _ _)
      (sieve_step R _ hU hq hout) (ih hT hd')
    rw [insert_union,card_insert_of_not_mem ho,pow_succ',mul_assoc]
    simpa only [baseTerm,omitted,prod_insert hout,mul_assoc] using hh

end QuadraticTwists.MixedSeries
