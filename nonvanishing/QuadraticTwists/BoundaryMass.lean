import QuadraticTwists.TypicalBase
import QuadraticTwists.Residuals

/-! # The support and relative mass of the boundary in §10 -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open Squarefree Real Filter Topology Finset

def lowerLength (B : Box) (j : ℕ) := B.X ^ (1-1/((j:ℝ)+1))

def boundaryProfile (B : Box) (j : ℕ) (d : Divisor B.Place) :=
  cut B.p B.X d - Typical.profile B j d

def boundaryMass (B : Box) (j : ℕ) :=
  B.normalizer - H B.p (cut B.p (lowerLength B j))

theorem boundary_length (B : Box) (j : ℕ) (hX : 1 < B.X) :
    1 ≤ lowerLength B j ∧ lowerLength B j ≤ B.X := by
  refine ⟨Real.one_le_rpow hX.le (sub_nonneg.mpr ?_),?_⟩
  · rw [div_le_one (by positivity)]; simp
  · exact (Real.rpow_le_rpow_of_exponent_le hX.le
      (sub_le_self 1 (by positivity : 0 ≤ 1/((j:ℝ)+1)))).trans_eq (Real.rpow_one _)

theorem taper_range (j : ℕ) (t : ℝ) : 0 ≤ taper j t ∧ taper j t ≤ 1 := by
  rw [taper]
  exact ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    (mul_le_of_le_one_right (smoothTransition.nonneg _)
      (smoothTransition.le_one _)).trans (smoothTransition.le_one _)⟩

theorem boundary_bound (B : Box) (j : ℕ) (hX : 1 < B.X) (d : Divisor B.Place) :
    |boundaryProfile B j d| ≤ cut B.p B.X d - cut B.p (lowerLength B j) d := by
  have hx := (boundary_length B j hX).2
  have hi : 1 ≤ index B.p d := by
    rw [← HarmonicBox.ix_cast]
    exact_mod_cast HarmonicBox.ix_pos B d
  unfold boundaryProfile Typical.profile Typical.profileOf
  by_cases hl : index B.p d ≤ lowerLength B j
  · have ht := Real.log_le_log (zero_lt_one.trans_le hi) hl
    rw [lowerLength,Real.log_rpow (zero_lt_one.trans hX)] at ht
    rw [taper_one j _ (div_nonneg (Real.log_nonneg hi) (Real.log_pos hX).le)
      ((div_le_iff₀ (Real.log_pos hX)).mpr ht)]
    simp [cut,hl,hl.trans hx]
  · simp only [cut,if_neg hl,sub_zero]
    split
    · rw [one_mul]
      obtain ⟨ht,h₁⟩ := taper_range j (log (index B.p d)/log B.X)
      rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
      exact sub_le_self _ ht
    · simp

/-- The estimate is independent of the width j, even for lower endpoint one. -/
theorem boundary_error (B : Box) (j : ℕ) (hx : 1 < B.X) {e : ℝ}
    (h : PrimeSum.Harmonic B e) :
    |boundaryMass B j / B.normalizer - 1/((j:ℝ)+1)| ≤
      2 * (e / B.normalizer) := by
  have hn := B.normalizer_pos hx.le
  obtain ⟨hy,hxy⟩ := boundary_length B j hx
  have h₁ : |B.normalizer - B.c * log B.X| ≤ e := h _ hx.le le_rfl
  have h₂ := h _ hy hxy
  rw [lowerLength,Real.log_rpow (zero_lt_one.trans hx)] at h₂
  have ht : 0 ≤ 1-1/((j:ℝ)+1) :=
    sub_nonneg.mpr (by rw [div_le_one (by positivity)]; simp)
  have he := (abs_nonneg _).trans h₁
  have h₃ := mul_le_mul_of_nonneg_left h₁ ht
  rw [← abs_of_nonneg ht,← abs_mul] at h₃
  have hs := abs_le.mp h₃
  have hl := abs_le.mp h₂
  have hu := one_div_pos.mpr (by positivity : 0 < (j:ℝ)+1)
  rw [div_sub' hn.ne',abs_div,abs_of_pos hn,← mul_div_assoc 2 e]
  apply div_le_div_of_nonneg_right _ hn.le
  unfold boundaryMass lowerLength
  rw [abs_of_nonneg ht] at hs
  rw [abs_le]
  constructor <;> linarith only [hs.1,hs.2,hl.1,hl.2,mul_nonneg hu.le he]

/-- The cutoff error is uniform even if the width varies with the weight. -/
theorem boundary_ratio_moving (J : ℕ → Instance) (P : Finset ℕ) (E : PrimeEstimates)
    (hp : ∀ p ∈ P, Nat.Prime p) {δ M a : ℝ} (hd : 0 ≤ δ) (hm : 0 < M) (ha : 0 < a)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) (j : ℕ → ℕ) :
    Tendsto (fun k => boundaryMass (box (J k) P a) (j k) / (box (J k) P a).normalizer -
      1 / ((j k : ℝ)+1)) atTop (𝓝 0) := by
  obtain ⟨A,hA,hP⟩ := E
  obtain ⟨T,hT,hb⟩ := budget_growth J P hd hm hw hq
  let B := fun k => box (J k) P a
  let u := fun k => budget (J k) P
  let D := Harmonic.K (HarmonicBox.budget A)
  let C := HarmonicBox.budget A * exp 4
  have hC : 0 < C := mul_pos (zero_lt_one.trans_le (HarmonicBox.budget_ge hA)) (exp_pos _)
  have hx (k) : 1 < (B k).X := Real.one_lt_rpow (weight_gt (J k)) ha
  have h (k) : PrimeSum.Harmonic (B k) (D*(1+log (u k))^2) ∧
      1/(C*(1+log (u k))) ≤ (B k).c := by
    have hm' := HarmonicBox.mertens_of_standard (B k) hp hA hP (budget_one (J k) P)
    exact HarmonicBox.estimate (B k) hp hm' (budget_bound _ _)
  have hc (k) := Growth.compare (J k) P (budget_one _ _) hC ha (h k).2
  have ht := Growth.moving_log (u := u) hT (Real.tendsto_log_atTop.comp hw)
    (hb.mono fun k hk => ⟨budget_one _ _,hk⟩)
  have he : Tendsto (fun k => (1+log (u k))^2 / ((B k).c * log (B k).X)) atTop (𝓝 0) := by
    have h₀ := ht.const_mul (C/a)
    rw [mul_zero] at h₀
    apply squeeze_zero_norm' _ h₀
    refine Eventually.of_forall fun k => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg _) (hc k).1.le)]
    exact (hc k).2
  have hf := Growth.switch_denominator (B := B) (D := D)
    (Eventually.of_forall fun k => (hx k).le) (Eventually.of_forall fun k => (h k).1)
    (Eventually.of_forall fun k => (hc k).1) he
  have h₁ := (hf.const_mul D).const_mul 2
  rw [mul_zero,mul_zero] at h₁
  apply squeeze_zero_norm' _ h₁
  refine Eventually.of_forall fun k => ?_
  rw [Real.norm_eq_abs,← mul_div_assoc D]
  exact boundary_error (B k) (j k) (hx k) (h k).1

theorem boundary_ratio (J : ℕ → Instance) (P : Finset ℕ) (E : PrimeEstimates)
    (hp : ∀ p ∈ P, Nat.Prime p) {δ M a : ℝ} (hd : 0 ≤ δ) (hm : 0 < M) (ha : 0 < a)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) (j : ℕ) :
    Tendsto (fun k => boundaryMass (box (J k) P a) j / (box (J k) P a).normalizer)
      atTop (𝓝 (1/((j:ℝ)+1))) := by
  simpa only [sub_add_cancel,zero_add] using
    (boundary_ratio_moving J P E hp hd hm ha hw hq (fun _ => j)).add_const (1/((j:ℝ)+1))

end QuadraticTwists.Arithmetic.Sieve
