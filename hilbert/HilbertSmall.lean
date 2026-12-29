import HilbertCutoff

/-! §28, small central values. Use the original normalized second moment on
the exceptional set. This avoids needing a separate bound for the smoothed
second moment. Here x = ML_S/H and y = M₀L_S/H. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Density
open Finset Filter Topology Moments
variable {ι : Type*}

theorem small_point {η x y : ℝ} (hη : 0 < η) (hit bad : Prop)
    [Decidable hit] [Decidable bad] (good : ¬hit → ¬bad → |y| ≤ η) :
    η * (if hit then 0 else |x|) ≤
      η^2 * (2+x^2) + (x-y)^2 + (if bad then 1 else 0) := by
  by_cases hh : hit
  · rw [if_pos hh, mul_zero]
    split <;> positivity
  rw [if_neg hh]
  by_cases hb : bad
  · rw [if_pos hb]
    have hd := sq_nonneg (η*|x|-1)
    rw [sub_sq, mul_pow, sq_abs] at hd
    nlinarith only [hd, sq_nonneg (x-y), sq_nonneg η,
      mul_nonneg (sq_nonneg η) (sq_nonneg x)]
  · rw [if_neg hb]
    have ha : |x| ≤ |x-y| + η := by
      linarith [abs_sub_abs_le_abs_sub x y, good hh hb]
    have hd := sq_nonneg (η-|x-y|)
    rw [sub_sq, sq_abs] at hd
    nlinarith only [hd, mul_le_mul_of_nonneg_left ha hη.le, sq_nonneg η,
      mul_nonneg (sq_nonneg η) (sq_nonneg x), sq_nonneg (x-y)]

/-- ε-budget with one common parameter η. The smoothing may be selected
after η and before the weight tends to infinity. -/
theorem small_budget (s : Finset ι) (w x y : ι → ℝ) (hit bad : ι → Prop)
    [DecidablePred hit] [DecidablePred bad] {C η : ℝ} (hη : 0 < η)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (ht : ∑ i ∈ s, w i * (2+x i^2) ≤ C)
    (hd : ∑ i ∈ s, w i * (x i-y i)^2 ≤ η^2)
    (hb : ∑ i ∈ s, w i * (if bad i then 1 else 0) ≤ η^2)
    (hg : ∀ i ∈ s, ¬hit i → ¬bad i → |y i| ≤ η) :
    ∑ i ∈ s, w i * (if hit i then 0 else |x i|) ≤ η*(C+2) := by
  apply le_of_mul_le_mul_left _ hη
  calc
    _ ≤ η^2 * (∑ i ∈ s, w i * (2+x i^2)) +
        (∑ i ∈ s, w i * (x i-y i)^2) + ∑ i ∈ s, w i * (if bad i then 1 else 0) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun i hi => ?_
      have h := mul_le_mul_of_nonneg_left
        (small_point (x := x i) hη (hit i) (bad i) (hg i hi)) (hw i hi)
      simp only [mul_add] at h
      linarith only [h]
    _ ≤ η * (η*(C+2)) := by
      linarith only [hd,hb,mul_le_mul_of_nonneg_left ht (sq_nonneg η)]

/-- Quantifiers for the smoothing step. The original second moment and mass
have a common bound C independent of the requested accuracy. -/
structure Typical [DecidableEq ι] (s : ℕ → Finset ι) (w x : ℕ → ι → ℝ)
    (hit : ℕ → ι → Prop) where
  C : ℝ
  nonneg : 0 ≤ C
  bounded : ∀ᶠ k in atTop, ∑ i ∈ s k, w k i * (2+x k i^2) ≤ C
  smooth : ∀ η : ℝ, 0 < η → ∃ (y : ℕ → ι → ℝ) (bad : ℕ → Finset ι),
    (∀ᶠ k in atTop, ∑ i ∈ s k, w k i * (x k i-y k i)^2 ≤ η^2) ∧
    Tendsto (fun k => ∑ i ∈ s k, w k i * (if i ∈ bad k then 1 else 0)) atTop (𝓝 0) ∧
    (∀ᶠ k in atTop, ∀ i ∈ s k, ¬hit k i → i ∉ bad k → |y k i| ≤ η)

variable [DecidableEq ι] {s : ℕ → Finset ι} {w x : ℕ → ι → ℝ}
  {hit : ℕ → ι → Prop} [∀ k, DecidablePred (hit k)]

theorem Typical.discard (H : Typical s w x hit) (hw : ∀ k, ∀ i ∈ s k, 0 ≤ w k i) :
    Tendsto (fun k => ∑ i ∈ s k, w k i * (if hit k i then 0 else |x k i|))
      atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro p hp
    exact Eventually.of_forall fun k => hp.trans_le (sum_nonneg fun i hi =>
      mul_nonneg (hw k i hi) (by split <;> simp))
  intro p hp
  have hc : 0 < H.C+2 := by linarith [H.nonneg]
  let η := p / (H.C+2) / 2
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨y,bad,hd,hb,hg⟩ := H.smooth η hη
  filter_upwards [H.bounded,hd,hb.eventually_lt_const (show 0 < η^2 by positivity),hg]
    with k ht hdk hbk hgk
  have h := small_budget (s k) (w k) (x k) (y k) (hit k) (fun i => i ∈ bad k)
    hη (hw k) ht hdk hbk.le hgk
  apply h.trans_lt
  rw [show η*(H.C+2) = p/2 by unfold η; field_simp; ring]
  linarith

/-- Discharge the small-value hypothesis of fixed_test. -/
theorem Typical.density (H : Typical s w x hit) {θ B : ℝ} (ht : 0 < θ)
    (hw : ∀ k, ∀ i ∈ s k, 0 ≤ w k i)
    (h1 : Tendsto (fun k => ∑ i ∈ s k, w k i*x k i) atTop (𝓝 B))
    (h2 : Tendsto (fun k => ∑ i ∈ s k, w k i*x k i^2) atTop (𝓝 (2*B*(1+θ)/θ))) :
    Lower (fun k => ∑ i ∈ s k, w k i*(if hit k i then 1 else 0)) (B/2*θ/(1+θ)) :=
  fixed_test s w x hit ht hw h1 h2 (H.discard hw)

end QuadraticTwists.Hilbert.Density
