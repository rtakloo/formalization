import HilbertWave

/-! §27. Integrate Leibniz's bound. The only amplitude data needed
are the unmodulated cutoff's derivative integrals. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Oscillation
open MeasureTheory Finset Set Filter
open scoped ContDiff

def cost (b : ℕ) (f : ℝ → ℂ) :=
  ∑ i ∈ range (b+1), (b.choose i:ℝ) * i.factorial * ∫ s, ‖iteratedDeriv (b-i) f s‖

theorem amplitude_point {f : ℝ → ℂ} {p : ℝ → ℝ} {D : ℝ} (b : ℕ) (hd : 1 ≤ D)
    (hf : ContDiff ℝ ∞ f) (s : ℝ)
    (hp : s ∈ tsupport f → ContDiffAt ℝ ∞ p s)
    (hb : s ∈ tsupport f → ∀ i : ℕ, 1 ≤ i → i ≤ b → ‖iteratedDeriv i p s‖ ≤ D^i) :
    ‖iteratedDeriv b (wave p * f) s‖ ≤
      ∑ i ∈ range (b+1), (b.choose i:ℝ) * i.factorial * ‖iteratedDeriv (b-i) f s‖ * D^b := by
  have hd' := zero_lt_one.trans_le hd
  by_cases h : s ∈ tsupport f
  · have hw : ContDiffAt ℝ ∞ (wave p) s :=
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp s (hp h)).mul contDiffAt_const).cexp
    obtain ⟨u,hu,ha⟩ := (contDiffAt_infty.mp hw b).contDiffOn le_rfl (by simp)
    have hs := mem_interior_iff_mem_nhds.mpr hu
    have H := norm_iteratedFDerivWithin_mul_le (ha.mono interior_subset)
      (contDiff_infty.mp hf b).contDiffOn isOpen_interior.uniqueDiffOn hs (n := b) le_rfl
    rw [iteratedFDerivWithin_of_isOpen b isOpen_interior hs,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv] at H
    refine H.trans (sum_le_sum fun i hi => ?_)
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [iteratedFDerivWithin_of_isOpen i isOpen_interior hs,
      iteratedFDerivWithin_of_isOpen (b-i) isOpen_interior hs,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv,norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have h1 := (wave_bound i (hp h) (fun j hj hj' => hb h j hj (hj'.trans hi'))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd hi') (by positivity))
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1
      (Nat.cast_nonneg (b.choose i))) (norm_nonneg _)).trans_eq (by ring)
  have he : wave p * f =ᶠ[nhds s] (fun _ => 0) := by
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp h] with x hx
    simp [hx]
  have hz (n : ℕ) : iteratedDeriv n (fun _ : ℝ => (0:ℂ)) = fun _ => 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [iteratedDeriv_succ,ih]; funext x; exact deriv_const x _
  rw [he.iteratedDeriv_eq b,hz,norm_zero]
  exact sum_nonneg fun _ _ => by positivity

theorem amplitude_integral {f : ℝ → ℂ} {p : ℝ → ℝ} {D : ℝ} (b : ℕ) (hd : 1 ≤ D)
    (hc : HasCompactSupport f) (hf : ContDiff ℝ ∞ f)
    (hp : ∀ s ∈ tsupport f, ContDiffAt ℝ ∞ p s)
    (hb : ∀ s ∈ tsupport f, ∀ i : ℕ, 1 ≤ i → i ≤ b → ‖iteratedDeriv i p s‖ ≤ D^i) :
    (∫ s, ‖iteratedDeriv b (wave p * f) s‖) ≤ cost b f * D^b := by
  let g := fun i s => (b.choose i:ℝ) * i.factorial * ‖iteratedDeriv (b-i) f s‖ * D^b
  have hi (i) (_ : i ∈ range (b+1)) : Integrable (g i) :=
    (((tower hc hf (b-i)).1.norm.const_mul _).mul_const _)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (integrable_finset_sum _ hi) (Eventually.of_forall fun s =>
      amplitude_point b hd hf s (hp s) (hb s))).trans_eq ?_
  rw [integral_finset_sum _ hi,cost,sum_mul]
  simp only [g,integral_mul_const,integral_const_mul]

end QuadraticTwists.Hilbert.Oscillation
