import QuadraticTwists.TraceBounds
import QuadraticTwists.SharpSecond
import QuadraticTwists.SharpGrowth
import QuadraticTwists.QuadraticTilt
import QuadraticTwists.DiagonalConstant

/-! # The first two mollified moments with no local test

The sharp quadratic error is calculated for the actual harmonic law.
The insertion estimate also accepts a finite local expansion with
bounded weighted coefficient norm. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open TraceError Finset Filter Topology Real

variable (J : ℕ → Instance) {δ M a : ℝ}

/-- The sharp correction, allowing the set of local indices to vary.
The formula retains outputs up to L times the squared length. -/
theorem sharp_insertion (P : Finset ℕ) (H : SquareTrace.External) (F : Active.Fourier)
    (hd : 0 ≤ δ) (hm : 0 < M) (ha : 0 < a) (ha' : a < (1-2*δ)/3)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    {L : ℝ} (hL : 1 ≤ L) (S : ℕ → Finset ℕ) (γ : ℕ → ℕ → ℝ)
    (hg : ∃ G : ℝ, 0 < G ∧ ∀ᶠ k in atTop, ∑ s ∈ S k, |γ k s| * √(s:ℝ) ≤ G) :
    Tendsto (fun k => let x := sharpSeq (box (J k) P a)
      Cost.rawCorrection (S k) (γ k) x x (J k) L a) atTop (𝓝 0) := by
  let x := fun k => sharpSeq (box (J k) P a)
  have hu (t : ℝ) (ht : 0 < t) : ∃ B : ℝ, 0 < B ∧ ∀ᶠ k in atTop,
      (∀ n, |x k n| ≤ B*K (J k)^t) ∧ (∀ n, |x k n| ≤ B*K (J k)^t) := by
    obtain ⟨B,hB,h⟩ := sharp_growth ha ht
    exact ⟨B,hB,Eventually.of_forall fun k =>
      ⟨sharpSeq_bound _ (h (J k) P),sharpSeq_bound _ (h (J k) P)⟩⟩
  have hh := Cost.vanishing_cost hm hL hd ha ha' Cost.divisorBound
    (fun _ _ hη he => TraceBounds.equation_2_1 hη he H F) J S γ x x hw hs hq hg hu
  exact hh.congr' (Eventually.of_forall fun k =>
    (Cost.correction_eq (J k) (sharpSeq_support (box (J k) P a))
      (sharpSeq_support (box (J k) P a))).symm)

theorem sharp_insertion_normalized (P : Finset ℕ) (H : SquareTrace.External)
    (F : Active.Fourier) (hd : 0 ≤ δ) (hm : 0 < M) (ha : 0 < a) (ha' : a < (1-2*δ)/3)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ)
    {L : ℝ} (hL : 1 ≤ L) (S : Finset ℕ) (γ : Instance → ℕ → ℝ)
    {G : ℝ} (hg : ∀ j s, |γ j s| ≤ G) :
    Tendsto (fun k => let B := box (J k) P a
      Cost.rawCorrection S (γ (J k)) (sharpSeq B) (sharpSeq B) (J k) L a /
        (4*B.normalizer^2)) atTop (𝓝 0) := by
  have hG : 0 ≤ G := (abs_nonneg _).trans (hg (J 0) 0)
  have hu := sharp_insertion J P H F hd hm ha ha' hw hs hq hL
    (fun _ => S) (fun k => γ (J k)) (by
      refine ⟨1 + ∑ s ∈ S, G * √(s:ℝ),by positivity,Eventually.of_forall fun k => ?_⟩
      exact (sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hg (J k) s)
        (sqrt_nonneg _)).trans (le_add_of_nonneg_left zero_le_one))
  have ht := hu.norm
  rw [norm_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards with k
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_div]
  apply div_le_self (abs_nonneg _)
  have hn := h_one (box (J k) P a) (valid _ _ ha)
  apply le_trans _ (le_abs_self _)
  nlinarith

theorem sharp_mean_limit (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (hd : 0 ≤ δ) (hm : 0 < M) (ha : 0 < a) (ha' : a < (1-2*δ)/3)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) :
    Tendsto (fun k => let B := box (J k) ∅ a
      mean (J k).F (fun i => (B.value i)^2) -
        (B.sizeRatio * (B.C / log (K (J k))) + B.logRatio)) atTop (𝓝 0) := by
  have hu := sharp_insertion_normalized J ∅ H F hd hm ha ha' hw hs hq le_rfl {1}
    (fun _ _ => 1) (G:=1) (by simp)
  have ht := (normalizers J ∅ E (by simp) hd hm ha hw hq).1.mul
    (constant_limit J hd hm hw hq)
  have hh := ht.add hu
  rw [mul_zero,add_zero] at hh
  refine hh.congr' (Eventually.of_forall fun k => ?_)
  dsimp only
  rw [sharp_second_mean (J k) ha H.hecke,sub_div]
  simp only [Box.C,box]
  ring

/-- The factor (1−2δ)/(4+δ) for the nonzero event in normalized
harmonic measure. There is no discrepancy or smoothing premise. -/
theorem harmonic_nonvanishing (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (hω : ∀ k i, 0 < weight (J k).F i)
    (hd : 0 ≤ δ) (hd' : δ < 1/2) (hm : 0 < M)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hq : ∀ᶠ k in atTop, ((J k).D.q:ℝ) ≤ M*K (J k)^δ) :
    (1-2*δ)/(4+δ) ≤ liminf (fun k =>
      (Transfer.tilted (J k).F 1 (hω k)).mass
        (univ.filter (fun i => (J k).X.central i ≠ 0))) atTop := by
  exact harmonic_nonzero J ∅ E H.first H.hecke (by simp) hω hd hd' hm hw hs hq
    (fun _ ha ha' => quadratic_limit J ∅ ha hd hm H.first.petersson E (by simp) hw hq hω
      (sharp_mean_limit J E H F hd hm ha ha' hw hs hq))

end QuadraticTwists.Arithmetic.Sieve
