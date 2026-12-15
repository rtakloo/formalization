import QuadraticTwists.GrowingRows

/-! Theorem 20.1 and Corollary 20.2 in both measures. -/
noncomputable section
namespace QuadraticTwists.Exceptions.ListCharacters.Batch
open Arithmetic Arithmetic.Sieve Arithmetic.Transfer Arithmetic.TraceError Arithmetic.Instance
open Filter Topology Real Finset
open scoped Classical

variable (b : ℕ → Batch) (E : PrimeEstimates) (H : SquareTrace.External)
    (F : Active.Fourier) (D : Ramanujan)
    (ho : OrderedAtOne) {C : ℝ} (hH : Ratio.Hadamard C)
    (tz : Density zeros)
    (hk : Tendsto (fun n => (b n).k) atTop atTop)
    (ht : Tendsto (fun n => ((b n).count : ℝ)) atTop atTop)
    (h : ℕ → ℝ) (hh : Tendsto h atTop atTop)
    (hnn : ∀ n i x, 0 ≤ central ((b n).single i) x)

    {L : ∀ n, Fin (b n).F.d → ℝ} {A : ℤ → ℝ}
    (hw : ∀ n i, 0 < weight (b n).F i)
    (he : EichlerSelberg (fun n => (b n).F) A)
    (hs : SymmetricSquare (fun n => (b n).F) L)

include E H F D ho hH tz hk ht hh hnn he hs hw

theorem theorem_20_1 {δ M : ℝ} (hd : 0 < δ) (hd' : δ < 1/2) (hm : 0 < M)
    (hq : ∀ᶠ n in atTop, ∀ i, (((b n).twist i).q:ℝ) ≤ M*(b n).k^δ) :
    Claim b h δ (fun n => tilted (b n).F 1 (hw n)) ∧ Claim b h δ (fun n => uniform (b n).F) :=
  both b E H F D ho hH tz hk ht h hh hnn hd.le hd' hm hq
    (from_formulas (fun n => (b n).base) H.first.petersson hk hw he hs)

theorem corollary_20_2 {p : ℝ} (_hp : 0 < p)
    (hq : ∀ᶠ n in atTop, ∀ i, (((b n).twist i).q:ℝ) ≤ (log (b n).k)^p)
    (s : ℕ → ℕ) (hsmall : Tendsto (fun n => (s n:ℝ)/(b n).count) atTop (𝓝 0)) :
    Tendsto (fun n => ((b n).results (h n) (tilted (b n).F 1 (hw n))).enough (s n)) atTop (𝓝 1) ∧
    Tendsto (fun n => ((b n).results (h n) (uniform (b n).F)).enough (s n)) atTop (𝓝 1) := by
  have hbound : ∀ᶠ n in atTop, ∀ i, (((b n).twist i).q:ℝ) ≤ 1*(b n).k^(1/4:ℝ) := by
    have hl := isLittleO_log_rpow_rpow_atTop p (by norm_num : (0:ℝ) < 1/4)
    filter_upwards [hk.eventually (hl.bound (by norm_num : (0:ℝ) < 1)),
      hk.eventually (eventually_ge_atTop 0),hq] with n hn hn0 hnq
    intro i
    simp only [one_mul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hn0 (1/4))] at hn ⊢
    exact (hnq i).trans ((le_abs_self _).trans hn)
  obtain ⟨h₁,h₂⟩ := theorem_20_1 b E H F D ho hH tz hk ht h hh hnn hw he hs
    (by norm_num : (0:ℝ) < 1/4) (by norm_num) one_pos hbound
  exact ⟨h₁.2 s hsmall,h₂.2 s hsmall⟩

end QuadraticTwists.Exceptions.ListCharacters.Batch
