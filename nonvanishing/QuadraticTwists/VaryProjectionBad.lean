import QuadraticTwists.MovingLower
import QuadraticTwists.VaryProjectionDeletion
import QuadraticTwists.CentralWindows

/-! From trimmed short sums to simultaneous central logarithms. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VaryProjection.Trimmed
open Sieve TraceError Real Filter Topology Finset Gaussian LogTilt
open ShortGaussian PrimeMoment VaryRows
open Transfer hiding c
open scoped Classical

def deleted (J : ℕ → Instance) (P : Finset ℕ) (S : ℕ → Finset ℕ) (a ξ : ℝ) (k : ℕ) :=
  univ.filter fun i => ξ/2 ≤ |(coord J P a).Z k i - poly (S k) (movingRow J k) (J k).F i|

def bad (J : ℕ → Instance) (P : Finset ℕ) (S : ℕ → Finset ℕ) (a ξ b : ℝ) (k : ℕ) :=
  (movingLow J P a (ξ/2) b k ∪ movingHigh J P a (ξ/2) k) ∪ deleted J P S a ξ k

theorem bad_limit (J : ℕ → Instance) (P : Finset ℕ) {a : ℝ}
    (E : PrimeEstimates) (H : SquareTrace.External) (F : Active.Fourier)
    (hp : ∀ p ∈ P, Nat.Prime p) (ha : 0 < a) (ha' : a < 1/3)
    (hw : Tendsto (fun k => K (J k)) atTop atTop)
    (hd : Tendsto (fun k => log ((J k).D.q:ℝ) / log (K (J k))) atTop (𝓝 0))
    (hs : ∀ᶠ k in atTop, sign (J k).F (J k).D = 1)
    (hω : ∀ k i, 0 < weight (J k).F i) (D : Ramanujan)
    (hn : CentralNonnegative J) {ξ b : ℝ} (hξ : 0 < ξ) (hb : 0 < b)
    (S : ℕ → Finset ℕ) (hS : ∀ᶠ k in atTop, S k ⊆ shortSet J P a k)
    (hv : Tendsto (fun k => cov (S k) (movingRow J k) (movingRow J k)) atTop (𝓝 1)) :
    Tendsto (fun k => ∑ i ∈ bad J P S a ξ b k, weight (J k).F i) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,he,hq⟩ := subpower_range J ha' hd
  have hu := moving_loghi J P E hp hδ (by linarith : δ < 1/2) one_pos hw hq H.first H.hecke
    hs hω D hn ha ha' (half_pos hξ)
  have hl := moving_loglo J P E hp hδ one_pos hw hq ha he hω D H F hs (half_pos hξ) hb
  have ht := (deleted_square J P E H.first.petersson H.hecke hp ha ha' hw hd S hS hv).div_const ((ξ/2)^2)
  rw [zero_div] at ht
  have hz := (hl.add hu).add ht
  rw [add_zero,add_zero] at hz
  refine squeeze_zero (fun k => sum_nonneg fun i _ => (hω k i).le) ?_ hz
  intro k
  let w := weight (J k).F
  have h (A B : Finset (Fin (J k).F.d)) :
      ∑ i ∈ A ∪ B, w i ≤ (∑ i ∈ A, w i) + ∑ i ∈ B, w i :=
    (le_add_of_nonneg_right (sum_nonneg (s := A ∩ B) (fun i _ => (hω k i).le))).trans_eq
      (sum_union_inter (f := w))
  refine (h _ _).trans (add_le_add (h _ _) ?_)
  rw [le_div_iff₀ (by positivity : 0 < (ξ/2)^2),sum_mul]
  refine le_trans (b := ∑ i, w i * (ξ/2)^2 *
    (if i ∈ deleted J P S a ξ k then 1 else 0)) ?_ ?_
  · simp only [mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
    exact le_rfl
  apply sum_le_sum
  intro i _
  split
  · rename_i hi
    rw [mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (hω k i).le
    simpa only [sq_abs] using pow_le_pow_left₀ (half_pos hξ).le (mem_filter.mp hi).2 2
  · rw [mul_zero]
    exact mul_nonneg (hω k i).le (sq_nonneg _)

theorem window_pass (J : ℕ → Instance) (P : Finset ℕ) (S : ℕ → Finset ℕ)
    (k : ℕ) (i : Fin (J k).F.d)
    {a ξ b : ℝ} {I : Set ℝ} (hi : I.OrdConnected)
    (hs : poly (S k) (movingRow J k) (J k).F i ∈ Gaussian.inset I ξ)
    (hv : b ≤ |(box (J k) P a).value i|) (he : i ∉ bad J P S a ξ b k) :
    (J k).X.central i ≠ 0 ∧ centralLog (J k) i ∈ I := by
  have h : ¬ ((J k).X.central i = 0 ∨ centralLog (J k) i < (coord J P a).Z k i - ξ/2) :=
    fun hh => he (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hv,hh⟩)))
  obtain ⟨h₁,h₂⟩ := not_or.mp h
  have h₃ : ¬ (coord J P a).Z k i + ξ/2 < centralLog (J k) i :=
    fun hh => he (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h₁,hh⟩)))
  have h₄ : ¬ ξ/2 ≤ |(coord J P a).Z k i - poly (S k) (movingRow J k) (J k).F i| :=
    fun hh => he (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hh⟩))
  obtain ⟨h₅,h₆⟩ := abs_lt.mp (lt_of_not_ge h₄)
  exact ⟨h₁,hi.out hs.1 hs.2 ⟨by linarith,by linarith⟩⟩

end QuadraticTwists.Arithmetic.Joint.VaryProjection.Trimmed
