import QuadraticTwists.CrossEntry
import QuadraticTwists.CrossUniformLocal

/-! Exact finite diagonal versus the ordered two-variable sum of §20.3. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve.CrossPad
open Squarefree HarmonicBox Finset Real TraceError
open QuadraticTwists.Exceptions

def smooth (A : Box) (h : ℝ → ℝ) (m : Divisor A.Place) := h (log (ix A m) / log A.X)

theorem log_support {h : ℝ → ℝ} (hs : ∀ u, 1 ≤ u → h u = 0)
    {X : ℝ} (hx : 1 < X) {d : ℕ} (hn : h (log d / log X) ≠ 0) : (d:ℝ) ≤ X := by
  by_contra! hd
  exact hn (hs _ ((one_le_div (log_pos hx)).mpr (log_le_log (by linarith) hd.le)))

theorem smooth_box (A : Box) (hx : 1 < A.X) {h : ℝ → ℝ}
    (hs : ∀ u, 1 ≤ u → h u = 0) (hb : ∀ u, |h u| ≤ 1) : onBox A (smooth A h) := by
  intro d
  rw [cut,← ix_cast]
  split
  · exact hb _
  · rename_i hn
    have he : smooth A h d = 0 := by
      by_contra hc
      exact hn (log_support hs hx hc)
    rw [he,abs_zero]

theorem diagonal (R : Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    {a : ℝ} (ha : 0 < a) {h : ℝ → ℝ} (hs : ∀ u, 1 ≤ u → h u = 0) :
    let A := box (Joint.first R) P a
    let B := box (Joint.second R) P a
    let U := a * log (K (left R))
    (∑' x : ℕ × ℕ, PairEuler.crossCoeff P (analyticPair R P hp).ψ x.1 x.2 *
        (h (log x.1 / U) : ℂ) * (h (log x.2 / U) : ℂ)) =
      (CrossTransport.paired A B (smooth A h) (smooth B h) (MixedTransport.kernel R) : ℂ) := by
  intro A B U
  let S := primes A.X
  have hS : ∀ p ∈ S, Nat.Prime p := fun _ h => (mem_filter.mp h).2
  have hi : A.support ⊆ S := sdiff_subset
  have hj : B.support ⊆ S := sdiff_subset
  have hx : 1 < A.X := one_lt_rpow (weight_gt _) ha
  have he : log A.X = U := log_rpow (zero_lt_one.trans (weight_gt _)) _
  have he' : log B.X = U := he
  let f := fun x : ℕ × ℕ => PairEuler.crossCoeff P (analyticPair R P hp).ψ x.1 x.2 *
    (h (log x.1 / U) : ℂ) * (h (log x.2 / U) : ℂ)
  let g := fun x : Divisor A.Place × Divisor B.Place => (ix A x.1,ix B x.2)
  have hg : Function.Injective g := fun _ _ e => Prod.ext
    (ix_inj A (congrArg Prod.fst e)) (ix_inj B (congrArg Prod.snd e))
  have hf : ∀ x ∉ univ.image g, f x = 0 := by
    rintro ⟨d,e⟩ hn
    by_contra hne
    have h₁ := left_ne_zero_of_mul hne
    have h₂ := right_ne_zero_of_mul hne
    obtain ⟨hd,he₀,hdi,hej⟩ := coeff_support R P hp (left_ne_zero_of_mul h₁)
    have hd' : h (log d / log A.X) ≠ 0 := by
      rw [he]; exact fun e => right_ne_zero_of_mul h₁ (by simp [e])
    have he'' : h (log e / log A.X) ≠ 0 := by
      rw [he]; exact fun x => h₂ (by simp [x])
    obtain ⟨m,hm⟩ := ix_exists A hd (log_support hs hx hd') hdi
    obtain ⟨n,hn'⟩ := ix_exists B he₀ (log_support hs hx he'') hej
    exact hn (mem_image.mpr ⟨(m,n),mem_univ _,Prod.ext hm hn'⟩)
  change (∑' x, f x) = _
  rw [tsum_eq_sum hf, sum_image hg.injOn,Fintype.sum_prod_type,
    common R P a hS hi hj (smooth A h) (smooth B h)]
  simp only [Complex.ofReal_sum]
  refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  change PairEuler.crossCoeff P (analyticPair R P hp).ψ (ix A m) (ix B n) *
    (h (log (ix A m) / U) : ℂ) * (h (log (ix B n) / U) : ℂ) = _
  have hmn := tensor_eq R P hp a hS hi hj m n
  dsimp only at hmn
  rw [hmn]
  simp only [smooth,he,he',Complex.ofReal_mul]
  ring

end QuadraticTwists.Arithmetic.Sieve.CrossPad
