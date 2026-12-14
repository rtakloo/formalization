import QuadraticTwists.Scaled
import QuadraticTwists.DualFinal

/-! # A single Mellin estimate for both leading terms -/
noncomputable section
namespace QuadraticTwists.Scaled
open Arithmetic Arithmetic.MellinBounds Arithmetic.Sieve Poisson SaddleMellin
open SaddleSum Aggregate Real Finset

variable {Q : ℕ} {R X : ℝ}

/-- The cutoff supplies the support restriction for every value of
the second hyperbola variable. The weight is common to the two forms. -/
theorem transfer (J L : Instance) (hJL : K J = K L)
    (i : Period Q (Gauss.data J.D)) (j : Period Q (Gauss.data L.D))
    (hr : 1 ≤ R) (hz : (Q:ℝ)^2 * R ≤ K J) (hk : 1 < log (K J))
    (H : MellinBounds.Inputs) {β : ℕ → ℝ} (hb : ∀ r, |β r| ≤ 1)
    (hX : 0 ≤ X)
    (ht : ∀ (f h : ℕ → ℕ → ℂ) (γ : ℕ → ℕ → ℂ),
      (∀ a b, ‖f a b‖ ≤ 1) → (∀ c d, ‖h c d‖ ≤ 1) →
      (∀ u ∈ indices R, ∀ v ∈ indices (R/u), ‖γ u v‖ ≤ 8*π / ((u:ℝ)*√(v:ℝ))) →
      ‖∑ u ∈ indices R, ∑ v ∈ indices (R/u), γ u v * contract (K J) i j v f h‖ ≤ X) :
    |Hyperbola.pairSum R β (Hyperbola.entry J (main J L (K J) i j))| ≤
      SaddleMellin.constant * (1+log (log (K J)))^2 * X := by
  let S := (indices R).sigma (fun u => indices (R/u))
  have h₁ (A : Instance) : ell A ≤ K A - 1 := by
    have he : 1 ≤ ell A := by unfold ell; exact_mod_cast A.F.weight_pos
    linarith [twice_ell A]
  have hq (A : Instance) (e : Period Q (Gauss.data A.D)) : A.D.q ≤ Q := by
    exact (Nat.le_mul_of_pos_left _ e.pos).trans_eq e.exact_period.symm
  have hu (m : Σ _ : ℕ, ℕ) (h : m ∈ S) : 0 < m.1 :=
    (mem_Icc.mp (mem_sigma.mp h).1).1
  have hv (m : Σ _ : ℕ, ℕ) (h : m ∈ S) : ((Q^2*m.2:ℕ):ℝ) ≤ K J := by
    have hh : (1:ℝ) ≤ m.1 := by exact_mod_cast hu m h
    have hp := zero_lt_one.trans_le hh
    have hR := zero_lt_one.trans_le hr
    have hm := le_index (mem_sigma.mp h).2 (by positivity)
    rw [Nat.cast_mul,Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_left
      (hm.trans (div_le_self hR.le hh)) (sq_nonneg _)).trans hz
  unfold Hyperbola.pairSum Hyperbola.entry
  simp_rw [← dual_eq,← Complex.re_sum]
  rw [Finset.sum_sigma']
  refine (Complex.abs_re_le_norm _).trans (uniform_bound J L hk (h₁ J)
    ((h₁ L).trans_eq (by rw [hJL])) (hq J i) (hq L j) i j H S
    Sigma.fst Sigma.snd (fun m => dualCoeff β J.D.value (Hyperbola.phase J) m.1 m.2)
    hu hv hX ?_)
  intro f h γ hf hh hγ
  have hχ : ∀ u, ‖J.D.value u‖ ≤ 1 := fun u => J.D.χ.norm_le_one _
  have hω : ‖Hyperbola.phase J‖ = 1 := by simp [Hyperbola.phase]
  have hdual := ht f h (fun u v => γ ⟨u,v⟩) hf hh (fun u hu v hv =>
    (hγ ⟨u,v⟩ (mem_sigma.mpr ⟨hu,hv⟩)).trans (dual_norm hb hχ hω u v))
  rw [Finset.sum_sigma'] at hdual
  exact hdual

end QuadraticTwists.Scaled
