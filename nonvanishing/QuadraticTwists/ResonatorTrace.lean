import QuadraticTwists.ResonatorSquare
import QuadraticTwists.ResonatorCount

/-! # Weighted and unweighted polynomial traces -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Large
open Real Finset Sieve Resonance TraceError
variable {S : Finset ℕ}

def loss (N : ℝ) (a : ↥S → ℝ) (t : ℝ) (d : ℕ) :=
  (∑ x : Mask S, |cut N a x|)^d * (N^d)^t

theorem first_trace (hp : ∀ p ∈ S, Nat.Prime p) (hh : SecondStart.Hecke)
    (P : Local ↥S) {N : ℝ} (hN : 0 < N) (a : ↥S → ℝ) (J : Instance)
    (h : ∀ p : ↥S, a p * alpha J.D p.val = P.u p)
    (hg : ∀ p, (a p)^2 = (P.g p)^2) (hl : ∀ p : ↥S, P.ℓ p = log p.val)
    {E t : ℝ} (hE : 0 ≤ E) (ht : 0 ≤ t) (hb : ∀ p : ↥S, 2 ≤ (p.val:ℝ)^t)
    (he : ∀ m : ℕ, 0 < m → (m:ℝ) ≤ N^2 → |firstError J m| ≤ E) :
    |mean J.F (fun i => central J i * resonator J.F N a i ^ 2) - 2*P.trunc 1 (log N)| ≤
      loss N a t 2 * E := by
  have hu := polynomial_trace hp hh J.F (fun i => weight J.F i * central J i)
    N a 2 2 (alpha J.D) ⟨alpha_one _,fun _ _ _ _ _ => SecondStart.alpha_mul _ _ _⟩
    hE ht hb (by
      intro m hm hm'
      simpa only [firstError,mean,firstMain,alpha,mul_div_assoc,mul_assoc,
        mul_comm (central J _) (eigen J.F _ m)] using he m hm hm')
  rw [first_square hp P hN _ J.D h hg hl] at hu
  simpa only [loss,mean,mul_assoc] using hu

theorem mixed_trace (hp : ∀ p ∈ S, Nat.Prime p) (hh : SecondStart.Hecke)
    (P : Local ↥S) {N : ℝ} (hN : 0 < N) (a : ↥S → ℝ) (R : Pair)
    (h : ∀ p : ↥S, a p * alpha R.D₁ p.val = P.u p)
    (h' : ∀ p : ↥S, a p * alpha R.D₂ p.val = P.u p)
    (hg : ∀ p, (a p)^2 = (P.g p)^2) (hl : ∀ p : ↥S, P.ℓ p = log p.val)
    {E t : ℝ} (hE : 0 ≤ E) (ht : 0 ≤ t) (hb : ∀ p : ↥S, 2 ≤ (p.val:ℝ)^t)
    (he : ∀ m : ℕ, 0 < m → (m:ℝ) ≤ N^2 → |mixedError R m| ≤ E) :
    |mean R.F (fun i => central (left R) i * central (Joint.second R) i *
        resonator R.F N a i ^ 2) - 4*Lproduct R*P.trunc 2 (log N)| ≤ loss N a t 2 * E := by
  have hu := polynomial_trace hp hh R.F
    (fun i => weight R.F i * ((R.X.central i).re * (R.Y.central i).re))
    N a 2 (4*Lproduct R) (crossCoeff R.D₁ R.D₂)
    ⟨crossCoeff_one _ _,fun _ _ _ _ hc => crossCoeff_coprime _ _ hc⟩ hE ht hb (by
      intro m hm hm'
      rw [show (∑ i, weight R.F i * ((R.X.central i).re * (R.Y.central i).re) *
        eigen R.F i m) = mean R.F (fun i => eigen R.F i m * (R.X.central i).re *
          (R.Y.central i).re) from sum_congr rfl fun i _ => by ring]
      rw [← mixedMain_eq]
      exact he m hm hm')
  rw [mixed_square hp P hN _ R.D₁ R.D₂ h h' hg hl] at hu
  simpa only [loss,mean,mul_assoc] using hu

theorem eighth_trace (hp : ∀ p ∈ S, Nat.Prime p) (hh : SecondStart.Hecke)
    (N : ℝ) (a : ↥S → ℝ) (J : Instance) (ha : ∀ p, |a p| ≤ 1)
    {E t : ℝ} (hE : 0 ≤ E) (ht : 0 ≤ t) (hb : ∀ p : ↥S, 2 ≤ (p.val:ℝ)^t)
    (he : ∀ m : ℕ, 0 < m → (m:ℝ) ≤ N^8 → |off J 1 m| ≤ E) :
    mean J.F (fun i => resonator J.F N a i ^ 8) ≤
      loss N a t 8 * E + exp (322 * ∑ p, (a p)^2) := by
  have hu := polynomial_trace hp hh J.F (weight J.F) N a 8 1 delta delta_mul hE ht hb (by
    intro m hm hm'
    simpa only [off,trace,eigen_one,one_mul,delta] using he m hm hm')
  rw [one_mul,← mul_assoc] at hu
  exact (sub_le_iff_le_add.mp (abs_le.mp hu).2).trans
    (add_le_add le_rfl (diagonal_eighth hp N a ha))

end QuadraticTwists.Arithmetic.Large
