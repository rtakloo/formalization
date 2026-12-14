import QuadraticTwists.MixedProfile
import QuadraticTwists.MixedLocal
import QuadraticTwists.MixedEndpoint
import QuadraticTwists.MixedTransport

/-! # Exact mixed moment for a local Hecke test in §12

The two conductors are excluded from the common support. On this
support the product of the normalized characters supplies precisely
the local sign in the two-variable arithmetic sum.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Sieve
open TraceError HarmonicBox Squarefree Finset

theorem mixed_alpha_psi (R : Pair) (n : ℕ) :
    alpha R.D₁ n * alpha R.D₂ n = MixedDiagonal.ψ R n / (n:ℝ) := by
  change MixedTrace.constant R n n = _
  rw [MixedTrace.constant_eq,Nat.cast_mul,Real.sqrt_mul_self (Nat.cast_nonneg n)]
  rfl

theorem mixed_local_sign (R : Pair) (A : Box) (j : A.Place) :
    A.p j * (alpha R.D₁ j.val * alpha R.D₂ j.val) = MixedDiagonal.ψ R j.val := by
  have h : A.p j ≠ 0 := (zero_lt_one.trans (A.prime_gt j)).ne'
  rw [mixed_alpha_psi]
  exact mul_div_cancel₀ _ h

theorem mixed_square_support (A B : Box) (h : B.support = A.support) (j : A.Place) :
    alpha B.J.D j.val ^ 2 = 1 / A.p j := by
  have hm : j.val ∈ B.support := by rw [h]; exact j.property
  exact SharpDiagonal.alpha_support B ⟨j.val,hm⟩

theorem mixed_common_profile (R : Pair) (P : Finset ℕ) (a : ℝ)
    (h₁ : forbidden (Joint.first R) P = P) (h₂ : forbidden (Joint.second R) P = P) :
    let A := box (Joint.first R) P a
    crossRaw R A =
      ∑ m, ∑ n, cut A.p A.X m * cut A.p A.X n *
        ∏ j : A.Place, MixedSeries.entry (A.p j) (MixedDiagonal.ψ R j.val) (m j) (n j) := by
  intro A
  let B := box (Joint.second R) P a
  have h : B.support = A.support := mixed_support R P a h₁ h₂
  have hx : ∀ j : A.Place, alpha R.D₁ j.val ^ 2 = 1 / A.p j :=
    SharpDiagonal.alpha_support A
  have hy : ∀ j : A.Place, alpha R.D₂ j.val ^ 2 = 1 / A.p j :=
    mixed_square_support A B h
  rw [crossRaw,cross_profile A R.D₁ R.D₂ hx hy]
  simp_rw [mixed_local_sign R A]

theorem crossRaw_squareSum (R : Pair) (P : Finset ℕ) (a : ℝ)
    (h₁ : forbidden (Joint.first R) P = P) (h₂ : forbidden (Joint.second R) P = P) :
    let A := box (Joint.first R) P a
    crossRaw R A = MixedSeries.squareSum (MixedDiagonal.ψ R) (primes A.X \ P) A.X := by
  intro A
  have hs : A.support = primes A.X \ P := by
    change primes A.X \ forbidden (Joint.first R) P = primes A.X \ P
    rw [h₁]
  rw [← hs]
  exact mixed_common_profile R P a h₁ h₂

/-- Exact identity with the signed trace remainder retained. The two
finite expansions must use the same S and the same coefficients. -/
theorem mixed_identity (R : Pair) (P : Finset ℕ) (a : ℝ) (ha : 0 < a)
    (H : SecondStart.Hecke) (h₁ : forbidden (Joint.first R) P = P)
    (h₂ : forbidden (Joint.second R) P = P) {r : ℕ} (S : Finset ℕ) (γ : ℕ → ℝ) {L : ℝ}
    (hs : ∀ s ∈ S, LocalIndex P s ∧ (s:ℝ) ≤ L)
    (ht : ∀ i, eigen R.F i r * test (Joint.first R) P i * test (Joint.second R) P i =
      ∑ s ∈ S, γ s * eigen R.F i s)
    (hc : (∑ s ∈ S, γ s * crossCoeff R.D₁ R.D₂ s) =
      if r = 1 then ∏ p ∈ P, (1-alpha R.D₁ p*alpha R.D₂ p) else 0) :
    let A := box (Joint.first R) P a
    let B := box (Joint.second R) P a
    mean R.F (fun i => eigen R.F i r * (A.value i * B.value i)) =
      (4*Lproduct R*(if r = 1 then ∏ p ∈ P, (1-alpha R.D₁ p*alpha R.D₂ p) else 0)*
        MixedSeries.squareSum (MixedDiagonal.ψ R) (primes A.X \ P) A.X +
        mixedCorrection R P a S γ L)/(4*A.normalizer^2) := by
  intro A B
  refine (mixed_transport R P ha H h₁ h₂ r S γ hs ht).trans ?_
  rw [hc,crossRaw_squareSum R P a h₁ h₂]

/-- For fixed twists and a local test, choose the finite expansion once.
It applies at every permitted weight and every positive exponent a. -/
theorem mixed_fixed_identity (X Y : Twist) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    {r : ℕ} (hr : LocalIndex P r) (H : SecondStart.Hecke) :
    ∃ (S : Finset ℕ) (γ : ℕ → ℝ) (L : ℝ), 1 ≤ L ∧
      (∀ s ∈ S, LocalIndex P s ∧ (s:ℝ) ≤ L) ∧
      ∀ (R : Pair), R.D₁ = X → R.D₂ = Y →
        forbidden (Joint.first R) P = P → forbidden (Joint.second R) P = P →
        ∀ (a : ℝ), 0 < a →
          let A := box (Joint.first R) P a
          let B := box (Joint.second R) P a
          mean R.F (fun i => eigen R.F i r * (A.value i * B.value i)) =
            (4*Lproduct R*(if r = 1 then ∏ p ∈ P, (1-alpha R.D₁ p*alpha R.D₂ p) else 0)*
              MixedSeries.squareSum (MixedDiagonal.ψ R) (primes A.X \ P) A.X +
              mixedCorrection R P a S γ L)/(4*A.normalizer^2) := by
  obtain ⟨S,γ,hs,ht,hc⟩ := mixed_local_expansion X Y P hp hr H
  let L := 1 + ∑ s ∈ S, (s:ℝ)
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hS : ∀ s ∈ S, LocalIndex P s ∧ (s:ℝ) ≤ L := by
    intro s h
    exact ⟨hs s h,(Finset.single_le_sum (fun n _ => Nat.cast_nonneg n) h).trans
      (le_add_of_nonneg_left zero_le_one)⟩
  refine ⟨S,γ,L,hL,hS,?_⟩
  intro R hX hY h₁ h₂ a ha
  exact mixed_identity R P a ha H h₁ h₂ S γ hS (ht R hX hY) (by rw [hX,hY]; exact hc)

end QuadraticTwists.Arithmetic.Sieve
