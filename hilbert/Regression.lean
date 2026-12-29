import HilbertDiagonal
import HilbertProductIntegral

/-! Edge cases for the comparison law and real-place transforms. -/
open QuadraticTwists.Hilbert.Primes QuadraticTwists.Hilbert.Oscillation
open Finset MeasureTheory

-- Norms need not separate places. Both degree-one factors have mean zero,
-- but the variance of their normalized sum is 1/2 + 1/2.
example : ∃ (n : ℕ) (M : Model (Fin 2) n),
    M.p = (fun _ => 2) ∧
    M.μ.avg (fun i => M.T 0 i * M.T 1 i) = 0 ∧
    M.μ.avg (fun i => short M univ i ^ 2) = 1 := by
  obtain ⟨n,M,hp,_,_⟩ := quadrature_exists (fun _ : Fin 2 => (2:ℝ)) (fun _ => le_rfl) 2
  refine ⟨n,M,hp,covariance M (by decide),?_⟩
  rw [variance,hp]
  norm_num

-- No prime labels. The zeroth tensor coefficient is one.
example : ∃ (n : ℕ) (M : Model (Fin 0) n),
    M.μ.avg (fun i => short M univ i ^ 2) = 0 ∧
    M.μ.avg (fun _ => 1) = 1 := by
  obtain ⟨n,M,_,_,_⟩ := quadrature_exists (fun _ : Fin 0 => (2:ℝ)) (fun _ => le_rfl) 0
  exact ⟨n,M,by rw [variance]; simp,by simp [QuadraticTwists.Law.avg,M.μ.total]⟩

-- An inactive axis needs no division by its phase derivative. Instantiate
-- it with phase zero and any admissible differentiable amplitude tower.
example (C : ℝ) (b : ℕ) (F : ℕ → ℝ → ℂ)
    (hi : ∀ j ≤ b, Integrable (F j))
    (hd : ∀ j < b, ∀ x, HasDerivAt (F j) (F (j+1) x) x)
    (h0 : (∫ x, ‖F 0 x‖) ≤ C) (hb : (∫ x, ‖F b x‖) ≤ C) :
    ∃ a : Axis 1 C b, a.phase = (fun _ => 0) ∧ a.F = F ∧ ‖coeff a 0‖ ≤ C := by
  let a : Axis 1 C b := {
    phase := fun _ => 0
    cutoff := F 0
    derivPhase := fun _ => 0
    quotient := fun _ => 0
    dq := fun _ => 0
    F := F
    start := by simp [wave]
    hp := fun x => hasDerivAt_const x _
    hg := fun x => hasDerivAt_const x _
    hf := hi 0 (Nat.zero_le _)
    h₀ := integrable_zero _ _ _
    h₁ := integrable_zero _ _ _
    cancel := fun h => False.elim (lt_irrefl _ h)
    basic := h0
    gain := fun h => False.elim (lt_irrefl _ h)
    integrable := hi
    derivatives := hd
    last := by simpa using hb }
  exact ⟨a,rfl,rfl,by simpa using coeff_zero a le_rfl⟩
