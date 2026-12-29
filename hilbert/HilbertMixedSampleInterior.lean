import HilbertMixedSampleExterior
import HilbertMixedSampleRecurrence

/-! §23. Solve the inhomogeneous recurrence on the interior shells.
At each step retain the adjacent sample to handle the second shift. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
variable {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)
local notation "K" => fieldAt w
local notation "M" => ambientKirillov w L.D L.ψ L.P L.h L.H
local notation "R" => ambientRealization w L.D L.ψ L.P L.h L.H
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
set_option maxHeartbeats 900000

theorem mixed_sample_interior (σ : L.D.Ω) (u : K) {c : ℕ}
    (T : LevelTable w M R σ c) {ε : ℂ} (B : FrickeData w M R T ε)
    (hc : ∀ v, ∀ᵐ y ∂L.P.ν, ‖y‖ = 1 →
      ∃ i, L.P.W σ (T.table.embed v) y = T.table.kir v 0 i)
    (n : ℕ) (z : K) (hn : ‖z‖ * q^n = 1) :
    mixedSample w M R (σ:=σ) (mixedUnip w L σ u) (oldVector T.table 0) z =
      T.table.a n * unitAverage w L.ψ (-u) := by
  let f := mixedSample w M R (σ:=σ) (mixedUnip w L σ u) (oldVector T.table 0)
  let U := unitAverage w L.ψ (-u)
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  suffices h : f z = T.table.a n * U ∧ f (B.a*z) = T.table.a ((n:ℤ)-1) * U from h.1
  induction n generalizing z with
  | zero =>
    rw [pow_zero,mul_one] at hn
    have he (j : ℕ) (hj : 0 < j) : f (B.a^j*z) = 0 :=
      mixed_sample_exterior w L σ u T hc j hj _ (by rw [norm_mul,norm_pow,B.norm,hn,mul_one])
    have h1 := he 1 (by decide)
    rw [pow_one] at h1
    have h := mixed_sample_recurrence w L T B u z
    change f z - oldFirst T.table * f (B.a*z) + oldSecond T.table * f (B.a^2*z) =
      unitIndicator w z * U at h
    rw [h1,he 2 (by decide),unitIndicator,Set.indicator_of_mem
      (show z ∈ unitShell w from hn)] at h
    simp only [mul_zero,sub_zero,add_zero,one_mul] at h
    rw [Nat.cast_zero,T.table.zero,T.table.neg (0-1) (by decide),one_mul,zero_mul]
    exact ⟨h,h1⟩
  | succ n ih =>
    have hn' : ‖B.a*z‖ * q^n = 1 := by
      rw [norm_mul,B.norm,mul_comm q,mul_assoc,← pow_succ']
      exact hn
    obtain ⟨h1,h2⟩ := ih _ hn'
    rw [← mul_assoc,← pow_two] at h2
    have hz : z ∉ unitShell w := by
      intro hm
      rw [show ‖z‖ = 1 from hm,one_mul] at hn
      exact (one_lt_pow₀ hq (Nat.succ_ne_zero n)).ne hn.symm
    have h := mixed_sample_recurrence w L T B u z
    change f z - oldFirst T.table * f (B.a*z) + oldSecond T.table * f (B.a^2*z) =
      unitIndicator w z * U at h
    rw [h1,h2,unitIndicator,Set.indicator_of_not_mem hz,zero_mul] at h
    have ht := old_recurrence T.table ((n:ℤ)+1)
    rw [if_neg (by omega),add_sub_cancel_right,show (n:ℤ)+1-2 = n-1 by omega] at ht
    rw [Nat.cast_succ,add_sub_cancel_right]
    refine ⟨?_,h1⟩
    linear_combination h - U * ht

end QuadraticTwists.Hilbert.Hecke
