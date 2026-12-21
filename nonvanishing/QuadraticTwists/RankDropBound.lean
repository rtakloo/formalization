import QuadraticTwists.RankBoxWindow
import QuadraticTwists.RankDyadicTail

/-! # The discarded dual packets of §21.1

`DropBound` for the differentiated kernel.  Deleting every dyadic box
outside a finite window costs at most a fixed negative power of the
weight, with no restriction on how many boxes the window keeps.
-/
noncomputable section
namespace QuadraticTwists.DoublePoisson.Rank
open Arithmetic Poisson Filter MeasureTheory Finset Sieve Real
open Arithmetic.RankDyadicTail (Data dropped)
open Arithmetic.DyadicTail (Removed Guard)
open Arithmetic.Joint.LogTilt.RankProfile
variable {D E : Primitive} {Q : ℕ} (J : Instance) {u v : ℕ}

/-- The packets of the boxes outside a finite window. -/
def lost (J : Instance) (i : Period Q D) (k : Period Q E) (j l u v : ℕ)
    (W : ℕ → Finset (ℤ × ℤ)) (n : ℕ) :=
  (∑' b, ∑' z, packet Dyadic.partition J i k j l u v (n+1) b z) -
    ∑ b ∈ W n, ∑' z, packet Dyadic.partition J i k j l u v (n+1) b z

theorem lost_norm (hgs : DiffTrace.GaussianShift) (A : Formula)
    (i : Period Q D) (k : Period Q E) (hT : 2 < T J) (hK : 2 < Sieve.K J)
    (hell : 2 ≤ MellinBounds.ell J) (j l : ℕ) (hu : 0 < u) (hv : 0 < v)
    (W : ℕ → Finset (ℤ × ℤ)) (n : ℕ)
    (ho : Summable (original D E v (n+1) (RankKernel.F J j l u v (n+1))))
    (he : Summable (fun m : ℕ × ℕ =>
      dropped J j l u v (omitW W) n (m.1,m.2))) :
    ‖lost J i k j l u v W n‖ ≤
      (∑' m : ℕ × ℕ, dropped J j l u v (omitW W) n (m.1,m.2)) +
      ∫ p, dropped J j l u v (omitW W) n p := by
  rw [lost,packet_remainder Dyadic.partition J hgs A i k hT hK hell j l hu hv (W n) ho]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · let f := fun p => omitW W n p *
      RankKernel.F J j l u v (n+1) p
    have hf := orig_bound D E v (n+1) (Nat.succ_pos n) f
    have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hf he
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hf he)
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (p_bound i k v 0 0)).trans
      (norm_integral_le_integral_norm _)

theorem apply_bound (hgs : DiffTrace.GaussianShift) (A : Formula)
    (i : Period Q D) (k : Period Q E) (hT : 2 < T J) (hK : 2 < Sieve.K J)
    (hell : 2 ≤ MellinBounds.ell J) (j l : ℕ) (hu : 0 < u) (hv : 0 < v)
    (W : ℕ → Finset (ℤ × ℤ)) {C K : ℝ}
    (ha : ∀ n : ℕ, Summable (original D E v (n+1) (RankKernel.F J j l u v (n+1))))
    (hl : Summable (fun z : ℕ × ℕ × ℕ =>
      dropped J j l u v (omitW W) z.1 (z.2.1,z.2.2)))
    (hl' : (∑' n : ℕ, ∑' z : ℕ × ℕ,
      dropped J j l u v (omitW W) n (z.1,z.2)) ≤ C*K)
    (hz : Summable (fun n => ∫ p,
      dropped J j l u v (omitW W) n p))
    (hz' : (∑' n, ∫ p,
      dropped J j l u v (omitW W) n p) ≤ C*K) :
    Summable (lost J i k j l u v W) ∧
      (∑' n, ‖lost J i k j l u v W n‖) ≤ 2*C*K := by
  let g : ℕ × ℕ × ℕ → ℝ := fun z =>
    dropped J j l u v (omitW W) z.1 (z.2.1,z.2.2)
  let h := fun n => ∫ p, dropped J j l u v (omitW W) n p
  exact @total_bound (lost J i k j l u v W) (fun n => ∑' m, g (n,m)) h C K
    (fun n => lost_norm J hgs A i k hT hK hell j l hu hv W n
      (ha n) (row_summable g hl n))
    (Summable.prod (f := g) hl) hz hl' hz'

/-- **Uniform estimate after deletion of all boxes outside a window.**
The count of boxes is unrestricted; the window has only to satisfy the
support criterion of §§6-7. -/
theorem omitted (st : DiffTrace.StirlingRatio) (hgs : DiffTrace.GaussianShift)
    (A : Formula) (j l : ℕ) {ξ R : ℝ} (hξ : 0 < ξ) (hR : 0 < R) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ Sieve.K J → 2 < T J → 2 < Sieve.K J →
      2 ≤ MellinBounds.ell J → ((⌈(R+4)/(ξ/2)+2⌉₊:ℝ)+1) ≤ MellinBounds.ell J →
      ∀ u v : ℕ, 0 < u → 0 < v → (v:ℝ) ≤ Sieve.K J →
      ∀ Y : ℝ, Sieve.K J*(J.D.q:ℝ) ≤ Y → Y ≤ Sieve.K J^2 →
      ∀ (i : Period Q D) (k : Period Q E),
      (∀ n : ℕ, D.χ n = J.D.value n) → (∀ n : ℕ, E.χ n = J.D.value n) →
      ∀ W : ℕ → Finset (ℤ × ℤ), retained J v Y ξ W →
      Summable (lost J i k j l u v W) ∧
        (∑' n, ‖lost J i k j l u v W n‖) ≤ C * Sieve.K J^(-R) := by
  obtain ⟨C,K₀,hC,h⟩ := Arithmetic.RankDyadicTail.uniform st hgs j l (half_pos hξ) hR
  refine ⟨2*C,K₀,by positivity,?_⟩
  intro J hk hT hK hell hell' u v hu hv hv' Y h₁ h₂ i k hχ hψ W hs
  have hT1 : (1:ℝ) ≤ T J := by linarith
  have hy : 0 < Y := lt_of_lt_of_le (mul_pos (zero_lt_one.trans (weight_gt J))
    (Nat.cast_pos.mpr J.D.positive)) h₁
  have hd := h J hk hT hK hell hell' u v hu hv hv' Y h₁ h₂
    (omitW W) (guarded J hy hs)
    (fun n => remainder_measurable Dyadic.partition (W n))
  have ha (n : ℕ) : Summable (original D E v (n+1) (RankKernel.F J j l u v (n+1))) :=
    original_absolute hgs J hT1 hell D E j l hu v (n+1)
  exact apply_bound J hgs A i k hT hK hell j l hu hv W ha hd.1.1 hd.1.2 hd.2.1 hd.2.2

end QuadraticTwists.DoublePoisson.Rank
