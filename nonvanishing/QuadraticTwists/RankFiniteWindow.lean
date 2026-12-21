import QuadraticTwists.RankDropBound
import QuadraticTwists.FiniteWindow
import QuadraticTwists.RankTransform

/-! # The finite window of §21.1

`FiniteWindow` for the differentiated kernel.  The dyadic geometry — the
width of the window, the range of the moduli, the retained boxes and
their spacing — is the §§6-7 construction, which does not see the
weight; what is proved here is that replacing the full dual sum by that
window costs at most a fixed negative power of the weight.
-/
noncomputable section
namespace QuadraticTwists.DoublePoisson.Rank
open Arithmetic Sieve Poisson Real Finset Filter Dyadic
open Arithmetic.Joint.LogTilt.RankProfile

variable {D E : Primitive} {Q v : ℕ} {ξ : ℝ}

/-- The whole dual sum of one pair of divisors. -/
def full (J : Instance) (i : Period Q D) (k : Period Q E) (j l u v : ℕ) : ℂ :=
  ∑' n : ℕ, ∑' b, ∑' z, packet Dyadic.partition J i k j l u v (n+1) b z

/-- Its finite window. -/
def finiteSum (J : Instance) (i : Period Q D) (k : Period Q E) (j l u v : ℕ)
    (ξ : ℝ) :=
  ∑ n ∈ Window.moduli (Sieve.K J) Q v ξ, ∑ b ∈ Window.boxes J Q v ξ n, ∑' z,
    packet Dyadic.partition J i k j l u v (n+1) b z

theorem error_bound (J : Instance) (i : Period Q D) (k : Period Q E) (j l u : ℕ)
    (h : Window.Data (Sieve.K J) Q v ξ)
    (hs : Summable (lost J i k j l u v (Window.boxes J Q v ξ))) :
    ‖full J i k j l u v - finiteSum J i k j l u v ξ‖ ≤
      ∑' n, ‖lost J i k j l u v (Window.boxes J Q v ξ) n‖ := by
  let f := fun n => ∑ b ∈ Window.boxes J Q v ξ n, ∑' z,
    packet Dyadic.partition J i k j l u v (n+1) b z
  have hf : HasSum f (finiteSum J i k j l u v ξ) := by
    apply hasSum_sum_of_ne_finset_zero
    intro n hn
    simp [f,Window.outside h hn]
  have he : full J i k j l u v = (∑' n, lost J i k j l u v (Window.boxes J Q v ξ) n) +
      finiteSum J i k j l u v ξ := by
    apply (hs.hasSum.add hf).congr_fun _ |>.tsum_eq
    intro n
    dsimp only [lost,f]
    rw [sub_add_cancel]
  rw [he,add_sub_cancel_right]
  exact norm_tsum_le_tsum_norm hs.norm

theorem scale_limits (J : Instance) (i : Period Q D)
    (h : Window.Data (Sieve.K J) Q v ξ) (h₁ : D.q = J.D.q) :
    Sieve.K J * (J.D.q:ℝ) ≤ Sieve.K J * Q ∧ Sieve.K J * Q ≤ Sieve.K J ^ 2 := by
  have hk := zero_lt_one.trans (weight_gt J)
  have hi : D.q ≤ Q :=
    Nat.le_of_dvd (qpos i) ⟨i.copies,i.exact_period.trans (Nat.mul_comm _ _)⟩
  rw [← h₁,sq]
  exact ⟨mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) hk.le,
    mul_le_mul_of_nonneg_left h.q_le hk.le⟩

/-- **The finite window of §21.1.**  Constants precede all weight,
character, common period and insertion data. -/
theorem truncate (st : DiffTrace.StirlingRatio) (hgs : DiffTrace.GaussianShift)
    (A : Formula) (j l : ℕ) {R : ℝ}
    (hξ : 0 < ξ) (hsmall : ξ ≤ 1/20) (hR : 0 < R) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ Sieve.K J → 2 < T J → 2 < Sieve.K J →
      2 ≤ MellinBounds.ell J → ((⌈(R+4)/(ξ/2)+2⌉₊:ℝ)+1) ≤ MellinBounds.ell J →
      ∀ (Q : ℕ) (D E : Primitive) (i : Period Q D) (k : Period Q E),
      D.q = J.D.q → E.q = J.D.q →
      (∀ n : ℕ, D.χ n = J.D.value n) → (∀ n : ℕ, E.χ n = J.D.value n) →
      ∀ u v : ℕ, 0 < u → 0 < v → (Q:ℝ)^2*v ≤ Sieve.K J →
      ‖full J i k j l u v - finiteSum J i k j l u v ξ‖ ≤ C * Sieve.K J^(-R) := by
  obtain ⟨C,K₀,hC,h⟩ := Arithmetic.RankDyadicTail.uniform st hgs j l (half_pos hξ) hR
  refine ⟨2*C,max K₀ 6,by positivity,?_⟩
  intro J hk hT hK hell hell' Q D E i k h₁ h₂ hχ hψ u v hu hv hv'
  obtain ⟨hk,hk'⟩ := max_le_iff.mp hk
  have hT1 : (1:ℝ) ≤ T J := by linarith
  have hd : Window.Data (Sieve.K J) Q v ξ := ⟨(weight_gt J).le,by exact_mod_cast qpos i,
    by exact_mod_cast hv,hv',hsmall⟩
  obtain ⟨ht₁,ht₂⟩ := scale_limits J i hd h₁
  have hy := mul_pos (zero_lt_one.trans (weight_gt J)) (zero_lt_one.trans_le hd.period)
  have hb := h J hk hT hK hell hell' u v hu hv hd.v_le (Sieve.K J*Q) ht₁ ht₂
    (omitW (Window.boxes J Q v ξ)) (guarded J hy (Window.keep hd))
    (fun n => remainder_measurable Dyadic.partition (Window.boxes J Q v ξ n))
  have ha (n : ℕ) : Summable (original D E v (n+1) (RankKernel.F J j l u v (n+1))) :=
    original_absolute hgs J hT1 hell D E j l hu v (n+1)
  have ht' := apply_bound J hgs A i k hT hK hell j l hu hv (Window.boxes J Q v ξ)
    ha hb.1.1 hb.1.2 hb.2.1 hb.2.2
  exact (error_bound J i k j l u hd ht'.1).trans ht'.2

/-- The finite window of the differentiated waves. -/
def window (J : Instance) (j l u v : ℕ) (ξ : ℝ) : ℂ :=
  finiteSum J (individual (Transform.datum J)) (individual (Transform.datum J))
    j l u v ξ

theorem wave_truncate (st : DiffTrace.StirlingRatio) (hgs : DiffTrace.GaussianShift)
    (A : Formula) (j l : ℕ) {R : ℝ}
    (hξ : 0 < ξ) (hsmall : ξ ≤ 1/20) (hR : 0 < R) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ Sieve.K J → 2 < T J → 2 < Sieve.K J →
      2 ≤ MellinBounds.ell J → ((⌈(R+4)/(ξ/2)+2⌉₊:ℝ)+1) ≤ MellinBounds.ell J →
      ∀ u v : ℕ, 0 < u → 0 < v → (J.D.q:ℝ)^2*v ≤ Sieve.K J →
      ‖Arithmetic.RankTransform.waves Dyadic.partition J j l u v - window J j l u v ξ‖
        ≤ C * Sieve.K J^(-R) := by
  obtain ⟨C,K₀,hC,h⟩ := truncate st hgs A j l hξ hsmall hR
  refine ⟨C,K₀,hC,?_⟩
  intro J hk hT hK hell hell' u v hu hv hs
  unfold window Arithmetic.RankTransform.waves Arithmetic.RankTransform.term Arithmetic.RankTransform.wave
  have h' := h J hk hT hK hell hell' (Transform.datum J).q (Transform.datum J)
    (Transform.datum J) (individual (Transform.datum J))
    (individual (Transform.datum J)) rfl rfl (Gauss.nat_value J.D)
    (Gauss.nat_value J.D) u v hu hv hs
  unfold full at h'
  exact h'

/-- **The finite window of the differentiated oscillation.** -/
theorem wave_total (st : DiffTrace.StirlingRatio) (hgs : DiffTrace.GaussianShift)
    (A : Formula) (j l : ℕ) {R : ℝ}
    (hξ : 0 < ξ) (hsmall : ξ ≤ 1/20) (hR : 0 < R) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ Sieve.K J → 2 < T J → 2 < Sieve.K J →
      2 ≤ MellinBounds.ell J → ((⌈(R+1+4)/(ξ/2)+2⌉₊:ℝ)+1) ≤ MellinBounds.ell J →
      ∀ r : ℕ, (J.D.q:ℝ)^2*r ≤ Sieve.K J →
      ‖Arithmetic.RankTransform.oscillation Dyadic.partition J j l r -
        Window.exterior J (fun u v => window J j l u v ξ) r‖ ≤ C * Sieve.K J^(-R) := by
  obtain ⟨C,K₀,hC,h⟩ := wave_truncate st hgs A j l hξ hsmall (show 0 < R+1 by positivity)
  refine ⟨8*π*C,K₀,by positivity,?_⟩
  intro J hk hT hK hell hell' r hr
  exact Window.summed J J.D.positive hr hC
    (Arithmetic.RankTransform.waves Dyadic.partition J j l)
    (fun u v => window J j l u v ξ) (fun u v => h J hk hT hK hell hell' u v)

end QuadraticTwists.DoublePoisson.Rank
