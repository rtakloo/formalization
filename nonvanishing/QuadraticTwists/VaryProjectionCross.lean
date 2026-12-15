import QuadraticTwists.VaryProjectionEnergy

/-! Moving correlations of the sharp mollifiers and detectors. -/

noncomputable section
namespace QuadraticTwists.Arithmetic.Joint.VaryProjection
open Sieve Sieve.SmallProduct TraceError Projection Real Filter Topology Finset

variable [dl : DetectorLength]

theorem correlation (J : ℕ → Instance) (P : Finset ℕ) (Y : ℕ → Twist)
    {t : ℝ} (hu : Tendsto (fun k => scalar (J k) (J k).D (Y k)) atTop (𝓝 t))
    (hv : Tendsto (fun k => scalar (J k) (Y k) (Y k)) atTop (𝓝 c))
    (h : SmallEnergy J P) (s : ℕ) (hs : LocalIndex P s) :
    Tendsto (fun k => mean (J k).F (fun i => eigen (J k).F i s *
      (V (J k) P i * UAt (J k) (Y k) i))) atTop (𝓝 (if s=1 then t else 0)) := by
  let m := fun k => if s=1 then scalar (J k) (J k).D (Y k) else 0
  have hm : Tendsto m atTop (𝓝 (if s=1 then t else 0)) := by
    by_cases he : s=1
    · simpa only [m,if_pos he] using hu
    · simp only [m,if_neg he]
      exact tendsto_const_nhds
  have ht := ((h s hs).mul hv).sqrt
  rw [zero_mul,sqrt_zero] at ht
  have hdiff : Tendsto (fun k => mean (J k).F (fun i => eigen (J k).F i s *
      (V (J k) P i * UAt (J k) (Y k) i)) - m k) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (Eventually.of_forall fun k => ?_) ht
    rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (compare_square (J k) P (Y k) s)
  simpa only [sub_add_cancel,zero_add] using hdiff.add hm

variable (R : ℕ → Pair) (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (sw : SW) {A : ℝ} (hA : 0 < A)
    (hk : Tendsto (fun k => K (left R k)) atTop atTop)
    (hi : Tendsto (fun k => log ((R k).D₁.q:ℝ) / log (K (left R k))) atTop (𝓝 0))
    (hj : Tendsto (fun k => log ((R k).D₂.q:ℝ) / log (K (left R k))) atTop (𝓝 0))
    (hq : ∀ᶠ k in atTop, ((analyticPair (R k) P hp).ψ.conductor:ℝ) ≤ (log (K (left R k)))^A)
include sw hA hk hi hj hq


theorem detector_correlations (E : PrimeEstimates) (H : FirstMoment.External)
    (hh : SecondStart.Hecke) : DetectorCorrelations R P := by
  have hl := finite_to_energy (left R) P hp E H hh hk hi (fun k => (R k).admissible₁)
  have hr := finite_to_energy (right R) P hp E H hh hk hj (fun k => (R k).admissible₂)
  have hx := scalar_limit (left R) _ _ hk (by norm_num : (1:ℝ)^2=1)
    (self_windows (left R) E hk hi dl.pos)
  have hy := scalar_limit (right R) _ _ hk (by norm_num : (1:ℝ)^2=1)
    (self_windows (right R) E hk hj dl.pos)
  have hxy := scalar_limit (left R) _ _ hk (by norm_num : (0:ℝ)^2=0)
    (cross_windows R P hp sw hA hk hi hj hq dl.pos)
  rw [one_mul] at hx hy
  rw [zero_mul] at hxy
  have hyx : Tendsto (fun k => scalar (right R k) (R k).D₂ (R k).D₁) atTop (𝓝 0) :=
    hxy.congr fun k => by
      simp only [DetectorIndex.scalar_expansion]
      exact sum_congr rfl fun _ _ => mul_comm _ _
  exact ⟨correlation (left R) P (fun k => (R k).D₁) hx hx hl,
    correlation (left R) P (fun k => (R k).D₂) hxy hy hl,
    correlation (right R) P (fun k => (R k).D₁) hyx hx hr,
    correlation (right R) P (fun k => (R k).D₂) hy hy hr⟩

end QuadraticTwists.Arithmetic.Joint.VaryProjection
