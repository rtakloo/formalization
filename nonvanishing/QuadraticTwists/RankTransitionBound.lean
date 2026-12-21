import QuadraticTwists.RankFrequencyWindow
import QuadraticTwists.Transition

/-! # The transition and exterior modes of the differentiated kernel, §21.1

The radial integration by parts and the angular decay are generic in the
amplitude, so the differentiated window inherits them once its radial
test data is supplied.  Only the range of the boxes travels along, as in
`RankFrequencyWindow`.
-/
noncomputable section
namespace QuadraticTwists.Frequency.Rank
open Real MeasureTheory Set Arithmetic DoublePoisson
open Arithmetic.Sieve (K)
open Arithmetic.MellinBounds (ell)
open Arithmetic.Joint.LogTilt.RankProfile (T)
open DoublePoisson.Dyadic (scale scale_pos)
open scoped Classical

/-- The radial test data of the differentiated window. -/
theorem radial_amplitudes (st : DiffTrace.StirlingRatio) (hgs : DiffTrace.GaussianShift)
    (j l : ℕ) (A : ℝ) :
    ∃ (D₀ : ℕ → ℝ) (K₀ : ℝ), ∀ J : Instance, K₀ ≤ K J → 1 ≤ T J →
      T J = Real.log (K J * (J.D.q:ℝ)) → 2 ≤ ell J →
      ∀ u : ℕ, 0 < u → ∀ b : ℤ × ℤ, |Real.log ((u:ℝ) * scale b.1)| ≤ A * T J →
        |Real.log (scale b.2)| ≤ A * T J → RadialTest (window J j l u b) D₀ := by
  obtain ⟨Cut,hcut⟩ := Amplitude.cutoff_bounds
  obtain ⟨Cj,Kj,hCj,hj⟩ := DiffTrace.RankWeight.V_jets st hgs j
  obtain ⟨Cl,Kl,hCl,hl⟩ := DiffTrace.RankWeight.V_jets st hgs l
  have hcut0 : ∀ n, 0 ≤ Cut n := fun n => (abs_nonneg _).trans (hcut n 0)
  refine ⟨Amplitude.combine (Amplitude.combine Cut (fun n => Cj n * Real.exp (A + Real.log 2)))
      (Amplitude.combine Cut (fun n => Cl n * Real.exp (A + Real.log 2))),max Kj Kl,?_⟩
  intro J hk hT hTe hell u hu b hb1 hb2
  obtain ⟨ha,hb⟩ := max_le_iff.mp hk
  refine ⟨window_continuous J hT j l hu b,window_band J j l u b,
    fun n p => (Amp.product J j l u b radialDirection n p : ℂ),
    funext (Amp.product_zero J j l hu b radialDirection),?_,?_⟩
  · intro n p
    exact (Amp.product_diff J hT j l hu b radialDirection n p).ofReal_comp
  · intro n p
    rw [Complex.norm_real,Real.norm_eq_abs]
    refine Amplitude.multiplied ?_ ?_ n p
    · exact Amp.profile_coeff J hT j (mul_pos (Nat.cast_pos.mpr hu) (scale_pos b.1)) hb1
        (hj J ha hT hTe hell) hCj hcut hcut0 (X := Prod.fst)
        (d := radialDirection) (by rw [radialDirection]; norm_num)
    · exact Amp.profile_coeff J hT l (scale_pos b.2) hb2
        (hl J hb hT hTe hell) hCl hcut hcut0 (X := Prod.snd)
        (d := radialDirection) (by rw [radialDirection]; norm_num)

/-- The differentiated window has bounded total mass. -/
theorem l1 (st : DiffTrace.StirlingRatio) (hgs : DiffTrace.GaussianShift)
    (j l : ℕ) (A : ℝ) :
    ∃ (M K₀ : ℝ), 0 < M ∧ ∀ J : Instance, K₀ ≤ K J → 1 ≤ T J →
      T J = Real.log (K J * (J.D.q:ℝ)) → 2 ≤ ell J →
      ∀ u : ℕ, 0 < u → ∀ b : ℤ × ℤ, |Real.log ((u:ℝ) * scale b.1)| ≤ A * T J →
        |Real.log (scale b.2)| ≤ A * T J →
        (∫ p, ‖window J j l u b p‖) ≤ M := by
  obtain ⟨D,K₀,hD⟩ := amplitudes st hgs j l A
  let S := Transition.square.indicator (fun _ => |D 0|)
  have hi : Integrable S :=
    (integrable_indicator_iff Transition.compact.measurableSet).mpr
      (integrableOn_const.mpr (Or.inr Transition.compact.measure_lt_top))
  refine ⟨1+|∫ p, S p|,K₀,by positivity,?_⟩
  intro J hk hT hTe hell u hu b hb1 hb2
  obtain ⟨g,hg,_,h⟩ := (hD J hk hT hTe hell u hu b hb1 hb2).2 (1,0) (Or.inl rfl)
  have hW : Integrable (window J j l u b) :=
    (window_continuous J hT j l hu b).integrable_of_hasCompactSupport
      (window_compact J j l u b)
  refine (integral_mono hW.norm hi (fun p => ?_)).trans
    (by linarith [le_abs_self (∫ p, S p)])
  dsimp [S]
  by_cases hw : window J j l u b p = 0
  · rw [hw,norm_zero]
    exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
  rw [Set.indicator_of_mem (Transition.in_square (window_band J j l u b p hw)),← hg]
  exact (h 0 p).trans (le_abs_self _)

/-- **Uniform radial decay for the differentiated window.** -/
theorem radial_decay (I : RadialIBP) (st : DiffTrace.StirlingRatio)
    (hgs : DiffTrace.GaussianShift) (j l : ℕ) (A : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ (D K₀ : ℝ), 0 < D ∧ ∀ J : Instance, K₀ ≤ K J → 1 ≤ T J →
      T J = Real.log (K J * (J.D.q:ℝ)) → 2 ≤ ell J →
      ∀ u : ℕ, 0 < u → ∀ b : ℤ × ℤ, |Real.log ((u:ℝ) * scale b.1)| ≤ A * T J →
        |Real.log (scale b.2)| ≤ A * T J →
      ∀ C X Y t ν : ℝ, 0 < C → C ≤ 4*π*K J^(3/2:ℝ) → C^2 ≤ 4*X*Y →
        K J/16 ≤ |C*Real.cos t| →
      ‖oscillate (window J j l u b) (phase C X Y t ν)‖ ≤ D*K J^(-s) := by
  obtain ⟨D,K₁,hD⟩ := radial_amplitudes st hgs j l A
  obtain ⟨P,hP,h⟩ := I D (2*s) (by positivity)
  refine ⟨P*(4096*π)^(2*s),max 4 K₁,by positivity,?_⟩
  intro J hk hT hTe hell u hu b hb1 hb2 C X Y t ν hc hh hab ht
  obtain ⟨hk4,hk1⟩ := max_le_iff.mp hk
  have hj : 0 < K J := by linarith
  have hg : Continuous (phase C X Y t ν) := by unfold phase center; fun_prop
  have hz (p : ℝ × ℝ) (n : ℕ) : jets C X Y t ν radialDirection (n+1) p =
      jets C X Y t ν radialDirection 1 p := by
    simp [jets,terms,show center radialDirection = 1 by norm_num [center,radialDirection],
      show radialDirection.1 = 1 from rfl,show radialDirection.2 = 1 from rfl]
  refine (h _ (hD J hk1 hT hTe hell u hu b hb1 hb2) _
    (jet_phase C X Y t ν radialDirection) hg
    (K J^(1/2:ℝ)/(4096*π)) (by positivity)
    (fun p hp => ⟨radial_bound hj hc hh hab ht hp,
      fun n => (congrArg abs (hz p n)).le⟩)).trans_eq ?_
  rw [Real.div_rpow (by positivity) (by positivity),← Real.rpow_mul hj.le,
    show (1/2:ℝ)*-(2*s) = -s by ring, Real.rpow_neg (by positivity : 0 ≤ 4096*π),
    div_inv_eq_mul]
  ring

/-- **Rapid decay of the differentiated oscillatory integral up to the
degenerate phase.** -/
theorem decay (I : RadialIBP) (st : DiffTrace.StirlingRatio) (hgs : DiffTrace.GaussianShift)
    (j l : ℕ) (A : ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ (D K₀ : ℝ), 0 < D ∧ ∀ J : Instance, K₀ ≤ K J → 1 ≤ T J →
      T J = Real.log (K J * (J.D.q:ℝ)) → 2 ≤ ell J →
      ∀ u : ℕ, 0 < u → ∀ b : ℤ × ℤ, |Real.log ((u:ℝ) * scale b.1)| ≤ A * T J →
        |Real.log (scale b.2)| ≤ A * T J →
      ∀ C X Y : ℝ, 0 < C → C ≤ 4*π*K J^(3/2:ℝ) → C^2 ≤ 4*X*Y →
      ‖Frequency.integral (window J j l u b) C X Y (Petersson.order J)‖ ≤ D*K J^(-s) := by
  obtain ⟨R,K₂,hR,hr⟩ := radial_decay I st hgs j l A hs
  obtain ⟨S,hS,ha⟩ := angle_decay hs
  obtain ⟨M,K₁,hM,hm⟩ := l1 st hgs j l A
  refine ⟨2*π*R+M*S,max 4 (max K₁ K₂),by positivity,?_⟩
  intro J hk hT hTe hell u hu b hb1 hb2 C X Y hc hc' ht
  obtain ⟨hk4,hk'⟩ := max_le_iff.mp hk
  obtain ⟨hk1,hk2⟩ := max_le_iff.mp hk'
  have hj : 0 < K J := by linarith
  have hn := Petersson.order_eq J
  let κ := fun t => angleCut (C*Real.cos t/K J)
  have hκ : Continuous κ := angleCut_continuous.comp
    (by fun_prop : Continuous (fun t => C*Real.cos t/K J))
  rw [add_mul,mul_assoc (2*π),mul_assoc M]
  refine Transition.combine (window_continuous J hT j l hu b) (window_compact J j l u b)
    hκ (fun _ => angleCut_bounds _) (by positivity) (by positivity)
    (hm J hk1 hT hTe hell u hu b hb1 hb2) ?_ ?_
  · intro t h
    refine hr J hk2 hT hTe hell u hu b hb1 hb2 _ _ _ _ _ hc hc' ht ?_
    by_contra! hn'
    apply h
    apply angleCut_zero
    rw [abs_div,abs_of_pos hj,div_le_iff₀ hj]
    linarith
  · intro p hp
    exact ha (K J) C X Y _ p hk4 (by linarith) (by linarith) hc hc'
      (window_band J j l u b p hp)

end QuadraticTwists.Frequency.Rank