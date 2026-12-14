import QuadraticTwists.ClipPolynomial

/-! # Normalization of the clipped harmonic averages -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Transfer
open TraceError Sieve Real Filter Topology Finset

/-- A uniform approximation to the positive part only costs the
weighted absolute first moment, even for an unbounded sequence of tests. -/
theorem clip_deviation (F : Population) (N : ℕ) (hw : ∀ i, 0 < weight F i)
    (Y U : Fin F.d → ℝ) {δ : ℝ}
    (hu : ∀ i, |max (observable F N i) 0 - U i| ≤ δ) :
    |total F N * (tilted F N hw).avg Y - mean F (fun i => U i * Y i)| ≤
      δ * mean F (fun i => |Y i|) := by
  rw [Law.avg,mean,mean,mul_sum,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc,scaled,raw,mul_assoc,← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_pos (hw i)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (hu i) (abs_nonneg _)) (hw i).le).trans_eq (by ring)

/-- The index set P is fixed as k grows. The polynomial and its
coefficients may depend on the approximation tolerance. -/
theorem clip_limit_of_approx (J : ℕ → Instance) {N : ℕ} (hN : 0 < N)
    (T : Inputs (fun k => (J k).F)) (P : Finset ℕ)
    (ha : ∀ {δ : ℝ}, 0 < δ → ∃ (S : Finset ℕ) (c : ℕ → ℝ),
      (∀ s ∈ S, LocalIndex P s) ∧ ∀ (F : Population) (i : Fin F.d),
        |max (observable F N i) 0 - ∑ s ∈ S, c s * eigen F i s| ≤ δ)
    (Y : ∀ k, Fin (J k).F.d → ℝ)
    (hY : ∃ A : ℝ, ∀ᶠ k in atTop, mean (J k).F (fun i => |Y k i|) ≤ A)
    (hy : ∀ (S : Finset ℕ) (c : ℕ → ℝ), (∀ s ∈ S, LocalIndex P s) →
      Tendsto (fun k => mean (J k).F (fun i => (∑ s ∈ S, c s * eigen (J k).F i s) * Y k i))
        atTop (𝓝 0)) :
    Tendsto (fun k => (tilted (J k).F N (T.pos k)).avg (Y k)) atTop (𝓝 0) := by
  obtain ⟨A,hA⟩ := hY
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / 4 / (|A|+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδA : δ * A ≤ ε / 4 := by
    apply (mul_le_mul_of_nonneg_left
      ((le_abs_self A).trans (le_add_of_nonneg_right zero_le_one)) hδ.le).trans_eq
    exact div_mul_cancel₀ _ (by positivity)
  obtain ⟨S,c,hS,hc⟩ := ha hδ
  filter_upwards [hA,total_adequate T hN,
    Metric.tendsto_nhds.mp (hy S c hS) (ε/4) (by positivity)] with k hk ht hp
  simp only [Real.dist_eq,sub_zero] at hp ⊢
  have hb := (clip_deviation (J k).F N (T.pos k) (Y k) _
    (hc (J k).F)).trans ((mul_le_mul_of_nonneg_left hk hδ.le).trans hδA)
  have hm := (abs_sub_le _ _ (0:ℝ)).trans_lt (add_lt_add_of_le_of_lt hb
    (show |mean (J k).F (fun i => (∑ s ∈ S, c s * eigen (J k).F i s) * Y k i) - 0|
      < ε/4 by simpa using hp))
  have ht' : (1:ℝ)/2 < total (J k).F N := ht
  rw [sub_zero,abs_mul,abs_of_pos (show 0 < total (J k).F N by linarith)] at hm
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ total (J k).F N by linarith)
  nlinarith

/-- Vanishing against fixed local Hecke polynomials transfers to
the normalized positive part for each fixed positive truncation length. -/
theorem clip_limit (J : ℕ → Instance) {N : ℕ} (hN : 0 < N)
    (T : Inputs (fun k => (J k).F)) (H : SecondStart.Hecke) (D : Ramanujan)
    (Y : ∀ k, Fin (J k).F.d → ℝ)
    (hY : ∃ A : ℝ, ∀ᶠ k in atTop, mean (J k).F (fun i => |Y k i|) ≤ A)
    (hy : ∀ (S : Finset ℕ) (c : ℕ → ℝ), (∀ s ∈ S, LocalIndex (places N) s) →
      Tendsto (fun k => mean (J k).F (fun i => (∑ s ∈ S, c s * eigen (J k).F i s) * Y k i))
        atTop (𝓝 0)) :
    Tendsto (fun k => (tilted (J k).F N (T.pos k)).avg (Y k)) atTop (𝓝 0) :=
  clip_limit_of_approx J hN T (places N) (fun he => approximation H D N he) Y hY hy

end QuadraticTwists.Arithmetic.Transfer
