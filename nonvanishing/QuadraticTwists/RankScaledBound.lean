import QuadraticTwists.RankScaledTransfer
import QuadraticTwists.ScaledBound

/-! # The differentiated leading sums over the full hyperbola

The lattice estimate of §8 and the cost absorption of §6 are
independent of the weights, so the differentiated leading sum obeys the
same bound, with the two caps of the differentiated kernel.
-/
noncomputable section
namespace QuadraticTwists.Scaled.Rank
open Finset Real MobiusBox SaddleMellin Aggregate Lattice
open Poisson (Period Primitive)
open Arithmetic Arithmetic.Sieve Arithmetic.TraceError
open Arithmetic.Joint.LogTilt.RankProfile (T)
open DiffTrace (cap)

variable {C : ℝ}

/-- The tilt exceeds the logarithm of the weight, so the Mellin line of
§6 lies inside the strip of the differentiated kernel. -/
theorem tilt_ge (J : Instance) : log (K J) ≤ T J := by
  have hq : (1:ℝ) ≤ (J.D.q:ℝ) := by exact_mod_cast J.D.positive
  have hK : (0:ℝ) < K J := by linarith [weight_gt J]
  exact Real.log_le_log hK (le_mul_of_one_le_right hK.le hq)

/-- **The differentiated leading estimate.** -/
theorem main_bound (hs : DiffTrace.GaussianShift) (j l : ℕ) {A ε : ℝ} (hc : 1 ≤ C)
    (ha : 0 ≤ A) (he : 0 < ε) (vd : Differencing) (cf : FirstDerivative C)
    (h : Cost.DivisorBound) :
    ∃ W K₀ : ℝ, 0 ≤ W ∧ ∀ J : Instance, K₀ ≤ K J →
      ∀ {q : ℕ} (a b : Period q (Gauss.data J.D)),
      ∀ R : ℝ, 1 ≤ R → (q:ℝ)^(4/3:ℝ)*R ≤ K J^(2/3:ℝ) → (q:ℝ)^2*R ≤ K J →
      ∀ B : ℝ, 0 ≤ B → B ≤ A*K J^(ε/2) → Factors a b B →
      ∀ β : ℕ → ℝ, (∀ r, |β r| ≤ 1) →
      |Hyperbola.pairSum R β
          (RankHyperbola.entry J (StationWeight.Rank.rankMain J j l a b))| ≤
        W * K J ^ (-(1/3:ℝ)+ε) * (q:ℝ)^(2/3:ℝ) * √R := by
  obtain ⟨W,K₀,hW,h₀,hh⟩ := absorb hc ha he h
  have hcc : 0 ≤ cap j * cap l := mul_nonneg (DiffTrace.cap_nonneg j) (DiffTrace.cap_nonneg l)
  refine ⟨cap j * cap l * W, K₀, mul_nonneg hcc hW, ?_⟩
  intro J hK q a b R hr hsz hz B hB hb F β hβ
  obtain ⟨hl,T₀,ht,htau,hy⟩ := hh _ hK
  have hk := h₀.trans hK
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast SaddleSum.period_pos a
  have hq' := zero_lt_one.trans_le hq
  have hlog : 0 < log (K J) := zero_lt_one.trans hl
  have hT1 : 1 ≤ T J := by linarith [tilt_ge J]
  have hline : 1/T J ≤ 1/log (K J) := one_div_le_one_div_of_le hlog (tilt_ge J)
  refine (transfer hs J j l a b hr hz hl hT1 hline hβ
    (bill_nonneg hk hc ht hq' hB)
    (contract_bound hk hc hr hq hsz hz vd cf ht htau hB F)).trans ?_
  have hfin := hy q R B hq' (zero_lt_one.trans_le hr) hB hb
  calc cap j * cap l * (SaddleMellin.constant*(1+log (log (K J)))^2) * bill (K J) C T₀ q R B
      = cap j * cap l *
        (SaddleMellin.constant*(1+log (log (K J)))^2 * bill (K J) C T₀ q R B) := by ring
    _ ≤ cap j * cap l * (W * K J ^ (-(1/3:ℝ)+ε) * (q:ℝ)^(2/3:ℝ) * √R) :=
        mul_le_mul_of_nonneg_left hfin hcc
    _ = cap j * cap l * W * K J ^ (-(1/3:ℝ)+ε) * (q:ℝ)^(2/3:ℝ) * √R := by ring

end QuadraticTwists.Scaled.Rank
