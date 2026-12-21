import QuadraticTwists.ScaledFactors
import QuadraticTwists.AggregateDirect
import QuadraticTwists.Reduction
import Mathlib.Data.Real.Pi.Bounds

/-! # The bill of §8 against the scale of the summation

All logarithmic losses, the divisor bound and the separation cost are
absorbed into an arbitrary power of the weight. What is left of the
lattice bill is exactly `K^(1/6-1/2) = K^(-1/3)`.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.Reduction
open Finset Real Filter Aggregate MobiusBox Sieve TraceError Transform Hyperbola Poisson
open scoped Classical

/-- **Logarithmic losses are absorbed into any power of the weight.** -/
theorem logs_small {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) :
    ∀ᶠ k : ℝ in atTop,
      M * ((1+log (log k))^2 * (1+log k/log 2)^2 * √(log (2*k))) ≤ k^(ε/2) := by
  have hδ : (0:ℝ) < ε/18 := by positivity
  set δ := ε/18 with hδ'
  set N := M * ((1+1/δ)^2 * (1+2/δ)^2 * √(1+1/δ)) with hN
  have hNn : 0 ≤ N := by rw [hN]; positivity
  have hone : ∀ᶠ k : ℝ in atTop, N ≤ k^(ε/4) :=
    (tendsto_rpow_atTop (by positivity : 0 < ε/4)).eventually_ge_atTop N
  filter_upwards [hone, eventually_ge_atTop (Real.exp 1)] with k hkN hke
  have hk1 : (1:ℝ) ≤ k := le_trans (by linarith [Real.add_one_le_exp (1:ℝ)]) hke
  have hk0 : (0:ℝ) < k := by linarith
  have hlk : (1:ℝ) ≤ log k := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hke
  have hp : (1:ℝ) ≤ k^δ := Real.one_le_rpow hk1 hδ.le
  have hlg : log k ≤ (1/δ)*k^δ := by
    rw [one_div, inv_mul_eq_div]
    exact Real.log_le_rpow_div hk0.le hδ
  have hl2 : log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  have hl2' : (1:ℝ)/2 ≤ log 2 :=
    le_of_lt (lt_trans (by norm_num) Real.log_two_gt_d9)
  have h1 : 1 + log (log k) ≤ (1+1/δ)*k^δ := by
    have hll : log (log k) ≤ log k :=
      Real.log_le_log (by linarith) (Real.log_le_self hk0.le)
    nlinarith [hp, hlg]
  have h2 : 1 + log k/log 2 ≤ (1+2/δ)*k^δ := by
    have hd : log k/log 2 ≤ 2*log k := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [hlk]
    have key : (1+2/δ)*k^δ = k^δ + 2*((1/δ)*k^δ) := by ring
    rw [key]
    linarith [hd, hlg, hp]
  have hsq2 : √(k^δ) = k^(δ/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hk0.le]
    ring_nf
  have h3 : √(log (2*k)) ≤ √(1+1/δ)*k^(δ/2) := by
    have hlog2k : log (2*k) ≤ (1+1/δ)*k^δ := by
      rw [Real.log_mul (by norm_num) hk0.ne']
      nlinarith [hp, hlg]
    have hsq : √((1+1/δ)*k^δ) = √(1+1/δ)*k^(δ/2) := by
      rw [Real.sqrt_mul (by positivity), hsq2]
    rw [← hsq]
    exact Real.sqrt_le_sqrt hlog2k
  have h1n : (0:ℝ) ≤ 1 + log (log k) := by nlinarith [Real.log_nonneg hlk]
  have h2n : (0:ℝ) ≤ 1 + log k/log 2 := by positivity
  have e1 : (k^δ)^2 = k^(2*δ) := by
    rw [← Real.rpow_natCast (k^δ) 2, ← Real.rpow_mul hk0.le]
    ring_nf
  calc M * ((1+log (log k))^2 * (1+log k/log 2)^2 * √(log (2*k)))
      ≤ M * (((1+1/δ)*k^δ)^2 * ((1+2/δ)*k^δ)^2 * (√(1+1/δ)*k^(δ/2))) := by
        gcongr <;> positivity
    _ = N * ((k^δ)^2 * (k^δ)^2 * k^(δ/2)) := by rw [hN]; ring
    _ = N * (k^(2*δ) * k^(2*δ) * k^(δ/2)) := by rw [e1]
    _ = N * k^(ε/4) := by
        rw [← Real.rpow_add hk0, ← Real.rpow_add hk0]
        congr 2
        rw [hδ']; ring
    _ ≤ k^(ε/4) * k^(ε/4) := mul_le_mul_of_nonneg_right hkN (by positivity)
    _ = k^(ε/2) := by rw [← Real.rpow_add hk0]; ring_nf

/-- **The lattice bill of §8 against the scale of the summation.** The
weight enters only as `K^(1/6-1/2) = K^(-1/3)`. -/
theorem bill_small {ε C₀ D₀ B₀ k q R : ℝ} (hε : 0 < ε) (hC : 1 ≤ C₀) (hD : 0 < D₀)
    (hB : 0 < B₀) (hk : 2 ≤ k)
    (hlog : SaddleMellin.constant * (2*(8*π)*240*C₀*D₀^3*B₀) *
      ((1+log (log k))^2 * (1+log k/log 2)^2 * √(log (2*k))) ≤ k^(ε/2))
    (hq : 1 ≤ q) (hR : 1 ≤ R) (hqk : q^2 ≤ k) :
    SaddleMellin.constant * (1+log (log k))^2 *
      Scaled.bill k C₀ (D₀*k^(ε/7)) q R (B₀*q^(ε/7)) ≤
      k^ε * (k^(-(1/3:ℝ)) * q^(2/3:ℝ) * √R) * Z^2 := by
  have hk0 : (0:ℝ) < k := by linarith
  have hq0 : (0:ℝ) < q := by linarith
  have hR0 : (0:ℝ) < R := by linarith
  have hcp := SaddleMellin.constant_pos
  -- the three replacements
  have hq2 : q ≤ k^(1/2:ℝ) := by
    have h := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ q^2) hqk (by norm_num : (0:ℝ) ≤ 1/2)
    rwa [← Real.rpow_natCast q 2, ← Real.rpow_mul hq0.le, show (2:ℕ) * (1/2:ℝ) = 1 by norm_num,
      Real.rpow_one] at h
  have hqe : q^(ε/7) ≤ k^(ε/14) := by
    have h := Real.rpow_le_rpow hq0.le hq2 (by positivity : (0:ℝ) ≤ ε/7)
    rwa [← Real.rpow_mul hk0.le, show (1/2:ℝ)*(ε/7) = ε/14 by ring] at h
  have hbox : boxCount k ≤ (1+log k/log 2)^2 := dyadic_count hk
  have hfrac : k^(1/6:ℝ)/√(2*π*(k-1)) ≤ k^(-(1/3:ℝ)) := by
    have hpi := Real.pi_gt_three
    have hcmp : k ≤ 2*π*(k-1) := by nlinarith
    have hsk : k^(1/2:ℝ) ≤ √(2*π*(k-1)) := by
      rw [show k^(1/2:ℝ) = √k from (Real.sqrt_eq_rpow k).symm]
      exact Real.sqrt_le_sqrt hcmp
    have hpos : (0:ℝ) < k^(1/2:ℝ) := Real.rpow_pos_of_pos hk0 _
    refine (div_le_div_of_nonneg_left (by positivity) hpos hsk).trans_eq ?_
    rw [← Real.rpow_sub hk0, show (1:ℝ)/6 - 1/2 = -(1/3) by norm_num]
  -- expand the bill
  have hbill : Scaled.bill k C₀ (D₀*k^(ε/7)) q R (B₀*q^(ε/7))
      = (2*(8*π)*240*C₀) * ((D₀*k^(ε/7))^3 * (B₀*q^(ε/7)))
        * (boxCount k * √(log (2*k))) * (k^(1/6:ℝ)/√(2*π*(k-1)))
        * (q^(2/3:ℝ)*√R) * Z^2 := by
    unfold Scaled.bill price
    rw [Nat.cast_one, Real.sqrt_one]
    ring
  have hT : (D₀*k^(ε/7))^3 = D₀^3 * k^(3*(ε/7)) := by
    rw [mul_pow, ← Real.rpow_natCast (k^(ε/7)) 3, ← Real.rpow_mul hk0.le,
      show (ε/7)*((3:ℕ):ℝ) = 3*(ε/7) by push_cast; ring]
  have hexp : k^(3*(ε/7)) * k^(ε/14) = k^(ε/2) := by
    rw [← Real.rpow_add hk0]
    congr 1
    ring
  have hfin : k^(ε/2) * k^(ε/2) = k^ε := by
    rw [← Real.rpow_add hk0]
    congr 1
    ring
  have hcn : (0:ℝ) ≤ SaddleMellin.constant := hcp.le
  have hlog2 : (0:ℝ) < log 2 := Real.log_pos (by norm_num)
  have hlk0 : (0:ℝ) ≤ log k := Real.log_nonneg (by linarith)
  have hln : (0:ℝ) ≤ 1 + log k/log 2 := by positivity
  have hsq : (0:ℝ) ≤ (1+log (log k))^2 := sq_nonneg _
  have hprod : (0:ℝ) ≤ SaddleMellin.constant * (1+log (log k))^2 := mul_nonneg hcn hsq
  have hl2k : (0:ℝ) ≤ log (2*k) := Real.log_nonneg (by linarith)
  have hbcn : (0:ℝ) ≤ boxCount k := by unfold boxCount; positivity
  have hbc : (0:ℝ) ≤ boxCount k * √(log (2*k)) := mul_nonneg hbcn (Real.sqrt_nonneg _)
  rw [hbill, hT]
  calc SaddleMellin.constant * (1+log (log k))^2 *
        ((2*(8*π)*240*C₀) * (D₀^3*k^(3*(ε/7)) * (B₀*q^(ε/7)))
          * (boxCount k * √(log (2*k))) * (k^(1/6:ℝ)/√(2*π*(k-1)))
          * (q^(2/3:ℝ)*√R) * Z^2)
      ≤ SaddleMellin.constant * (1+log (log k))^2 *
        ((2*(8*π)*240*C₀) * (D₀^3*k^(3*(ε/7)) * (B₀*k^(ε/14)))
          * ((1+log k/log 2)^2 * √(log (2*k))) * (k^(-(1/3:ℝ)))
          * (q^(2/3:ℝ)*√R) * Z^2) := by
        gcongr <;> first | exact hqe | exact hbox | exact hfrac | exact hprod | exact hsq | exact hln | exact hbc | exact hbcn | positivity | linarith | nlinarith [hcn, hsq]
    _ = (SaddleMellin.constant * (2*(8*π)*240*C₀*D₀^3*B₀) *
          ((1+log (log k))^2 * (1+log k/log 2)^2 * √(log (2*k)))) *
        (k^(3*(ε/7)) * k^(ε/14)) * (k^(-(1/3:ℝ)) * (q^(2/3:ℝ)*√R) * Z^2) := by ring
    _ ≤ k^(ε/2) * k^(ε/2) * (k^(-(1/3:ℝ)) * (q^(2/3:ℝ)*√R) * Z^2) := by
        rw [hexp]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hlog (by positivity)) (by positivity)
    _ = k^ε * (k^(-(1/3:ℝ)) * q^(2/3:ℝ) * √R) * Z^2 := by rw [hfin]; ring

set_option maxHeartbeats 1600000 in
/-- **(2.1) with no separation premise.** The finite leading sum is
bounded by the lattice estimate of §§3 and 7, so the packet
decomposition of `Aggregate` is not needed. -/
theorem equation_2_1_free {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (E : SquareTrace.External) (hdiv : Cost.DivisorBound)
    (hs : ExpansionAt η) (Hm : MellinBounds.Inputs) :
    SquareConclusion η ε := by
  obtain ⟨C₀,hC₀,cf⟩ := Lattice.firstDerivative
  obtain ⟨D₀,hD₀,hdv⟩ := MobiusBox.divisor_estimate hdiv (show (0:ℝ) < ε/7 by positivity)
  obtain ⟨A,K₁,hA,ha⟩ := diagonal_estimate hη E
  obtain ⟨Bm,K₂,hBm,hb⟩ := remainder_estimate_of_expansion hη
    (show (0:ℝ) < ε/2 by positivity) hdiv hs
  set B₀ : ℝ := 4096 * 4^⌈(4:ℝ)^(ε/7)⁻¹⌉₊ with hB₀def
  have hB₀ : (0:ℝ) < B₀ := by rw [hB₀def]; positivity
  have hC0' : (0:ℝ) < C₀ := by linarith
  have hM : (0:ℝ) ≤ SaddleMellin.constant * (2*(8*π)*240*C₀*D₀^3*B₀) :=
    mul_nonneg SaddleMellin.constant_pos.le
      (mul_pos (mul_pos (mul_pos (show (0:ℝ) < 2*(8*π)*240 by positivity) hC0')
        (pow_pos hD₀ 3)) hB₀).le
  obtain ⟨K₃,hk₃⟩ := eventually_atTop.mp
    (logs_small (M := SaddleMellin.constant * (2*(8*π)*240*C₀*D₀^3*B₀)) hε hM)
  obtain ⟨K₄,hk₄⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.eventually (eventually_gt_atTop 1)))
  refine ⟨Aggregate.constant (max 1 (max A Bm)),
    max (max K₁ K₂) (max (max K₃ K₄) 6), Aggregate.constant_pos (le_max_left _ _), ?_⟩
  intro J hj R hr
  obtain ⟨⟨h₁,h₂⟩,⟨⟨h₃,h₄⟩,hk6⟩⟩ := (show (K₁ ≤ K J ∧ K₂ ≤ K J) ∧
    ((K₃ ≤ K J ∧ K₄ ≤ K J) ∧ 6 ≤ K J) by simpa only [max_le_iff] using hj)
  have hk2 : (2:ℝ) ≤ K J := by linarith
  set C := max 1 (max A Bm) with hCdef
  have hC : 1 ≤ C := le_max_left _ _
  have hAC : A ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hBC : Bm ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  have hk0 : (0:ℝ) < K J := by linarith
  have hq1 : (1:ℝ) ≤ (J.D.q:ℝ) := conductor_ge J.D
  have hqsq : (J.D.q:ℝ)^2 ≤ K J := by
    have h := hr.2.2.1
    have hR1 := hr.2.1
    have : (J.D.q:ℝ)^2 ≤ (J.D.q:ℝ)^2*R := le_mul_of_one_le_right (by positivity) hR1
    refine this.trans (h.trans ?_)
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (by linarith : 1-η ≤ 1)).trans_eq (Real.rpow_one _)
  have hpow : (0:ℝ) ≤ K J ^ (ε/2) := (Real.rpow_pos_of_pos hk0 _).le
  have hone : (1:ℝ) ≤ K J ^ (ε/2) := Real.one_le_rpow (by linarith) (by positivity)
  refine Aggregate.weighted_bound_of_leading (by linarith) hq1 hr.2.1 hC hε hr.2.2.2
    (fun β hβ => Hyperbola.split_dual J E (by linarith) hr.1
      (by linarith [hr.2.1]) β) ?_ ?_ ?_
  · intro r hri
    have hr' : (r:ℝ) ≤ K J ^ (1-η) :=
      (le_index hri (by linarith [hr.2.1])).trans
        ((le_mul_of_one_le_left (by linarith [hr.2.1]) (one_le_pow₀ hq1)).trans hr.2.2.1)
    refine (ha J h₁ r (mem_Icc.mp hri).1 hr').trans ?_
    gcongr
    exact le_trans hAC (le_mul_of_one_le_right (by linarith) hone)
  · intro u hu v hv
    refine (hb J h₂ hr.1 u v (mem_Icc.mp hu).1 (mem_Icc.mp hv).1
      (saddle_range hr hu hv)).trans ?_
    have : Bm * K J^(ε/2) ≤ C * K J^(ε/2) := mul_le_mul_of_nonneg_right hBC hpow
    gcongr
  · intro β hβ
    have hdual := Scaled.dual_estimate (C := C₀) (T := D₀*K J^(ε/7))
      (B := B₀*(J.D.q:ℝ)^(ε/7)) (β := β) (κ := fun u => J.D.value u)
      (ω := Hyperbola.phase J) J hη hr (hk₄ (K J) h₄) Hm
      (individual (datum J)) (individual (datum J)) hβ
      (fun n => J.D.χ.norm_le_one _) (by simp [Hyperbola.phase])
      hC₀ Lattice.differencing cf (by positivity)
      (fun n hn => hdv (K J) hk2 n hn) (by nlinarith)
      (Scaled.factors J.D (show (0:ℝ) < ε/7 by positivity)) (by positivity)
    have hsmall := bill_small (ε := ε) (C₀ := C₀) (D₀ := D₀) (B₀ := B₀)
      (k := K J) (q := (J.D.q:ℝ)) (R := R) hε hC₀ hD₀ hB₀ hk2
      (hk₃ (K J) h₃) hq1 hr.2.1 hqsq
    have hgoal : |Hyperbola.pairSum R β (Hyperbola.entry J (Hyperbola.model J))| ≤
        K J^ε * (K J^(-(1/3:ℝ)) * (J.D.q:ℝ)^(2/3:ℝ) * √R) * Z^2 := by
      refine le_trans ?_ (hdual.trans hsmall)
      exact le_of_eq rfl
    refine hgoal.trans ?_
    have hsc : K J^ε * (K J^(-(1/3:ℝ)) * (J.D.q:ℝ)^(2/3:ℝ) * √R) * Z^2
        = K J^ε * scale (K J) (J.D.q:ℝ) R * Z^2 := by unfold scale; ring
    rw [hsc]
    have hcc : K J^ε ≤ (C*K J^(ε/2))^2 := by
      have hsq : (K J^(ε/2))^2 = K J^ε := by
        rw [← Real.rpow_natCast (K J^(ε/2)) 2, ← Real.rpow_mul hk0.le]
        congr 1
        push_cast
        ring
      rw [mul_pow, hsq]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hk0.le ε) (one_le_pow₀ hC)
    have hsp : (0:ℝ) ≤ scale (K J) (J.D.q:ℝ) R * Z^2 :=
      mul_nonneg (scale_pos hk0 (by linarith) (by linarith [hr.2.1])).le (sq_nonneg _)
    calc K J^ε * scale (K J) (J.D.q:ℝ) R * Z^2
        = K J^ε * (scale (K J) (J.D.q:ℝ) R * Z^2) := by ring
      _ ≤ (C*K J^(ε/2))^2 * (scale (K J) (J.D.q:ℝ) R * Z^2) :=
          mul_le_mul_of_nonneg_right hcc hsp
      _ = (C*K J^(ε/2))^2 * scale (K J) (J.D.q:ℝ) R * Z^2 := by ring

end QuadraticTwists.Arithmetic.Reduction
