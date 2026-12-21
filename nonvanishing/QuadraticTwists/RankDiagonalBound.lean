import QuadraticTwists.RankDiagonalPairs
import QuadraticTwists.RankUniform
import QuadraticTwists.RankStationaryPhase
import QuadraticTwists.RankSplitDual

/-! # The differentiated diagonal saves a power of the weight, §21.1

`RankDiagonalPairs.diagonal_pairs` evaluates the diagonal of the
differentiated trace, up to an error which is an arbitrary power of the
two quotients by the weight.  The coefficients of that error are the
weight coefficients of the residue polynomial; `RankUniform.jet_arch`
bounds their jets geometrically with an absolute constant, so the whole
error is bounded by a constant times a power of the weight.  Taking the
power large enough against the second range, the differentiated diagonal
of §21.1 saves one power of the weight, which is what §8 asks of it.
-/
noncomputable section
namespace QuadraticTwists.Arithmetic.RankDiagonalBound
open Real Finset Set MeasureTheory Sieve TraceError
open scoped Classical
open Arithmetic.RankDiagonalInner (wcoeff)
open Arithmetic.Joint.LogTilt.RankProfile

/-- **The weight coefficients of the diagonal are bounded**, with a
constant depending only on the order. -/
theorem wcoeff_sum (st : DiffTrace.StirlingRatio) (k : ℕ) :
    ∃ C K₀ : ℝ, 0 ≤ C ∧ ∀ J : Instance, K₀ ≤ K J →
      ∀ v : ℝ, |v| ≤ 1 → ∑ b ∈ range (k+1), |wcoeff J k b v| * (J.D.q:ℝ)^b
        ≤ C * (J.D.q:ℝ)^k := by
  obtain ⟨C₀,K₀,hC₀,h⟩ := RankUniform.jet_arch st
  refine ⟨((k:ℝ)+1)*(k+1)*(k.factorial:ℝ)*2^k*C₀,max K₀ 8,by positivity,?_⟩
  intro J hj v hv
  obtain ⟨hk₀,hk₈⟩ := max_le_iff.mp hj
  have hq1 : (1:ℝ) ≤ (J.D.q:ℝ) := conductor_ge J.D
  have hT : 2 < T J := StationaryPhase.Rank.tilt_large hk₈
  have hjet := h (K J) (J.D.q:ℝ) (T J) hk₀ (by linarith) (by linarith) rfl
  have he : ∀ i : ℕ, |DiffTrace.ec (-1:ℝ) i| = 1/(i.factorial:ℝ) := by
    intro i
    rw [DiffTrace.ec,abs_div,abs_pow,abs_neg,abs_one,one_pow,Nat.abs_cast]
  have hb : ∀ b ∈ range (k+1), |wcoeff J k b v| ≤ ((k:ℝ)+1)*(k.factorial:ℝ)*2^k*C₀ := by
    intro b _
    have hsum : |∑ i ∈ range (k-b+1), DiffTrace.jet (DiffTrace.arch (K J) (J.D.q:ℝ) (T J))
        (k-b-i) * DiffTrace.ec (-1:ℝ) i * v^i| ≤ ((k:ℝ)+1)*2^k*C₀ := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ i ∈ range (k-b+1),
          |DiffTrace.jet (DiffTrace.arch (K J) (J.D.q:ℝ) (T J)) (k-b-i) *
            DiffTrace.ec (-1:ℝ) i * v^i| ≤ C₀*2^k := by
        intro i _
        rw [abs_mul,abs_mul,he i]
        have h₁ := (hjet (k-b-i)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : k-b-i ≤ k)) hC₀)
        have h₂ : |v^i| ≤ 1 := by
          rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hv
        have h₃ : (1:ℝ)/(i.factorial:ℝ) ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast i.factorial_pos) (by positivity)
        have h₄ : (0:ℝ) ≤ C₀*2^k := by positivity
        refine le_trans (mul_le_mul (mul_le_mul h₁ h₃ (by positivity) h₄) h₂
          (abs_nonneg _) (by positivity)) (le_of_eq (by ring))
      refine (sum_le_sum hterm).trans ?_
      rw [sum_const,card_range,nsmul_eq_mul]
      have hc : ((k-b+1:ℕ):ℝ) ≤ (k:ℝ)+1 := by
        have : (k-b+1:ℕ) ≤ k+1 := by omega
        exact_mod_cast this
      exact le_trans (mul_le_mul_of_nonneg_right hc (by positivity)) (le_of_eq (by ring))
    have hec : |DiffTrace.ec (-1:ℝ) b| ≤ 1 := by
      rw [he b]
      exact div_le_one_of_le₀ (by exact_mod_cast b.factorial_pos) (by positivity)
    rw [wcoeff,abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (k.factorial:ℝ))]
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hsum (by positivity)) hec
      (abs_nonneg _) (by positivity)) (le_of_eq (by ring))
  refine le_trans (sum_le_sum (fun b hb' => mul_le_mul (hb b hb')
    (pow_le_pow_right₀ hq1 (Nat.lt_succ_iff.mp (mem_range.mp hb'))) (by positivity) (by positivity))) ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  ring_nf
  exact le_refl _

/-- A power of the weight beats any fixed power once the exponent is
large enough. -/
theorem tail_power {x η : ℝ} (hx : 1 ≤ x) {N m : ℕ} (hN : (m:ℝ)+1 ≤ η*N) :
    x^m * (x^(-η:ℝ))^N ≤ 1/x := by
  have hx0 : (0:ℝ) < x := by linarith
  rw [← Real.rpow_natCast x m, ← Real.rpow_natCast (x^(-η:ℝ)) N,
    ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0, one_div, ← Real.rpow_neg_one x]
  exact Real.rpow_le_rpow_of_exponent_le hx (by push_cast; nlinarith)

set_option maxHeartbeats 1600000 in
/-- **The differentiated diagonal saves a power of the weight.** -/
theorem diagonal_estimate {η : ℝ} (hη : 0 < η) (st : DiffTrace.StirlingRatio)
    (hps : DiffTrace.PolyShift) (Hz : RankZetaGrowth.ZetaGrowth)
    (hgs : DiffTrace.GaussianShift) (hem : Arithmetic.EulerZero.EulerMaclaurin)
    (j l : ℕ) (hjl : Even (j+l)) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → ∀ r : ℕ, 0 < r →
      (J.D.q:ℝ)^2*(r:ℝ) ≤ K J ^ (1-η) →
      |RankHyperbola.diagonal J j l r| ≤ C / K J := by
  classical
  set N : ℕ := max (l+2) (⌈((l:ℝ)+4)/η⌉₊ + 1) with hNdef
  obtain ⟨C₁,hC₁,hdp⟩ := RankDiagonalPairs.diagonal_pairs hps Hz hgs hem j l N
    (le_trans (by omega) (le_max_left _ _)) (lt_of_lt_of_le (by omega) (le_max_left _ _))
  obtain ⟨C₂,K₂,hC₂,hw⟩ := wcoeff_sum st l
  have hNη : ((l:ℝ)+3)+1 ≤ η*N := by
    have h₁ : ⌈((l:ℝ)+4)/η⌉₊ + 1 ≤ N := le_max_right _ _
    have h₂ : ((l:ℝ)+4)/η ≤ (⌈((l:ℝ)+4)/η⌉₊:ℝ) := Nat.le_ceil _
    have h₃ : ((⌈((l:ℝ)+4)/η⌉₊:ℝ)) ≤ (N:ℝ) := by
      have : (⌈((l:ℝ)+4)/η⌉₊:ℝ) + 1 ≤ (N:ℝ) := by exact_mod_cast h₁
      linarith
    have := (div_le_iff₀ hη).mp (h₂.trans h₃)
    linarith
  refine ⟨4*C₁*(C₂+1)+1,max (max K₂ 8) (4*((N+2:ℕ):ℝ)),by positivity,?_⟩
  intro J hj r hr hrange
  obtain ⟨⟨hk₂,hk₈⟩,hkN⟩ := (show (K₂ ≤ K J ∧ 8 ≤ K J) ∧ 4*((N+2:ℕ):ℝ) ≤ K J by
    simpa only [max_le_iff] using hj)
  set x := K J with hxdef
  have hx1 : (1:ℝ) ≤ x := by linarith
  have hx0 : (0:ℝ) < x := by linarith
  have hq1 : (1:ℝ) ≤ (J.D.q:ℝ) := conductor_ge J.D
  have hT : 2 < T J := StationaryPhase.Rank.tilt_large hk₈
  have hr1 : (1:ℝ) ≤ (r:ℝ) := by exact_mod_cast hr
  -- the second range confines the index and the conductor
  have hrx : (r:ℝ) ≤ x^(1-η) := le_trans
    (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hq1)) hrange
  have hqx : (J.D.q:ℝ) ≤ x^(1-η) := by
    refine le_trans (le_trans (le_self_pow₀ hq1 two_ne_zero)
      (le_mul_of_one_le_right (by positivity) hr1)) hrange
  have hxη : x^(1-η) ≤ x := by
    exact le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : 1-η ≤ 1))
      (le_of_eq (Real.rpow_one x))
  -- the tilt is at most a square of the weight
  have hTx : T J ≤ x^2 := by
    have h₁ : Real.log (x*(J.D.q:ℝ)) ≤ x*(J.D.q:ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h₂ : (J.D.q:ℝ) ≤ x := le_trans hqx hxη
    have : T J = Real.log (x*(J.D.q:ℝ)) := rfl
    nlinarith
  -- each factor of the error
  have hpow : ∀ y : ℝ, 0 ≤ y → y ≤ x^(1-η) → (y/x)^N ≤ (x^(-η:ℝ))^N := by
    intro y hy0 hy
    refine pow_le_pow_left₀ (by positivity) ?_ N
    rw [div_le_iff₀ hx0]
    calc y ≤ x^(1-η) := hy
      _ = x^(-η:ℝ)*x := by
          rw [show (1-η) = (-η)+1 by ring, Real.rpow_add hx0, Real.rpow_one]
  -- the two divisor sums are the same sum
  have hdiv : ∑ p ∈ r.divisorsAntidiagonal, ∑' i, RankDiagonalWeight.innerV J j l p.1 p.2 i
      = ∑ u ∈ r.divisors, ∑' i, RankDiagonalWeight.innerV J j l u (r/u) i :=
    Nat.sum_divisorsAntidiagonal (fun a b => ∑' i, RankDiagonalWeight.innerV J j l a b i)
  have hint : ∑ p ∈ r.divisorsAntidiagonal,
        ∫ y in Ioi (0:ℝ), RankKernel.G J j l (p.1:ℝ) (p.2:ℝ) y
      = ∑ u ∈ r.divisors, RankTraceDivisors.integral J j l u (r/u) :=
    Nat.sum_divisorsAntidiagonal
      (fun a b => ∫ y in Ioi (0:ℝ), RankKernel.G J j l (a:ℝ) (b:ℝ) y)
  -- the zero frequency of the dual sum is the integral the diagonal leaves
  have hzero : RankTraceDivisors.zero J j l r
      = 4 * alpha J.D r * cq J.D * ∑ p ∈ r.divisorsAntidiagonal,
          ∫ y in Ioi (0:ℝ), RankKernel.G J j l (p.1:ℝ) (p.2:ℝ) y := by
    rw [RankTraceDivisors.zero,hint,Even.neg_one_pow hjl]
    simp only [one_mul,← Finset.mul_sum]
    ring
  have hnum : 4 * alpha J.D r * (∑ u ∈ r.divisors,
        ∑' i, RankDiagonalWeight.innerV J j l u (r/u) i)
      + RankTraceDivisors.zero J j l r - mixedDiagonal J j l r
      = 4 * alpha J.D r * (∑ p ∈ r.divisorsAntidiagonal,
          ∑' i, RankDiagonalWeight.innerV J j l p.1 p.2 i)
        - (mixedDiagonal J j l r - 4 * alpha J.D r * cq J.D *
            ∑ p ∈ r.divisorsAntidiagonal,
              ∫ y in Ioi (0:ℝ), RankKernel.G J j l (p.1:ℝ) (p.2:ℝ) y) := by
    rw [hzero,hdiv]; ring
  -- so the diagonal is at most the error of the inner evaluation
  have habs : |RankHyperbola.diagonal J j l r| ≤
      4 * ∑ p ∈ r.divisorsAntidiagonal,
        (C₁ * (∑ b ∈ range (l+1), |wcoeff J l b (Real.log (p.2:ℝ)/T J)| * (J.D.q:ℝ)^b) *
          T J * ((p.1:ℝ)/x)^N + C₁ * ((p.2:ℝ)/p.1) * ((p.2:ℝ)/x)^N) := by
    rw [RankHyperbola.diagonal,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
    refine le_trans (div_le_self (abs_nonneg _) (Real.one_le_sqrt.mpr hr1)) ?_
    rw [hnum]
    exact hdp J r hr (by linarith) hkN
  refine le_trans habs ?_
  -- every factor of that error is a power of the weight
  set θ : ℝ := (x^(-η:ℝ))^N with hθdef
  have hθ0 : (0:ℝ) ≤ θ := by positivity
  have hterm : ∀ p ∈ r.divisorsAntidiagonal,
      C₁ * (∑ b ∈ range (l+1), |wcoeff J l b (Real.log (p.2:ℝ)/T J)| * (J.D.q:ℝ)^b) *
        T J * ((p.1:ℝ)/x)^N + C₁ * ((p.2:ℝ)/p.1) * ((p.2:ℝ)/x)^N
      ≤ C₁ * (C₂ * x^l) * x^2 * θ + C₁ * x * θ := by
    intro p hp
    obtain ⟨hmul,hr0⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    have h1 : 0 < p.1 := Nat.pos_of_ne_zero (fun h => hr0 (by rw [← hmul,h,zero_mul]))
    have h2 : 0 < p.2 := Nat.pos_of_ne_zero (fun h => hr0 (by rw [← hmul,h,mul_zero]))
    have h1' : (1:ℝ) ≤ (p.1:ℝ) := by exact_mod_cast h1
    have h2' : (1:ℝ) ≤ (p.2:ℝ) := by exact_mod_cast h2
    have hp1 : (p.1:ℝ) ≤ (r:ℝ) := by
      exact_mod_cast Nat.le_of_dvd hr ⟨p.2,hmul.symm⟩
    have hp2 : (p.2:ℝ) ≤ (r:ℝ) := by
      exact_mod_cast Nat.le_of_dvd hr ⟨p.1,by rw [← hmul]; ring⟩
    -- the logarithm of a divisor is at most the tilt
    have hlog : |Real.log (p.2:ℝ)/T J| ≤ 1 := by
      have hl0 : 0 ≤ Real.log (p.2:ℝ) := Real.log_nonneg h2'
      have hlT : Real.log (p.2:ℝ) ≤ T J := by
        have : (p.2:ℝ) ≤ x*(J.D.q:ℝ) :=
          le_trans (le_trans hp2 (le_trans hrx hxη))
            (le_mul_of_one_le_right (by linarith) hq1)
        exact le_trans (Real.log_le_log (by linarith) this) (le_of_eq rfl)
      rw [abs_of_nonneg (by positivity)]
      exact (div_le_one (by linarith)).mpr hlT
    have hW := hw J hk₂ _ hlog
    have hql : (J.D.q:ℝ)^l ≤ x^l :=
      pow_le_pow_left₀ (by linarith) (le_trans hqx hxη) l
    have hA : ((p.1:ℝ)/x)^N ≤ θ := hpow _ (by positivity) (le_trans hp1 hrx)
    have hB : ((p.2:ℝ)/x)^N ≤ θ := hpow _ (by positivity) (le_trans hp2 hrx)
    have hratio : (p.2:ℝ)/p.1 ≤ x := by
      rw [div_le_iff₀ (by linarith)]
      exact le_trans (le_trans hp2 (le_trans hrx hxη))
        (le_mul_of_one_le_right (by linarith) h1')
    have hT0 : 0 ≤ T J := by linarith
    have hWnn : 0 ≤ ∑ b ∈ range (l+1), |wcoeff J l b (Real.log (p.2:ℝ)/T J)| * (J.D.q:ℝ)^b :=
      Finset.sum_nonneg fun b _ => by positivity
    have hx2 : (0:ℝ) ≤ x^2 := by positivity
    gcongr
    all_goals first
      | exact le_trans hW (mul_le_mul_of_nonneg_left hql hC₂)
      | exact hTx
      | assumption
      | positivity
      | linarith
  calc 4 * ∑ p ∈ r.divisorsAntidiagonal,
        (C₁ * (∑ b ∈ range (l+1), |wcoeff J l b (Real.log (p.2:ℝ)/T J)| * (J.D.q:ℝ)^b) *
          T J * ((p.1:ℝ)/x)^N + C₁ * ((p.2:ℝ)/p.1) * ((p.2:ℝ)/x)^N)
      ≤ 4 * ∑ _p ∈ r.divisorsAntidiagonal, (C₁ * (C₂ * x^l) * x^2 * θ + C₁ * x * θ) := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by norm_num)
    _ = 4 * ((r.divisorsAntidiagonal.card:ℝ) * (C₁ * (C₂ * x^l) * x^2 * θ + C₁ * x * θ)) := by
        rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ 4 * (x * (C₁ * (C₂ * x^l) * x^2 * θ + C₁ * x * θ)) := by
        have hcard : (r.divisorsAntidiagonal.card:ℝ) = (r.divisors.card:ℝ) := by
          have h := Nat.sum_divisorsAntidiagonal (n := r) (fun _ _ => (1:ℝ))
          simpa using h
        have hcr : (r.divisors.card:ℝ) ≤ (r:ℝ) := by
          exact_mod_cast Nat.card_divisors_le_self r
        have : (r.divisorsAntidiagonal.card:ℝ) ≤ x := by
          rw [hcard]; exact le_trans hcr (le_trans hrx hxη)
        have hpos : (0:ℝ) ≤ C₁ * (C₂ * x^l) * x^2 * θ + C₁ * x * θ := by positivity
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hpos) (by norm_num)
    _ ≤ 4*C₁*(C₂+1) * (x^(l+3) * θ) := by
        have h₁ : x^2 ≤ x^(l+3) := pow_le_pow_right₀ hx1 (by omega)
        have h₂ : x * (x^l * x^2) = x^(l+3) := by ring
        nlinarith [mul_nonneg hC₁ hθ0, mul_nonneg hC₂ hθ0, pow_nonneg hx0.le l,
          pow_nonneg hx0.le (l+3), mul_nonneg (mul_nonneg hC₁ hC₂) hθ0]
    _ ≤ 4*C₁*(C₂+1) * (1/x) := by
        have := tail_power (x := x) (η := η) hx1 (N := N) (m := l+3) (by push_cast; linarith)
        exact mul_le_mul_of_nonneg_left this (by positivity)
    _ ≤ (4*C₁*(C₂+1)+1)/x := by
        rw [mul_one_div]
        gcongr <;> linarith

end QuadraticTwists.Arithmetic.RankDiagonalBound
