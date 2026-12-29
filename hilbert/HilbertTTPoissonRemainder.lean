import HilbertTTShiftMassPoisson
import HilbertTTBoxSaving

/-! §27, lines 6403–6409 and 6450–6453. Consequences of (eq:qpois) for the
off-diagonal term of (eq:qcs). With Poisson order `B = 6` the bound holds for
every pair of shifts in the boxes in the form `V (P ∏ (L_v')⁻¹ + ε)`,
`P = C/cov`, `ε = 2(4^d+1) P K^{-6}`, and for large `K` the remainder absorbs
any fixed constant and power of `1 + log K` into `K^{-4}`. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Real Finset Oscillation Phase
open scoped Classical nonZeroDivisors ContDiff
set_option maxHeartbeats 1600000

theorem tt_remainder_small {K E c : ℝ} (m : ℕ) (hk : 1 ≤ K) (hE : 0 ≤ E) (hc : 0 ≤ c)
    (hbig : E*c*(1+(m:ℝ))^m ≤ K) :
    E*(1+Real.log K)^m*(c*K^(-(6:ℝ))) ≤ (K^4)⁻¹ := by
  have hk0 := zero_lt_one.trans_le hk
  have hlog : (1+Real.log K)^m ≤ (1+(m:ℝ))^m*K := by
    simpa using tt_log_power hk zero_lt_one m
  have h6 : K^(-(6:ℝ)) = (K^6)⁻¹ := by
    rw [Real.rpow_neg hk0.le]
    congr 1
    exact_mod_cast Real.rpow_natCast K 6
  have h1 : E*(1+Real.log K)^m*c ≤ K^2 := by
    calc
      E*(1+Real.log K)^m*c ≤ E*((1+(m:ℝ))^m*K)*c :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hE) hc
      _ = (E*c*(1+(m:ℝ))^m)*K := by ring
      _ ≤ K*K := mul_le_mul_of_nonneg_right hbig hk0.le
      _ = K^2 := by ring
  have h2 : (K^4)⁻¹ = K^2*(K^6)⁻¹ := by
    rw [show K^6 = K^2*K^4 by ring,mul_inv,← mul_assoc,mul_inv_cancel₀ (by positivity),
      one_mul]
  rw [h6,h2,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "a₀" => arch IsTotallyReal.isReal
local notation "d" => Fintype.card (InfinitePlace F)
local notation "J₀" => FractionalIdeal (𝓞 F)⁰ F

theorem tt_qpois_offdiagonal (I : J₀ˣ) : ∃ c : ℝ, 0 < c ∧
    ∀ (act σ sg : V → Bool) (n : V → ℕ) (U W H J : V → ℝ) (Z Y R Q : Finset F)
      (b m : ℕ) (K τ E : ℝ),
    (∀ v, act v = true → σ v = true) → (∀ v, 0 < U v) → (∀ v, 0 < W v) →
    (∀ v, act v = true → ∀ x ∈ Z, a₀ x v ∈ Set.Icc (U v) (2*U v)) →
    (∀ v, act v = true → H v ≤ W v/4) →
    (∀ y, y ∈ Y ↔ y ∈ groupOf I.val ∧ ∀ v, |a₀ y v| ≤ 3*W v) →
    (∀ h ∈ R, ∀ v, |a₀ h v| ≤ H v) → (∀ j ∈ Q, ∀ v, |a₀ j v| ≤ J v) →
    1 ≤ K → d+1 ≤ b → 6 ≤ τ/(2*d) * b →
    K^τ * ttBandCap act n U W H J ≤ ∏ v, W v → 1 < c*K^(τ/2:ℝ) → 0 ≤ E →
    let P := (∏ v, axisCost b (ttCutoffAxis (σ v)))/idealCov I
    let ε := 2*((4:ℝ)^d+1)*(P*K^(-(6:ℝ)))
    E*(2*((4:ℝ)^d+1)*P)*(1+(m:ℝ))^m ≤ K →
    (∀ h ∈ R, ∀ j ∈ Q, ∀ z ∈ ttStar Z h j,
      HasSum (fun ξ : groupOf (FractionalIdeal.dual ℤ ℚ I.val) =>
        transform (ttPoissonKernel act σ sg n W z h j) (a₀ ξ.val)/(idealCov I:ℂ))
        (∑' w : groupOf I.val, ttPoissonKernel act σ sg n W z h j (a₀ w.val))) →
    (0 ≤ P ∧ 0 ≤ ε) ∧
    (∀ h ∈ R, ∀ j ∈ Q, ∀ z ∈ ttStar Z h j,
      ‖∑ w ∈ Y, ((fun w => ttOmega σ W (a₀ w)) w:ℂ) *
          ttOsc (ttDoublePhase (ttGlobalAngle act sg n) h j z w)‖ ≤
        (∏ v, W v)*(P*(∏ v, max 1 (ttActualEll (ttActive act)
          (fun v => 2*(n v:ℝ)) U W h j v))⁻¹+ε)) ∧
    E*(1+Real.log K)^m*ε ≤ (K^4)⁻¹ := by
  obtain ⟨c,hc,hp⟩ := tt_qpois I
  refine ⟨c,hc,?_⟩
  intro act σ sg n U W H J Z Y R Q b m K τ E hσ hu hw hx hH hY hR hQ hk hb order cap small hE
  intro P ε hbig hsum
  have hK : 0 < K := zero_lt_one.trans_le hk
  have hP : 0 ≤ P := div_nonneg (prod_nonneg fun v _ => axisCost_nonneg _ _) (idealCov_pos I).le
  have hc' : 0 ≤ 2*((4:ℝ)^d+1)*P := by positivity
  have hε : 0 ≤ ε := by
    have := rpow_nonneg hK.le (-(6:ℝ))
    positivity
  refine ⟨⟨hP,hε⟩,?_,?_⟩
  · intro h hh j hj z hz
    obtain ⟨_,hcap⟩ := tt_band_cap act n U W H J h j hu hw (hR h hh) (hQ j hj)
    have hm := hp act σ sg n U W Z Y z h j b K τ 6 hσ hu hw hz hx
      (fun v hv => (hR h hh v).trans (hH v hv)) hY hk hb
      ((mul_le_mul_of_nonneg_left hcap (rpow_nonneg hK.le τ)).trans cap) small order
      (hsum h hh j hj z hz)
    refine hm.trans_eq ?_
    simp only [P,ε,ttBand]
    ring
  · have h := tt_remainder_small m hk hE hc' hbig
    refine le_of_eq_of_le ?_ h
    simp only [ε]
    ring

end QuadraticTwists.Hilbert.Hecke
