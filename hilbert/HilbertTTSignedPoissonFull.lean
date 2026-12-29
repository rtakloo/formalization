import HilbertTTSignedPoisson
import HilbertTTPoissonRemainder
import HilbertTTShiftMassAverage
import HilbertTTLatticeFrequency

/-! §27, lines 6403–6412 and 6434–6453. (eq:qpois) on every signed box with
no Poisson or torus hypothesis: the signed kernel is a packet of local axes,
so the full Poisson identity on the ideal applies to it. With Poisson order
six this gives the off-diagonal term of (eq:qcs) for the actual signed cutoff
and phase, `M ≤ HJ·X·(E P (1+log K)^{2d}/L + K⁻⁴)` for large `K`. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Real Finset Oscillation Phase MeasureTheory
open scoped Classical nonZeroDivisors ContDiff
set_option maxHeartbeats 1600000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "a₀" => arch IsTotallyReal.isReal
local notation "d" => Fintype.card (InfinitePlace F)
local notation "J₀" => FractionalIdeal (𝓞 F)⁰ F

theorem tt_signed_kernel_poisson (I : J₀ˣ) : ∃ c : ℝ, 0 < c ∧
    ∀ (act σ sg : V → Bool) (n : V → ℕ) (U W H J : V → ℝ) (Z : Finset F) (z h j : F)
      (b : ℕ) (K τ : ℝ),
    (∀ v, 0 < U v) → (∀ v, 0 < W v) → z ∈ ttStar Z h j →
    (∀ v, act v = true → ∀ x ∈ Z, ttCutoffSign (σ v) (a₀ x v) ∈ Set.Icc (U v) (2*U v)) →
    (∀ v, act v = true → H v ≤ W v/4) →
    (∀ v, |a₀ h v| ≤ H v) → (∀ v, |a₀ j v| ≤ J v) →
    1 ≤ K → d+1 ≤ b → K^τ * ttBandCap act n U W H J ≤ ∏ v, W v → 1 < c*K^(τ/2:ℝ) →
    HasSum (fun ξ : groupOf (FractionalIdeal.dual ℤ ℚ I.val) =>
      transform (ttSignedKernel act σ sg n W z h j) (a₀ ξ.val)/(idealCov I:ℂ))
      (∑' w : groupOf I.val, ttSignedKernel act σ sg n W z h j (a₀ w.val)) := by
  obtain ⟨c,hc,hp⟩ := tt_ideal_poisson_full I
  refine ⟨c,hc,?_⟩
  intro act σ sg n U W H J Z z h j b K τ hu hw hz hx hH hh hj hk hb cap small
  have hK : 0 < K := zero_lt_one.trans_le hk
  obtain ⟨_,hcap⟩ := tt_band_cap act n U W H J h j hu hw hh hj
  obtain ⟨a,ha⟩ := tt_signed_axes act σ sg n U W b hu hw hz hx
    (fun v hv => (hh v).trans (hH v hv))
  have hm := (hp a W (B := τ/(2*d)*b) hk (fun v => axisCost_nonneg _ _) hw
    (fun v => le_max_left _ _) hb
    ((mul_le_mul_of_nonneg_left hcap (rpow_nonneg hK.le τ)).trans cap) small
    le_rfl).1
  rw [ha] at hm
  exact hm

theorem tt_qpois_full (I : J₀ˣ) : ∃ c : ℝ, 0 < c ∧
    ∀ (act σ sg : V → Bool) (n : V → ℕ) (U W H J : V → ℝ) (Z Y R Q : Finset F)
      (b : ℕ) (K τ B : ℝ),
    (∀ v, 0 < U v) → (∀ v, 0 < W v) →
    (∀ v, act v = true → ∀ x ∈ Z, ttCutoffSign (σ v) (a₀ x v) ∈ Set.Icc (U v) (2*U v)) →
    (∀ v, act v = true → H v ≤ W v/4) →
    (∀ y, y ∈ Y ↔ y ∈ groupOf I.val ∧ ∀ v, |a₀ y v| ≤ 3*W v) →
    (∀ h ∈ R, ∀ v, |a₀ h v| ≤ H v) → (∀ j ∈ Q, ∀ v, |a₀ j v| ≤ J v) →
    1 ≤ K → d+1 ≤ b → K^τ * ttBandCap act n U W H J ≤ ∏ v, W v →
    1 < c*K^(τ/2:ℝ) → B ≤ τ/(2*d) * b →
    let P := (axisCost b (ttCutoffAxis true))^d/idealCov I
    0 ≤ P ∧ ∀ h ∈ R, ∀ j ∈ Q, ∀ z ∈ ttStar Z h j,
      ‖∑ w ∈ Y, ((fun w => ttOmega σ W (a₀ w)) w:ℂ) *
          ttOsc (ttDoublePhase (ttGlobalAngle act sg n) h j z w)‖ ≤
        (∏ v, W v)*(P*(∏ v, max 1 (ttActualEll (ttActive act)
          (fun v => 2*(n v:ℝ)) U W h j v))⁻¹+2*((4:ℝ)^d+1)*(P*K^(-B))) := by
  obtain ⟨c1,hc1,h1⟩ := tt_signed_kernel_poisson I
  obtain ⟨c2,hc2,h2⟩ := tt_qpois_signed I
  refine ⟨min c1 c2,lt_min hc1 hc2,?_⟩
  intro act σ sg n U W H J Z Y R Q b K τ B hu hw hx hH hY hR hQ hk hb cap small order
  have hpow : 0 < K^(τ/2:ℝ) := rpow_pos_of_pos (zero_lt_one.trans_le hk) _
  have s1 : 1 < c1*K^(τ/2:ℝ) :=
    small.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hpow.le)
  have s2 : 1 < c2*K^(τ/2:ℝ) :=
    small.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hpow.le)
  exact h2 act σ sg n U W H J Z Y R Q b K τ B hu hw hx hH hY hR hQ hk hb cap s2 order
    (fun h hh j hj z hz => h1 act σ sg n U W H J Z z h j b K τ hu hw hz hx hH
      (hR h hh) (hQ j hj) hk hb cap s1)

theorem tt_offdiagonal_full (I : J₀ˣ) : ∃ c c₂ : ℝ, 0 < c ∧ 0 < c₂ ∧
    ∀ (act σ sg : V → Bool) (n : V → ℕ) (U W H J : V → ℝ) (Z Y R Q : Finset F)
      (b : ℕ) (K τ X bZ a : ℝ),
    (∀ v, 0 < U v) → (∀ v, 0 < W v) → (∀ v, 0 < H v) → (∀ v, 0 < J v) →
    (∀ v, act v = true → ∀ x ∈ Z, ttCutoffSign (σ v) (a₀ x v) ∈ Set.Icc (U v) (2*U v)) →
    (∀ v, act v = true → H v ≤ W v/4) →
    (∀ y, y ∈ Y ↔ y ∈ groupOf I.val ∧ ∀ v, |a₀ y v| ≤ 3*W v) →
    (∀ x ∈ R, x ∈ groupOf I.val ∧ ∀ v, |a₀ x v| ≤ H v) →
    (∀ x ∈ Q, x ∈ groupOf I.val ∧ ∀ v, |a₀ x v| ≤ J v) →
    1 ≤ K → d+1 ≤ b → 6 ≤ τ/(2*d) * b →
    K^τ * ttBandCap act n U W H J ≤ ∏ v, W v → 1 < c*K^(τ/2:ℝ) →
    0 ≤ X → 0 ≤ bZ → (Z.card:ℝ)*(∏ v, W v) ≤ bZ*X →
    0 ≤ a → (∏ v, H v) ≤ K^a → (∏ v, J v) ≤ K^a →
    let P := (axisCost b (ttCutoffAxis true))^d/idealCov I
    let ε := 2*((4:ℝ)^d+1)*(P*K^(-(6:ℝ)))
    let E := bZ*c₂^2*4^d*(1+Real.logb 2 (max 1 c₂)+a/Real.log 2)^(2*d)
    E*(2*((4:ℝ)^d+1)*P)*(1+((2*d:ℕ):ℝ))^(2*d) ≤ K →
    (0 ≤ P ∧ 0 ≤ ε ∧ 0 ≤ E) ∧
    (∀ h ∈ R.erase 0, ∀ j ∈ Q.erase 0, ∀ z ∈ ttStar Z h j,
      ‖∑ w ∈ Y, ((fun w => ttOmega σ W (a₀ w)) w:ℂ) *
          ttOsc (ttDoublePhase (ttGlobalAngle act sg n) h j z w)‖ ≤
        (∏ v, W v)*(P*(∏ v, max 1 (ttActualEll (ttActive act)
          (fun v => 2*(n v:ℝ)) U W h j v))⁻¹+ε)) ∧
    E*(1+Real.log K)^(2*d)*ε ≤ (K^4)⁻¹ ∧
    (∑ h ∈ R.erase 0, ∑ j ∈ Q.erase 0, ttShiftMass Z Y (fun w => ttOmega σ W (a₀ w))
        (ttGlobalAngle act sg n) h j) ≤
      (∏ v, H v)*(∏ v, J v)*X *
        (E*P*(1+Real.log K)^(2*d)/ttBandCap act n U W H J+(K^4)⁻¹) := by
  obtain ⟨c,hc,hp⟩ := tt_qpois_full I
  obtain ⟨c₂,hc₂,hq⟩ := tt_shift_mass_poly I.val
  refine ⟨c,c₂,hc,hc₂,?_⟩
  intro act σ sg n U W H J Z Y R Q b K τ X bZ a hu hw hH hJ hx
    hHW hY hR hQ hk hb order cap small hX hbZ hZ ha hHK hJK
  intro P ε E hbig
  have hK : 0 < K := zero_lt_one.trans_le hk
  obtain ⟨hP,hpois⟩ := hp act σ sg n U W H J Z Y
    (R.erase 0) (Q.erase 0) b K τ 6 hu hw hx hHW hY
    (fun h hh => (hR h (mem_of_mem_erase hh)).2) (fun j hj => (hQ j (mem_of_mem_erase hj)).2)
    hk hb cap small order
  have hc' : 0 ≤ 2*((4:ℝ)^d+1)*P := by positivity
  have hε : 0 ≤ ε := by
    have := rpow_nonneg hK.le (-(6:ℝ))
    positivity
  have hpow : 0 ≤ (1+Real.logb 2 (max 1 c₂)+a/Real.log 2)^(2*d) := by
    rw [pow_mul]
    positivity
  have hE : 0 ≤ E := mul_nonneg (by positivity) hpow
  have hsmall : E*(1+Real.log K)^(2*d)*ε ≤ (K^4)⁻¹ :=
    le_of_eq_of_le (by simp only [ε]; ring) (tt_remainder_small (2*d) hk hE hc' hbig)
  exact ⟨⟨hP,hε,hE⟩,hpois,hsmall,hq (ttActive act) (fun v => 2*(n v:ℝ)) U W H J R Q Z Y
    (fun w => ttOmega σ W (a₀ w)) (ttGlobalAngle act sg n) bZ P ε X K a hu hw hH hJ hR hQ
    hP hε hX hZ hk ha hHK hJK hpois hsmall⟩

end QuadraticTwists.Hilbert.Hecke
