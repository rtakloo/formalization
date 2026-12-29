import HilbertTTActualPoisson

/-! §27, lines 6335–6344 and 6375–6409. Insert (eq:qpois) into the shifted
masses of (eq:qcs). The bandwidth cap is checked once for the manuscript's
`L`, built from the shift caps `H_v`, `J_v`; it then holds for every pair of
shifts in the boxes. Summing over `z` in the four-corner intersection and
over the shifts leaves the average of `∏ (L_v')⁻¹` and the `K^{-B}` term. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Real Finset Oscillation Phase
open scoped Classical nonZeroDivisors ContDiff
set_option maxHeartbeats 1600000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "a₀" => arch IsTotallyReal.isReal
local notation "d" => Fintype.card (InfinitePlace F)
local notation "J₀" => FractionalIdeal (𝓞 F)⁰ F

def ttBandCap (act : V → Bool) (n : V → ℕ) (U W H J : V → ℝ) : ℝ :=
  ∏ v ∈ ttActive act, max 1 (2*(n v:ℝ)*√(min (U v) (W v)/max (U v) (W v))*(H v*J v)/
    (min (U v) (W v)*U v))

theorem tt_band_cap (act : V → Bool) (n : V → ℕ) (U W H J : V → ℝ) (h j : F)
    (hu : ∀ v, 0 < U v) (hw : ∀ v, 0 < W v)
    (hh : ∀ v, |a₀ h v| ≤ H v) (hj : ∀ v, |a₀ j v| ≤ J v) :
    (∀ v, 1 ≤ ttBand act n U W h j v) ∧
    (∏ v, ttBand act n U W h j v) ≤ ttBandCap act n U W H J :=
  ⟨fun _ => le_max_left _ _,
    tt_actual_product (ttActive act) (fun v => 2*(n v:ℝ)) U W H J h j
      (fun _ => by positivity) hu hw hh hj⟩

theorem tt_shift_mass_qpois (I : J₀ˣ) : ∃ c : ℝ, 0 < c ∧
    ∀ (act σ sg : V → Bool) (n : V → ℕ) (U W H J : V → ℝ) (Z Y R Q : Finset F)
      (b : ℕ) (K τ B : ℝ),
    (∀ v, act v = true → σ v = true) → (∀ v, 0 < U v) → (∀ v, 0 < W v) →
    (∀ v, act v = true → ∀ x ∈ Z, a₀ x v ∈ Set.Icc (U v) (2*U v)) →
    (∀ v, act v = true → H v ≤ W v/4) →
    (∀ y, y ∈ Y ↔ y ∈ groupOf I.val ∧ ∀ v, |a₀ y v| ≤ 3*W v) →
    (∀ h ∈ R, ∀ v, |a₀ h v| ≤ H v) → (∀ j ∈ Q, ∀ v, |a₀ j v| ≤ J v) →
    1 ≤ K → d+1 ≤ b → K^τ * ttBandCap act n U W H J ≤ ∏ v, W v →
    1 < c*K^(τ/2:ℝ) → B ≤ τ/(2*d) * b →
    (∀ h ∈ R, ∀ j ∈ Q, ∀ z ∈ ttStar Z h j,
      HasSum (fun ξ : groupOf (FractionalIdeal.dual ℤ ℚ I.val) =>
        transform (ttPoissonKernel act σ sg n W z h j) (a₀ ξ.val)/(idealCov I:ℂ))
        (∑' w : groupOf I.val, ttPoissonKernel act σ sg n W z h j (a₀ w.val))) →
    let R₀ := (∏ v, W v)/idealCov I
    let C := ∏ v, axisCost b (ttCutoffAxis (σ v))
    (∑ h ∈ R, ∑ j ∈ Q, ttShiftMass Z Y (fun w => ttOmega σ W (a₀ w))
        (ttGlobalAngle act sg n) h j) ≤
      Z.card * (R₀*C) * ((∑ h ∈ R, ∑ j ∈ Q, (∏ v, ttBand act n U W h j v)⁻¹) +
        R.card*Q.card*(2*((4:ℝ)^d+1)*K^(-B))) := by
  obtain ⟨c,hc,hp⟩ := tt_qpois I
  refine ⟨c,hc,?_⟩
  intro act σ sg n U W H J Z Y R Q b K τ B hσ hu hw hx hH hY hR hQ hk hb cap small order hsum
  intro R₀ C
  have hK : 0 < K := zero_lt_one.trans_le hk
  have hR₀ : 0 ≤ R₀ := div_nonneg (prod_nonneg fun v _ => (hw v).le) (idealCov_pos I).le
  have hC : 0 ≤ C := prod_nonneg fun v _ => axisCost_nonneg _ _
  have hE : 0 ≤ 2*((4:ℝ)^d+1)*K^(-B) := by
    have := rpow_nonneg hK.le (-B)
    positivity
  have key : ∀ h ∈ R, ∀ j ∈ Q, ttShiftMass Z Y (fun w => ttOmega σ W (a₀ w))
      (ttGlobalAngle act sg n) h j ≤
      Z.card * (R₀*C) * ((∏ v, ttBand act n U W h j v)⁻¹ + 2*((4:ℝ)^d+1)*K^(-B)) := by
    intro h hh j hj
    obtain ⟨hl,hcap⟩ := tt_band_cap act n U W H J h j hu hw (hR h hh) (hQ j hj)
    have hP : 0 < ∏ v, ttBand act n U W h j v :=
      prod_pos fun v _ => zero_lt_one.trans_le (hl v)
    have hb0 : 0 ≤ R₀*C * ((∏ v, ttBand act n U W h j v)⁻¹ + 2*((4:ℝ)^d+1)*K^(-B)) :=
      mul_nonneg (mul_nonneg hR₀ hC) (add_nonneg (inv_nonneg.mpr hP.le) hE)
    have each : ∀ z ∈ ttStar Z h j,
        ‖∑ w ∈ Y, ((fun w => ttOmega σ W (a₀ w)) w:ℂ) *
          ttOsc (ttDoublePhase (ttGlobalAngle act sg n) h j z w)‖ ≤
        R₀*C * ((∏ v, ttBand act n U W h j v)⁻¹ + 2*((4:ℝ)^d+1)*K^(-B)) := by
      intro z hz
      have hm := hp act σ sg n U W Z Y z h j b K τ B hσ hu hw hz hx
        (fun v hv => (hR h hh v).trans (hH v hv)) hY hk hb
        ((mul_le_mul_of_nonneg_left hcap (rpow_nonneg hK.le τ)).trans cap) small order
        (hsum h hh j hj z hz)
      refine hm.trans_eq ?_
      simp only [R₀,C]
      ring
    calc
      _ ≤ ∑ _z ∈ ttStar Z h j,
          R₀*C * ((∏ v, ttBand act n U W h j v)⁻¹ + 2*((4:ℝ)^d+1)*K^(-B)) :=
        sum_le_sum each
      _ = (ttStar Z h j).card *
          (R₀*C * ((∏ v, ttBand act n U W h j v)⁻¹ + 2*((4:ℝ)^d+1)*K^(-B))) := by
        rw [sum_const,nsmul_eq_mul]
      _ ≤ Z.card * (R₀*C * ((∏ v, ttBand act n U W h j v)⁻¹ + 2*((4:ℝ)^d+1)*K^(-B))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (filter_subset _ _)) hb0
      _ = _ := by ring
  calc
    _ ≤ ∑ h ∈ R, ∑ j ∈ Q, Z.card * (R₀*C) *
        ((∏ v, ttBand act n U W h j v)⁻¹ + 2*((4:ℝ)^d+1)*K^(-B)) :=
      sum_le_sum fun h hh => sum_le_sum fun j hj => key h hh j hj
    _ = _ := by
      simp only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
      ring

end QuadraticTwists.Hilbert.Hecke
