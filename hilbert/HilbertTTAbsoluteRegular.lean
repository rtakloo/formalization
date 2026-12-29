import HilbertTTFiniteAbsolute
import HilbertTTRealMajorant

/-! §26, v1 lines 5829–5842. Absolute convergence and the pointwise
estimate for the explicit regular remainder in the trace proposition.
The good product is unrestricted at every orbit. All absolute local
factors integrate the norm. The real diagonal is already divided out
in the real product, leaving only the fixed finite normalization.
Identification of the spectral trace with the unfolded geometric
terms is a separate step. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation MeasureTheory Real
open scoped Classical nonZeroDivisors ENNReal
attribute [local instance] localMeas localBorel localProper
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "P" => FinitePlace F
local notation "d" => Fintype.card (InfinitePlace F)
local notation "a₀" => arch IsTotallyReal.isReal
local notation "D" => (Ideal (𝓞 F))⁰
local notation "N" => Ideal.absNorm
local notation "Reg" => {t : F // t ≠ 0 ∧ t ≠ 1}

variable (E : Finset (FinitePlace F)) (μ : Measure ℝˣ) (f : LocalTests F)
    (ν : ∀ w : (FinitePlace F), Measure (fieldAt w)ˣ)

def ttNormalizedOrbit (h : V → ℕ) (m : D) (t : Reg) : ℂ :=
  (∏ᶠ w : P, if w.maximalIdeal.asIdeal ∉ mixedPrimeSet E then
    ttGoodIntegral w (ν w) t.val (localExponent m.val w) else 1) *
      ttOrbitBad E f ν t * ttRegularReal μ h t.val /
        Complex.ofReal (√(absDiscWW F)*zetaWW E)

def ttAbsoluteOrbit (h : V → ℕ) (m : D) (t : Reg) : ℝ :=
  (∏ᶠ w : P, if w.maximalIdeal.asIdeal ∉ mixedPrimeSet E then
    ttGoodAbsAt w (ν w) t.val (localExponent m.val w) else 1) *
      ttBadAbs E f ν t * ttAbsRealProduct μ h t.val /
        (√(absDiscWW F)*zetaWW E)

theorem tt_normalized_orbit_sum (h : V → ℕ) (m : D) :
    ttRegularRemainder E (mixedPrimeSet E) μ f ν (absDiscWW F) (zetaWW E) h m.val =
      ∑' t, ttNormalizedOrbit E μ f ν h m t := by
  have hn : m.val ≠ ⊥ := nonZeroDivisors.coe_ne_zero m
  rw [ttRegularRemainder,dif_pos hn,ttUnrestrictedE]
  unfold ttNormalizedOrbit
  rw [tsum_div_const]

theorem tt_normalized_orbit_le (h : V → ℕ) (m : D) (t : Reg) :
    ‖ttNormalizedOrbit E μ f ν h m t‖ ≤ ttAbsoluteOrbit E μ f ν h m t := by
  have hd := zero_lt_one.trans_le (disc_bound F)
  have hz := zero_lt_one.trans_le (zeta_bound E)
  have hb := tt_bad_abs_norm E f ν t
  have hr := tt_abs_real_compare μ h t.val
  rw [ttNormalizedOrbit,ttAbsoluteOrbit,← tt_good_abs_product,norm_div,
    Complex.norm_real,Real.norm_of_nonneg (by positivity),norm_mul,norm_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _)) hr (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans hb))) (by positivity)

theorem tt_absolute_orbit_domination {e : ℝ} (he : 0 < e) :
    ∃ (b : Ideal (𝓞 F)) (B : ℝ), b ≠ 0 ∧ 0 ≤ B ∧
      ∀ (μ : Measure ℝˣ) [μ.IsHaarMeasure],
      μ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2) →
      ∀ (ν : ∀ w : P, Measure (fieldAt w)ˣ) [∀ w, (ν w).IsHaarMeasure],
      (∀ w, ν w (Units.val ⁻¹' unitShell w) = 1) →
      ∀ (h : V → ℕ), (∀ v, 2 ≤ h v) →
      ∀ m : D, (∀ w ∈ E, ¬ w.maximalIdeal.asIdeal ∣ m.val) →
      ∀ t : Reg, ttAbsoluteOrbit E μ f ν h m t ≤
        B / √(∏ v, 2*(h v:ℝ)) * ttAbsOrbitCost b m.val e t := by
  obtain ⟨b,C,hb,hC,hfin⟩ := tt_finite_absolute E f (mixedPrimeSet E) (mixed_prime_mem E) he
  let L := √(absDiscWW F)*zetaWW E
  let A := (ttAbsConstant * (√2*π))^d
  have hd := zero_lt_one.trans_le (disc_bound F)
  have hz := zero_lt_one.trans_le (zeta_bound E)
  have hL : 0 < L := by unfold L; positivity
  have hA : 0 ≤ A := by unfold A ttAbsConstant; positivity
  refine ⟨b,C*A/L,hb,by positivity,?_⟩
  intro ρ _ hρ ν₀ _ mass h hh m cop t
  have hf := (hfin ν₀ mass m cop t).1
  have hr := tt_abs_real_product ρ hρ h hh t.val t.property.2 t.property.1
  have hn : 0 ≤ ttAbsRealProduct ρ h t.val :=
    (norm_nonneg _).trans (tt_abs_real_compare ρ h t.val)
  have ht : 0 ≤ ttAbsArithmetic b m.val e t := by
    unfold ttAbsArithmetic
    dsimp only
    split <;> positivity
  rw [ttAbsoluteOrbit,← tt_good_abs_product]
  refine (div_le_div_of_nonneg_right (mul_le_mul hf hr hn (mul_nonneg hC ht)) hL.le).trans_eq ?_
  rw [← tt_abs_arithmetic_cost]
  unfold A
  simp only [div_eq_mul_inv]
  ring


/-- The absolute estimate is uniform over all allowed weights, all nonzero
integral ideals away from E, and all calibrated Haar measures. No size
restriction on the ideal is needed for the explicit geometric expression. -/
theorem tt_absolute_regular {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (μ : Measure ℝˣ) [μ.IsHaarMeasure],
      μ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2) →
      ∀ (ν : ∀ w : P, Measure (fieldAt w)ˣ) [∀ w, (ν w).IsHaarMeasure],
      (∀ w, ν w (Units.val ⁻¹' unitShell w) = 1) →
      ∀ (h : V → ℕ), (∀ v, 2 ≤ h v) →
      ∀ m : D, (∀ w ∈ E, ¬ w.maximalIdeal.asIdeal ∣ m.val) →
      let K := ∏ v, 2*(h v:ℝ)
      let R := ttRegularRemainder E (mixedPrimeSet E) μ f ν (absDiscWW F) (zetaWW E) h m.val
      let U := C * K^(-(1:ℝ)/2) * (N m.val:ℝ)^((1:ℝ)/2 + ε)
      Summable (ttAbsoluteOrbit E μ f ν h m) ∧
      Summable (ttNormalizedOrbit E μ f ν h m) ∧
      HasSum (ttNormalizedOrbit E μ f ν h m) R ∧
      ‖R‖ ≤ ∑' t, ttAbsoluteOrbit E μ f ν h m t ∧
      (∑' t, ttAbsoluteOrbit E μ f ν h m t) ≤ U ∧ ‖R‖ ≤ U := by
  let e := min (ε/3) (1/4)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨b,B,hb,hB,dom⟩ := tt_absolute_orbit_domination E f he
  obtain ⟨A,hA,hsum⟩ := tt_absolute_dyadic_sum b hb he (min_le_right _ _)
  refine ⟨B*A,by positivity,?_⟩
  intro ρ _ hρ ν₀ _ mass h hh m cop K R U
  have hn := nonZeroDivisors.coe_ne_zero m
  have hm : 1 ≤ (N m.val:ℝ) :=
    Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hn))
  have hk : 0 ≤ K := prod_nonneg (fun _ _ => by positivity)
  obtain ⟨hs,hbnd⟩ := hsum m.val hn
  have hd := dom ρ hρ ν₀ mass h hh m cop
  have hc := tt_normalized_orbit_le E ρ f ν₀ h m
  have hs' := hs.mul_left (B/√K)
  have hpos (t : Reg) : 0 ≤ ttAbsoluteOrbit E ρ f ν₀ h m t := (norm_nonneg _).trans (hc t)
  have hab := Summable.of_nonneg_of_le hpos hd hs'
  have hnor := Summable.of_norm_bounded _ hab hc
  have hR : R = ∑' t, ttNormalizedOrbit E ρ f ν₀ h m t := tt_normalized_orbit_sum E ρ f ν₀ h m
  have hr : ‖R‖ ≤ ∑' t, ttAbsoluteOrbit E ρ f ν₀ h m t := by
    rw [hR]
    exact (norm_tsum_le_tsum_norm hnor.norm).trans (hnor.norm.tsum_le_tsum hc hab)
  have hbound : (∑' t, ttAbsoluteOrbit E ρ f ν₀ h m t) ≤ U := by
    apply le_trans (hab.tsum_le_tsum hd hs')
    rw [tsum_mul_left]
    have he' : (1:ℝ)/2 + 3*e ≤ 1/2 + ε := by
      have : e ≤ ε/3 := min_le_left _ _
      linarith
    have hb' := hbnd.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hm he') hA)
    apply le_trans (mul_le_mul_of_nonneg_left hb' (show 0 ≤ B/√K by positivity))
    unfold U
    rw [neg_div,rpow_neg hk,← sqrt_eq_rpow]
    exact le_of_eq (by ring)
  exact ⟨hab,hnor,hR.symm ▸ hnor.hasSum,hr,hbound,hr.trans hbound⟩

end QuadraticTwists.Hilbert.Hecke
