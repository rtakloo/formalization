import HilbertTTShiftCutoff

/-! §27, lines 6173–6206. The common fractional ideal denominator
controls both numerator orders. The logarithmic cost is absorbed
uniformly over all stretches, including the discarded shells. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Oscillation
open scoped Classical nonZeroDivisors
attribute [local instance] localMeas localBorel localProper
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "a₀" => arch IsTotallyReal.isReal
local notation "d" => Fintype.card (InfinitePlace F)

theorem tt_stretch_norm (T : ℝ) (U W : V → ℝ) (x : F)
    (ht : 1 ≤ T) (hx : ∀ v, |a₀ x v| < 2 * max (U v) (W v)) :
    (∏ v, |a₀ x v|) ≤ 2^d * (T * ttBoxStretch T U W) := by
  let Y := T ^ (1/(d:ℝ))
  have ht0 := zero_lt_one.trans_le ht
  have hy : 0 < Y := by unfold Y; positivity
  have hd : (d:ℝ) ≠ 0 := by positivity
  have hpow : Y^d = T := by
    unfold Y
    rw [← Real.rpow_mul_natCast ht0.le,div_mul_cancel₀ _ hd,Real.rpow_one]
  have h (v : V) : |a₀ x v| ≤ 2*Y*max 1 (max (U v) (W v)/Y) := by
    rw [mul_assoc]
    exact (hx v).le.trans (mul_le_mul_of_nonneg_left
      ((div_le_iff₀' hy).mp (le_max_right _ _)) (by norm_num))
  have hh := prod_le_prod (s:=univ) (fun _ _ => abs_nonneg _) (fun v _ => h v)
  rw [prod_mul_distrib,prod_const,card_univ,mul_pow,hpow,mul_assoc] at hh
  exact hh

variable (I : FractionalIdeal (𝓞 F)⁰ F) (E : Finset (FinitePlace F)) (f : LocalTests F)

theorem tt_exceptional_norm_growth (ε : ℝ) (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧
    ∀ (ν : ∀ w : E, Measure (fieldAt w.val)ˣ) [∀ w : E, (ν w).IsHaarMeasure],
      (∀ w : E, ν w (Units.val ⁻¹' unitShell w.val) = 1) →
    ∀ (X : ℝ) (z y : F), 1 ≤ X → z ∈ groupOf I → y ∈ groupOf I → z ≠ 0 → y ≠ 0 →
      (∏ v, |a₀ z v|) ≤ X → (∏ v, |a₀ y v|) ≤ X →
      ‖ttStrataValue E f ν z y‖ ≤ A * X^ε := by
  obtain ⟨C,P,hc,hp,hamp⟩ := tt_strata_amplitude I E f
  obtain ⟨D,hd,hlog⟩ := tt_polylog_loss (2*E.card) 1 ε zero_le_one he
  refine ⟨(P+1)*D*(C+1)^ε,by positivity,?_⟩
  intro ν hν mass X z y hx hz hy hz0 hy0 hu hw
  have hx0 := zero_lt_one.trans_le hx
  let B := ⌈C * X⌉₊
  have hb : (B:ℝ) ≤ ((C+1)*X)^(1:ℝ) := by
    rw [Real.rpow_one]
    have h : (B:ℝ) < C*X + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have aux (x : F) (hm : x ∈ groupOf I) (hn : x ≠ 0) (h : (∏ v, |a₀ x v|) ≤ X) :
      ttStrataPoint I C B x :=
    ⟨hm,hn,(mul_le_mul_of_nonneg_left h hc.le).trans (Nat.le_ceil _)⟩
  refine (hamp ν mass B z y (aux _ hz hz0 hu) (aux _ hy hy0 hw)).trans ?_
  rw [← pow_mul]
  have h := hlog _ B (one_le_mul_of_one_le_of_one_le (by linarith) hx) hb
  refine (mul_le_mul (show P ≤ P+1 by linarith) h (by positivity) (by positivity)).trans ?_
  rw [Real.mul_rpow (by positivity : 0 ≤ C+1) hx0.le]
  exact le_of_eq (by ring)

theorem tt_exceptional_growth (ν : ∀ w : E, Measure (fieldAt w.val)ˣ)
    [∀ w : E, (ν w).IsHaarMeasure] (mass : ∀ w : E, ν w (Units.val ⁻¹' unitShell w.val) = 1)
    (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (U W : V → ℝ) (z y : F),
      1 ≤ T → z ∈ groupOf I → y ∈ groupOf I → z ≠ 0 → y ≠ 0 →
      (∀ v, |a₀ z v| < 2*U v) → (∀ v, |a₀ y v| < 2*W v) →
      ‖ttStrataValue E f ν z y‖ ≤ C * (T*ttBoxStretch T U W)^ε := by
  obtain ⟨A,ha,h⟩ := tt_exceptional_norm_growth I E f ε he
  refine ⟨A*((2:ℝ)^d)^ε,by positivity,?_⟩
  intro T U W z y ht hz hy hz0 hy0 hu hw
  have hd : 1 ≤ ttBoxStretch T U W := by
    let g := fun v => max 1 (max (U v) (W v) / T^(1/(d:ℝ)))
    simpa [ttBoxStretch,g] using prod_le_prod (s:=univ) (f:=fun _ : V => (1:ℝ))
      (g:=g) (fun _ _ => zero_le_one) (fun _ _ => le_max_left _ _)
  have hx := one_le_mul_of_one_le_of_one_le ht hd
  have h1 := tt_stretch_norm T U W z ht (fun v => (hu v).trans_le
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
  have h2 := tt_stretch_norm T U W y ht (fun v => (hw v).trans_le
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)))
  refine (h ν mass _ z y (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) hx) hz hy hz0 hy0 h1 h2).trans ?_
  rw [Real.mul_rpow (by positivity) (zero_le_one.trans hx),mul_assoc]

end QuadraticTwists.Hilbert.Hecke
