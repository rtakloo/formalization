import HilbertTTShiftCutoff

/-! §27, v1 lines 6157–6172. Nonempty dyadic rectangles on the
common fractional ideal lattice. No truncation of D is needed here. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "a₀" => arch IsTotallyReal.isReal
local notation "d" => Fintype.card (InfinitePlace F)
set_option maxHeartbeats 1200000

theorem tt_side_floor (I : FractionalIdeal (𝓞 F)⁰ F) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : F) (U : V → ℝ), x ∈ groupOf I → x ≠ 0 →
      (∀ v, |a₀ x v| < 2 * U v) → c ≤ ∏ v, U v := by
  obtain ⟨b,hb,hh⟩ := clear_group I
  refine ⟨clearance b / 2^d,div_pos (clearance_pos hb) (by positivity),?_⟩
  intro x U hx hn hu
  have he := arch_min IsTotallyReal.isReal hb hn (hh x hx)
  have hp := prod_le_prod (s := univ) (fun v _ => abs_nonneg (a₀ x v))
    (fun v _ => (hu v).le)
  rw [prod_mul_distrib,prod_const,card_univ] at hp
  exact (div_le_iff₀' (by positivity : (0:ℝ) < 2^d)).mpr (he.trans hp)

omit [IsTotallyReal F] in
theorem tt_stretch_bounds (T H : ℝ) (U W : V → ℝ)
    (ht : 1 ≤ T) (hh : 1 ≤ H) (hm : ∀ v, 0 < max (U v) (W v))
    (hl : ∀ v, T^(1/(d:ℝ)) ≤ 4*H*max (U v) (W v)) :
    (∏ v, max (U v) (W v)) ≤ T * ttBoxStretch T U W ∧
      T * ttBoxStretch T U W ≤ (4*H)^d * (∏ v, max (U v) (W v)) := by
  let P := T ^ (1/(d:ℝ))
  let M := fun v => max (U v) (W v)
  have ht0 := zero_lt_one.trans_le ht
  have hp : 0 < P := by unfold P; positivity
  have hd0 : (d:ℝ) ≠ 0 := by positivity
  have hpow : P^d = T := by
    unfold P
    rw [← Real.rpow_mul_natCast ht0.le,div_mul_cancel₀ _ hd0,Real.rpow_one]
  have he : T * ttBoxStretch T U W = ∏ v, max P (M v) := by
    have he' (v : V) : max P (M v) = P * max 1 (M v / P) := by
      rw [mul_max_of_nonneg _ _ hp.le,mul_one,mul_div_cancel₀ _ hp.ne']
    simp_rw [he']
    rw [prod_mul_distrib,prod_const,card_univ,hpow]
    rfl
  rw [he]
  constructor
  · exact prod_le_prod (fun v _ => (hm v).le) (fun v _ => le_max_right _ _)
  · rw [← card_univ,← prod_const,← prod_mul_distrib]
    exact prod_le_prod (fun _ _ => hp.le.trans (le_max_left _ _))
      (fun v _ => max_le (hl v) (le_mul_of_one_le_left (hm v).le (by linarith)))

theorem tt_dyadic_geometry (I : FractionalIdeal (𝓞 F)⁰ F) :
    ∃ c : ℝ, 0 < c ∧ ∀ (T H : ℝ) (U W : V → ℝ) (α z y : F),
      1 ≤ T → 1 ≤ H → (∀ v, T^(1/(d:ℝ))/H ≤ a₀ α v) →
      z ∈ groupOf I → y ∈ groupOf I → z ≠ 0 → y ≠ 0 → z+y = α →
      (∀ v, U v ≤ |a₀ z v| ∧ |a₀ z v| < 2*U v) →
      (∀ v, W v ≤ |a₀ y v| ∧ |a₀ y v| < 2*W v) →
      let m := ∏ v, min (U v) (W v)
      let M := ∏ v, max (U v) (W v)
      let ρ := ∏ v, min (U v) (W v) / max (U v) (W v)
      let D := ttBoxStretch T U W
      (∀ v, T^(1/(d:ℝ)) ≤ 4*H*max (U v) (W v)) ∧
      M ≤ T*D ∧ T*D ≤ (4*H)^d*M ∧ m = ρ*M ∧
      (∏ v, U v)*(∏ v, W v) = m*M ∧ c ≤ ∏ v, U v ∧ c ≤ ∏ v, W v ∧
      c^2 / (T*D)^2 ≤ ρ := by
  obtain ⟨c,hc,h⟩ := tt_side_floor I
  refine ⟨c,hc,?_⟩
  intro T H U W α z y ht hh ha hz hy hz0 hy0 hs hu hw m M ρ D
  have hU := h z U hz hz0 (fun v => (hu v).2)
  have hW := h y W hy hy0 (fun v => (hw v).2)
  have hm (v : V) : 0 < max (U v) (W v) := by
    linarith [(hu v).2,abs_nonneg (a₀ z v),le_max_left (U v) (W v)]
  have hM : 0 < M := prod_pos (fun v _ => hm v)
  have hl (v : V) : T^(1/(d:ℝ)) ≤ 4*H*max (U v) (W v) := by
    have hv : a₀ α v = a₀ z v + a₀ y v := by rw [← hs]; simp [arch]
    have hle : a₀ α v ≤ 4*max (U v) (W v) := by
      linarith [(hu v).2,(hw v).2,le_abs_self (a₀ z v),le_abs_self (a₀ y v),
        le_max_left (U v) (W v),le_max_right (U v) (W v)]
    have ht' := (div_le_iff₀ (zero_lt_one.trans_le hh)).mp ((ha v).trans hle)
    linarith
  obtain ⟨hlow,hhigh⟩ := tt_stretch_bounds T H U W ht hh hm hl
  have he : m = ρ*M := by
    unfold ρ
    rw [prod_div_distrib,div_mul_cancel₀ _ hM.ne']
  have huv : (∏ v, U v)*(∏ v, W v) = m*M := by
    unfold m M
    simp only [← prod_mul_distrib,min_mul_max]
  refine ⟨hl,hlow,hhigh,he,huv,hU,hW,?_⟩
  have hρ : c^2 ≤ ρ * M^2 := by
    rw [sq,sq,← mul_assoc,← he,← huv]
    exact mul_le_mul hU hW hc.le (hc.le.trans hU)
  exact (div_le_div_of_nonneg_left (sq_nonneg c) (pow_pos hM 2)
    (pow_le_pow_left₀ hM.le hlow 2)).trans ((div_le_iff₀ (pow_pos hM 2)).mpr hρ)

end QuadraticTwists.Hilbert.Hecke
