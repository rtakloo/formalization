import HilbertTTInteriorBound
import HilbertTTExteriorBound
import HilbertTTDyadicGeometry

/-! §27, v1 lines 6051–6094 and 6175–6183. Both signs of b after
the a integration. The exterior branch retains the sign of 1-t,
including for odd h. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Real MeasureTheory Finset NumberField Oscillation
open scoped ComplexConjugate
set_option maxHeartbeats 1500000

def ttOriginalLine (h : ℕ) (t : ℝ) : ℂ :=
  ∫ s : ℝ, let b := √|t| * exp s
    ((↑(1-t):ℂ) / (↑(1+t) + Complex.I * (↑(b-t/b) : ℂ)))^h

def ttLinePair (h : ℕ) (t : ℝ) := ttOriginalLine h t + conj (ttOriginalLine h t)

theorem tt_exterior_original_line (h : ℕ) {t : ℝ} (ht : 0 < t) (hn : t ≠ 1) :
    ttOriginalLine h t = (↑((1-t)/|1-t|):ℂ)^h * ttExteriorLine h t := by
  have hp := Real.sqrt_pos.mpr ht
  have hd : (↑|1-t|:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (sub_ne_zero.mpr hn.symm))
  rw [ttOriginalLine,ttExteriorLine,← integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro s
  have hb : √|t| * exp s - t / (√|t| * exp s) = 2 * √t * sinh s := by
    rw [abs_of_pos ht,sinh_eq,exp_neg]
    field_simp
    linear_combination 2 * exp s * Real.sq_sqrt ht.le
  dsimp only
  rw [hb,ttExteriorA,← inv_pow,← mul_pow,← div_eq_mul_inv,
    Complex.ofReal_div,Complex.ofReal_div,Complex.ofReal_div,
    show (↑(1+t):ℂ) / ↑|1-t| + Complex.I * (↑(2*√t) / (↑|1-t|:ℂ)) * ↑(sinh s) =
      ((↑(1+t):ℂ) + Complex.I * ↑(2*√t*sinh s))/↑|1-t| by push_cast; ring,
    div_div_div_cancel_right₀ hd]

theorem tt_line_box (z y U V P H : ℝ) (h : ℕ) (hh : 2 ≤ h)
    (hp : 0 < P) (hH : 1 ≤ H) (ha : 0 < z+y) (hu : z+y ≤ H*P)
    (hz : 0 < U) (hy : 0 < V) (hU : U ≤ |z|) (hV : V ≤ |y|)
    (hl : P ≤ 4*H*max U V) :
    let D := max 1 (max U V/P)
    let ρ := min U V/max U V
    ‖ttLinePair h (-z/y)‖^4*(2*(h:ℝ))^2*ρ*D^8 ≤ (2*H^2)^2*(2*H)^6*(32*π^2)^2 := by
  have hn : z*y ≠ 0 := mul_ne_zero (abs_pos.mp (hz.trans_le hU)) (abs_pos.mp (hy.trans_le hV))
  rcases lt_or_gt_of_ne hn with he|he
  · obtain ⟨ht,ht1,_⟩ := tt_ext_parameter he ha
    have hh' : ttLinePair h (-z/y) = ttExteriorPair h (-z/y) := by
      rw [ttLinePair,tt_exterior_original_line h ht ht1]
      rfl
    rw [hh']
    exact tt_exterior_box z y U V P H h hh he hp hH ha hu hz hy hU hV hl
  · have ht := (tt_int_parameter he ha).1
    have hd : 0 < 1- -z/y := by linarith
    have hh' : ttLinePair h (-z/y) = ttInteriorPair h (-z/y) := by
      simp only [ttLinePair,ttOriginalLine,tt_interior_original_line h ht,
        ttInteriorPair,abs_of_pos hd,div_self hd.ne',Complex.ofReal_one,one_pow,one_mul]
    rw [hh']
    exact tt_interior_box z y U V P H h hh he hp hH ha hu hz hy hU hV hl

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "a₀" => arch IsTotallyReal.isReal
local notation "d" => Fintype.card (InfinitePlace F)

theorem tt_line_product (h : V → ℕ) (hh : ∀ v, 2 ≤ h v) (z y α t : F)
    (hs : z+y = α) (ht : t = -z/y)
    (T H : ℝ) (U W : V → ℝ) (hT : 1 ≤ T) (hH : 1 ≤ H)
    (ha : ∀ v, T^(1/(d:ℝ))/H ≤ a₀ α v ∧ a₀ α v ≤ H*T^(1/(d:ℝ)))
    (hu : ∀ v, U v ≤ |a₀ z v| ∧ |a₀ z v| < 2*U v)
    (hw : ∀ v, W v ≤ |a₀ y v| ∧ |a₀ y v| < 2*W v) :
    let D := ttBoxStretch T U W
    let ρ := ∏ v, min (U v) (W v)/max (U v) (W v)
    let K := ∏ v, 2*(h v:ℝ)
    ‖∏ v, ttLinePair (h v) (a₀ t v)‖^4*K^2*ρ*D^8 ≤
      ((2*H^2)^2*(2*H)^6*(32*π^2)^2)^d := by
  let P := T^(1/(d:ℝ))
  have ht0 := zero_lt_one.trans_le hT
  have hH0 := zero_lt_one.trans_le hH
  have hp : 0 < P := by unfold P; positivity
  let D := fun v => max 1 (max (U v) (W v)/P)
  let r := fun v => min (U v) (W v)/max (U v) (W v)
  have hu' (v : V) : 0 < U v := by linarith [(hu v).2,abs_nonneg (a₀ z v)]
  have hw' (v : V) : 0 < W v := by linarith [(hw v).2,abs_nonneg (a₀ y v)]
  have hprod : (∏ v, ‖ttLinePair (h v) (a₀ t v)‖^4*(2*(h v:ℝ))^2*r v*(D v)^8) ≤
      ∏ _v : V, (2*H^2)^2*(2*H)^6*(32*π^2)^2 := by
    apply prod_le_prod
    · intro v _
      have h1 := hu' v
      have h2 := hw' v
      unfold r D
      positivity
    intro v _
    have he : a₀ α v = a₀ z v + a₀ y v := by rw [← hs]; simp [arch]
    have hval : a₀ t v = -a₀ z v / a₀ y v := by rw [ht]; simp [arch]
    have hl : P/H ≤ a₀ z v + a₀ y v := he ▸ (ha v).1
    have hm : a₀ z v + a₀ y v ≤ 4*max (U v) (W v) := by
      linarith [(hu v).2,(hw v).2,le_abs_self (a₀ z v),le_abs_self (a₀ y v),
        le_max_left (U v) (W v),le_max_right (U v) (W v)]
    have hm' := (div_le_iff₀ hH0).mp (hl.trans hm)
    rw [hval]
    exact tt_line_box _ _ (U v) (W v) P H (h v) (hh v) hp hH
      ((div_pos hp hH0).trans_le hl) (he ▸ (ha v).2)
      (hu' v) (hw' v) (hu v).1 (hw v).1 (by linarith)
  simp only [prod_mul_distrib,prod_const,card_univ] at hprod
  simpa only [norm_prod,prod_pow,mul_pow,prod_mul_distrib,prod_const,card_univ,ttBoxStretch] using hprod

end QuadraticTwists.Hilbert.Hecke
