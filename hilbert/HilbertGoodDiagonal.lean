import HilbertDiagonalShell

/-! §25. Evaluation at an unramified place, with additive Haar mass
one on the integers. For positive even exponent the conductor witness
translates the full support into itself. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "O" => w.maximalIdeal.adicCompletionIntegers F
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "μv" => localHaar w.maximalIdeal
attribute [local instance] localMeas localBorel localProper hHaar

def goodDiagonal (τ : K → ℂ) (r : ℕ) (x : K) :=
  τ (-x) * sphericalMatrix w r (upperAt w 1 x)

theorem good_diagonal_zero (τ : K → ℂ) (h0 : ∀ x ∈ O, τ x = 1) :
    goodDiagonal w τ 0 = (O : Set K).indicator (fun _ => (1:ℂ)) := by
  funext x
  have he : x ∈ O ↔ ‖x‖ ≤ 1 := (completion_le _ _).symm
  by_cases hx : x ∈ O
  · have ht := h0 (-x) (neg_mem hx)
    simp [goodDiagonal,sphericalMatrix,diagonal_shell,Set.indicator_of_mem hx,
      he.mp hx,ht,shellWeight]
  simp [goodDiagonal,sphericalMatrix,diagonal_shell,Set.indicator_of_not_mem hx,mt he.mpr hx]

theorem good_diagonal_pos (τ : K → ℂ) (hτ : ∀ x y, τ (x+y) = τ x * τ y)
    (hc : ∃ y, ‖y‖ ≤ q ∧ τ y ≠ 1) (i : ℕ) (hi : 0 < i) :
    ∫ x, goodDiagonal w τ (2*i) x ∂μv = 0 := by
  obtain ⟨y,hy,ht⟩ := hc
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hy' : ‖-y‖ ≤ q^i := (norm_neg y).le.trans
    (hy.trans (le_self_pow₀ hq.le hi.ne'))
  let f := goodDiagonal w τ (2*i)
  have he (x) : f (x + -y) = τ y * f x := by
    unfold f goodDiagonal
    rw [diagonal_shift w x (-y) i hy',neg_add,neg_neg,hτ]
    ring
  have H := integral_add_right_eq_self (μ:=μv) f (-y)
  simp only [he,integral_const_mul] at H
  exact (mul_eq_zero.mp (show (τ y-1) * (∫ x, f x ∂μv) = 0 by
    rw [sub_mul,H,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr ht)

theorem good_diagonal (τ : K → ℂ) (hτ : ∀ x y, τ (x+y) = τ x * τ y)
    (h0 : ∀ x ∈ O, τ x = 1) (hc : ∃ y, ‖y‖ ≤ q ∧ τ y ≠ 1) (r : ℕ) :
    (∫ x, goodDiagonal w τ r x ∂μv) = if r = 0 then 1 else 0 := by
  by_cases hr : r = 0
  · have hm : MeasurableSet (O : Set K) := by
      rw [integral_ball]; exact Metric.isClosed_closedBall.measurableSet
    rw [if_pos hr,hr,good_diagonal_zero w τ h0,integral_indicator_const _ hm,
      measureReal_def,unit_mass,ENNReal.toReal_one,one_smul]
  rw [if_neg hr]
  by_cases he : ∃ i, r = 2*i
  · obtain ⟨i,rfl⟩ := he
    exact good_diagonal_pos w τ hτ hc i (by omega)
  have hz (x) : goodDiagonal w τ r x = 0 := by
    have hn : ¬integralMatrix w (upperAt w 1 x) r := by
      intro h
      obtain ⟨i,hi,_⟩ := (diagonal_shell w x r).mp h
      exact he ⟨i,hi⟩
    rw [goodDiagonal,sphericalMatrix,if_neg hn,mul_zero]
  simp [hz]

end QuadraticTwists.Hilbert.Hecke
