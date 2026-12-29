import HilbertAdjointDirichletRatio
import HilbertAdjointContourShift
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! §29, lines 6950–6959. The inverse partial zeta on a neighborhood of the
shift rectangle, with a majorant independent of the omitted finite places. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Complex Set
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F

def adjointZetaMajorant (w : P) : ℝ :=
  (3/2) * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)^(-(3/2:ℝ))

def adjointZetaDen (E : Finset P) (s : ℂ) :=
  ∏' w : {w : P // w ∉ E}, (1 - adjointPrimePower w.val (2*(1+s)))⁻¹

def adjointZetaLog (w : P) (s : ℂ) := log (1 - adjointPrimePower w (2*(1+s)))

theorem adjoint_zeta_log_bound (w : P) (s : ℂ) (hs : -1/4 < s.re) :
    DifferentiableAt ℂ (adjointZetaLog w) s ∧
      ‖adjointZetaLog w s‖ ≤ adjointZetaMajorant w := by
  let q := (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
  have hq : 2 ≤ q := by
    unfold q
    exact_mod_cast (show 2 ≤ Ideal.absNorm w.maximalIdeal.asIdeal from
      NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have hp : 0 < q := by linarith
  have ht : 3/2 < (2*(1+s)).re := by simp; linarith
  let r := adjointPrimePower w (2*(1+s))
  have hr : ‖r‖ ≤ q^(-(3/2:ℝ)) := by
    unfold r
    rw [(adjoint_prime_decay w _ (by linarith : 1 < (2*(1+s)).re)).1]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ q) (neg_le_neg ht.le)
  have hh : ‖r‖ ≤ 1/2 := by
    refine hr.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ q)
      (by norm_num : -(3/2:ℝ) ≤ -1)).trans ?_)
    rw [Real.rpow_neg hp.le, Real.rpow_one, one_div]
    exact inv_anti₀ (by norm_num) hq
  constructor
  · have hn : (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_natCast]
      exact ofReal_ne_zero.mpr hp.ne'
    have hd : DifferentiableAt ℂ (fun z : ℂ => -(2*(1+z))) s := by fun_prop
    apply (differentiableAt_const (1 : ℂ) |>.sub (hd.const_cpow (Or.inl hn))).clog
    apply mem_slitPlane_iff.mpr
    left
    change 0 < (1-r).re
    rw [sub_re, one_re]
    linarith [re_le_norm r]
  · change ‖log (1-r)‖ ≤ (3/2)*q^(-(3/2:ℝ))
    rw [sub_eq_add_neg]
    refine (norm_log_one_add_half_le_self (by rwa [norm_neg] : ‖-r‖ ≤ 1/2)).trans ?_
    rw [norm_neg]
    exact mul_le_mul_of_nonneg_left hr (by norm_num)

theorem adjoint_zeta_strip (E : Finset P) :
    DifferentiableOn ℂ (fun s => (adjointZetaDen E s)⁻¹) {s : ℂ | -1/4 < s.re} ∧
    ∀ s : ℂ, -1/8 ≤ s.re → adjointZetaDen E s ≠ 0 ∧
      ‖(adjointZetaDen E s)⁻¹‖ ≤ Real.exp (∑' w : P, adjointZetaMajorant w) := by
  let U := {s : ℂ | -1/4 < s.re}
  let L := fun w : {w : P // w ∉ E} => adjointZetaLog w.val
  have h : Summable (adjointZetaMajorant (F:=F)) :=
    (good_norm_summable (F:=F) (3/2) (by norm_num)).mul_left (3/2)
  have he := h.subtype (fun w => w ∉ E)
  have hb (w) (s) (hs : s ∈ U) : ‖L w s‖ ≤ adjointZetaMajorant w.val :=
    (adjoint_zeta_log_bound w.val s hs).2
  have hd := Complex.differentiableOn_tsum_of_summable_norm he
    (fun w s hs => (adjoint_zeta_log_bound w.val s hs).1.differentiableWithinAt)
    (isOpen_lt continuous_const continuous_re) hb
  have eq (s) (hs : s ∈ U) :
      (adjointZetaDen E s)⁻¹ = exp (∑' w, L w s) := by
    change -1/4 < s.re at hs
    have ht : 1 < (2*(1+s)).re := by simp; linarith
    obtain ⟨z,_,hz,hi⟩ := adjoint_zeta_product E _ ht
    have hn (w : {w : P // w ∉ E}) : 1 - adjointPrimePower w.val (2*(1+s)) ≠ 0 := by
      apply sub_ne_zero.mpr
      intro e
      have t := (adjoint_prime_decay w.val _ ht).2
      rw [← e, norm_one] at t
      exact lt_irrefl _ t
    have hl : Summable (fun w => L w s) := Summable.of_norm_bounded _ he (fun w => hb w s hs)
    unfold adjointZetaDen
    rw [hz.tprod_eq]
    exact hi.unique (Complex.hasProd_of_hasSum_log hn hl.hasSum)
  refine ⟨hd.cexp.congr eq, ?_⟩
  intro s hs
  have hu : s ∈ U := by change -1/4 < s.re; linarith
  constructor
  · intro hz
    have e := eq s hu
    rw [hz, inv_zero] at e
    exact exp_ne_zero _ e.symm
  rw [eq s hu, norm_exp]
  apply Real.exp_le_exp.mpr
  refine (re_le_norm _).trans ((norm_tsum_le_tsum_norm
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => hb w s hu) he)).trans ?_)
  exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun w => hb w s hu) he
    |>.tsum_le_tsum (fun w => hb w s hu) he).trans
      (Summable.tsum_subtype_le _ _ (by intro w; unfold adjointZetaMajorant; positivity) h)

theorem adjoint_ratio_rectangle (E : Finset P) {a T : ℝ} (ha : -1/8 ≤ a)
    (L : ℂ → ℂ) (hd : DifferentiableOn ℂ L (Icc (1+a) 2 ×ℂ Icc (-T) T)) :
    DifferentiableOn ℂ (fun s => L (1+s) / adjointZetaDen E s) (Icc a 1 ×ℂ Icc (-T) T) ∧
    ∀ s ∈ Icc a 1 ×ℂ Icc (-T) T, ‖L (1+s) / adjointZetaDen E s‖ ≤
      ‖L (1+s)‖ * Real.exp (∑' w : P, adjointZetaMajorant w) := by
  have hm : MapsTo (fun s : ℂ => 1+s) (Icc a 1 ×ℂ Icc (-T) T)
      (Icc (1+a) 2 ×ℂ Icc (-T) T) := by
    intro s hs
    simp only [mem_reProdIm, mem_Icc, add_re, one_re, add_im, one_im, zero_add] at hs ⊢
    exact ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩,hs.2⟩
  have hu : Icc a 1 ×ℂ Icc (-T) T ⊆ {s : ℂ | -1/4 < s.re} := by
    intro s hs
    change -1/4 < s.re
    linarith [hs.1.1]
  simp only [div_eq_mul_inv]
  refine ⟨(hd.comp (by fun_prop) hm).mul ((adjoint_zeta_strip E).1.mono hu), ?_⟩
  intro s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left ((adjoint_zeta_strip E).2 s (ha.trans hs.1.1)).2 (norm_nonneg _)

end QuadraticTwists.Hilbert.Hecke
