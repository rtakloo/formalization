import HilbertAdjointEvenSeries
import HilbertGoodEulerProduct

/-! §29, lines 6940–6950. The even Satake expansion at complex
arguments and its convergent product away from the excluded places. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset QuadraticTwists.Typical Filter Topology
open scoped Classical

theorem adjoint_complex_even (a : ℂˣ) (ha : ‖(a:ℂ)‖ = 1) (r : ℂ) (hr : ‖r‖ < 1) :
    HasSum (fun n : ℕ => satakeSum a (a:ℂ)⁻¹ (2*n) * r^n)
      (((1-(a:ℂ)^2*r)⁻¹ * (1-((a:ℂ)⁻¹)^2*r)⁻¹) * (1-r)⁻¹ * (1-r^2)) := by
  let x := 2 * (a:ℂ).re
  have hm := mul_inv_cancel₀ a.ne_zero
  have hx : (a:ℂ) + (a:ℂ)⁻¹ = (x:ℂ) := ww_unitary_trace a ha
  let b := (1+r) / ((1-(a:ℂ)^2*r)*(1-r)*(1-((a:ℂ)⁻¹)^2*r))
  have h : HasSum (fun n : ℕ => (U n x:ℂ)^2 * r^n) b := by
    simpa only [satake_polynomial _ _ hm x hx] using adjoint_good_series _ _ _ ha hm hr
  have e : ((1-(a:ℂ)^2*r)⁻¹ * (1-((a:ℂ)⁻¹)^2*r)⁻¹) * (1-r)⁻¹ * (1-r^2) = b*(1-r) := by
    unfold b
    rw [div_eq_mul_inv,mul_inv,mul_inv]
    ring
  rw [e,← hasSum_nat_add_iff' 1]
  have t := (hasSum_nat_add_iff' 1).mpr h
  simp only [sum_range_one,mul_zero,U,pow_zero,Complex.ofReal_one,one_pow,mul_one,
    satake_polynomial _ _ hm x hx] at t ⊢
  rw [show b*(1-r)-1 = (b-1)-b*r by ring]
  refine (t.sub (h.mul_right r)).congr_fun ?_
  intro n
  rw [adjoint_even_difference,Complex.ofReal_sub,Complex.ofReal_pow,Complex.ofReal_pow,pow_succ]
  ring

variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F

def adjointPrimePower (w : P) (s : ℂ) := (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ)^(-s)

theorem adjoint_prime_decay (w : P) (s : ℂ) (hs : 1 < s.re) :
    ‖adjointPrimePower w s‖ = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)^(-s.re) ∧
      ‖adjointPrimePower w s‖ < 1 := by
  have hp : 1 < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  unfold adjointPrimePower
  rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hp),Complex.neg_re]
  exact ⟨rfl,Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith)⟩

theorem adjoint_zeta_product (E : Finset P) (s : ℂ) (hs : 1 < s.re) :
    ∃ z : ℂ, z ≠ 0 ∧ HasProd (fun w : {w : P // w ∉ E} => (1-adjointPrimePower w.val s)⁻¹) z ∧
      HasProd (fun w : {w : P // w ∉ E} => 1-adjointPrimePower w.val s) z⁻¹ := by
  let r := fun w : {w : P // w ∉ E} => adjointPrimePower w.val s
  have h : Summable r := Summable.of_norm_bounded _
    ((good_norm_summable (F:=F) _ hs).subtype (fun w => w ∉ E))
    (fun w => (adjoint_prime_decay w.val s hs).1.le)
  have hn (w) : 1-r w ≠ 0 := sub_ne_zero.mpr (by
    intro e
    have hu : ‖r w‖ < 1 := (adjoint_prime_decay w.val s hs).2
    rw [← e,norm_one] at hu
    exact lt_irrefl _ hu)
  have hl := Complex.summable_log_one_add_of_summable h.neg
  simp only [← sub_eq_add_neg] at hl
  have hp := Complex.hasProd_of_hasSum_log hn hl.hasSum
  refine ⟨_,inv_ne_zero (Complex.exp_ne_zero _),?_,by rw [inv_inv]; exact hp⟩
  unfold HasProd at hp ⊢
  simpa only [prod_inv_distrib] using hp.inv₀ (Complex.exp_ne_zero _)

def adjointEulerSeries (w : P) (a : ℂˣ) (s : ℂ) (n : ℕ) :=
  satakeSum a (a:ℂ)⁻¹ (2*n) * adjointPrimePower w s ^ n

def adjointEulerFactor (w : P) (a : ℂˣ) (s : ℂ) :=
  goodEuler w ((a:ℂ)^2) (((a:ℂ)^2)⁻¹) s * (1-adjointPrimePower w s)⁻¹

theorem adjoint_ratio_local (w : P) (a : ℂˣ) (ha : ‖(a:ℂ)‖ = 1) (s : ℂ) (hs : 1 < s.re) :
    HasSum (adjointEulerSeries w a s)
      (adjointEulerFactor w a s * (1-adjointPrimePower w (2*s))) := by
  have eq : adjointPrimePower w (2*s) = adjointPrimePower w s ^ 2 := by
    unfold adjointPrimePower
    rw [← mul_neg,Complex.cpow_ofNat_mul]
  rw [eq]
  simpa only [adjointEulerSeries,adjointEulerFactor,goodEuler,adjointPrimePower,inv_pow]
    using adjoint_complex_even a ha _ (adjoint_prime_decay w s hs).2

theorem adjoint_dirichlet_ratio (E : Finset P) (a : {w : P // w ∉ E} → ℂˣ)
    (ha : ∀ w, ‖(a w:ℂ)‖ = 1) (s : ℂ) (hs : 1 < s.re) :
    ∃ L Z : ℂ, L ≠ 0 ∧ Z ≠ 0 ∧
      HasProd (fun w : {w : P // w ∉ E} => adjointEulerFactor w.val (a w) s) L ∧
      HasProd (fun w : {w : P // w ∉ E} => (1-adjointPrimePower w.val (2*s))⁻¹) Z ∧
      HasProd (fun w : {w : P // w ∉ E} => ∑' n, adjointEulerSeries w.val (a w) s n) (L/Z) := by
  obtain ⟨u,hu,hp⟩ := (good_euler_product E (fun w => (a w:ℂ)^2)
    (fun w => by rw [norm_pow,ha,one_pow]) s hs).2
  obtain ⟨v,hv,hq,_⟩ := adjoint_zeta_product E s hs
  obtain ⟨z,hz,ht,hi⟩ := adjoint_zeta_product E (2*s) (by
    simp only [Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat]
    linarith)
  refine ⟨u*v,z,mul_ne_zero hu hv,hz,hp.mul hq,ht,?_⟩
  rw [div_eq_mul_inv]
  exact ((hp.mul hq).mul hi).congr_fun fun w => (adjoint_ratio_local _ _ (ha w) s hs).tsum_eq

theorem adjoint_ratio_majorant (w : P) (a : ℂˣ) (ha : ‖(a:ℂ)‖ = 1) (s : ℂ) (hs : 1 < s.re) :
    (∑' n, ‖adjointEulerSeries w a s n‖) ≤
      ‖∑' n, adjointEulerSeries w 1 (s.re:ℂ) n‖ := by
  let q := (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
  have hq : 1 < q := by
    unfold q
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have h0 : ∀ n, adjointEulerSeries w 1 (s.re:ℂ) n =
      (↑(((2*n:ℕ):ℝ)+1) : ℂ) * (↑(q^(-s.re)) : ℂ)^n := by
    intro n
    have eq : adjointPrimePower w (s.re:ℂ) = (↑(q^(-s.re)) : ℂ) := by
      rw [Complex.ofReal_cpow (zero_lt_one.trans hq).le,Complex.ofReal_neg]
      simp [q,adjointPrimePower]
    simp [adjointEulerSeries,eq,satakeSum]
  let g := fun n : ℕ => (((2*n:ℕ):ℝ)+1) * (q^(-s.re))^n
  have eg : adjointEulerSeries w 1 (s.re:ℂ) = fun n => (g n:ℂ) := by
    funext n
    rw [h0]
    simp only [g,Complex.ofReal_mul,Complex.ofReal_pow]
  have hg := (adjoint_ratio_local w 1 (by simp) (s.re:ℂ) hs).summable
  rw [eg,Complex.summable_ofReal] at hg
  rw [eg,← Complex.ofReal_tsum,Complex.norm_real,Real.norm_eq_abs]
  refine le_trans (Summable.tsum_le_tsum ?_ (adjoint_ratio_local w a ha s hs).summable.norm hg)
    (le_abs_self _)
  intro n
  unfold adjointEulerSeries g
  rw [norm_mul,norm_pow,(adjoint_prime_decay w s hs).1]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold satakeSum
  refine (norm_sum_le _ _).trans ?_
  simp [norm_mul,norm_pow,ha]

/-- Absolute convergence bound independent of the unitary parameters
and of the chosen finite set of good primes. -/
theorem adjoint_ratio_uniform (E : Finset P) (s : ℂ) (hs : 1 < s.re) :
    ∃ C : ℝ, ∀ (a : {w : P // w ∉ E} → ℂˣ), (∀ w, ‖(a w:ℂ)‖ = 1) →
    ∀ T : Finset {w : P // w ∉ E},
      (∏ w ∈ T, ∑' n, ‖adjointEulerSeries w.val (a w) s n‖) ≤ C := by
  obtain ⟨L,Z,_,_,_,_,hp⟩ := adjoint_dirichlet_ratio E (fun _ => 1)
    (fun _ => by simp) (s.re:ℂ) hs
  refine ⟨‖L/Z‖,?_⟩
  intro a ha T
  apply ge_of_tendsto hp.norm
  filter_upwards [eventually_ge_atTop T] with U hu
  let f := fun w : {w : P // w ∉ E} => ∑' n, ‖adjointEulerSeries w.val (a w) s n‖
  refine le_trans (b := ∏ w ∈ U, f w) ?_ ?_
  · rw [← prod_sdiff hu]
    apply le_mul_of_one_le_left (prod_nonneg fun _ _ => tsum_nonneg fun _ => norm_nonneg _)
    refine le_trans (prod_const_one.symm.le : (1:ℝ) ≤ ∏ _w ∈ U \ T, (1:ℝ)) (prod_le_prod (fun _ _ => zero_le_one) ?_)
    intro w _
    unfold f
    have b := (adjoint_ratio_local w.val (a w) (ha w) s hs).summable.norm
    simpa [adjointEulerSeries,satakeSum] using b.le_tsum 0 (fun _ _ => norm_nonneg _)
  · exact prod_le_prod (fun _ _ => tsum_nonneg fun _ => norm_nonneg _)
      (fun w _ => adjoint_ratio_majorant _ _ (ha w) s hs)

end QuadraticTwists.Hilbert.Hecke
