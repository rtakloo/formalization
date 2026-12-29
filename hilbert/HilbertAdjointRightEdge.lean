import HilbertAdjointDirichletRatio
import HilbertAdjointLogBranch
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! §29, lines 6920–6940 and 6950–6959. Form a holomorphic logarithm
by adding the three local logarithms before summation over primes. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter Topology
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F

def adjointLogOne (w : P) (b s : ℂ) := -Complex.log (1 + -(b * adjointPrimePower w s))

theorem adjoint_log_one (w : P) (b : ℂ) (hb : ‖b‖ = 1) :
    DifferentiableOn ℂ (adjointLogOne w b) {s | 1 < s.re} ∧
    ∀ s : ℂ, 1 < s.re →
      Complex.exp (adjointLogOne w b s) = (1-b*adjointPrimePower w s)⁻¹ ∧
      ‖adjointLogOne w b s‖ ≤ (3/2) * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)^(-s.re) := by
  have hq : 2 ≤ (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) := by
    exact_mod_cast (show 2 ≤ Ideal.absNorm w.maximalIdeal.asIdeal from
      NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have h (s : ℂ) (hs : 1 < s.re) : ‖-(b * adjointPrimePower w s)‖ ≤ 1/2 := by
    rw [norm_neg,norm_mul,hb,one_mul,(adjoint_prime_decay w s hs).1]
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (Ideal.absNorm
      w.maximalIdeal.asIdeal:ℝ)) (by linarith : -s.re ≤ -1)).trans ?_
    rw [Real.rpow_neg_one,one_div]
    exact inv_anti₀ (by norm_num) hq
  have slit (s : ℂ) (hs : 1 < s.re) : 1 + -(b * adjointPrimePower w s) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_of_norm_lt_one ((h s hs).trans_lt (by norm_num))
  constructor
  · have hp : Differentiable ℂ (adjointPrimePower w) := by
      have hn : (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ) ≠ 0 := by
        exact_mod_cast (show (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ≠ 0 by linarith)
      exact differentiable_id.neg.const_cpow (.inl hn)
    exact ((differentiableOn_const _ |>.add (hp.differentiableOn.const_mul b).neg).clog slit).neg
  intro s hs
  unfold adjointLogOne
  constructor
  · rw [Complex.exp_neg,Complex.exp_log (Complex.slitPlane_ne_zero (slit s hs)),sub_eq_add_neg]
  · rw [norm_neg]
    simpa only [norm_neg,norm_mul,hb,one_mul,(adjoint_prime_decay w s hs).1] using
      Complex.norm_log_one_add_half_le_self (h s hs)

def adjointLogFactor (w : P) (a : ℂˣ) (s : ℂ) :=
  adjointLogOne w ((a:ℂ)^2) s + adjointLogOne w (((a:ℂ)^2)⁻¹) s + adjointLogOne w 1 s

theorem adjoint_log_factor (w : P) (a : ℂˣ) (ha : ‖(a:ℂ)‖ = 1) :
    DifferentiableOn ℂ (adjointLogFactor w a) {s | 1 < s.re} ∧
    ∀ s : ℂ, 1 < s.re →
      Complex.exp (adjointLogFactor w a s) = adjointEulerFactor w a s ∧
      ‖adjointLogFactor w a s‖ ≤ (9/2) * (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)^(-s.re) := by
  obtain ⟨d,h⟩ := adjoint_log_one w ((a:ℂ)^2) (by simp [norm_pow,ha])
  obtain ⟨d',h'⟩ := adjoint_log_one w (((a:ℂ)^2)⁻¹) (by simp [norm_inv,norm_pow,ha])
  obtain ⟨d0,h0⟩ := adjoint_log_one w 1 norm_one
  refine ⟨(d.add d').add d0,?_⟩
  intro s hs
  unfold adjointLogFactor
  constructor
  · rw [Complex.exp_add,Complex.exp_add,(h s hs).1,(h' s hs).1,(h0 s hs).1,one_mul]
    rfl
  · refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (h0 s hs).2).trans ?_)
    linarith [(h s hs).2,(h' s hs).2]

variable (E : Finset (FinitePlace F)) (a : FinitePlace F → ℂˣ)
    (ha : ∀ w ∉ E, ‖(a w:ℂ)‖ = 1)
local notation "G" => {w : FinitePlace F // w ∉ E}

def adjointLogCap (σ : ℝ) :=
  ∑' w : G, (9/2:ℝ) * (Ideal.absNorm w.val.maximalIdeal.asIdeal : ℝ)^(-σ)

def adjointEulerLog (s : ℂ) :=
  ∑' w : G, adjointLogFactor w.val (a w.val) s

include ha

theorem adjoint_log_majorant (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun w : G => (9/2:ℝ) * (Ideal.absNorm w.val.maximalIdeal.asIdeal : ℝ)^(-σ)) ∧
    ∀ w : G, ∀ s : ℂ, σ ≤ s.re → ‖adjointLogFactor w.val (a w.val) s‖ ≤
      (9/2) * (Ideal.absNorm w.val.maximalIdeal.asIdeal : ℝ)^(-σ) := by
  refine ⟨((good_norm_summable (F:=F) σ hσ).subtype (fun w => w ∉ E)).mul_left _,?_⟩
  intro w s hs
  refine ((adjoint_log_factor w.val _ (ha _ w.property)).2 s (hσ.trans_le hs)).2.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.rpow_le_rpow_of_exponent_le _ (neg_le_neg hs)
  exact_mod_cast (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.val.maximalIdeal).le

theorem adjoint_log_holomorphic :
    DifferentiableOn ℂ (adjointEulerLog E a) {s | 1 < s.re} := by
  intro z hz
  obtain ⟨σ,hσ,hz'⟩ := exists_between (show 1 < z.re from hz)
  obtain ⟨hu,hb⟩ := adjoint_log_majorant E a ha σ hσ
  have ho : IsOpen {w : ℂ | σ < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have h : DifferentiableOn ℂ (adjointEulerLog E a) {w | σ < w.re} := by
    apply Complex.differentiableOn_tsum_of_summable_norm
      (F:=fun w : G => adjointLogFactor w.val (a w.val)) hu _ ho
    · exact fun i w hw => hb i w (le_of_lt hw)
    · exact fun i => (adjoint_log_factor _ _ (ha _ i.property)).1.mono
        (fun _ hw => hσ.trans hw)
  exact (h.differentiableAt (ho.mem_nhds hz')).differentiableWithinAt

theorem adjoint_euler_log_bound (σ : ℝ) (hσ : 1 < σ) (s : ℂ) (hs : σ ≤ s.re) :
    HasProd (fun w : G => adjointEulerFactor w.val (a w.val) s)
      (Complex.exp (adjointEulerLog E a s)) ∧
    ‖adjointEulerLog E a s‖ ≤ adjointLogCap E σ := by
  obtain ⟨hu,hb⟩ := adjoint_log_majorant E a ha σ hσ
  have hf : Summable (fun w : G => adjointLogFactor w.val (a w.val) s) :=
    Summable.of_norm_bounded _ hu (fun w => hb w s hs)
  exact ⟨hf.hasSum.cexp.congr_fun fun w =>
    ((adjoint_log_factor _ _ (ha _ w.property)).2 s (hσ.trans_le hs)).1.symm,
    (norm_tsum_le_tsum_norm hf.norm).trans (hf.norm.tsum_le_tsum (fun w => hb w s hs) hu)⟩

theorem adjoint_right_edge (s : ℂ) (hs : s.re = 2) (L : ℂ)
    (hL : HasProd (fun w : G => adjointEulerFactor w.val (a w.val) s) L) :
    ‖L‖ ≤ Real.exp (adjointLogCap E 2) := by
  obtain ⟨hp,hu⟩ := adjoint_euler_log_bound E a ha 2 one_lt_two s hs.ge
  rw [hL.unique hp,Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hu)

omit ha in
theorem adjoint_tempered_strip (η B ε : ℝ) (hη : 0 < η) (hs : η < 1/8)
    (hb : 0 < B) (he : 0 < ε) :
    ∀ᶠ K : ℝ in atTop, ∀ (a : P → ℂˣ) (L : ℂ → ℂ),
    let S := {z : ℂ | 1-η ≤ z.re ∧ |z.im| ≤ 2*(Real.log K)^2}
    (∀ w ∉ E, ‖(a w:ℂ)‖ = 1) →
    (∀ s : ℂ, 1 < s.re → HasProd (fun w : G => adjointEulerFactor w.val (a w.val) s) (L s)) →
    DifferentiableOn ℂ L S → (∀ z ∈ S, L z ≠ 0) →
    (∀ z ∈ S, ‖L z‖ ≤ K^B) →
    ∀ y : ℂ, 1-η/4 ≤ y.re → |y.im| ≤ (Real.log K)^2 → ‖L y‖ ≤ K^ε := by
  filter_upwards [adjoint_subpower_strip η (adjointLogCap E (3/2)) B ε hη hs hb he] with K hk
  intro a L S ha hp hd hn hu
  exact hk L (adjointEulerLog E a) hd hn hu (adjoint_log_holomorphic E a ha)
    (fun s h => (adjoint_euler_log_bound E a ha s.re h s le_rfl).1.unique (hp s h))
    (fun s h => (adjoint_euler_log_bound E a ha (3/2) (by norm_num) s h).2)

end QuadraticTwists.Hilbert.Hecke
