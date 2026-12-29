import HilbertAdjointTemperedRoots
import HilbertAdjointConvexity
import Mathlib.Analysis.Complex.CauchyIntegral

/-! §29, 6920–6934. The cost of deleting the exceptional places.
Upper and lower products on the logarithm disk are independent of the
ordinate. The convexity strip needs only an upper bound. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter Asymptotics
open scoped Classical Topology
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
set_option maxHeartbeats 1500000

theorem adjoint_one_factor_upper (w : P) (b s : ℂ) (h : ‖b‖ ≤ 1)
    (δ : ℝ) (hs : δ ≤ s.re) :
    ‖1 - b * adjointPrimePower w s‖ ≤ 1 + (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ (-δ) := by
  have hq : 1 < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    change 1 < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hn : ‖adjointPrimePower w s‖ = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ (-s.re) := by
    simpa [adjointPrimePower] using
      Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hq) (-s)
  apply (norm_sub_le _ _).trans
  rw [norm_one,norm_mul,hn]
  exact add_le_add le_rfl ((mul_le_of_le_one_left
    (Real.rpow_nonneg (zero_lt_one.trans hq).le _) h).trans
      (Real.rpow_le_rpow_of_exponent_le hq.le (neg_le_neg hs)))

theorem adjoint_deletion_majorant (E : Finset (FinitePlace F)) (β : FinitePlace F × Fin 3 → ℂ)
    (hb : ∀ j : FinitePlace F × Fin 3, j.1 ∈ E → ‖β j‖ ≤ 1) (δ : ℝ) (s : ℂ) (hs : δ ≤ s.re) :
    ‖adjointDeletion (F:=F) E β s‖ ≤ ∏ w ∈ E, (1 + adjointQ (F:=F) w ^ (-δ))^3 := by
  rw [adjointDeletion, norm_prod, prod_product]
  apply prod_le_prod (fun w _ => prod_nonneg (fun _ _ => norm_nonneg _))
  intro w hw
  simpa only [prod_const,card_univ,Fintype.card_fin] using
    (prod_le_prod (s := (univ : Finset (Fin 3)))
      (fun i _ => norm_nonneg (1 - β (w,i) * adjointPrimePower w s))
      (fun i _ => adjoint_one_factor_upper w (β (w,i)) s (hb (w,i) hw) δ hs))

theorem adjoint_deletion_disk (E : Finset (FinitePlace F)) (β : FinitePlace F × Fin 3 → ℂ)
    (hb : ∀ j : FinitePlace F × Fin 3, j.1 ∈ E → ‖β j‖ ≤ 1) (η t : ℝ) (hη : 0 < 1 - 3*η/4)
    (s : ℂ) (hs : ‖s - (2 + (t:ℂ)*Complex.I)‖ ≤ 1 + 3*η/4) :
    let δ := 1 - 3*η/4
    0 < (∏ w ∈ E, (1 - adjointQ (F:=F) w ^ (-δ))^3) ∧
    (∏ w ∈ E, (1 - adjointQ (F:=F) w ^ (-δ))^3) ≤ ‖adjointDeletion (F:=F) E β s‖ ∧
    ‖adjointDeletion (F:=F) E β s‖ ≤ ∏ w ∈ E, (1 + adjointQ (F:=F) w ^ (-δ))^3 := by
  intro δ
  have lower (w : P) (hw : w ∈ E) (i : Fin 3) :=
    adjoint_root_disk w (β (w,i)) s (hb (w,i) hw) η t hη hs
  have pos (w : P) (hw : w ∈ E) : 0 < 1 - adjointQ (F:=F) w ^ (-δ) := (lower w hw 0).1
  refine ⟨prod_pos (fun w hw => pow_pos (pos w hw) _),?_,
    adjoint_deletion_majorant E β hb δ s ?_⟩
  · rw [adjointDeletion,norm_prod,prod_product]
    apply prod_le_prod (fun w hw => pow_nonneg (pos w hw).le _)
    intro w hw
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      (prod_le_prod (s := (univ : Finset (Fin 3)))
        (fun _ _ => (pos w hw).le) (fun i _ => (lower w hw i).2))
  · have lo := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hs)
    simp at lo
    unfold δ
    linarith

theorem adjoint_deletion_neighborhood (E : Finset (FinitePlace F)) (β : FinitePlace F × Fin 3 → ℂ)
    (hb : ∀ j : FinitePlace F × Fin 3, j.1 ∈ E → ‖β j‖ ≤ 1) (η t : ℝ) (hη : 0 < 1 - 3*η/4) :
    ∃ U : Set ℂ, IsOpen U ∧ Metric.closedBall (2 + (t:ℂ)*Complex.I) (1 + 3*η/4) ⊆ U ∧
      AnalyticOnNhd ℂ (adjointDeletion (F:=F) E β) U ∧
      (∀ s ∈ U, adjointDeletion (F:=F) E β s ≠ 0) ∧
      AnalyticOnNhd ℂ (fun s : ℂ => (adjointDeletion (F:=F) E β s)⁻¹) U := by
  obtain ⟨hol,nz⟩ := adjoint_deletion_control E β hb
  refine ⟨{s : ℂ | 0 < s.re}, isOpen_lt continuous_const Complex.continuous_re, ?_,
    fun s _ => hol.analyticAt s, fun s hs => (nz s hs).1,
    fun s hs => (hol.analyticAt s).inv (nz s hs).1⟩
  intro s hs
  rw [Metric.mem_closedBall, dist_eq_norm] at hs
  have lo := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans hs)
  simp at lo
  change 0 < s.re
  linarith

theorem adjoint_deletion_convexity (E : Finset (FinitePlace F)) (β : FinitePlace F × Fin 3 → ℂ)
    (hb : ∀ j : FinitePlace F × Fin 3, j.1 ∈ E → ‖β j‖ ≤ 1) (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (A B : ℝ) (M : ℕ)
    (order : ∃ c < Real.pi/3, ∃ B₁, f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓
      𝓟 (Complex.re ⁻¹' Set.Ioo (-1) 2)] fun z => Real.exp (B₁ * Real.exp (c * |z.im|)))
    (right : ∀ z : ℂ, z.re = 2 → ‖f z‖ ≤ A)
    (left : ∀ z : ℂ, z.re = -1 → ‖f z‖ ≤ B * (2+|z.im|)^M)
    (s : ℂ) (h1 : -1 ≤ s.re) (h2 : s.re ≤ 2) :
    ‖f s * adjointDeletion (F:=F) E β s‖ ≤
      (max A (B * 2^M) * (∏ w ∈ E, (1 + adjointQ (F:=F) w)^3)) * (5+|s.im|)^M := by
  have up := adjoint_deletion_majorant E β hb (-1) s h1
  simp only [neg_neg, Real.rpow_one] at up
  have hf' := adjoint_strip_convexity f hf A B M order right left s h1 h2
  rw [norm_mul,mul_right_comm (max A (B * 2^M))]
  exact mul_le_mul hf' up (norm_nonneg _) ((norm_nonneg _).trans hf')

end QuadraticTwists.Hilbert.Hecke
