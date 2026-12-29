import HilbertDifferentHaar
import Mathlib.MeasureTheory.Integral.Pi

/-! §25, v1 lines 5700–5735. At a fixed finite stage, distribute the
single volume factor into the exceptional additive measures. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical ENNReal
set_option maxHeartbeats 600000
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F]

theorem mixed_split_pi {𝕜 : Type} [RCLike 𝕜] (T : Finset (FinitePlace F))
    (m : ∀ w : (FinitePlace F), Measure (fieldAt w × fieldAt w)) [∀ w, SigmaFinite (m w)]
    (f : ∀ w : (FinitePlace F), fieldAt w × fieldAt w → 𝕜) :
    (∫ p : ∀ w : T, fieldAt w.val × fieldAt w.val, ∏ w : T, f w.val (p w)
      ∂Measure.pi (fun w : T => m w.val)) =
    ∏ w ∈ T, ∫ p, f w p ∂m w := by
  letI : ∀ w : T, MeasureSpace (fieldAt w.val × fieldAt w.val) := fun w => ⟨m w.val⟩
  letI : ∀ w : T, SigmaFinite (volume : Measure (fieldAt w.val × fieldAt w.val)) :=
    fun w => inferInstanceAs (SigmaFinite (m w.val))
  exact (integral_fintype_prod_eq_prod T (fun w : T => f w.val)).trans
    (prod_attach T (fun w => ∫ p, f w p ∂m w))

variable (d : (FinitePlace F) → ℕ) (ν : ∀ w : (FinitePlace F), Measure (fieldAt w)) [∀ w, SigmaFinite (ν w)]

def mixedSplitPair (w : (FinitePlace F)) :=
  ((ν w).restrict ({0}ᶜ : Set (fieldAt w))).prod (localHaar w.maximalIdeal)

def mixedSplitExceptional (w : (FinitePlace F)) :=
  ((ν w).restrict ({0}ᶜ : Set (fieldAt w))).prod
    (differentScale d w • localHaar w.maximalIdeal)

theorem mixed_split_additive (w : (FinitePlace F)) :
    mixedSplitExceptional d ν w = differentScale d w • mixedSplitPair ν w := by
  haveI : SigmaFinite (differentScale d w • localHaar w.maximalIdeal) := by
    apply Measure.sigmaFinite_of_le (localHaar w.maximalIdeal)
    intro s
    rw [Measure.smul_apply,smul_eq_mul]
    exact mul_le_of_le_one_left bot_le (different_range d w).2
  unfold mixedSplitExceptional mixedSplitPair
  apply Measure.prod_eq
  intro s t _ _
  rw [Measure.smul_apply,Measure.prod_prod,Measure.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem mixed_split_scalar {𝕜 : Type} [RCLike 𝕜] (E T : Finset (FinitePlace F)) (h : E ⊆ T)
    (f : ∀ w : (FinitePlace F), fieldAt w × fieldAt w → 𝕜) :
    (∫ p : ∀ w : T, fieldAt w.val × fieldAt w.val, ∏ w : T, f w.val (p w)
      ∂((∏ w ∈ E, differentScale d w) • Measure.pi (fun w : T => mixedSplitPair ν w.val))) =
    (∫ p : ∀ w : E, fieldAt w.val × fieldAt w.val, ∏ w : E, f w.val (p w)
      ∂Measure.pi (fun w : E => mixedSplitExceptional d ν w.val)) *
    (∫ p : ∀ w : ↥(T \ E), fieldAt w.val × fieldAt w.val, ∏ w : ↥(T \ E), f w.val (p w)
      ∂Measure.pi (fun w : ↥(T \ E) => mixedSplitPair ν w.val)) := by
  haveI : ∀ w, SigmaFinite (mixedSplitPair ν w) := fun w => by
    unfold mixedSplitPair
    infer_instance
  haveI : ∀ w, SigmaFinite (mixedSplitExceptional d ν w) := fun w => by
    rw [mixed_split_additive]
    apply Measure.sigmaFinite_of_le (mixedSplitPair ν w)
    intro s
    rw [Measure.smul_apply,smul_eq_mul]
    exact mul_le_of_le_one_left bot_le (different_range d w).2
  rw [integral_smul_measure,mixed_split_pi T (mixedSplitPair ν) f,
    mixed_split_pi E (mixedSplitExceptional d ν) f,mixed_split_pi (T \ E) (mixedSplitPair ν) f]
  simp_rw [mixed_split_additive,integral_smul_measure,RCLike.real_smul_eq_coe_mul]
  rw [ENNReal.toReal_prod,RCLike.ofReal_prod,prod_mul_distrib,mul_assoc,
    mul_comm (∏ w ∈ E, ∫ p, f w p ∂mixedSplitPair ν w),prod_sdiff h]

theorem mixed_exceptional_split (E T : Finset (FinitePlace F)) (h : E ⊆ T)
    (f : ∀ w : (FinitePlace F), fieldAt w × fieldAt w → ℂ) :
    let g := fun (S : Finset (FinitePlace F)) (p : ∀ w : S, fieldAt w.val × fieldAt w.val) =>
      ∏ w : S, f w.val (p w)
    let μ := (∏ w ∈ E, differentScale d w) • Measure.pi (fun w : T => mixedSplitPair ν w.val)
    let η := Measure.pi (fun w : E => mixedSplitExceptional d ν w.val)
    let ρ := Measure.pi (fun w : ↥(T \ E) => mixedSplitPair ν w.val)
    (∫ p, g T p ∂μ) = (∫ p, g E p ∂η) * (∫ p, g (T \ E) p ∂ρ) ∧
    (∫ p, ‖g T p‖ ∂μ) = (∫ p, ‖g E p‖ ∂η) * (∫ p, ‖g (T \ E) p‖ ∂ρ) := by
  intro g μ η ρ
  refine ⟨mixed_split_scalar d ν E T h f,?_⟩
  simp only [g,norm_prod]
  exact mixed_split_scalar d ν E T h (fun w p => ‖f w p‖)

end QuadraticTwists.Hilbert.Hecke
