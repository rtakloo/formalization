import HilbertMixedPiIntegral
import HilbertMixedPlancherelFinite

/-! §24. Restrict the product weight to the positive total sign. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory

theorem mixed_sign_integral {ι : Type} [Fintype ι] {X : ι → Type}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (A e : ∀ i, X i → ℂ) (s : ℂ) (hs : s^2 = 1) (he : ∀ i x, (e i x)^2 = 1)
    (ha : ∀ i, Integrable (A i) (μ i))
    (hw : ∀ i, Integrable (fun x => A i x * e i x) (μ i)) :
    let f := fun x : ∀ i, X i =>
      if s * ∏ i, e i (x i) = 1 then ∏ i, A i (x i) else (0:ℂ)
    Integrable f (Measure.pi μ) ∧
      (∏ i, ∫ x, A i x ∂μ i) + s * (∏ i, ∫ x, A i x * e i x ∂μ i) =
        2 * ∫ x, f x ∂Measure.pi μ := by
  intro f
  obtain ⟨hi,hi'⟩ := mixed_pi_integral μ A ha
  obtain ⟨hj,hj'⟩ := mixed_pi_integral μ (fun i x => A i x * e i x) hw
  have h (x : ∀ i, X i) : (∏ i, A i (x i)) + s * (∏ i, A i (x i) * e i (x i)) =
      2 * f x := by
    have hu : (s * ∏ i, e i (x i))^2 = 1 := by
      rw [mul_pow,hs,one_mul,← Finset.prod_pow]
      exact Finset.prod_eq_one fun i _ => he i _
    rw [Finset.prod_mul_distrib, mul_left_comm s, ← mul_one_add]
    unfold f
    rcases sq_eq_one_iff.mp hu with hp|hp
    · rw [if_pos hp,hp]; ring
    · rw [if_neg (by rw [hp]; norm_num),hp]; ring
  constructor
  · refine ((hi.add (hj.const_mul s)).div_const 2).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply,h]
    ring
  rw [← hi',← hj',← integral_const_mul,← integral_add hi (hj.const_mul s)]
  simp_rw [h,integral_const_mul]

end QuadraticTwists.Hilbert.Hecke
