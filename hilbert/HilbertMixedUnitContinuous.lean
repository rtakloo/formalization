import HilbertMixedTestMatch
import HilbertFiniteRestricted

/-! §25. Continuity of the mixed test on the local torus times the additive field. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField
open scoped Classical
attribute [local instance] localMeas localBorel localProper
variable {F : Type} [Field F] [NumberField F]
variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  {S : Set (Ideal (𝓞 F))} {K : ℝ} (r : Places S K → ℕ)

theorem mixed_unit_continuous (w : FinitePlace F) (δ : Option (fieldAt w)) (hc : Continuous (τ w)) :
    Continuous (fun p : (fieldAt w)ˣ × fieldAt w => mixedTestAt E τ L r w δ (p.1.val,p.2)) := by
  let X := (fieldAt w)ˣ × fieldAt w
  let M := fun p : X => mixedMatrix p.1.val δ p.2 * rowScale (finiteDelta E τ L w) 1
  have hn (p : X) : (M p).det ≠ 0 := by
    unfold M
    rw [Matrix.det_mul,mixedMatrix_det]
    exact mul_ne_zero (inv_ne_zero p.1.ne_zero)
      (by simp [rowScale,Matrix.det_fin_two,finiteDelta_ne E τ L w])
  have hm : Continuous M := by
    unfold M mixedMatrix
    refine Continuous.mul (Continuous.mul (Continuous.mul ?_ continuous_const) ?_) continuous_const
    · have hi : Continuous (fun p : X => p.1.val⁻¹) :=
        (Units.continuous_val.comp continuous_fst).inv₀ (fun p => p.1.ne_zero)
      apply continuous_matrix
      intro i j
      fin_cases i <;> fin_cases j <;> simp [rowScale,hi] <;> exact continuous_const
    · apply continuous_matrix
      intro i j
      fin_cases i <;> fin_cases j <;> simp [unip] <;> first | exact continuous_const | exact continuous_snd
  let A : X → InvertibleAt w := fun p => ⟨M p,hn p⟩
  have ha : Continuous A := hm.subtype_mk _
  have hp : Continuous (projAt w) := continuous_coinduced_rng
  have ht := (pgl_factor_regular r E (originalTests E τ L) w).1.comp
    ((pglAtHomeo w).continuous.comp (hp.comp ha))
  have h : (fun p : X => mixedTestAt E τ L r w δ (p.1.val,p.2)) =
      fun p : X => τ w p.2 * pglFactor r E (originalTests E τ L) w
        (pglAtHomeo w (projAt w (A p))) := by
    funext p
    rw [pgl_factor_lift]
    rfl
  rw [h]
  exact (hc.comp continuous_snd).mul ht

end QuadraticTwists.Hilbert.Hecke
