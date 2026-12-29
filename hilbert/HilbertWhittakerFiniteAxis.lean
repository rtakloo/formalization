import HilbertPacketModel
import HilbertWhittakerAction

/-! §24. A single finite argument, also at places dividing the
different. All other character factors are one by the conductor
condition at zero. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "U" => AdeleRing (𝓞 F) F

theorem finitePlace_character (ψ : U → ℂ) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (hc : ∀ w, BallConductor (F:=F) w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (hp : ∀ y, ψ y = (∏ᶠ w, τ w (y.2 w.maximalIdeal)) * ∏ j, charOne (archCoord j (y.1 j)))
    (w : FinitePlace F) (y : fieldAt w) :
    ψ (singlePlace w y) = τ w y := by
  have hs : Function.mulSupport (fun v => τ v ((singlePlace w y).2 v.maximalIdeal)) ⊆
      (↑({w} : Finset (FinitePlace F)) : Set (FinitePlace F)) := by
    intro v hv
    apply mem_singleton.mpr
    by_contra hvw
    apply hv
    dsimp only
    rw [single_other w y v hvw]
    exact (hc v).trivial 0 (by rw [norm_zero]; positivity)
  rw [hp,finprod_eq_prod_of_mulSupport_subset _ hs,prod_singleton,single_same]
  change τ w y * (∏ j : InfinitePlace F, charOne (archCoord j 0)) = _
  simp [charOne]

variable (w : FinitePlace F) (y : fieldAt w)
local notation "N" => axisUnipotent (singlePlace w y)

theorem finitePlace_axis_same :
    (N).1 w = localClass (axisUnit y) := by
  change localClass (axisUnit ((singlePlace w y).2 w.maximalIdeal)) = _
  rw [single_same]

theorem finitePlace_axis_other (v : FinitePlace F) (hv : v ≠ w) :
    (N).1 v = 1 := by
  change localClass (axisUnit ((singlePlace w y).2 v.maximalIdeal)) = _
  rw [single_other w y v hv]
  exact congrArg (fun g : TraceGroup F => g.1 v) (axisUnipotent_zero (F:=F))

theorem finitePlace_axis_real : (N).2 = 1 :=
  congrArg Prod.snd (axisUnipotent_zero (F:=F))

theorem finitePlace_axis_truncate (T : Finset (FinitePlace F)) (hw : w ∈ T) :
    finiteTruncate T (N).1 = (N).1 := by
  apply Subtype.ext
  funext v
  by_cases hv : v ∈ T
  · exact truncate_inside T _ v hv
  exact (truncate_outside T _ v hv).trans
    (finitePlace_axis_other w y v (fun h => hv (h.symm ▸ hw))).symm

end QuadraticTwists.Hilbert.Hecke

namespace QuadraticTwists.Hilbert.Hecke
open NumberField
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
variable {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)

theorem finiteAxis_unipotent (y : K) :
    (pglAtHomeo w).symm (localClass (axisUnit y)) = unipAt w y := by
  apply (pglAtHomeo w).injective
  rw [Homeomorph.apply_symm_apply,unipAt,pglAt_lift]
  apply congrArg localClass
  apply Units.ext
  rfl

theorem originalEquiv_unipotent (y : K) :
    originalEquiv w L (localClass (axisUnit y)) = L.P.N y := by
  rw [L.H.unip]
  exact congrArg L.H.e (finiteAxis_unipotent w y)

theorem conjugated_unipotent (y : K) :
    originalEquiv w L ((deltaClass w L)⁻¹ * localClass (axisUnit y) * deltaClass w L) =
      L.P.N (y / L.Δ) := by
  rw [L.H.unip]
  change L.H.e ((pglAtHomeo w).symm _) = _
  apply congrArg L.H.e
  rw [deltaClass,shift_conjugate,finiteAxis_unipotent]
  have h : unipAt w y = projAt w ⟨upperAt w 1 (-y),by
      simp [upperAt,Matrix.det_fin_two]⟩ := by
    unfold unipAt
    apply congrArg (projAt w)
    apply Subtype.ext
    simp [upperAt]
  rw [h,conjugate_upper,neg_div,neg_neg]

/-- The pointwise action is required on the smooth model only.
No evaluation map on arbitrary local Hilbert classes is used. -/
theorem shiftedModel_equivariant {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (a : K → Z →ₗ[ℂ] Z) (W₀ : K → Z →ₗ[ℂ] ℂ)
    (ha : ∀ b z x, x ≠ 0 → W₀ x (a b z) = L.ψ (b*x) * W₀ x z)
    (b : K) (z : Z) :
    W₀ L.Δ⁻¹ (a b z) = τ b * W₀ L.Δ⁻¹ z := by
  have hΔ : L.Δ ≠ 0 := delta_ne w (placeModel w L)
  rw [ha b z _ (inv_ne_zero hΔ),L.hψ,mul_left_comm L.Δ,mul_inv_cancel₀ hΔ,mul_one]

end QuadraticTwists.Hilbert.Hecke
