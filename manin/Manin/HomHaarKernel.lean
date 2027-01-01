import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Prod

/-! Proposition 13.1, Step 4. A measurable section t of the logarithm
L : H → A splits the stabilizer as a product of A and the kernel of L.
Right translation becomes a skew product in the coordinates h = k t(r),
so the product of da and a right-invariant measure on the kernel gives
a right-invariant measure on the stabilizer. -/

namespace Manin
open MeasureTheory

variable {H A : Type*} [Group H] [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableInv H]
    [AddCommGroup A] [MeasurableSpace A] (L : H →* Multiplicative A)

omit [MeasurableSpace H] [MeasurableMul₂ H] [MeasurableInv H] [MeasurableSpace A] in
/-- Dividing by the section at the logarithm lands in the kernel. -/
theorem hom_haar_kernel_mem {t : A → H} (hLt : ∀ r, (L (t r)).toAdd = r) (h : H) :
    h * (t (L h).toAdd)⁻¹ ∈ L.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
  exact (congrArg Multiplicative.ofAdd (hLt (L h).toAdd)).symm

/-- The coordinates h = k t(r) on the stabilizer, with r the logarithm of h. -/
def homHaarEquiv (hL : Measurable fun h => (L h).toAdd) {t : A → H} (ht : Measurable t)
    (hLt : ∀ r, (L (t r)).toAdd = r) : A × L.ker ≃ᵐ H where
  toFun x := x.2.val * t x.1
  invFun h := ((L h).toAdd, ⟨h * (t (L h).toAdd)⁻¹, hom_haar_kernel_mem L hLt h⟩)
  left_inv := by
    rintro ⟨r, k, hk⟩
    have h1 : (L (k * t r)).toAdd = r := by
      rw [map_mul, MonoidHom.mem_ker.mp hk, one_mul, hLt]
    refine Prod.ext h1 (Subtype.ext ?_)
    change k * t r * (t (L (k * t r)).toAdd)⁻¹ = k
    rw [h1, mul_inv_cancel_right]
  right_inv h := inv_mul_cancel_right _ _
  measurable_toFun := (measurable_subtype_coe.comp measurable_snd).mul (ht.comp measurable_fst)
  measurable_invFun := hL.prodMk ((measurable_id.mul (ht.comp hL).inv).subtype_mk)

@[simp] theorem hom_haar_equiv_apply (hL : Measurable fun h => (L h).toAdd) {t : A → H}
    (ht : Measurable t) (hLt : ∀ r, (L (t r)).toAdd = r) (x : A × L.ker) :
    homHaarEquiv L hL ht hLt x = x.2.val * t x.1 := rfl

/-- The image of da × dk under (r,k) ↦ k t(r). -/
noncomputable def homHaarMeasure (da : Measure A) (muK : Measure L.ker) (t : A → H) :
    Measure H :=
  (da.prod muK).map fun x => x.2.val * t x.1

variable [MeasurableAdd A] (da : Measure A) [SFinite da] [da.IsAddRightInvariant]
    (muK : Measure L.ker) [SFinite muK] [muK.IsMulRightInvariant]

/-- Step B1: right invariance of da × dk, without any hypothesis on the
modular character. -/
theorem hom_haar_right_invariant (hL : Measurable fun h => (L h).toAdd) {t : A → H}
    (ht : Measurable t) (hLt : ∀ r, (L (t r)).toAdd = r) :
    (homHaarMeasure L da muK t).IsMulRightInvariant := by
  constructor
  intro h
  have hc : ∀ r, t r * h * (t (r + (L h).toAdd))⁻¹ ∈ L.ker := by
    intro r
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, mul_inv_eq_one]
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, hLt, hLt]
  have hcm : Measurable fun r => t r * h * (t (r + (L h).toAdd))⁻¹ :=
    (ht.mul_const h).mul (ht.comp (measurable_add_const _)).inv
  have hm : Measurable fun x : A × L.ker => x.2.val * t x.1 :=
    (homHaarEquiv L hL ht hLt).measurable
  have hS : MeasurePreserving
      (fun x : A × L.ker => (x.1 + (L h).toAdd,
        x.2 * (⟨t x.1 * h * (t (x.1 + (L h).toAdd))⁻¹, hc x.1⟩ : L.ker)))
      (da.prod muK) (da.prod muK) := by
    refine (measurePreserving_add_right da (L h).toAdd).skew_product
      (g := fun r k => k * (⟨t r * h * (t (r + (L h).toAdd))⁻¹, hc r⟩ : L.ker)) ?_
      (Filter.Eventually.of_forall fun r => ?_)
    · exact ((measurable_subtype_coe.comp measurable_snd).mul
        (hcm.comp measurable_fst)).subtype_mk
    · exact map_mul_right_eq_self muK _
  unfold homHaarMeasure
  rw [Measure.map_map (measurable_mul_const h) hm]
  conv_rhs => rw [← hS.map_eq, Measure.map_map hm hS.measurable]
  congr 1
  funext x
  simp only [Function.comp_apply, Subgroup.coe_mul, mul_assoc, inv_mul_cancel, mul_one]

end Manin
