import Manin.UnitaryExamplePole

/-! Example 9.4. Model the punctured normal fiber over a fixed base
point by a nonzero vector ξ and a nonzero normal coordinate w,
up to simultaneous change of scale. -/
namespace Manin

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

abbrev UnitaryNormalPair (K V : Type*) [Field K] [AddCommGroup V] :=
  Kˣ × {x : V // x ≠ 0}

noncomputable def unitaryNormalScale (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    Setoid (UnitaryNormalPair K V) where
  r p q := ∃ a : Kˣ, q.1 = a * p.1 ∧ q.2.val = (a : K) • p.2.val
  iseqv := by
    constructor
    · intro p
      exact ⟨1,by simp,by simp⟩
    · rintro p q ⟨a,ha,hv⟩
      refine ⟨a⁻¹,by rw [ha,inv_mul_cancel_left],?_⟩
      rw [hv,smul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]
    · rintro p q r ⟨a,ha,hv⟩ ⟨b,hb,hw⟩
      exact ⟨b*a,by rw [hb,ha,mul_assoc],by rw [hw,hv,smul_smul,Units.val_mul]⟩

noncomputable def unitaryNormalVector (p : UnitaryNormalPair K V) : {x : V // x ≠ 0} :=
  ⟨((p.1⁻¹ : Kˣ) : K) • p.2.val,smul_ne_zero (Units.ne_zero _) p.2.property⟩

theorem unitary_example_normal_scale {p q : UnitaryNormalPair K V}
    (h : (unitaryNormalScale K V).r p q) : unitaryNormalVector p = unitaryNormalVector q := by
  obtain ⟨a,ha,hv⟩ := h
  apply Subtype.ext
  simp only [unitaryNormalVector,ha,hv,mul_inv_rev,smul_smul,← Units.val_mul,
    mul_assoc,inv_mul_cancel,mul_one]

noncomputable def unitaryNormalEquiv (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    Quotient (unitaryNormalScale K V) ≃ {x : V // x ≠ 0} where
  toFun := Quotient.lift unitaryNormalVector (fun _ _ => unitary_example_normal_scale)
  invFun x := Quotient.mk _ (1,x)
  left_inv p := by
    refine Quotient.inductionOn p fun q => Quotient.sound ?_
    exact ⟨q.1, (mul_one _).symm,by
      change q.2.val = (q.1 : K) • (((q.1⁻¹ : Kˣ) : K) • q.2.val)
      rw [smul_smul,← Units.val_mul,mul_inv_cancel,Units.val_one,one_smul]⟩
  right_inv x := by
    change unitaryNormalVector ((1 : Kˣ),x) = x
    exact Subtype.ext (by simp [unitaryNormalVector])

theorem unitary_example_normal_leading (c d : K)
    (p : UnitaryNormalPair K (K × K × K)) :
    unitary_example_leading c d ((unitaryNormalEquiv K _ (Quotient.mk _ p)).val) =
      (c*p.2.val.1 + d*p.2.val.2.1) / (p.1 : K) := by
  change unitary_example_leading c d (((p.1⁻¹ : Kˣ) : K) • p.2.val) = _
  rw [map_smul,smul_eq_mul,Units.val_inv_eq_inv_val,div_eq_mul_inv,mul_comm]
  rfl

end Manin
