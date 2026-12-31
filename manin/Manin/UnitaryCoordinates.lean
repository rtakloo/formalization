import Manin.UnitaryFront
import Manin.UnitaryKernel
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! Each open cylinder splits topologically as archimedean units,
the omitted and selected local groups, and a compact unit tail. -/

namespace Manin
open NumberField IsDedekindDomain
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

noncomputable def unitaryCylinderGroup (S : Finset (PrimeAway q)) : Subgroup (NarrowIdele K) where
  carrier := unitaryCylinder S
  one_mem' := fun _ _ => map_one _
  mul_mem' := by
    intro x y hx hy P hp
    change Valued.v (x.val.2 (narrowPlace P) * y.val.2 (narrowPlace P)) = 1
    rw [map_mul, hx P hp, hy P hp, one_mul]
  inv_mem' := by
    intro x hx P hp
    let v := narrowPlace P
    have h : Valued.v (unitaryAt v x).val = 1 := hx P hp
    change Valued.v (unitaryAt v x⁻¹).val = 1
    rw [map_inv, Units.val_inv_eq_inv_val, map_inv₀, h, inv_one]

abbrev UnitaryCoordinates (S : Finset (PrimeAway q)) :=
  UnitaryFront S × ↥(unitaryKernel (unitarySelected S))

noncomputable def unitaryJoin (S : Finset (PrimeAway q)) :
    UnitaryCoordinates S →* NarrowIdele K where
  toFun a := unitaryFront S a.1 * a.2.val
  map_one' := by simp
  map_mul' x y := by simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Subgroup.coe_mul]; ac_rfl

theorem unitaryJoin_continuous (S : Finset (PrimeAway q)) : Continuous (unitaryJoin S) :=
  ((unitaryFront_continuous S).comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)

theorem unitaryJoin_arch {S : Finset (PrimeAway q)} (a : UnitaryCoordinates S) :
    (unitaryJoin S a).val.1 = (unitaryInfinityIn K a.1.1).val.1 := by
  change (unitaryFront S a.1).val.1 * a.2.val.val.1 = _
  rw [unitaryFront_arch, a.2.property.1, mul_one]

theorem unitaryJoin_selected {S : Finset (PrimeAway q)} (a : UnitaryCoordinates S)
    (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ unitarySelected S) :
    unitaryAt v (unitaryJoin S a) = unitaryAt v (unitaryFront S a.1) := by
  have h : unitaryAt v a.2.val = 1 := Units.ext (a.2.property.2.2 v hv)
  change unitaryAt v (unitaryFront S a.1 * a.2.val) = _
  rw [map_mul, h, mul_one]

theorem unitaryJoin_other {S : Finset (PrimeAway q)} (a : UnitaryCoordinates S)
    (v : HeightOneSpectrum (𝓞 K)) (hv : v ∉ unitarySelected S) :
    Valued.v ((unitaryJoin S a).val.2 v) = 1 := by
  change Valued.v (unitaryAt v (unitaryFront S a.1 * a.2.val)).val = 1
  rw [map_mul, unitaryFront_other _ _ hv, one_mul]
  exact a.2.property.2.1 v

theorem unitaryRead_join {S : Finset (PrimeAway q)} (a : UnitaryCoordinates S) :
    unitaryRead S (unitaryJoin S a) = a.1 := by
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · change unitaryInfinityOut K (unitaryJoin S a) = a.1.1
    refine Eq.trans ?_ (unitaryInfinityOut_in a.1.1)
    refine Prod.ext (funext fun v => Units.ext ?_) (funext fun v => Units.ext ?_)
    · rw [unitaryInfinityOut_real, unitaryInfinityOut_real, unitaryJoin_arch]
    · rw [unitaryInfinityOut_complex, unitaryInfinityOut_complex, unitaryJoin_arch]
  · exact (unitaryJoin_selected a (narrowPlace i.val)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ i.property))).trans
        (unitaryFront_left _ i)
  · exact (unitaryJoin_selected a (narrowPlace i.val)
      ((unitarySelected_away i.val).mpr i.property)).trans (unitaryFront_right _ i)

private theorem residual {S : Finset (PrimeAway q)} (x : ↥(unitaryCylinderGroup S)) :
    x.val * (unitaryFront S (unitaryRead S x.val))⁻¹ ∈ unitaryKernel (unitarySelected S) := by
  let y := unitaryFront S (unitaryRead S x.val)
  have hsel (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ unitarySelected S) :
      (x.val * y⁻¹).val.2 v = 1 := by
    change (unitaryAt v (x.val * y⁻¹)).val = 1
    rw [map_mul, map_inv, show unitaryAt v y = unitaryAt v x.val from unitaryFront_read _ v hv,
      mul_inv_cancel, Units.val_one]
  refine ⟨?_, ?_, hsel⟩
  · have hy : y.val.1 = x.val.val.1 := (unitaryFront_arch _).trans (unitaryInfinityIn_out _)
    change x.val.val.1 * y.inv.1 = 1
    rw [← hy]
    exact congrArg (fun b : AdeleRing (𝓞 K) K => b.1) y.val_inv
  · intro v
    by_cases hv : v ∈ unitarySelected S
    · rw [hsel v hv, map_one]
    have ha : ¬ v.asIdeal ∣ q.val := fun h => hv (unitarySelected_mem.mpr (.inl h))
    let P : PrimeAway q := ⟨v.asIdeal, v.prime, ha⟩
    have hp : P ∉ S := fun h => hv ((unitarySelected_away P).mpr h)
    change Valued.v (unitaryAt v (x.val * y⁻¹)).val = 1
    rw [map_mul, map_inv, show unitaryAt v y = 1 from unitaryFront_other _ v hv,
      inv_one, mul_one]
    exact x.property P hp

noncomputable def unitaryCoordinates (S : Finset (PrimeAway q)) :
    UnitaryCoordinates S ≃ₜ* ↥(unitaryCylinderGroup S) where
  toFun a := ⟨unitaryJoin S a, fun P hp =>
    unitaryJoin_other a (narrowPlace P) (mt (unitarySelected_away P).mp hp)⟩
  invFun x := (unitaryRead S x.val, ⟨_, residual x⟩)
  map_mul' x y := Subtype.ext (map_mul (unitaryJoin S) x y)
  left_inv a := by
    refine Prod.ext (unitaryRead_join a) (Subtype.ext ?_)
    change unitaryJoin S a * (unitaryFront S (unitaryRead S (unitaryJoin S a)))⁻¹ = a.2.val
    rw [unitaryRead_join]
    change unitaryFront S a.1 * a.2.val * (unitaryFront S a.1)⁻¹ = _
    rw [mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]
  right_inv x := by
    apply Subtype.ext
    change unitaryFront S (unitaryRead S x.val) *
      (x.val * (unitaryFront S (unitaryRead S x.val))⁻¹) = x.val
    rw [mul_comm, mul_assoc, inv_mul_cancel, mul_one]
  continuous_toFun := (unitaryJoin_continuous S).subtype_mk _
  continuous_invFun := by
    have h := (unitaryRead_continuous S).comp (continuous_subtype_val
      (p := fun x => x ∈ unitaryCylinderGroup S))
    exact h.prodMk ((continuous_subtype_val.mul ((unitaryFront_continuous S).comp h).inv).subtype_mk _)

end Manin
