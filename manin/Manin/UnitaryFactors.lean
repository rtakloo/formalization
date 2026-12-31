import Manin.UnitaryRect
import Manin.UnitaryTail
import Manin.UnitaryLayer

/-! A23. Pointwise separation of the finite local factors on a cylinder. -/

namespace Manin

open NumberField IsDedekindDomain
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}
    {χ : NarrowIdele K →* ℂ}

private noncomputable def cylinderTwist (χ : NarrowIdele K →* ℂ) (s : ℂ) :
    NarrowIdele K →* ℂ where
  toFun x := χ x * (unitaryNorm x : ℂ) ^ s
  map_one' := by
    have h : unitaryNorm (1 : NarrowIdele K) = 1 := by
      simpa only [map_one] using unitaryNorm_principal (1 : Kˣ)
    simp [h]
  map_mul' x y := by
    rw [map_mul, unitaryNorm_mul, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (unitaryNorm_pos x).le (unitaryNorm_pos y).le, mul_mul_mul_comm]

private theorem tail_norm {D : Finset (HeightOneSpectrum (𝓞 K))}
    (x : unitaryKernel D) : unitaryNorm x.val = 1 := by
  rw [unitaryNorm, unitaryArchNorm, x.property.1, map_one, map_one, one_mul]
  unfold unitaryFiniteNorm
  apply finprod_eq_one_of_forall_eq_one
  intro v
  have hv := x.property.2.1 v
  have hn := hv.trans_ne one_ne_zero
  have hu : WithZero.unzero hn = 1 := WithZero.coe_inj.mp ((WithZero.coe_unzero hn).trans hv)
  change (Ideal.absNorm v.asIdeal : ℝ) ^ (WithZero.unzero hn).toAdd = 1
  rw [hu, toAdd_one, zpow_zero]

private theorem tail_twist (ht : UnitaryTail q χ) (s : ℂ) {S : Finset (PrimeAway q)}
    (x : unitaryKernel (unitarySelected S)) : cylinderTwist χ s x.val = 1 := by
  have h : χ x.val = 1 :=
    ht _ x.property.1 x.property.2.1
      (fun v hv => x.property.2.2 v (unitarySelected_mem.mpr (.inl hv)))
  change χ x.val * (unitaryNorm x.val : ℂ) ^ s = 1
  rw [h, tail_norm, Complex.ofReal_one, Complex.one_cpow, one_mul]

private theorem selected_prod (S : Finset (PrimeAway q)) (f : HeightOneSpectrum (𝓞 K) → ℂ) :
    (∏ v ∈ unitarySelected S, f v) =
      (∏ i : ↥(unitaryExtra 1 q), f (narrowPlace i.val)) *
      (∏ i : S, f (narrowPlace i.val)) := by
  have hd : Disjoint ((unitaryExtra 1 q).image narrowPlace) (S.image narrowPlace) := by
    apply Finset.disjoint_left.mpr
    intro v hl hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨r, _, he⟩ := Finset.mem_image.mp hr
    have hv : (narrowPlace p).asIdeal ∣ q.val := (unitaryExtra_mem p).mp hp
    rw [← he] at hv
    exact r.property.2 hv
  rw [unitarySelected, Finset.prod_union hd, Finset.prod_image unitaryPlace_injective.injOn,
    Finset.prod_image unitaryPlace_injective.injOn]
  exact congrArg₂ (· * ·)
    (Finset.prod_coe_sort (unitaryExtra 1 q) (fun p => f (narrowPlace p))).symm
    (Finset.prod_coe_sort S (fun p => f (narrowPlace p))).symm

private theorem joined_test (χ : NarrowIdele K →* ℂ) {S : Finset (PrimeAway q)}
    (a : UnitaryCoordinates S) :
    (∏ᶠ v, unitaryLocalTest q χ v ((unitaryJoin S a).val.2 v)) =
      (∏ i : ↥(unitaryExtra 1 q), unitaryLocalTest q χ (narrowPlace i.val) (a.1.2.1 i).val) *
      (∏ i : S, unitaryLocalTest q χ (narrowPlace i.val) (a.1.2.2 i).val) := by
  let f := fun v => unitaryLocalTest q χ v (unitaryAt v (unitaryJoin S a)).val
  have hs : Function.mulSupport f ⊆ (unitarySelected S : Set _) := by
    intro v hv
    by_contra hn
    have hd : ¬ v.asIdeal ∣ q.val := fun h => hn (unitarySelected_mem.mpr (.inl h))
    have hu : (unitaryAt v (unitaryJoin S a)).val ∈ v.adicCompletionIntegers K :=
      (unitaryJoin_other a v hn).le
    apply hv
    unfold f
    rw [unitary_test_away χ hd, if_pos hu]
  change (∏ᶠ v, f v) = _
  rw [finprod_eq_prod_of_mulSupport_subset _ hs, selected_prod]
  simp only [f, unitaryJoin_left, unitaryJoin_right]

private theorem pack_twist (ψ : NarrowIdele K →* ℂ) {T : Finset (PrimeAway q)}
    (b : UnitaryBlock T) :
    ψ (unitaryPack T b) = ∏ i : T, ψ (unitaryLocal (narrowPlace i.val) (b i)) := by
  change ψ (∏ i : T, unitaryLocal (narrowPlace i.val) (b i)) = _
  rw [map_prod]

private theorem local_prod (q : (Ideal (𝓞 K))⁰) (χ : NarrowIdele K →* ℂ) (s : ℂ)
    {r : (Ideal (𝓞 K))⁰} {T : Finset (PrimeAway r)} (b : UnitaryBlock T) :
    (∏ i : T, unitaryLocalIntegrand q χ (narrowPlace i.val) s (b i)) =
      (∏ i : T, unitaryLocalTest q χ (narrowPlace i.val) (b i).val) *
        cylinderTwist χ s (unitaryPack T b) := by
  rw [pack_twist, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ => mul_assoc _ _ _

theorem unitaryJoin_factors (ht : UnitaryTail q χ) (s : ℂ) {S : Finset (PrimeAway q)}
    (a : UnitaryCoordinates S) :
    (∏ᶠ v, unitaryLocalTest q χ v ((unitaryJoin S a).val.2 v)) * χ (unitaryJoin S a) *
        (unitaryNorm (unitaryJoin S a) : ℂ) ^ s =
      (χ (unitaryInfinityIn K a.1.1) * (unitaryNorm (unitaryInfinityIn K a.1.1) : ℂ) ^ s) *
        ((∏ i : ↥(unitaryExtra 1 q), unitaryLocalIntegrand q χ (narrowPlace i.val) s (a.1.2.1 i)) *
          (∏ i : S, unitaryLocalIntegrand q χ (narrowPlace i.val) s (a.1.2.2 i))) := by
  rw [mul_assoc, joined_test, local_prod, local_prod]
  change _ * cylinderTwist χ s (unitaryInfinityIn K a.1.1 *
    unitaryPack (unitaryExtra 1 q) a.1.2.1 * unitaryPack S a.1.2.2 * a.2.val) =
    cylinderTwist χ s (unitaryInfinityIn K a.1.1) * _
  rw [map_mul, map_mul, map_mul, tail_twist ht, mul_one]
  ac_rfl

end Manin
