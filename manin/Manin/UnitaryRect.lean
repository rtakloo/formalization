import Manin.UnitaryCoordinates

/-! Product coordinates for the normalization box and the local insertions. -/

namespace Manin
open NumberField IsDedekindDomain Set
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

def unitaryRealAnnulus : Set ℝˣ := {x | |x.val| ∈ Icc 1 (Real.exp 1)}
def unitaryComplexAnnulus : Set ℂˣ := {x | ‖x.val‖ ∈ Icc 1 (Real.exp 1)}

def unitaryBlockBox (S : Finset (PrimeAway q)) : Set (UnitaryBlock S) :=
  univ.pi fun _ => {u | Valued.v u.val = 1}

def unitaryRect (S : Finset (PrimeAway q)) : Set (UnitaryCoordinates S) :=
  (((univ.pi fun _ => unitaryRealAnnulus) ×ˢ (univ.pi fun _ => unitaryComplexAnnulus)) ×ˢ
    (unitaryBlockBox (unitaryExtra 1 q) ×ˢ unitaryBlockBox S)) ×ˢ univ

theorem unitaryBox_subset (S : Finset (PrimeAway q)) :
    unitaryBox K ⊆ unitaryCylinder S := fun _ hx P _ => hx.1 (narrowPlace P)

theorem unitaryJoin_left {S : Finset (PrimeAway q)} (a : UnitaryCoordinates S)
    (i : ↥(unitaryExtra 1 q)) : unitaryAt (narrowPlace i.val) (unitaryJoin S a) = a.1.2.1 i :=
  (unitaryJoin_selected a _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ i.property))).trans
    (unitaryFront_left _ i)

theorem unitaryJoin_right {S : Finset (PrimeAway q)} (a : UnitaryCoordinates S)
    (i : S) : unitaryAt (narrowPlace i.val) (unitaryJoin S a) = a.1.2.2 i :=
  (unitaryJoin_selected a _ ((unitarySelected_away i.val).mpr i.property)).trans
    (unitaryFront_right _ i)

theorem unitaryJoin_box (S : Finset (PrimeAway q)) :
    unitaryJoin S ⁻¹' unitaryBox K = unitaryRect S := by
  ext a
  simp only [unitaryBox, mem_preimage, mem_setOf_eq, unitaryJoin_arch, unitaryInfinityIn_mixed,
    unitaryRect, mem_prod, unitaryBlockBox, mem_pi, mem_univ, forall_true_left, and_true,
    unitaryRealAnnulus, unitaryComplexAnnulus]
  constructor
  · rintro ⟨hu, hr, hc⟩
    refine ⟨⟨hr, hc⟩, fun i => ?_, fun i => ?_⟩
    · rw [← unitaryJoin_left a i]
      exact hu _
    · rw [← unitaryJoin_right a i]
      exact hu _
  · rintro ⟨⟨hr, hc⟩, hl, hs⟩
    refine ⟨fun v => ?_, hr, hc⟩
    by_cases hv : v ∈ unitarySelected S
    · change Valued.v (unitaryAt v (unitaryJoin S a)).val = 1
      rcases Finset.mem_union.mp hv with h | h
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
        rw [unitaryJoin_left a (⟨p, hp⟩ : ↥(unitaryExtra 1 q))]
        exact hl ⟨p, hp⟩
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
        rw [unitaryJoin_right a (⟨p, hp⟩ : S)]
        exact hs ⟨p, hp⟩
    · exact unitaryJoin_other a v hv

theorem unitaryJoin_omitted (S : Finset (PrimeAway q)) (i : ↥(unitaryExtra 1 q))
    (u : ((narrowPlace i.val).adicCompletion K)ˣ) :
    unitaryJoin S ((1, Pi.mulSingle i u, 1), 1) = unitaryLocal (narrowPlace i.val) u := by
  change unitaryInfinityIn K 1 * unitaryPack (unitaryExtra 1 q) (Pi.mulSingle i u) *
    unitaryPack S 1 * 1 = _
  rw [unitaryPack_single, map_one, map_one, one_mul, mul_one, mul_one]

theorem unitaryJoin_additional (S : Finset (PrimeAway q)) (i : S)
    (u : ((narrowPlace i.val).adicCompletion K)ˣ) :
    unitaryJoin S ((1, 1, Pi.mulSingle i u), 1) = unitaryLocal (narrowPlace i.val) u := by
  change unitaryInfinityIn K 1 * unitaryPack (unitaryExtra 1 q) 1 *
    unitaryPack S (Pi.mulSingle i u) * 1 = _
  rw [unitaryPack_single, map_one, map_one, one_mul, one_mul, mul_one]

theorem unitaryJoin_infinity (S : Finset (PrimeAway q)) (a : UnitaryInfinity K) :
    unitaryJoin S ((a, 1, 1), 1) = unitaryInfinityIn K a := by
  change unitaryInfinityIn K a * unitaryPack (unitaryExtra 1 q) 1 * unitaryPack S 1 * 1 = _
  rw [map_one, map_one, mul_one, mul_one, mul_one]

/-- Product coordinates and the specified normalization box on the open subgroup. -/
theorem unitary_cylinder_coordinates (S : Finset (PrimeAway q))
    (hl : ∀ v : HeightOneSpectrum (𝓞 K),
      IsCompact (v.adicCompletionIntegers K : Set (v.adicCompletion K))) :
    IsOpen (unitaryCylinder S) ∧ CompactSpace ↥(unitaryKernel (unitarySelected S)) ∧
    ∃ e : UnitaryCoordinates S ≃ₜ* ↥(unitaryCylinderGroup S),
      (∀ a, (e a).val = unitaryJoin S a) ∧
      (fun a => (e a).val) ⁻¹' unitaryBox K = unitaryRect S :=
  ⟨unitaryCylinder_open S, unitaryKernel_compact _ hl, unitaryCoordinates S,
    fun _ => rfl, unitaryJoin_box S⟩

end Manin
