import Manin.UnitaryStrata
import Manin.UnitaryExhaust

/-! Continuous projections and products of distinct local insertions. -/
namespace Manin
open NumberField IsDedekindDomain
open scoped Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]
    {q : (Ideal (𝓞 K))⁰}

noncomputable def unitaryAt (v : HeightOneSpectrum (𝓞 K)) :
    NarrowIdele K →* (v.adicCompletion K)ˣ where
  toFun x := ⟨x.val.2 v, x.inv.2 v,
    congrArg (fun a : AdeleRing (𝓞 K) K => a.2 v) x.val_inv,
    congrArg (fun a : AdeleRing (𝓞 K) K => a.2 v) x.inv_val⟩
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

theorem unitaryAt_continuous (v : HeightOneSpectrum (𝓞 K)) :
    Continuous (unitaryAt v) := by
  apply Units.isEmbedding_val₀.continuous_iff.mpr
  have hf : Continuous (fun x : NarrowIdele K => x.val.2) := Units.continuous_val.snd
  exact ((continuous_apply (π := fun w : HeightOneSpectrum (𝓞 K) => w.adicCompletion K) v).comp
    RestrictedProduct.continuous_coe).comp hf

theorem unitaryPlace_injective : Function.Injective (narrowPlace (q := q)) :=
  fun _ _ h => Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)

abbrev UnitaryBlock (S : Finset (PrimeAway q)) :=
  ∀ i : S, ((narrowPlace i.val).adicCompletion K)ˣ

noncomputable def unitaryPack (S : Finset (PrimeAway q)) : UnitaryBlock S →* NarrowIdele K where
  toFun y := ∏ i : S, unitaryLocal (narrowPlace i.val) (y i)
  map_one' := by simp
  map_mul' _ _ := by simp [Finset.prod_mul_distrib]

theorem unitaryPack_continuous (S : Finset (PrimeAway q)) : Continuous (unitaryPack S) :=
  continuous_finset_prod _ fun i _ => (unitaryLocal_continuous _).comp (continuous_apply i)

theorem unitaryAt_pack {S : Finset (PrimeAway q)} (y : UnitaryBlock S) (i : S) :
    unitaryAt (narrowPlace i.val) (unitaryPack S y) = y i := by
  change unitaryAt _ (∏ j : S, unitaryLocal (narrowPlace j.val) (y j)) = _
  rw [map_prod, Finset.prod_eq_single i]
  · exact Units.ext (unitaryLocal_same _ _)
  · intro j _ h
    exact Units.ext (unitaryLocal_ne _ _ (fun e => h (Subtype.ext (unitaryPlace_injective e.symm))))
  · simp

theorem unitaryAt_outside {S : Finset (PrimeAway q)} (y : UnitaryBlock S)
    (v : HeightOneSpectrum (𝓞 K)) (h : ∀ i : S, v ≠ narrowPlace i.val) :
    unitaryAt v (unitaryPack S y) = 1 := by
  change unitaryAt v (∏ j : S, unitaryLocal (narrowPlace j.val) (y j)) = _
  rw [map_prod]
  exact Finset.prod_eq_one fun i _ => Units.ext (unitaryLocal_ne _ _ (h i))

theorem unitaryPack_single (S : Finset (PrimeAway q)) (i : S)
    (u : ((narrowPlace i.val).adicCompletion K)ˣ) :
    unitaryPack S (Pi.mulSingle i u) = unitaryLocal (narrowPlace i.val) u := by
  change (∏ j : S, unitaryLocal (narrowPlace j.val)
    ((Pi.mulSingle i u : UnitaryBlock S) j)) = _
  rw [Finset.prod_eq_single i]
  · rw [Pi.mulSingle_eq_same]
  · intro j _ h
    rw [Pi.mulSingle_eq_of_ne h, map_one]
  · simp

theorem unitaryPack_infinite {S : Finset (PrimeAway q)} (y : UnitaryBlock S) :
    (unitaryPack S y).val.1 = 1 := by
  let f : NarrowIdele K →* InfiniteAdeleRing K :=
    { toFun := fun x => x.val.1, map_one' := rfl, map_mul' := fun _ _ => rfl }
  change f (∏ j : S, unitaryLocal (narrowPlace j.val) (y j)) = _
  rw [map_prod]
  exact Finset.prod_eq_one fun _ _ => rfl

noncomputable def unitarySelected (S : Finset (PrimeAway q)) : Finset (HeightOneSpectrum (𝓞 K)) :=
  (unitaryExtra 1 q).image narrowPlace ∪ S.image narrowPlace

theorem unitarySelected_mem {S : Finset (PrimeAway q)} {v : HeightOneSpectrum (𝓞 K)} :
    v ∈ unitarySelected S ↔ v.asIdeal ∣ q.val ∨ ∃ P ∈ S, narrowPlace P = v := by
  rw [unitarySelected, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  apply or_congr_left
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (unitaryExtra_mem p).mp hp
  · intro h
    let p : PrimeAway (1 : (Ideal (𝓞 K))⁰) :=
      ⟨v.asIdeal, v.prime, fun e => v.prime.not_unit (isUnit_of_dvd_one e)⟩
    exact ⟨p, (unitaryExtra_mem p).mpr h, rfl⟩

theorem unitarySelected_away {S : Finset (PrimeAway q)} (P : PrimeAway q) :
    narrowPlace P ∈ unitarySelected S ↔ P ∈ S := by
  rw [unitarySelected_mem, or_iff_right (show ¬ (narrowPlace P).asIdeal ∣ q.val from P.property.2)]
  exact ⟨fun ⟨p, h, e⟩ => unitaryPlace_injective e ▸ h, fun h => ⟨P, h, rfl⟩⟩

end Manin
