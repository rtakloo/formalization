import Manin.UnitaryComponents

/-! A21. The archimedean factor of the idèle group and its continuous splitting. -/

namespace Manin

open NumberField InfinitePlace InfinitePlace.Completion IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

abbrev UnitaryInfinity (K : Type) [Field K] [NumberField K] :=
  ({v : InfinitePlace K // IsReal v} → ℝˣ) × ({v : InfinitePlace K // IsComplex v} → ℂˣ)

private noncomputable def mixedVal (K : Type) [Field K] [NumberField K] :
    (UnitaryInfinity K) →* mixedEmbedding.mixedSpace K where
  toFun y := (fun v => (y.1 v).val, fun v => (y.2 v).val)
  map_one' := rfl
  map_mul' _ _ := rfl

noncomputable def unitaryInfinityIn (K : Type) [Field K] [NumberField K] :
    (UnitaryInfinity K) →* NarrowIdele K :=
  MonoidHom.toHomUnits
    { toFun := fun y => ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (mixedVal K y), 1)
      map_one' := by rw [map_one, map_one]; rfl
      map_mul' := fun x y => by rw [map_mul, map_mul]; exact Prod.ext rfl (one_mul 1).symm }

private theorem continuous_mixed_symm (K : Type) [Field K] [NumberField K] :
    Continuous (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm := by
  let f := (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm
  have he (y : mixedEmbedding.mixedSpace K) :
      InfiniteAdeleRing.ringEquiv_mixedSpace K (f y) = y :=
    (InfiniteAdeleRing.ringEquiv_mixedSpace K).apply_symm_apply y
  change Continuous (fun y => (f y : (v : InfinitePlace K) → v.Completion))
  apply continuous_pi
  intro v
  by_cases hv : IsReal v
  · apply (isometry_extensionEmbedding_of_isReal hv).comp_continuous_iff.mp
    have h (y : mixedEmbedding.mixedSpace K) :
        extensionEmbeddingOfIsReal hv (f y v) = y.1 ⟨v, hv⟩ :=
      congrFun (congrArg Prod.fst (he y)) ⟨v, hv⟩
    simp only [Function.comp_def, h]
    exact (continuous_apply (π := fun _ : {w : InfinitePlace K // IsReal w} => ℝ)
      ⟨v, hv⟩).comp continuous_fst
  · apply (isometry_extensionEmbedding v).comp_continuous_iff.mp
    have h (y : mixedEmbedding.mixedSpace K) : extensionEmbedding v (f y v) =
        y.2 ⟨v, not_isReal_iff_isComplex.mp hv⟩ :=
      congrFun (congrArg Prod.snd (he y)) ⟨v, not_isReal_iff_isComplex.mp hv⟩
    simp only [Function.comp_def, h]
    exact (continuous_apply (π := fun _ : {w : InfinitePlace K // IsComplex w} => ℂ)
      ⟨v, not_isReal_iff_isComplex.mp hv⟩).comp continuous_snd

theorem unitaryInfinityIn_continuous (K : Type) [Field K] [NumberField K] :
    Continuous (unitaryInfinityIn K) := by
  have hm : Continuous (mixedVal K) := by
    change Continuous (fun y : UnitaryInfinity K =>
      (fun v => (y.1 v).val, fun v => (y.2 v).val))
    refine Continuous.prodMk (continuous_pi fun v => ?_) (continuous_pi fun v => ?_)
    · exact Units.continuous_val.comp ((continuous_apply
        (π := fun _ : {w : InfinitePlace K // IsReal w} => ℝˣ) v).comp continuous_fst)
    · exact Units.continuous_val.comp ((continuous_apply
        (π := fun _ : {w : InfinitePlace K // IsComplex w} => ℂˣ) v).comp continuous_snd)
  have ha : Continuous (fun y => (unitaryInfinityIn K y).val) :=
    ((continuous_mixed_symm K).comp hm).prodMk (continuous_const (y := (1 : FiniteAdeleRing (𝓞 K) K)))
  exact Units.continuous_iff.mpr ⟨ha, ha.comp continuous_inv⟩

noncomputable def unitaryInfinityOut (K : Type) [Field K] [NumberField K] :
    NarrowIdele K →* UnitaryInfinity K :=
  let m : NarrowIdele K →* mixedEmbedding.mixedSpace K :=
    (InfiniteAdeleRing.ringEquiv_mixedSpace K).toMonoidHom.comp
      ((MonoidHom.fst _ _).comp (Units.coeHom _))
  (Pi.monoidHom fun v : {w : InfinitePlace K // IsReal w} => MonoidHom.toHomUnits
    ((Pi.evalMonoidHom (fun _ => ℝ) v).comp ((MonoidHom.fst _ _).comp m))).prod
    (Pi.monoidHom fun v : {w : InfinitePlace K // IsComplex w} => MonoidHom.toHomUnits
      ((Pi.evalMonoidHom (fun _ => ℂ) v).comp ((MonoidHom.snd _ _).comp m)))

theorem unitaryInfinityOut_real (x : NarrowIdele K) (v : {v : InfinitePlace K // IsReal v}) :
    ((unitaryInfinityOut K x).1 v).val =
      (InfiniteAdeleRing.ringEquiv_mixedSpace K x.val.1).1 v := rfl

theorem unitaryInfinityOut_complex (x : NarrowIdele K) (v : {v : InfinitePlace K // IsComplex v}) :
    ((unitaryInfinityOut K x).2 v).val =
      (InfiniteAdeleRing.ringEquiv_mixedSpace K x.val.1).2 v := rfl

theorem unitaryInfinityOut_continuous (K : Type) [Field K] [NumberField K] :
    Continuous (unitaryInfinityOut K) := by
  have hf : Continuous (fun x : NarrowIdele K => x.val.1) := Units.continuous_val.fst
  refine continuous_prodMk.mpr ⟨continuous_pi fun v => ?_, continuous_pi fun v => ?_⟩
  · have h : Continuous (fun x : InfiniteAdeleRing K =>
        (InfiniteAdeleRing.ringEquiv_mixedSpace K x).1 v) :=
      (isometry_extensionEmbedding_of_isReal v.2).continuous.comp
        (continuous_apply (π := fun w : InfinitePlace K => w.Completion) v.1)
    exact Units.continuous_iff.mpr ⟨h.comp hf, (h.comp hf).comp continuous_inv⟩
  · have h : Continuous (fun x : InfiniteAdeleRing K =>
        (InfiniteAdeleRing.ringEquiv_mixedSpace K x).2 v) :=
      (isometry_extensionEmbedding v.1).continuous.comp
        (continuous_apply (π := fun w : InfinitePlace K => w.Completion) v.1)
    exact Units.continuous_iff.mpr ⟨h.comp hf, (h.comp hf).comp continuous_inv⟩

theorem unitaryInfinityIn_finite (a : UnitaryInfinity K) :
    (unitaryInfinityIn K a).val.2 = 1 := rfl

theorem unitaryInfinityIn_mixed (a : UnitaryInfinity K) :
    InfiniteAdeleRing.ringEquiv_mixedSpace K (unitaryInfinityIn K a).val.1 =
      (fun v => (a.1 v).val, fun v => (a.2 v).val) :=
  (InfiniteAdeleRing.ringEquiv_mixedSpace K).apply_symm_apply (mixedVal K a)

theorem unitaryInfinityOut_in (a : UnitaryInfinity K) :
    unitaryInfinityOut K (unitaryInfinityIn K a) = a := by
  refine Prod.ext (funext fun v => Units.ext ?_) (funext fun v => Units.ext ?_)
  · rw [unitaryInfinityOut_real, unitaryInfinityIn_mixed]
  · rw [unitaryInfinityOut_complex, unitaryInfinityIn_mixed]

theorem unitaryInfinityIn_out (x : NarrowIdele K) :
    (unitaryInfinityIn K (unitaryInfinityOut K x)).val.1 = x.val.1 :=
  (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm_apply_apply x.val.1

end Manin
