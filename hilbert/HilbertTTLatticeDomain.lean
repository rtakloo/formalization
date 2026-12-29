import HilbertTTPeriodization

/-! §27, v1 lines 6403–6433. The embedded ideal Λ in ℝ^V is the ℤ-span
of a real basis, hence countable, and the half-open parallelepiped of
that basis is a fundamental domain of Lebesgue volume equal to the
covolume N(I)·√|disc|. These are the fundamental-domain, countability
and volume inputs of the periodization identity. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Oscillation Real
open scoped Classical nonZeroDivisors
set_option maxHeartbeats 1600000

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

def ttMixed : (InfinitePlace F → ℝ) ≃ₗ[ℝ] mixedEmbedding.mixedSpace F where
  toFun x := (fun w => x w.val,0)
  invFun m := fun v => m.1 ⟨v,IsTotallyReal.isReal v⟩
  map_add' _ _ := Prod.ext rfl (add_zero 0).symm
  map_smul' _ _ := Prod.ext rfl (smul_zero _).symm
  left_inv _ := rfl
  right_inv _ :=
    haveI : IsEmpty {j : InfinitePlace F // j.IsComplex} :=
      Fintype.card_eq_zero_iff.mp (IsTotallyReal.nrComplexPlaces_eq_zero F)
    Prod.ext rfl (Subsingleton.elim _ _)

theorem tt_mixed_arch (x : F) :
    ttMixed (arch IsTotallyReal.isReal x) = mixedEmbedding F x := by
  haveI : IsEmpty {j : InfinitePlace F // j.IsComplex} :=
    Fintype.card_eq_zero_iff.mp (IsTotallyReal.nrComplexPlaces_eq_zero F)
  exact Prod.ext rfl (Subsingleton.elim _ _)

theorem tt_mixed_preserving :
    MeasurePreserving (ttMixed (F:=F)) volume volume := by
  haveI : IsEmpty {j : InfinitePlace F // j.IsComplex} :=
    Fintype.card_eq_zero_iff.mp (IsTotallyReal.nrComplexPlaces_eq_zero F)
  let ε : {j : InfinitePlace F // j.IsReal} ≃ InfinitePlace F :=
    ⟨Subtype.val,fun v => ⟨v,IsTotallyReal.isReal v⟩,fun _ => rfl,fun _ => rfl⟩
  have hg := (volume_measurePreserving_piCongrLeft (fun _ : InfinitePlace F => ℝ) ε).symm
  have hm : Measurable (fun y : {j : InfinitePlace F // j.IsReal} → ℝ =>
      ((y,0) : mixedEmbedding.mixedSpace F)) := measurable_prodMk_right
  have he : (ttMixed (F:=F) : (InfinitePlace F → ℝ) → mixedEmbedding.mixedSpace F) =
      (fun y : {j : InfinitePlace F // j.IsReal} → ℝ =>
        ((y,0) : mixedEmbedding.mixedSpace F)) ∘
        (MeasurableEquiv.piCongrLeft (fun _ : InfinitePlace F => ℝ) ε).symm := rfl
  refine ⟨he ▸ hm.comp hg.measurable,?_⟩
  rw [he,← Measure.map_map hm hg.measurable,hg.map_eq,Measure.volume_eq_prod,
    ← Measure.prod_dirac]
  congr 1
  exact (Measure.pi_of_empty _ _).symm

def ttLatticeBasis (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Basis (Module.Free.ChooseBasisIndex ℤ I) ℝ (InfinitePlace F → ℝ) :=
  (mixedEmbedding.fractionalIdealLatticeBasis F I).map ttMixed.symm

theorem tt_lattice_basis_apply (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (i : Module.Free.ChooseBasisIndex ℤ I) :
    ttLatticeBasis I i = arch IsTotallyReal.isReal (basisOfFractionalIdeal F I i) := by
  rw [ttLatticeBasis,Basis.map_apply,mixedEmbedding.fractionalIdealLatticeBasis_apply,
    ← tt_mixed_arch,LinearEquiv.symm_apply_apply]

theorem tt_lattice_span (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (Submodule.span ℤ (Set.range (ttLatticeBasis I))).toAddSubgroup =
      (ttArchMap I.val).range := by
  ext x
  rw [Submodule.mem_toAddSubgroup,ttLatticeBasis,← ZSpan.map,Submodule.mem_map]
  constructor
  · rintro ⟨m,hm,rfl⟩
    obtain ⟨y,hy,rfl⟩ := (mixedEmbedding.mem_span_fractionalIdealLatticeBasis F I).mp hm
    refine ⟨⟨y,hy⟩,?_⟩
    change arch IsTotallyReal.isReal y = ttMixed.symm (mixedEmbedding F y)
    rw [← tt_mixed_arch,LinearEquiv.symm_apply_apply]
  · rintro ⟨y,rfl⟩
    refine ⟨mixedEmbedding F y.val,
      (mixedEmbedding.mem_span_fractionalIdealLatticeBasis F I).mpr ⟨y.val,y.property,rfl⟩,?_⟩
    change ttMixed.symm (mixedEmbedding F y.val) = arch IsTotallyReal.isReal y.val
    rw [← tt_mixed_arch,LinearEquiv.symm_apply_apply]

theorem tt_lattice_countable (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Countable (ttArchMap I.val).range := by
  rw [← tt_lattice_span I]
  exact (inferInstance : Countable (Submodule.span ℤ (Set.range (ttLatticeBasis I))))

theorem tt_lattice_domain (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    IsAddFundamentalDomain (ttArchMap I.val).range
      (ZSpan.fundamentalDomain (ttLatticeBasis I)) volume := by
  rw [← tt_lattice_span I]
  exact ZSpan.isAddFundamentalDomain' (ttLatticeBasis I) volume

theorem tt_domain_volume (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    volume (ZSpan.fundamentalDomain (ttLatticeBasis I)) = ENNReal.ofReal (idealCov I) := by
  have himg : (ttMixed (F:=F)) ⁻¹'
      ZSpan.fundamentalDomain (mixedEmbedding.fractionalIdealLatticeBasis F I) =
      ZSpan.fundamentalDomain (ttLatticeBasis I) := by
    rw [ttLatticeBasis,← ZSpan.map_fundamentalDomain,LinearEquiv.image_symm_eq_preimage]
  rw [← himg,tt_mixed_preserving.measure_preimage
    (ZSpan.fundamentalDomain_measurableSet _).nullMeasurableSet]
  have hc := ZLattice.covolume_eq_measure_fundamentalDomain (mixedEmbedding.idealLattice F I)
    volume (mixedEmbedding.fundamentalDomain_idealLattice F I)
  rw [covolume_real] at hc
  rw [hc,Measure.real,ENNReal.ofReal_toReal
    (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne]

end QuadraticTwists.Hilbert.Hecke
