import Manin.HomQhnResidueFromVoight
import Manin.HomQuadricBrauerOrbit
import Mathlib.Analysis.Complex.Isometry
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.FractionalIdeal

/-! The mass τ(T) = 1 of the split torus T = 𝔾_m over a number field, in the normalization of §13.

Issue #82. Source: arXiv:2612.37749v1, TeX 1159–1211 and 4020–4148. `HomQuadricHaarNormalization`
(#51) defines the self-dual measures, θ = ρ⁻¹ ∏_v λ_v |t|⁻¹ dt on T(𝔸), and the measure μ on T(𝔸)¹
given by θ and Lebesgue measure da on ℝ. Here τ(T) = μ(D), for a fundamental domain D of T(F) in
T(𝔸)¹.

* `hom_qtm_domain_unique`, `hom_qtm_fundamental`: an explicit measurable set of representatives;
* `hom_qtm_covolume`: μ(D) = ρ⁻¹ 2^{r₁}(2π)^{r₂} h R / (w |d_F|^{1/2}), for every D and every ρ ≠ 0;
* `hom_qtm_residue`: the residue ρ of ζ_F at 1 exists and has the value of the class number formula;
* `hom_qtm_mass_one`, `hom_qtm_number_field`, `hom_qtm_rational`: τ(T) = 1 over every F;
* `hom_qtm_disintegration`: the mass formula of #51, with its quotient data constructed;
* `hom_qtm_orbit_identity`: the orbit identity of #60, with the actual mass as the weight.

No literature input is assumed. Nonsplit tori, the other orbits of §13, vol([SL₂]) and
Proposition 13.1 are not treated. -/

namespace Manin

open Filter MeasureTheory Set NumberField IsDedekindDomain
open scoped ENNReal NNReal Topology nonZeroDivisors

/-! ### The discriminant, the density of the ideals, and representatives for the units -/

section Discriminant
variable (F : Type*) [Field F] [NumberField F]

theorem hom_qtm_dual_basis : ∃ b : Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) ℤ
    (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)), ∀ i, (b i : F) =
      (Algebra.traceForm ℚ F).dualBasis (traceForm_nondegenerate ℚ F) (integralBasis F) i := by
  classical
  let B := Algebra.traceForm ℚ F
  let bd := B.dualBasis (traceForm_nondegenerate ℚ F) (integralBasis F)
  have h1 : LinearIndependent ℤ bd := bd.linearIndependent.restrict_scalars (by
    intro a b h
    simpa using h)
  have h2 : ((FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) :
      Submodule (𝓞 F) F).restrictScalars ℤ) = Submodule.span ℤ (range bd) := by
    rw [← LinearMap.BilinForm.dualSubmodule_span_of_basis B (traceForm_nondegenerate ℚ F)
      (integralBasis F), FractionalIdeal.coe_dual ℤ ℚ
        (one_ne_zero (α := FractionalIdeal (𝓞 F)⁰ F))]
    have h3 : Submodule.span ℤ (range (integralBasis F)) =
        ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ := by
      ext x
      rw [mem_span_integralBasis]
      simp [RingHom.mem_range]
    rw [h3]
    rfl
  let e : Submodule.span ℤ (range bd) ≃ₗ[ℤ]
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :=
    LinearEquiv.ofEq _ _ h2.symm
  refine ⟨(Basis.span h1).map e, fun i => ?_⟩
  rw [Basis.map_apply]
  exact Basis.span_apply h1 i

/-- The norm of the different is the absolute value of the discriminant. -/
theorem hom_qtm_different_discr :
    (Ideal.absNorm (differentIdeal ℤ (𝓞 F)) : ℚ) = |(discr F : ℚ)| := by
  classical
  obtain ⟨b, hb⟩ := hom_qtm_dual_basis F
  let B := Algebra.traceForm ℚ F
  let bd := B.dualBasis (traceForm_nondegenerate ℚ F) (integralBasis F)
  have h1 := FractionalIdeal.abs_det_basis_change (RingOfIntegers.basis F)
    (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) b
  have h2 : ((↑) ∘ b : _ → F) = bd := funext hb
  rw [h2] at h1
  have h3 : (integralBasis F).det bd * bd.det (integralBasis F) = 1 := by
    rw [Basis.det_apply, Basis.det_apply, ← Matrix.det_mul, Basis.toMatrix_mul_toMatrix_flip,
      Matrix.det_one]
  have h4 : bd.det (integralBasis F) = discr F := by
    rw [coe_discr, Algebra.discr_def, Basis.det_apply]
    congr 1
    ext i j
    rw [Basis.toMatrix_apply, LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply, Algebra.traceForm_apply, mul_comm]
  have h5 := congrArg (FractionalIdeal.absNorm (R := 𝓞 F) (K := F))
    (coeIdeal_differentIdeal ℤ ℚ F (𝓞 F))
  rw [FractionalIdeal.coeIdeal_absNorm, map_inv₀, ← h1] at h5
  rw [h5, ← h4]
  have h6 := congrArg abs h3
  rw [abs_mul, abs_one] at h6
  exact (eq_inv_of_mul_eq_one_right h6).symm

end Discriminant

section Count
variable (F : Type*) [Field F] [NumberField F]
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone NumberField.Units

open Classical in
/-- The volume of the points of norm at most one in the fundamental cone, as a real number. -/
noncomputable def homQtmCone : ℝ := (volume (normLeOne F)).toReal

open Classical in
/-- The density of the ideals of one class: vol/(w · covol(𝒪_F)). -/
noncomputable def homQtmClassDensity : ℝ :=
  homQtmCone F / ((2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces F * √|(discr F : ℝ)|) / torsionOrder F

/-- Ideals of the class C are the principal multiples of J divided by J, for J of class C⁻¹. -/
theorem hom_qtm_class_card (C : ClassGroup (𝓞 F)) (J : (Ideal (𝓞 F))⁰)
    (hJ : ClassGroup.mk0 J = C⁻¹) (s : ℝ) :
    Nat.card {I : (Ideal (𝓞 F))⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s ∧ ClassGroup.mk0 I = C} =
      Nat.card {I : (Ideal (𝓞 F))⁰ // J.1 ∣ I.1 ∧ Submodule.IsPrincipal I.1 ∧
        (Ideal.absNorm I.1 : ℝ) ≤ s * Ideal.absNorm J.1} := by
  have hN : (0 : ℝ) < Ideal.absNorm J.1 :=
    Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J)
  have hp (I : (Ideal (𝓞 F))⁰) : Submodule.IsPrincipal (J * I).1 ↔ ClassGroup.mk0 I = C := by
    rw [← ClassGroup.mk0_eq_one_iff (J * I).2]
    show ClassGroup.mk0 (J * I) = 1 ↔ _
    rw [map_mul, hJ, inv_mul_eq_one, eq_comm]
  refine Nat.card_congr (Equiv.ofBijective
    (fun I => ⟨J * I.1, Dvd.intro _ rfl, (hp _).mpr I.2.2, ?_⟩)
    ⟨fun I I' h => ?_, fun I => ?_⟩)
  · rw [Submonoid.coe_mul, map_mul, Nat.cast_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right I.2.1 hN.le
  · have h1 : J * I.1 = J * I'.1 := congrArg Subtype.val h
    exact Subtype.ext (mul_left_cancel h1)
  · obtain ⟨⟨I, hI⟩, h1, h2, h3⟩ := I
    obtain ⟨A, hA⟩ := h1
    have hA0 : A ∈ (Ideal (𝓞 F))⁰ := by
      refine mem_nonZeroDivisors_iff_ne_zero.mpr fun h => ?_
      rw [h, mul_zero] at hA
      exact nonZeroDivisors.ne_zero hI hA
    have h4 : (⟨I, hI⟩ : (Ideal (𝓞 F))⁰) = J * ⟨A, hA0⟩ := Subtype.ext hA
    refine ⟨⟨⟨A, hA0⟩, ?_, ?_⟩, Subtype.ext h4.symm⟩
    · rw [h4, Submonoid.coe_mul, map_mul, Nat.cast_mul, mul_comm] at h3
      exact le_of_mul_le_mul_right h3 hN
    · rw [← hp, ← h4]; exact h2

/-- The points of the lattice of J in the cone count the ideals of the class. -/
theorem hom_qtm_cone_card (C : ClassGroup (𝓞 F)) (J : (Ideal (𝓞 F))⁰)
    (hJ : ClassGroup.mk0 J = C⁻¹) (c s : ℝ) (hc : c = s * Ideal.absNorm J.1) :
    Nat.card ({x | euclidean.toMixed F x ∈ fundamentalCone F ∧
      mixedEmbedding.norm (euclidean.toMixed F x) ≤ c} ∩
        {x | euclidean.toMixed F x ∈ mixedEmbedding.idealLattice F (FractionalIdeal.mk0 F J)} :
          Set (euclidean.mixedSpace F)) =
      Nat.card {I : (Ideal (𝓞 F))⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s ∧ ClassGroup.mk0 I = C} *
        torsionOrder F := by
  subst hc
  rw [hom_qtm_class_card F C J hJ, card_isPrincipal_dvd_norm_le]
  refine Nat.card_congr (((euclidean.toMixed F).toEquiv.subtypeEquiv fun x => ?_).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ idealSet F J)
      (fun a => mixedEmbedding.norm a ≤ s * Ideal.absNorm J.1)).symm)
  exact and_right_comm

/-- **The ideals of one class have a density**, which does not depend on the class. -/
theorem hom_qtm_class_tendsto (C : ClassGroup (𝓞 F)) :
    Tendsto (fun s : ℝ => (Nat.card {I : (Ideal (𝓞 F))⁰ // (Ideal.absNorm I.1 : ℝ) ≤ s ∧
      ClassGroup.mk0 I = C} : ℝ) / s) atTop (𝓝 (homQtmClassDensity F)) := by
  classical
  obtain ⟨J, hJ⟩ := ClassGroup.mk0_surjective C⁻¹
  have hN : (0 : ℝ) < Ideal.absNorm J.1 :=
    Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors J)
  have hw : (0 : ℝ) < torsionOrder F := Nat.cast_pos.mpr (torsionOrder F).pos
  have hm := euclidean.volumePreserving_toMixed F
  let L := ZLattice.comap ℝ (mixedEmbedding.idealLattice F (FractionalIdeal.mk0 F J))
    (euclidean.toMixed F).toLinearMap
  let X : Set (euclidean.mixedSpace F) := euclidean.toMixed F ⁻¹' fundamentalCone F
  let N : euclidean.mixedSpace F → ℝ := fun x => mixedEmbedding.norm (euclidean.toMixed F x)
  have hX : {x ∈ X | N x ≤ 1} = euclidean.toMixed F ⁻¹' normLeOne F := rfl
  have h1 := ZLattice.covolume.tendsto_card_le_div' L (X := X) (F := N) ?_ ?_ ?_ ?_ ?_
  · have h2 : volume.real {x ∈ X | N x ≤ 1} = homQtmCone F := by
      rw [hX, hm.measureReal_preimage (measurableSet_normLeOne F).nullMeasurableSet]
      rfl
    have h3 : ZLattice.covolume L = Ideal.absNorm J.1 *
        ((2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces F * √|(discr F : ℝ)|) := by
      rw [ZLattice.covolume_comap _ volume volume hm, covolume_idealLattice,
        FractionalIdeal.coe_mk0, FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast, mul_assoc]
    rw [h2, h3] at h1
    have h4 := (h1.comp (tendsto_id.atTop_mul_const hN)).mul_const
      ((Ideal.absNorm J.1 : ℝ) / torsionOrder F)
    have h5 : homQtmCone F / (Ideal.absNorm J.1 *
        ((2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces F * √|(discr F : ℝ)|)) *
          ((Ideal.absNorm J.1 : ℝ) / torsionOrder F) = homQtmClassDensity F := by
      have h6 : ((2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces F * √|(discr F : ℝ)|) ≠ 0 := by
        have : (discr F : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (discr_ne_zero F)
        positivity
      have h8 := hN.ne'
      have h9 := hw.ne'
      rw [homQtmClassDensity, div_mul_div_comm, div_div, div_eq_div_iff
        (mul_ne_zero (mul_ne_zero h8 h6) h9) (mul_ne_zero h6 h9)]
      ring
    rw [h5] at h4
    refine h4.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    have h7 := hom_qtm_cone_card F C J hJ (s * Ideal.absNorm J.1) s rfl
    have h8 : (Nat.card ({x ∈ X | N x ≤ s * Ideal.absNorm J.1} ∩ L :
        Set (euclidean.mixedSpace F)) : ℝ) = Nat.card {I : (Ideal (𝓞 F))⁰ //
          (Ideal.absNorm I.1 : ℝ) ≤ s ∧ ClassGroup.mk0 I = C} * (torsionOrder F : ℕ) := by
      rw [← Nat.cast_mul]
      exact congrArg Nat.cast h7
    show (Nat.card ({x ∈ X | N x ≤ s * Ideal.absNorm J.1} ∩ L :
      Set (euclidean.mixedSpace F)) : ℝ) / (s * Ideal.absNorm J.1) *
        ((Ideal.absNorm J.1 : ℝ) / torsionOrder F) = _
    rw [h8, div_mul_div_comm, div_eq_div_iff
      (mul_ne_zero (mul_ne_zero hs.ne' hN.ne') hw.ne') hs.ne']
    ring
  · intro x r hx hr
    show euclidean.toMixed F (r • x) ∈ _
    rw [map_smul]
    exact smul_mem_of_mem hx hr.ne'
  · intro x r hr
    show mixedEmbedding.norm (euclidean.toMixed F (r • x)) = _
    rw [map_smul, mixedEmbedding.norm_smul, abs_of_nonneg hr, euclidean.finrank]
  · rw [hX]
    exact (euclidean.toMixed F).antilipschitz.isBounded_preimage (isBounded_normLeOne F)
  · rw [hX]
    exact hm.measurable (measurableSet_normLeOne F)
  · rw [hX]
    have h2 := (euclidean.toMixed F).toHomeomorph.preimage_frontier (normLeOne F)
    have h3 : frontier (euclidean.toMixed F ⁻¹' normLeOne F) =
      euclidean.toMixed F ⁻¹' frontier (normLeOne F) := h2.symm
    rw [h3, hm.measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet,
      volume_frontier_normLeOne]

/-- The number of ideals of norm n. -/
noncomputable def homQtmIdealCount (n : ℕ) : ℝ :=
  Nat.card {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm I.1 = n}

theorem hom_qtm_norm_finite (n : ℕ) :
    Finite {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm I.1 ≤ n} := by
  have h1 := Ideal.finite_setOf_absNorm_le (S := 𝓞 F) n
  exact (h1.preimage (Subtype.val_injective (p := (· ∈ (Ideal (𝓞 F))⁰))).injOn).to_subtype

/-- **The density of the ideals**: the ideals of norm at most n number hκ₀n + o(n). -/
theorem hom_qtm_count_tendsto :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, homQtmIdealCount F k) / (n : ℝ)) atTop
      (𝓝 (classNumber F * homQtmClassDensity F)) := by
  classical
  have h1 := (tendsto_finset_sum (Finset.univ : Finset (ClassGroup (𝓞 F))) fun C _ =>
    hom_qtm_class_tendsto F C).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  refine h1.congr fun n => ?_
  simp only [Function.comp_apply]
  rw [← Finset.sum_div]
  congr 1
  haveI := hom_qtm_norm_finite F n
  have e1 : Nat.card {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm I.1 ≤ n} =
      ∑ C : ClassGroup (𝓞 F), Nat.card {I : (Ideal (𝓞 F))⁰ // (Ideal.absNorm I.1 : ℝ) ≤ n ∧
        ClassGroup.mk0 I = C} := by
    haveI (C : ClassGroup (𝓞 F)) : Finite {I : (Ideal (𝓞 F))⁰ // (Ideal.absNorm I.1 : ℝ) ≤ n ∧
        ClassGroup.mk0 I = C} :=
      Finite.of_injective (fun I => (⟨I.1, by exact_mod_cast I.2.1⟩ :
        {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm I.1 ≤ n})) fun I I' h =>
          Subtype.ext (Subtype.mk.inj h)
    rw [← Nat.card_sigma]
    exact Nat.card_congr
      { toFun := fun I => ⟨ClassGroup.mk0 I.1, I.1, by exact_mod_cast I.2, rfl⟩
        invFun := fun x => ⟨x.2.1, by exact_mod_cast x.2.2.1⟩
        left_inv := fun _ => rfl
        right_inv := by rintro ⟨_, I, h, rfl⟩; rfl }
  have e2 : Nat.card {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm I.1 ≤ n} =
      ∑ k : Finset.Icc 1 n, Nat.card {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm I.1 = k} := by
    haveI (k : Finset.Icc 1 n) : Finite {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm I.1 = k} :=
      Finite.of_injective (fun I => (⟨I.1, I.2.le.trans (Finset.mem_Icc.mp k.2).2⟩ :
        {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm I.1 ≤ n})) fun I I' h =>
          Subtype.ext (Subtype.mk.inj h)
    rw [← Nat.card_sigma]
    exact Nat.card_congr
      { toFun := fun I => ⟨⟨Ideal.absNorm I.1.1, Finset.mem_Icc.mpr
          ⟨Ideal.absNorm_pos_of_nonZeroDivisors I.1, I.2⟩⟩, I.1, rfl⟩
        invFun := fun x => ⟨x.2.1, by rw [x.2.2]; exact (Finset.mem_Icc.mp x.1.2).2⟩
        left_inv := fun _ => rfl
        right_inv := by
          rintro ⟨⟨k, hk⟩, I, h⟩
          have h' : Ideal.absNorm I.1 = k := h
          subst h'
          rfl }
  rw [← Nat.cast_sum, ← e1, e2, Nat.cast_sum]
  exact Finset.sum_coe_sort (Finset.Icc 1 n) (homQtmIdealCount F)

end Count

section Cone
variable (F : Type*) [Field F] [NumberField F]
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone NumberField.Units

open Classical in
/-- One coordinate of a point of ℝ^r₁ × ℂ^r₂, as a complex number. -/
noncomputable def homQtmCoord (w : InfinitePlace F) (x : mixedSpace F) : ℂ :=
  if h : w.IsReal then (x.1 ⟨w, h⟩ : ℂ) else
    x.2 ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp h⟩

omit [NumberField F] in
theorem hom_qtm_coord_measurable (w : InfinitePlace F) : Measurable (homQtmCoord F w) := by
  unfold homQtmCoord
  split_ifs
  · exact Complex.measurable_ofReal.comp ((measurable_pi_apply _).comp measurable_fst)
  · exact (measurable_pi_apply _).comp measurable_snd

omit [NumberField F] in
theorem hom_qtm_coord_mul (w : InfinitePlace F) (x y : mixedSpace F) :
    homQtmCoord F w (x * y) = homQtmCoord F w x * homQtmCoord F w y := by
  unfold homQtmCoord
  split_ifs <;> simp

omit [NumberField F] in
theorem hom_qtm_coord_embedding (w : InfinitePlace F) (a : F) :
    homQtmCoord F w (mixedEmbedding F a) = w.embedding a := by
  unfold homQtmCoord
  split_ifs with h
  · exact InfinitePlace.embedding_of_isReal_apply h a
  · rfl

omit [NumberField F] in
theorem hom_qtm_coord_norm (w : InfinitePlace F) (x : mixedSpace F) :
    ‖homQtmCoord F w x‖ = normAtPlace w x := by
  unfold homQtmCoord
  split_ifs with h
  · rw [normAtPlace_apply_of_isReal h, Complex.norm_real]
  · rw [normAtPlace_apply_of_isComplex]

/-- A root of unity that fixes the argument of one coordinate is 1. -/
theorem hom_qtm_arg_injective (w : InfinitePlace F) {x : mixedSpace F}
    (hx : mixedEmbedding.norm x ≠ 0) {u u' : (𝓞 F)ˣ} (hu : u ∈ torsion F) (hu' : u' ∈ torsion F)
    (h : (homQtmCoord F w (u • x)).arg = (homQtmCoord F w (u' • x)).arg) : u = u' := by
  have h0 : homQtmCoord F w x ≠ 0 := by
    rw [← norm_ne_zero_iff, hom_qtm_coord_norm]
    exact mixedEmbedding.norm_ne_zero_iff.mp hx w
  have hn {u : (𝓞 F)ˣ} (hu : u ∈ torsion F) : ‖homQtmCoord F w (u • x)‖ = ‖homQtmCoord F w x‖ := by
    rw [unitSMul_smul, hom_qtm_coord_mul, hom_qtm_coord_embedding, norm_mul,
      InfinitePlace.norm_embedding_eq, (mem_torsion F).mp hu w, one_mul]
  have h1 := Complex.ext_norm_arg ((hn hu).trans (hn hu').symm) h
  rw [unitSMul_smul, unitSMul_smul, hom_qtm_coord_mul, hom_qtm_coord_mul] at h1
  have h2 := mul_right_cancel₀ h0 h1
  rw [hom_qtm_coord_embedding, hom_qtm_coord_embedding] at h2
  exact Units.ext (RingOfIntegers.ext (w.embedding.injective h2))

/-- A set of representatives for the action of 𝒪_Fˣ on the points of norm ≠ 0: the points of the
fundamental cone for which one coordinate has the least argument under the roots of unity. -/
def homQtmReps (w : InfinitePlace F) : Set (mixedSpace F) :=
  {x | x ∈ fundamentalCone F ∧ ∀ u ∈ torsion F, (homQtmCoord F w x).arg ≤
    (homQtmCoord F w (u • x)).arg}

theorem hom_qtm_unit_smul_measurable (u : (𝓞 F)ˣ) : Measurable fun x : mixedSpace F => u • x := by
  simp only [unitSMul_smul]
  exact (continuous_const.mul continuous_id).measurable

theorem hom_qtm_reps_measurable (w : InfinitePlace F) : MeasurableSet (homQtmReps F w) := by
  refine (measurableSet_fundamentalCone F).inter ?_
  have h1 : {x : mixedSpace F | ∀ u ∈ torsion F, (homQtmCoord F w x).arg ≤
      (homQtmCoord F w (u • x)).arg} = ⋂ u : torsion F, {x | (homQtmCoord F w x).arg ≤
      (homQtmCoord F w ((u : (𝓞 F)ˣ) • x)).arg} := by
    ext x; simp
  have hc := hom_qtm_coord_measurable F w
  show MeasurableSet {x : mixedSpace F | ∀ u ∈ torsion F, _}
  rw [h1]
  exact MeasurableSet.iInter fun u => measurableSet_le (Complex.measurable_arg.comp hc)
    (Complex.measurable_arg.comp (hc.comp (hom_qtm_unit_smul_measurable F u)))

/-- Each point of the cone has one multiple by a root of unity in the set of representatives. -/
theorem hom_qtm_reps_torsion (w : InfinitePlace F) {x : mixedSpace F} (hx : x ∈ fundamentalCone F) :
    ∃! u : torsion F, (u : (𝓞 F)ˣ) • x ∈ homQtmReps F w := by
  obtain ⟨u, hu⟩ := Finite.exists_min fun u : torsion F =>
    (homQtmCoord F w ((u : (𝓞 F)ˣ) • x)).arg
  refine ⟨u, ⟨torsion_smul_mem_of_mem hx u.2, fun v hv => ?_⟩, fun u' hu' => ?_⟩
  · have h1 : ((⟨v, hv⟩ * u : torsion F) : (𝓞 F)ˣ) = v * u := rfl
    have h2 := hu (⟨v, hv⟩ * u)
    rw [h1, mul_smul] at h2
    exact h2
  · refine Subtype.ext (hom_qtm_arg_injective F w hx.2 u'.2 u.2 (le_antisymm ?_ (hu u')))
    have h1 := hu'.2 _ (mul_mem u.2 (inv_mem u'.2))
    rwa [smul_smul, inv_mul_cancel_right] at h1

/-- **Representatives for the units.** Each point of norm ≠ 0 has exactly one multiple by a unit of
𝒪_F in the set. -/
theorem hom_qtm_reps_unique (w : InfinitePlace F) {x : mixedSpace F}
    (hx : mixedEmbedding.norm x ≠ 0) : ∃! u : (𝓞 F)ˣ, u • x ∈ homQtmReps F w := by
  obtain ⟨u, hu⟩ := exists_unit_smul_mem hx
  obtain ⟨v, hv, hv'⟩ := hom_qtm_reps_torsion F w hu
  refine ⟨v * u, by simpa only [mul_smul] using hv, fun u' hu' => ?_⟩
  have h1 : (u' * u⁻¹) • u • x ∈ homQtmReps F w := by rwa [smul_smul, inv_mul_cancel_right]
  have h2 := (unit_smul_mem_iff_mem_torsion hu _).mp h1.1
  have h3 := congrArg Subtype.val (hv' ⟨_, h2⟩ h1)
  have h4 : u' * u⁻¹ = v := h3
  rw [← h4, inv_mul_cancel_right]

open Classical in
/-- Multiplication by a root of unity preserves the volume of ℝ^r₁ × ℂ^r₂. -/
theorem hom_qtm_torsion_preserving {u : (𝓞 F)ˣ} (hu : u ∈ torsion F) :
    MeasurePreserving (fun x : mixedSpace F => u • x) := by
  have hr (w : {w : InfinitePlace F // w.IsReal}) : MeasurePreserving
      (fun t : ℝ => (mixedEmbedding F (u : 𝓞 F)).1 w * t) := by
    have h1 : |(mixedEmbedding F (u : 𝓞 F)).1 w| = 1 := by
      have h2 := normAtPlace_apply_of_isReal w.2 (mixedEmbedding F (u : 𝓞 F))
      rw [normAtPlace_apply, (mem_torsion F).mp hu w.1] at h2
      exact h2.symm
    refine ⟨measurable_const_mul _, ?_⟩
    have h3 := Real.smul_map_volume_mul_left (a := (mixedEmbedding F (u : 𝓞 F)).1 w)
      (fun h => by rw [h, abs_zero] at h1; exact zero_ne_one h1)
    rwa [h1, ENNReal.ofReal_one, one_smul] at h3
  have hc (w : {w : InfinitePlace F // w.IsComplex}) : MeasurePreserving
      (fun t : ℂ => (mixedEmbedding F (u : 𝓞 F)).2 w * t) := by
    have h1 : ‖(mixedEmbedding F (u : 𝓞 F)).2 w‖ = 1 := by
      have h2 := normAtPlace_apply_of_isComplex w.2 (mixedEmbedding F (u : 𝓞 F))
      rw [normAtPlace_apply, (mem_torsion F).mp hu w.1] at h2
      exact h2.symm
    exact (rotation ⟨_, mem_sphere_zero_iff_norm.mpr h1⟩).measurePreserving
  exact (volume_preserving_pi hr).prod (volume_preserving_pi hc)

open Classical in
/-- **The volume of the set of representatives**: w times its part of norm ≤ 1 has the volume of
the part of norm ≤ 1 of the fundamental cone. -/
theorem hom_qtm_reps_volume (w : InfinitePlace F) :
    (torsionOrder F : ℝ≥0∞) * volume (homQtmReps F w ∩ {x | mixedEmbedding.norm x ≤ 1}) =
      volume (normLeOne F) := by
  let S := homQtmReps F w ∩ {x | mixedEmbedding.norm x ≤ 1}
  have hS : MeasurableSet S := (hom_qtm_reps_measurable F w).inter
    (measurableSet_le (mixedEmbedding.continuous_norm F).measurable measurable_const)
  have h1 : normLeOne F = ⋃ u : torsion F, (fun x : mixedSpace F => (u : (𝓞 F)ˣ) • x) ⁻¹' S := by
    ext x
    simp only [mem_iUnion, mem_preimage]
    constructor
    · intro hx
      obtain ⟨u, hu, -⟩ := hom_qtm_reps_torsion F w hx.1
      exact ⟨u, hu, by rw [mem_setOf_eq, norm_unit_smul]; exact hx.2⟩
    · rintro ⟨u, hu, hu'⟩
      rw [mem_setOf_eq, norm_unit_smul] at hu'
      have h2 := torsion_smul_mem_of_mem hu.1 (inv_mem u.2)
      rw [inv_smul_smul] at h2
      exact ⟨h2, hu'⟩
  rw [h1, measure_iUnion, tsum_fintype]
  · rw [Finset.sum_congr rfl fun u _ =>
      (hom_qtm_torsion_preserving F u.2).measure_preimage hS.nullMeasurableSet]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    rfl
  · intro u v huv
    refine disjoint_left.mpr fun x hx hx' => huv ?_
    have h2 := torsion_smul_mem_of_mem hx.1.1 (inv_mem u.2)
    rw [inv_smul_smul] at h2
    exact (hom_qtm_reps_torsion F w h2).unique hx.1 hx'.1
  · exact fun u => hom_qtm_unit_smul_measurable F u hS

end Cone

/-! ### Representatives for F* in the ideles -/

section Ideles
variable (F : Type*) [Field F] [NumberField F]
open NumberField.mixedEmbedding NumberField.Units

/-- F* → T(𝔸) = 𝔸_Fˣ, the diagonal embedding. -/
noncomputable def homQtmPrincipal : Fˣ →* homQhnIdeles (HomOhcCompletion F) :=
  (Pi.monoidHom fun v => Units.map (homOhcEmb F v).toMonoidHom).codRestrict _ fun c => by
    show ∀ᶠ v in cofinite, homLmjAbs (homOhcEmb F v c) = 1
    refine ((homOhcNumberField F).finite c c.ne_zero).subset fun v hv h => hv ?_
    exact (hom_rmj_abs_number_field F v _).symm.trans h

theorem hom_qtm_principal_apply (c : Fˣ) (v) :
    (((homQtmPrincipal F c).1 v : (HomOhcCompletion F v)ˣ) : HomOhcCompletion F v) =
      homOhcEmb F v c := rfl

/-- The product formula. -/
theorem hom_qtm_principal_log (c : Fˣ) :
    homQhnLog (HomOhcCompletion F) (homQtmPrincipal F c) = 1 := by
  have h1 : ∑ᶠ v, Real.log (homLmjAbs (((homQtmPrincipal F c).1 v : (HomOhcCompletion F v)ˣ) :
      HomOhcCompletion F v)) = 0 := by
    refine (finsum_congr fun v => ?_).trans (hom_ohc_product_log (homOhcNumberField F) c)
    rw [hom_qtm_principal_apply, ← hom_rmj_abs_number_field]
    rfl
  exact congrArg Multiplicative.ofAdd h1

theorem hom_qtm_principal_injective : Function.Injective (homQtmPrincipal F) := fun c c' h => by
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  have h1 := congrArg (fun t : homQhnIdeles (HomOhcCompletion F) =>
    ((t.1 (.inl w) : (HomOhcCompletion F (.inl w))ˣ) : HomOhcCompletion F (.inl w))) h
  exact Units.ext ((homOhcEmb F (.inl w)).injective h1)

/-! ### The finite places and the ideal of an idele -/

variable {F}

theorem hom_qtm_abs_valued (w : HeightOneSpectrum (𝓞 F)) {x : w.adicCompletion F} {n : ℤ}
    (h : Valued.v x = ((Multiplicative.ofAdd n : Multiplicative ℤ) : WithZero (Multiplicative ℤ))) :
    homLmjAbs (K := HomOhcCompletion F (.inr w)) x = (homQhnNorm F w : ℝ) ^ n := by
  rw [← hom_rmj_abs_number_field]
  show ((WithZeroMulInt.toNNReal (RingOfIntegers.HeightOneSpectrum.absNorm_ne_zero w)
    (Valued.v x) : ℝ≥0) : ℝ) = _
  rw [h, WithZeroMulInt.toNNReal_neg_apply _ WithZero.coe_ne_zero, NNReal.coe_zpow]
  rfl

theorem hom_qtm_zpow_injective (w : HeightOneSpectrum (𝓞 F)) :
    Function.Injective fun n : ℤ => (homQhnNorm F w : ℝ) ^ n :=
  zpow_right_injective₀ (by exact_mod_cast zero_lt_one.trans (hom_qhn_norm_one_lt F w))
    (by exact_mod_cast (hom_qhn_norm_one_lt F w).ne')

/-- The absolute value of c ∈ F* at a finite place, by the exponent of the ideal (c). -/
theorem hom_qtm_abs_principal (w : HeightOneSpectrum (𝓞 F)) {c : F} (hc : c ≠ 0) :
    homLmjAbs (homOhcEmb F (.inr w) c) = (homQhnNorm F w : ℝ) ^
      (-(FractionalIdeal.count F w (FractionalIdeal.spanSingleton (𝓞 F)⁰ c))) := by
  classical
  have h1 {a : 𝓞 F} (ha : a ≠ 0) : homLmjAbs (homOhcEmb F (.inr w) (algebraMap (𝓞 F) F a)) =
      (homQhnNorm F w : ℝ) ^
        (-(FractionalIdeal.count F w (FractionalIdeal.spanSingleton (𝓞 F)⁰
          (algebraMap (𝓞 F) F a)))) := by
    refine hom_qtm_abs_valued w ?_
    rw [← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.count_coe F w (by
      rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot])]
    refine (w.valuedAdicCompletion_eq_valuation (K := F) a).trans ?_
    rw [w.valuation_eq_intValuationDef, w.intValuationDef_if_neg ha]
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) c
  have hb0 : algebraMap (𝓞 F) F b ≠ 0 := fun h => hc (by rw [h, div_zero])
  have hb1 : b ≠ 0 := fun h => hb0 (by rw [h, map_zero])
  have ha1 : a ≠ 0 := fun h => hc (by rw [h, map_zero, zero_div])
  have h2 := FractionalIdeal.count_mul F w
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hc)
    (FractionalIdeal.spanSingleton_ne_zero_iff (R := 𝓞 F).mpr hb0)
  rw [FractionalIdeal.spanSingleton_mul_spanSingleton, div_mul_cancel₀ _ hb0] at h2
  have h3 : homLmjAbs (homOhcEmb F (.inr w) (algebraMap (𝓞 F) F a / algebraMap (𝓞 F) F b)) *
      homLmjAbs (homOhcEmb F (.inr w) (algebraMap (𝓞 F) F b)) =
        homLmjAbs (homOhcEmb F (.inr w) (algebraMap (𝓞 F) F a)) := by
    rw [← map_mul, ← map_mul, div_mul_cancel₀ _ hb0]
  have hq : (homQhnNorm F w : ℝ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans (hom_qhn_norm_one_lt F w)).ne'
  rw [h1 ha1, h1 hb1, h2, neg_add, zpow_add₀ hq] at h3
  exact mul_right_cancel₀ (zpow_ne_zero _ hq) h3

/-- A fractional ideal is determined by its exponents. -/
theorem hom_qtm_ideal_ext {A B : FractionalIdeal (𝓞 F)⁰ F} (hA : A ≠ 0) (hB : B ≠ 0)
    (h : ∀ w, FractionalIdeal.count F w A = FractionalIdeal.count F w B) : A = B := by
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' F hA,
    ← FractionalIdeal.finprod_heightOneSpectrum_factorization' F hB]
  exact finprod_congr fun w => by rw [h]

/-- t has the ideal A: |t_w| = N(w)^{−ord_w(A)} at the finite places. -/
def HomQtmIdeal (t : homQhnIdeles (HomOhcCompletion F)) (A : FractionalIdeal (𝓞 F)⁰ F) : Prop :=
  ∀ w, homLmjAbs (t.1 (.inr w) : HomOhcCompletion F (.inr w)) =
    (homQhnNorm F w : ℝ) ^ (-(FractionalIdeal.count F w A))

/-- Every idele has an ideal. -/
theorem hom_qtm_ideal_exists (t : homQhnIdeles (HomOhcCompletion F)) :
    ∃ A : FractionalIdeal (𝓞 F)⁰ F, A ≠ 0 ∧ HomQtmIdeal t A := by
  have h1 (w : HeightOneSpectrum (𝓞 F)) : ∃ n : ℤ,
      homLmjAbs (t.1 (.inr w) : HomOhcCompletion F (.inr w)) = (homQhnNorm F w : ℝ) ^ (-n) := by
    let x : w.adicCompletion F :=
      ((t.1 (.inr w) : (HomOhcCompletion F (.inr w))ˣ) : HomOhcCompletion F (.inr w))
    have h2 : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).mpr (t.1 (.inr w)).ne_zero
    obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp h2
    exact ⟨-m.toAdd, by rw [neg_neg]; exact hom_qtm_abs_valued w hm.symm⟩
  choose n hn using h1
  have h3 : ∀ᶠ w in cofinite, n w = 0 := by
    have h4 : ∀ᶠ w in cofinite, homLmjAbs (t.1 (.inr w) : HomOhcCompletion F (.inr w)) = 1 :=
      Sum.inr_injective.tendsto_cofinite.eventually t.2
    filter_upwards [h4] with w hw
    rw [hn] at hw
    exact neg_eq_zero.mp (hom_qtm_zpow_injective w (hw.trans (zpow_zero _).symm))
  refine ⟨∏ᶠ w : HeightOneSpectrum (𝓞 F), (w.asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ n w, ?_, ?_⟩
  · refine finprod_induction (· ≠ 0) one_ne_zero (fun _ _ => mul_ne_zero) fun w => ?_
    exact zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr w.ne_bot)
  · intro w
    rw [hn, FractionalIdeal.count_finprod F w n h3]

/-- The ideal of c·t is (c)·A. -/
theorem hom_qtm_ideal_mul {t : homQhnIdeles (HomOhcCompletion F)} {A : FractionalIdeal (𝓞 F)⁰ F}
    (hA : A ≠ 0) (h : HomQtmIdeal t A) (c : Fˣ) :
    HomQtmIdeal (homQtmPrincipal F c * t) (FractionalIdeal.spanSingleton (𝓞 F)⁰ (c : F) * A) := by
  intro w
  show homLmjAbs (homOhcEmb F (.inr w) c * (t.1 (.inr w) : HomOhcCompletion F (.inr w))) = _
  have hq : (homQhnNorm F w : ℝ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans (hom_qhn_norm_one_lt F w)).ne'
  rw [map_mul, h w, hom_qtm_abs_principal w c.ne_zero, FractionalIdeal.count_mul F w
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr c.ne_zero) hA, neg_add, zpow_add₀ hq]

theorem hom_qtm_ideal_unique {t : homQhnIdeles (HomOhcCompletion F)}
    {A B : FractionalIdeal (𝓞 F)⁰ F} (hA : A ≠ 0) (hB : B ≠ 0) (h : HomQtmIdeal t A)
    (h' : HomQtmIdeal t B) : A = B :=
  hom_qtm_ideal_ext hA hB fun w =>
    neg_injective (hom_qtm_zpow_injective w ((h w).symm.trans (h' w)))

/-- There is an idele with a given ideal and with components 1 at the infinite places. -/
theorem hom_qtm_ideal_idele (A : FractionalIdeal (𝓞 F)⁰ F) :
    ∃ t : homQhnIdeles (HomOhcCompletion F), (∀ w, t.1 (.inl w) = 1) ∧ HomQtmIdeal t A := by
  have h1 (w : HeightOneSpectrum (𝓞 F)) : ∃ ϖ : (HomOhcCompletion F (.inr w))ˣ,
      homLmjAbs (ϖ : HomOhcCompletion F (.inr w)) = (homQhnNorm F w : ℝ)⁻¹ := by
    obtain ⟨ϖ, hϖ0, -, hv⟩ := place_uniformizer_valuation w
    have h2 := hom_qtm_abs_valued w hv
    refine ⟨Units.mk0 (ϖ : w.adicCompletion F) fun h => hϖ0 (Subtype.ext h), ?_⟩
    rw [← zpow_neg_one]
    exact h2
  choose ϖ hϖ using h1
  let s : ∀ v, (HomOhcCompletion F v)ˣ
    | .inl _ => 1
    | .inr w => ϖ w ^ FractionalIdeal.count F w A
  have h3 (w : HeightOneSpectrum (𝓞 F)) : homLmjAbs (s (.inr w) : HomOhcCompletion F (.inr w)) =
      (homQhnNorm F w : ℝ) ^ (-(FractionalIdeal.count F w A)) := by
    show homLmjAbs ((ϖ w ^ FractionalIdeal.count F w A : (HomOhcCompletion F (.inr w))ˣ) :
      HomOhcCompletion F (.inr w)) = _
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hϖ, inv_zpow, zpow_neg]
  refine ⟨⟨s, ?_⟩, fun _ => rfl, h3⟩
  show {v | ¬ homLmjAbs (s v : HomOhcCompletion F v) = 1}.Finite
  have h4 : {w | ¬ FractionalIdeal.count F w A = 0}.Finite := FractionalIdeal.finite_factors A
  refine (h4.image Sum.inr).subset ?_
  rintro (w | w) hv
  · exact absurd (by show homLmjAbs ((1 : (HomOhcCompletion F (.inl w))ˣ) : HomOhcCompletion F
      (.inl w)) = 1; rw [Units.val_one, map_one]) hv
  · refine ⟨w, fun h => hv ?_, rfl⟩
    rw [h3, h, neg_zero, zpow_zero]

/-! ### The infinite places -/

variable (F)

/-- The components at the infinite places, as a point of ℝ^r₁ × ℂ^r₂. -/
noncomputable def homQtmMixed (t : homQhnIdeles (HomOhcCompletion F)) : mixedSpace F :=
  (fun w => homQhnReal F w.1 w.2 (t.1 (.inl w.1) : HomOhcCompletion F (.inl w.1)),
    fun w => homQhnComplex F w.1 w.2 (t.1 (.inl w.1) : HomOhcCompletion F (.inl w.1)))

variable {F}

theorem hom_qtm_mixed_norm (t : homQhnIdeles (HomOhcCompletion F)) (w : InfinitePlace F) :
    normAtPlace w (homQtmMixed F t) ^ w.mult =
      homLmjAbs (t.1 (.inl w) : HomOhcCompletion F (.inl w)) := by
  rw [← hom_rmj_abs_number_field]
  show _ = ‖((t.1 (.inl w) : (HomOhcCompletion F (.inl w))ˣ) : HomOhcCompletion F (.inl w))‖ ^
    w.mult
  congr 1
  rcases w.isReal_or_isComplex with h | h
  · rw [normAtPlace_apply_of_isReal h]
    exact (hom_qhn_real_isometry F w h).norm_map_of_map_zero (map_zero (homQhnReal F w h)) _
  · rw [normAtPlace_apply_of_isComplex h]
    exact (hom_qhn_complex_isometry F w h).norm_map_of_map_zero (map_zero (homQhnComplex F w h)) _

theorem hom_qtm_mixed_ne (t : homQhnIdeles (HomOhcCompletion F)) :
    mixedEmbedding.norm (homQtmMixed F t) ≠ 0 := by
  refine mixedEmbedding.norm_ne_zero_iff.mpr fun w h => ?_
  have h1 := hom_qtm_mixed_norm t w
  rw [h, zero_pow InfinitePlace.mult_ne_zero] at h1
  exact (hom_lmj_abs_pos (t.1 (.inl w)).ne_zero).ne h1

theorem hom_qtm_mixed_mul (c : Fˣ) (t : homQhnIdeles (HomOhcCompletion F)) :
    homQtmMixed F (homQtmPrincipal F c * t) = mixedEmbedding F c * homQtmMixed F t := by
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · show homQhnReal F w.1 w.2 (homOhcEmb F (.inl w.1) c * (t.1 (.inl w.1) : _)) = _
    rw [map_mul]
    congr 1
    exact InfinitePlace.Completion.extensionEmbedding_of_isReal_coe w.2 _
  · show homQhnComplex F w.1 w.2 (homOhcEmb F (.inl w.1) c * (t.1 (.inl w.1) : _)) = _
    rw [map_mul]
    congr 1
    exact InfinitePlace.Completion.extensionEmbedding_coe w.1 _

/-! ### Representatives for F* -/

variable (F)

/-- An integral ideal in each ideal class. -/
noncomputable def homQtmClassRep (C : ClassGroup (𝓞 F)) : (Ideal (𝓞 F))⁰ :=
  Function.surjInv ClassGroup.mk0_surjective C

theorem hom_qtm_class_rep (C : ClassGroup (𝓞 F)) : ClassGroup.mk0 (homQtmClassRep F C) = C :=
  Function.surjInv_eq _ C

/-- The ideles with the ideal A and with infinite part in the representatives for the units. -/
def homQtmPiece (w : InfinitePlace F) (A : FractionalIdeal (𝓞 F)⁰ F) :
    Set (homQhnIdeles (HomOhcCompletion F)) :=
  {t | HomQtmIdeal t A ∧ homQtmMixed F t ∈ homQtmReps F w}

/-- **A set of representatives for F* in 𝔸_Fˣ**: one piece for each ideal class. -/
def homQtmDomain (w : InfinitePlace F) : Set (homQhnIdeles (HomOhcCompletion F)) :=
  ⋃ C, homQtmPiece F w (homQtmClassRep F C).1

theorem hom_qtm_rep_ne (C : ClassGroup (𝓞 F)) :
    ((homQtmClassRep F C).1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
  FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.ne_zero (homQtmClassRep F C).2)

/-- The units of F with trivial ideal are the units of 𝒪_F. -/
theorem hom_qtm_unit {c : F} (hc : c ≠ 0) (h : FractionalIdeal.spanSingleton (𝓞 F)⁰ c = 1) :
    ∃ u : (𝓞 F)ˣ, ((u : 𝓞 F) : F) = c := by
  have h1 {c : F} (h : FractionalIdeal.spanSingleton (𝓞 F)⁰ c = 1) : ∃ a : 𝓞 F, (a : F) = c := by
    have h2 := FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ c
    rw [h] at h2
    exact (FractionalIdeal.mem_one_iff _).mp h2
  obtain ⟨a, ha⟩ := h1 h
  obtain ⟨b, hb⟩ := h1 (c := c⁻¹) (by rw [← FractionalIdeal.spanSingleton_inv, h, inv_one])
  have h3 : a * b = 1 := RingOfIntegers.ext (by
    show (a : F) * (b : F) = 1
    rw [ha, hb, mul_inv_cancel₀ hc])
  exact ⟨⟨a, b, h3, by rw [mul_comm, h3]⟩, ha⟩

/-- **Exactly one multiple c·t, c ∈ F*, lies in the set.** -/
theorem hom_qtm_domain_unique (w : InfinitePlace F) (t : homQhnIdeles (HomOhcCompletion F)) :
    ∃! c : Fˣ, homQtmPrincipal F c * t ∈ homQtmDomain F w := by
  obtain ⟨A, hA0, hA⟩ := hom_qtm_ideal_exists t
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨a, I, ha, hI⟩ := FractionalIdeal.exists_eq_spanSingleton_mul A
    have ha0 : algebraMap (𝓞 F) F a ≠ 0 := fun h => ha (RingOfIntegers.coe_injective
      (h.trans (map_zero _).symm))
    have hI0 : I ≠ 0 := by
      rintro rfl
      exact hA0 (by rw [hI, Ideal.zero_eq_bot, FractionalIdeal.coeIdeal_bot, mul_zero])
    let I' : (Ideal (𝓞 F))⁰ := ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI0⟩
    obtain ⟨x, hx0, hx⟩ := (ClassGroup.mk0_eq_mk0_iff_exists_fraction_ring F).mp
      (hom_qtm_class_rep F (ClassGroup.mk0 I')).symm
    let c : Fˣ := Units.mk0 (x * algebraMap (𝓞 F) F a) (mul_ne_zero hx0 ha0)
    have h1 : FractionalIdeal.spanSingleton (𝓞 F)⁰ (c : F) * A =
        (homQtmClassRep F (ClassGroup.mk0 I')).1 := by
      rw [← hx, hI, ← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton]
      congr 2
      show x * algebraMap (𝓞 F) F a * (algebraMap (𝓞 F) F a)⁻¹ = x
      rw [mul_assoc, mul_inv_cancel₀ ha0, mul_one]
    have h2 := hom_qtm_ideal_mul hA0 hA c
    rw [h1] at h2
    obtain ⟨u, hu, -⟩ := hom_qtm_reps_unique F w (hom_qtm_mixed_ne (homQtmPrincipal F c * t))
    let u' : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom u
    refine ⟨u' * c, mem_iUnion.mpr ⟨ClassGroup.mk0 I', ?_, ?_⟩⟩
    · have h3 := hom_qtm_ideal_mul (hom_qtm_rep_ne F _) h2 u'
      have h4 : FractionalIdeal.spanSingleton (𝓞 F)⁰ (u' : F) = 1 := by
        show FractionalIdeal.spanSingleton (𝓞 F)⁰ (algebraMap (𝓞 F) F (u : 𝓞 F)) = 1
        rw [← FractionalIdeal.coeIdeal_span_singleton, Ideal.span_singleton_eq_top.mpr u.isUnit,
          FractionalIdeal.coeIdeal_top]
      rwa [h4, one_mul, ← mul_assoc, ← map_mul] at h3
    · rw [map_mul, mul_assoc, hom_qtm_mixed_mul]
      exact hu
  · intro c c' h h'
    obtain ⟨C, hC1, hC2⟩ := mem_iUnion.mp h
    obtain ⟨C', hC1', hC2'⟩ := mem_iUnion.mp h'
    have hs (c : Fˣ) : FractionalIdeal.spanSingleton (𝓞 F)⁰ (c : F) ≠ 0 :=
      FractionalIdeal.spanSingleton_ne_zero_iff.mpr c.ne_zero
    have h1 := hom_qtm_ideal_unique (mul_ne_zero (hs c) hA0) (hom_qtm_rep_ne F C)
      (hom_qtm_ideal_mul hA0 hA c) hC1
    have h2 := hom_qtm_ideal_unique (mul_ne_zero (hs c') hA0) (hom_qtm_rep_ne F C')
      (hom_qtm_ideal_mul hA0 hA c') hC1'
    let e : Fˣ := c' * c⁻¹
    have he : e * c = c' := inv_mul_cancel_right c' c
    have h3 : FractionalIdeal.spanSingleton (𝓞 F)⁰ (e : F) *
        (homQtmClassRep F C).1 = (homQtmClassRep F C').1 := by
      rw [← h1, ← h2, ← mul_assoc, FractionalIdeal.spanSingleton_mul_spanSingleton, ← Units.val_mul,
        he]
    have h4 : C = C' := by
      rw [← hom_qtm_class_rep F C, ← hom_qtm_class_rep F C']
      exact (ClassGroup.mk0_eq_mk0_iff_exists_fraction_ring F).mpr ⟨e, e.ne_zero, h3⟩
    subst h4
    obtain ⟨u, hu⟩ := hom_qtm_unit F e.ne_zero
      (mul_right_cancel₀ (hom_qtm_rep_ne F C) (h3.trans (one_mul _).symm))
    have h5 : homQtmMixed F (homQtmPrincipal F c' * t) =
        u • homQtmMixed F (homQtmPrincipal F c * t) := by
      rw [← he, map_mul, mul_assoc, hom_qtm_mixed_mul, ← hu]
      rfl
    rw [h5] at hC2'
    have h6 := (hom_qtm_reps_unique F w (hom_qtm_mixed_ne _)).unique hC2'
      (show (1 : (𝓞 F)ˣ) • _ ∈ _ by rwa [one_smul])
    have h7 : e = 1 := Units.ext (by rw [← hu, h6]; rfl)
    rw [← he, h7, one_mul]

end Ideles

/-! ### The measure at the infinite places -/

section Arch
variable (F : Type*) [Field F] [NumberField F]
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone NumberField.Units

/-- The infinite places as the finite set T₀ of #51. -/
noncomputable def homQtmPlaces : InfinitePlace F ≃ homQhnInfinite F :=
  Equiv.ofBijective (fun w => ⟨.inl w, (hom_qhn_infinite_mem F _).mpr ⟨w, rfl⟩⟩)
    ⟨fun _ _ h => Sum.inl_injective (congrArg Subtype.val h), fun v => by
      obtain ⟨w, hw⟩ := (hom_qhn_infinite_mem F _).mp v.2
      exact ⟨w, Subtype.ext hw.symm⟩⟩

/-- The component at the infinite place w. -/
noncomputable def homQtmComp (y : ∀ v : homQhnInfinite F, (HomOhcCompletion F v.1)ˣ)
    (w : InfinitePlace F) : (HomOhcCompletion F (.inl w))ˣ := y (homQtmPlaces F w)

/-- The components at the infinite places, from a family of units at these places. -/
noncomputable def homQtmArch (y : ∀ v : homQhnInfinite F, (HomOhcCompletion F v)ˣ) :
    mixedSpace F :=
  (fun w => homQhnReal F w.1 w.2 (homQtmComp F y w.1 : HomOhcCompletion F (.inl w.1)),
    fun w => homQhnComplex F w.1 w.2 (homQtmComp F y w.1 : HomOhcCompletion F (.inl w.1)))

theorem hom_qtm_arch_norm (y : ∀ v : homQhnInfinite F, (HomOhcCompletion F v)ˣ) :
    mixedEmbedding.norm (homQtmArch F y) =
      ∏ v : homQhnInfinite F, homLmjAbs (y v : HomOhcCompletion F v.1) := by
  rw [mixedEmbedding.norm_apply, ← (homQtmPlaces F).prod_comp]
  refine Finset.prod_congr rfl fun w _ => ?_
  show _ = homLmjAbs (homQtmComp F y w : HomOhcCompletion F (.inl w))
  rw [← hom_rmj_abs_number_field]
  show _ = ‖(homQtmComp F y w : HomOhcCompletion F (.inl w))‖ ^ w.mult
  congr 1
  rcases w.isReal_or_isComplex with h | h
  · rw [normAtPlace_apply_of_isReal h]
    exact (hom_qhn_real_isometry F w h).norm_map_of_map_zero (map_zero (homQhnReal F w h)) _
  · rw [normAtPlace_apply_of_isComplex h]
    exact (hom_qhn_complex_isometry F w h).norm_map_of_map_zero (map_zero (homQhnComplex F w h)) _

variable [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)]

theorem hom_qtm_arch_measurable : Measurable (homQtmArch F) := by
  refine (measurable_pi_lambda _ fun w => ?_).prodMk (measurable_pi_lambda _ fun w => ?_)
  · exact (hom_qhn_real_isometry F w.1 w.2).continuous.measurable.comp
      ((hom_qhn_units_embedding (K := HomOhcCompletion F (.inl w.1))).measurable.comp
        (measurable_pi_apply (homQtmPlaces F w.1)))
  · exact (hom_qhn_complex_isometry F w.1 w.2).continuous.measurable.comp
      ((hom_qhn_units_embedding (K := HomOhcCompletion F (.inl w.1))).measurable.comp
        (measurable_pi_apply (homQtmPlaces F w.1)))

/-- The additive measure dx_v on the units. -/
noncomputable def homQtmUnits (v : InfinitePlace F ⊕ HeightOneSpectrum (𝓞 F)) :
    Measure (HomOhcCompletion F v)ˣ := (homQhnDual F v).comap Units.val

theorem hom_qtm_units_density (v) : homQtmUnits F v =
    (homQhnTorus (homQhnDual F v)).withDensity
      fun t => ENNReal.ofReal (homLmjAbs (t : HomOhcCompletion F v)) := by
  have h1 := hom_qhn_density_cancel (homQtmUnits F v)
    (w := fun t => (homLmjAbs (t : HomOhcCompletion F v))⁻¹)
    (hom_lmj_abs_measurable.comp
      (hom_qhn_units_embedding (K := HomOhcCompletion F v)).measurable).inv
    fun t => inv_pos.mpr (hom_lmj_abs_pos t.ne_zero)
  simp only [inv_inv] at h1
  exact h1.symm

instance homQtmUnitsSigma (v) : SigmaFinite (homQtmUnits F v) := by
  rw [hom_qtm_units_density]
  exact SigmaFinite.withDensity_ofReal _

/-- The units have full measure. -/
theorem hom_qtm_units_map (v) : (homQtmUnits F v).map Units.val = homQhnDual F v := by
  rw [homQtmUnits, (hom_qhn_units_embedding (K := HomOhcCompletion F v)).map_comap]
  refine Measure.restrict_eq_self_of_ae_mem ?_
  have h1 : ∀ᵐ x ∂homQhnDual F v, x ≠ 0 := by
    rw [ae_iff]
    simp only [ne_eq, not_not, setOf_eq_eq_singleton]
    exact measure_singleton 0
  filter_upwards [h1] with x hx
  exact ⟨Units.mk0 x hx, rfl⟩

theorem hom_qtm_real_preserving (w : {w : InfinitePlace F // w.IsReal}) : MeasurePreserving
    (fun t : (HomOhcCompletion F (.inl w.1))ˣ => homQhnReal F w.1 w.2 t)
      (homQtmUnits F (.inl w.1)) volume := by
  have h1 := (hom_qhn_real_isometry F w.1 w.2).continuous.measurable
  have h2 := (hom_qhn_units_embedding (K := HomOhcCompletion F (.inl w.1))).measurable
  refine ⟨h1.comp h2, ?_⟩
  rw [← (hom_qhn_dual_values F).1 w.1 w.2, ← hom_qtm_units_map, Measure.map_map h1 h2]
  rfl

theorem hom_qtm_complex_preserving (w : {w : InfinitePlace F // w.IsComplex}) : MeasurePreserving
    (fun t : (HomOhcCompletion F (.inl w.1))ˣ => homQhnComplex F w.1 w.2 t)
      (homQtmUnits F (.inl w.1)) (((2 : ℝ≥0) : ℝ≥0∞) • volume) := by
  have h1 := (hom_qhn_complex_isometry F w.1 w.2).continuous.measurable
  have h2 := (hom_qhn_units_embedding (K := HomOhcCompletion F (.inl w.1))).measurable
  refine ⟨h1.comp h2, ?_⟩
  have h3 := (hom_qhn_dual_values F).2.1 w.1 w.2
  rw [← hom_qtm_units_map, Measure.map_map h1 h2] at h3
  exact h3

open Classical in
/-- A family over the infinite places from families over the real and the complex places. -/
noncomputable def homQtmGlue
    (p : (∀ w : {w : InfinitePlace F // w.IsReal}, (HomOhcCompletion F (.inl w.1))ˣ) ×
      (∀ w : {w : InfinitePlace F // w.IsComplex}, (HomOhcCompletion F (.inl w.1))ˣ)) :
    ∀ v : homQhnInfinite F, (HomOhcCompletion F v)ˣ
  | ⟨.inl w, _⟩ => if h : w.IsReal then p.1 ⟨w, h⟩ else
      p.2 ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp h⟩
  | ⟨.inr _, h⟩ => False.elim (by
      obtain ⟨w', hw'⟩ := (hom_qhn_infinite_mem F _).mp h
      exact Sum.inr_ne_inl hw')

omit [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)] in
open Classical in
theorem hom_qtm_glue_apply (p) (w : InfinitePlace F) : homQtmComp F (homQtmGlue F p) w =
    if h : w.IsReal then p.1 ⟨w, h⟩ else
      p.2 ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp h⟩ := rfl

omit [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)] in
theorem hom_qtm_glue_real (p) (w : {w : InfinitePlace F // w.IsReal}) :
    homQtmComp F (homQtmGlue F p) w.1 = p.1 w := by
  rw [hom_qtm_glue_apply, dif_pos w.2]

omit [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)] in
theorem hom_qtm_glue_complex (p) (w : {w : InfinitePlace F // w.IsComplex}) :
    homQtmComp F (homQtmGlue F p) w.1 = p.2 w := by
  rw [hom_qtm_glue_apply, dif_neg (InfinitePlace.not_isReal_iff_isComplex.mpr w.2)]

omit [∀ v, BorelSpace (HomOhcCompletion F v)] in
theorem hom_qtm_glue_measurable : Measurable (homQtmGlue F) := by
  refine measurable_pi_lambda _ fun v => ?_
  obtain ⟨w, rfl⟩ := (homQtmPlaces F).surjective v
  by_cases h : w.IsReal
  · have h1 : (fun p => homQtmComp F (homQtmGlue F p) w) = fun p => p.1 ⟨w, h⟩ :=
      funext fun p => hom_qtm_glue_real F p ⟨w, h⟩
    have h2 : Measurable fun p => homQtmComp F (homQtmGlue F p) w := by
      rw [h1]
      exact (measurable_pi_apply _).comp measurable_fst
    exact h2
  · have h' := InfinitePlace.not_isReal_iff_isComplex.mp h
    have h1 : (fun p => homQtmComp F (homQtmGlue F p) w) = fun p => p.2 ⟨w, h'⟩ :=
      funext fun p => hom_qtm_glue_complex F p ⟨w, h'⟩
    have h2 : Measurable fun p => homQtmComp F (homQtmGlue F p) w := by
      rw [h1]
      exact (measurable_pi_apply _).comp measurable_snd
    exact h2

open Classical in
theorem hom_qtm_glue_map : (Measure.pi fun v : homQhnInfinite F => homQtmUnits F v) =
    ((Measure.pi fun w : {w : InfinitePlace F // w.IsReal} => homQtmUnits F (.inl w.1)).prod
      (Measure.pi fun w : {w : InfinitePlace F // w.IsComplex} => homQtmUnits F (.inl w.1))).map
        (homQtmGlue F) := by
  refine Measure.pi_eq fun s hs => ?_
  have h1 : homQtmGlue F ⁻¹' univ.pi s =
      (univ.pi fun w : {w : InfinitePlace F // w.IsReal} => s (homQtmPlaces F w.1)) ×ˢ
        univ.pi fun w : {w : InfinitePlace F // w.IsComplex} => s (homQtmPlaces F w.1) := by
    ext p
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_prod]
    constructor
    · intro h
      exact ⟨fun w => by rw [← hom_qtm_glue_real]; exact h _,
        fun w => by rw [← hom_qtm_glue_complex]; exact h _⟩
    · rintro ⟨h, h'⟩ v
      obtain ⟨w, rfl⟩ := (homQtmPlaces F).surjective v
      by_cases hw : w.IsReal
      · show homQtmComp F (homQtmGlue F p) w ∈ _
        rw [hom_qtm_glue_real F p ⟨w, hw⟩]; exact h ⟨w, hw⟩
      · have hw' := InfinitePlace.not_isReal_iff_isComplex.mp hw
        show homQtmComp F (homQtmGlue F p) w ∈ _
        rw [hom_qtm_glue_complex F p ⟨w, hw'⟩]; exact h' ⟨w, hw'⟩
  rw [Measure.map_apply (hom_qtm_glue_measurable F) (MeasurableSet.univ_pi hs), h1,
    Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← (homQtmPlaces F).prod_comp,
    ← Fintype.prod_subtype_mul_prod_subtype (fun w : InfinitePlace F => w.IsReal)]
  congr 1
  exact (Fintype.prod_equiv (Equiv.subtypeEquivRight fun w =>
    InfinitePlace.not_isReal_iff_isComplex) _ _ fun w => rfl).symm

open Classical in
/-- **The archimedean measure**: ∏ dx_v over the infinite places is 2^{r₂} times the volume of
ℝ^r₁ × ℂ^r₂. -/
theorem hom_qtm_arch_map : (Measure.pi fun v : homQhnInfinite F => homQtmUnits F v).map
    (homQtmArch F) = (2 : ℝ≥0∞) ^ InfinitePlace.nrComplexPlaces F • volume := by
  have h1 : homQtmArch F ∘ homQtmGlue F = Prod.map
      (fun a (w : {w : InfinitePlace F // w.IsReal}) => homQhnReal F w.1 w.2 (a w))
      (fun b (w : {w : InfinitePlace F // w.IsComplex}) => homQhnComplex F w.1 w.2 (b w)) := by
    funext p
    refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
    · show homQhnReal F w.1 w.2 (homQtmComp F (homQtmGlue F p) w.1) = _
      rw [hom_qtm_glue_real]; rfl
    · show homQhnComplex F w.1 w.2 (homQtmComp F (homQtmGlue F p) w.1) = _
      rw [hom_qtm_glue_complex]; rfl
  haveI : SigmaFinite (((2 : ℝ≥0) : ℝ≥0∞) • (volume : Measure ℂ)) :=
    inferInstanceAs (SigmaFinite ((2 : ℝ≥0) • (volume : Measure ℂ)))
  have h2 := measurePreserving_pi _ _ (hom_qtm_real_preserving F)
  have h3 := measurePreserving_pi _ _ (hom_qtm_complex_preserving F)
  have h4 := hom_qhn_pi_smul (fun _ : {w : InfinitePlace F // w.IsComplex} => (volume : Measure ℂ))
    fun _ => 2
  rw [Finset.prod_const, Finset.card_univ] at h4
  have h5 := hom_qhn_prod_smul 1 ((2 : ℝ≥0) ^ InfinitePlace.nrComplexPlaces F)
    (Measure.pi fun _ : {w : InfinitePlace F // w.IsReal} => (volume : Measure ℝ))
    (Measure.pi fun _ : {w : InfinitePlace F // w.IsComplex} => (volume : Measure ℂ))
  rw [ENNReal.coe_one, one_smul, one_mul] at h5
  haveI : SFinite (Measure.pi fun _ : {w : InfinitePlace F // w.IsComplex} =>
    ((2 : ℝ≥0) : ℝ≥0∞) • (volume : Measure ℂ)) := inferInstance
  have h6 := (h2.prod h3).map_eq
  rw [hom_qtm_glue_map, Measure.map_map (hom_qtm_arch_measurable F) (hom_qtm_glue_measurable F), h1,
    h6]
  refine ((congrArg _ h4).trans h5).trans ?_
  rw [ENNReal.coe_pow]
  rfl

omit [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)] in
/-- The representatives for the units are stable under positive homotheties. -/
theorem hom_qtm_reps_smul (w : InfinitePlace F) {r : ℝ} (hr : 0 < r) (x : mixedSpace F) :
    r • x ∈ homQtmReps F w ↔ x ∈ homQtmReps F w := by
  have h1 (y : mixedSpace F) : (homQtmCoord F w (r • y)).arg = (homQtmCoord F w y).arg := by
    have h2 : homQtmCoord F w (r • y) = r * homQtmCoord F w y := by
      unfold homQtmCoord
      split_ifs <;> simp
    rw [h2, Complex.arg_real_mul _ hr]
  have h3 (u : (𝓞 F)ˣ) : u • r • x = r • u • x := by
    rw [unitSMul_smul, unitSMul_smul, mul_smul_comm]
  unfold homQtmReps
  simp only [mem_setOf_eq, smul_mem_iff_mem hr.ne', h1, h3]

omit [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)] in
open scoped Pointwise Classical in
/-- The volume grows linearly with the norm. -/
theorem hom_qtm_reps_scale (w : InfinitePlace F) {c : ℝ} (hc : 0 < c) :
    volume (homQtmReps F w ∩ {x | mixedEmbedding.norm x ≤ c}) =
      ENNReal.ofReal c * volume (homQtmReps F w ∩ {x | mixedEmbedding.norm x ≤ 1}) := by
  have hn : (Module.finrank ℚ F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  let r : ℝ := c ^ (Module.finrank ℚ F : ℝ)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos hc _
  have hrn : r ^ Module.finrank ℚ F = c := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, inv_mul_cancel₀ hn, Real.rpow_one]
  have h1 : homQtmReps F w ∩ {x | mixedEmbedding.norm x ≤ c} =
      r • (homQtmReps F w ∩ {x | mixedEmbedding.norm x ≤ 1}) := by
    ext x
    rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne', mem_inter_iff, mem_inter_iff,
      hom_qtm_reps_smul F w (inv_pos.mpr hr), mem_setOf_eq, mem_setOf_eq,
      mixedEmbedding.norm_smul, abs_of_pos (inv_pos.mpr hr), inv_pow, hrn,
      inv_mul_le_iff₀ hc, mul_one]
  rw [h1, Measure.addHaar_smul, mixedEmbedding.finrank, hrn, abs_of_pos hc]

end Arch

/-! ### The mass of the representatives -/

section Mass
variable (F : Type*) [Field F] [NumberField F]
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone NumberField.Units

/-- T(F), as a subgroup of T(𝔸). -/
noncomputable def homQtmGlobal : Subgroup (homQhnIdeles (HomOhcCompletion F)) :=
  (homQtmPrincipal F).range

/-- **T(F), as a subgroup of T(𝔸)¹.** -/
noncomputable def homQtmRational : Subgroup (homQhnLog (HomOhcCompletion F)).ker :=
  ((homQtmPrincipal F).codRestrict _ fun c =>
    MonoidHom.mem_ker.mpr (hom_qtm_principal_log F c)).range

instance homQtmFieldCountable : Countable Fˣ := by
  haveI : Countable F := (Module.finBasis ℚ F).equivFun.injective.countable
  exact Units.ext.countable

instance homQtmGlobalCountable : Countable (homQtmGlobal F) :=
  (MonoidHom.rangeRestrict_surjective _).countable

instance homQtmRationalCountable : Countable (homQtmRational F) :=
  (MonoidHom.rangeRestrict_surjective _).countable

/-- The set of representatives for F* in 𝔸¹. -/
def homQtmNormDomain (w : InfinitePlace F) : Set (homQhnLog (HomOhcCompletion F)).ker :=
  {k | k.1 ∈ homQtmDomain F w}

theorem hom_qtm_norm_domain_unique (w : InfinitePlace F)
    (k : (homQhnLog (HomOhcCompletion F)).ker) :
    ∃! γ : homQtmRational F, γ.1 * k ∈ homQtmNormDomain F w := by
  obtain ⟨c, hc, hc'⟩ := hom_qtm_domain_unique F w k.1
  refine ⟨⟨_, ⟨c, rfl⟩⟩, hc, ?_⟩
  rintro ⟨_, ⟨c', rfl⟩⟩ h
  have h1 : c' = c := hc' c' h
  subst h1
  rfl

variable [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)]

theorem hom_qtm_mixed_measurable : Measurable (homQtmMixed F) := by
  refine (measurable_pi_lambda _ fun w => ?_).prodMk (measurable_pi_lambda _ fun w => ?_)
  · exact (hom_qhn_real_isometry F w.1 w.2).continuous.measurable.comp
      ((hom_qhn_units_embedding (K := HomOhcCompletion F (.inl w.1))).measurable.comp
        ((measurable_pi_apply (Sum.inl w.1)).comp measurable_subtype_coe))
  · exact (hom_qhn_complex_isometry F w.1 w.2).continuous.measurable.comp
      ((hom_qhn_units_embedding (K := HomOhcCompletion F (.inl w.1))).measurable.comp
        ((measurable_pi_apply (Sum.inl w.1)).comp measurable_subtype_coe))

theorem hom_qtm_piece_measurable (w : InfinitePlace F) (A : FractionalIdeal (𝓞 F)⁰ F) :
    MeasurableSet (homQtmPiece F w A) := by
  haveI := countable_heightOneSpectrum F
  refine MeasurableSet.inter ?_ (hom_qtm_mixed_measurable F (hom_qtm_reps_measurable F w))
  have h1 : {t : homQhnIdeles (HomOhcCompletion F) | HomQtmIdeal t A} =
      ⋂ v : HeightOneSpectrum (𝓞 F), {t | homLmjAbs (t.1 (.inr v) : HomOhcCompletion F (.inr v)) =
        (homQhnNorm F v : ℝ) ^ (-(FractionalIdeal.count F v A))} := by
    ext t; simp [HomQtmIdeal]
  show MeasurableSet {t : homQhnIdeles (HomOhcCompletion F) | HomQtmIdeal t A}
  rw [h1]
  exact MeasurableSet.iInter fun v => measurableSet_eq_fun (hom_lmj_abs_measurable.comp
    ((hom_qhn_units_embedding (K := HomOhcCompletion F (.inr v))).measurable.comp
      ((measurable_pi_apply (Sum.inr v)).comp measurable_subtype_coe))) measurable_const

theorem hom_qtm_domain_measurable (w : InfinitePlace F) : MeasurableSet (homQtmDomain F w) :=
  MeasurableSet.iUnion fun _ => hom_qtm_piece_measurable F w _

theorem hom_qtm_norm_domain_measurable (w : InfinitePlace F) :
    MeasurableSet (homQtmNormDomain F w) :=
  measurable_subtype_coe (hom_qtm_domain_measurable F w)

/-- **A measurable fundamental domain for T(F) in T(𝔸)¹**, for every measure. -/
theorem hom_qtm_fundamental (w : InfinitePlace F)
    (μ : Measure (homQhnLog (HomOhcCompletion F)).ker) :
    IsFundamentalDomain (homQtmRational F) (homQtmNormDomain F w) μ :=
  IsFundamentalDomain.mk' (hom_qtm_norm_domain_measurable F w).nullMeasurableSet
    (hom_qtm_norm_domain_unique F w)

/-! ### The integral of |t| over the units at the finite places -/

/-- The product ∏_w vol(𝒪_wˣ) λ_w = ∏_w N(𝔡_w)^{-1/2} over the finite places. -/
noncomputable def homQtmTail : ℝ≥0 :=
  ∏' v, homQhnTail (homQhnUnits (HomOhcCompletion F))
    (fun v => (homQhnFactor F v : ℝ≥0∞) • homQhnTorus (homQhnDual F v)) (homQhnInfinite F) v

open Classical in
/-- The volume at the infinite places: 2^{r₂} times the volume of the representatives for the units
of norm at most one. -/
noncomputable def homQtmInfinite (w : InfinitePlace F) : ℝ≥0∞ :=
  (2 : ℝ≥0∞) ^ InfinitePlace.nrComplexPlaces F *
    volume (homQtmReps F w ∩ {x | mixedEmbedding.norm x ≤ 1})

omit [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)] in
theorem hom_qtm_ideal_one (t : homQhnIdeles (HomOhcCompletion F)) :
    HomQtmIdeal t 1 ↔ t ∈ homRmjStage (homQhnUnits (HomOhcCompletion F)) (homQhnInfinite F) := by
  constructor
  · rintro h (v | v) hv
    · exact absurd ((hom_qhn_infinite_mem F _).mpr ⟨v, rfl⟩) hv
    · show homLmjAbs (t.1 (.inr v) : HomOhcCompletion F (.inr v)) = 1
      rw [h v, FractionalIdeal.count_one, neg_zero, zpow_zero]
  · intro h v
    rw [FractionalIdeal.count_one, neg_zero, zpow_zero]
    refine h (.inr v) fun h1 => ?_
    obtain ⟨w, hw⟩ := (hom_qhn_infinite_mem F _).mp h1
    exact Sum.inr_ne_inl hw

omit [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)] in
/-- For an idele that is a unit at the finite places, |t| is the norm of the infinite part. -/
theorem hom_qtm_stage_log {t : homQhnIdeles (HomOhcCompletion F)}
    (ht : t ∈ homRmjStage (homQhnUnits (HomOhcCompletion F)) (homQhnInfinite F)) :
    Real.exp (homQhnLog (HomOhcCompletion F) t).toAdd = mixedEmbedding.norm (homQtmMixed F t) := by
  have h1 : (homQhnLog (HomOhcCompletion F) t).toAdd =
      ∑ v ∈ homQhnInfinite F, Real.log (homLmjAbs (t.1 v : HomOhcCompletion F v)) := by
    refine finsum_eq_sum_of_support_subset _ fun v hv => ?_
    refine Classical.byContradiction fun h => hv ?_
    have h2 : homLmjAbs (t.1 v : HomOhcCompletion F v) = 1 := ht v h
    simp only [h2, Real.log_one]
  have h2 := hom_qtm_arch_norm F
    (homRmjProj (homQhnUnits (HomOhcCompletion F)) (homQhnInfinite F) t)
  rw [h1, Real.exp_sum, ← Finset.prod_coe_sort]
  refine (Finset.prod_congr rfl fun v _ => ?_).trans h2.symm
  exact Real.exp_log (hom_lmj_abs_pos (t.1 v).ne_zero)

/-- The function |t| on |t| ≤ e^c. -/
noncomputable def homQtmCut (c a : ℝ) : ℝ≥0∞ :=
  (Iic c).indicator (fun a => ENNReal.ofReal (Real.exp a)) a

theorem hom_qtm_cut_measurable (c : ℝ) : Measurable (homQtmCut c) :=
  Real.measurable_exp.ennreal_ofReal.indicator measurableSet_Iic

theorem hom_qtm_cut_shift (a b : ℝ) :
    homQtmCut 0 (a + b) = ENNReal.ofReal (Real.exp b) * homQtmCut (-b) a := by
  unfold homQtmCut
  by_cases h : a + b ≤ 0
  · rw [indicator_of_mem (show a + b ∈ Iic 0 from h), indicator_of_mem (show a ∈ Iic (-b) from
      by rw [mem_Iic]; linarith), ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      add_comm b]
  · rw [indicator_of_not_mem (show a + b ∉ Iic 0 from h),
      indicator_of_not_mem (show a ∉ Iic (-b) from
      by rw [mem_Iic]; intro h'; exact h (by linarith)), mul_zero]

theorem hom_qtm_cut_integral : ∫⁻ a, homQtmCut 0 a = 1 := by
  unfold homQtmCut
  rw [lintegral_indicator measurableSet_Iic, ← ofReal_integral_eq_lintegral_ofReal
    (integrableOn_exp_Iic 0) (Eventually.of_forall fun a => (Real.exp_pos a).le),
    integral_exp_Iic_zero, ENNReal.ofReal_one]

/-- **The volume of one piece.** ∫ |t| over |t| ≤ e^c, over the ideles that are units at the finite
places, with infinite part in the representatives for 𝒪_Fˣ. -/
theorem hom_qtm_piece_integral {M : Measure (homQhnIdeles (HomOhcCompletion F))}
    (hM : HomQhnProduct (homQhnUnits (HomOhcCompletion F))
      (fun v => (homQhnFactor F v : ℝ≥0∞) • homQhnTorus (homQhnDual F v)) (homQhnInfinite F) M)
    (w : InfinitePlace F) (c : ℝ) :
    ∫⁻ t in homQtmPiece F w 1, homQtmCut c (homQhnLog (HomOhcCompletion F) t).toAdd ∂M =
      ENNReal.ofReal (Real.exp c) * (homQtmTail F * homQtmInfinite F w) := by
  classical
  let S := homQhnUnits (HomOhcCompletion F)
  let T := homQhnInfinite F
  let B : Set (mixedSpace F) := homQtmReps F w ∩ {x | mixedEmbedding.norm x ≤ Real.exp c}
  have hB : MeasurableSet B := (hom_qtm_reps_measurable F w).inter
    (measurableSet_le (mixedEmbedding.continuous_norm F).measurable measurable_const)
  let H : (∀ v : T, (HomOhcCompletion F v)ˣ) → ℝ≥0∞ := (homQtmArch F ⁻¹' B).indicator
    fun y => ENNReal.ofReal (∏ v : T, homLmjAbs (y v : HomOhcCompletion F v.1))
  have hg : Measurable fun y : (∀ v : T, (HomOhcCompletion F v)ˣ) =>
      ENNReal.ofReal (∏ v : T, homLmjAbs (y v : HomOhcCompletion F v.1)) :=
    (Finset.measurable_prod Finset.univ fun (v : T) _ => hom_lmj_abs_measurable.comp
      ((hom_qhn_units_embedding (K := HomOhcCompletion F v.1)).measurable.comp
        (measurable_pi_apply v))).ennreal_ofReal
  have hB' : MeasurableSet (homQtmArch F ⁻¹' B) := hom_qtm_arch_measurable F hB
  have hH : Measurable H := hg.indicator hB'
  have hst : MeasurableSet (homRmjStage S T) :=
    hom_rmj_stage_measurable (hom_qhn_sets_measurable F).2.1 T
  have hpr : Measurable (homRmjProj S T) := hom_rmj_proj_measurable T
  have h1 : ∫⁻ t in homQtmPiece F w 1, homQtmCut c (homQhnLog (HomOhcCompletion F) t).toAdd ∂M =
      ∫⁻ t in homRmjStage S T, H (homRmjProj S T t) ∂M := by
    rw [← lintegral_indicator (hom_qtm_piece_measurable F w 1)]
    refine Eq.trans ?_ (lintegral_indicator (α := homQhnIdeles (HomOhcCompletion F)) hst _)
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ homRmjStage S T
    · rw [indicator_of_mem ht]
      have h2 := hom_qtm_stage_log F ht
      have h3 := hom_qtm_arch_norm F (homRmjProj S T t)
      have h4 : homQtmArch F (homRmjProj S T t) = homQtmMixed F t := rfl
      by_cases h5 : homRmjProj S T t ∈ homQtmArch F ⁻¹' B
      · have h6 : homQtmMixed F t ∈ homQtmReps F w := h5.1
        have h7 : mixedEmbedding.norm (homQtmMixed F t) ≤ Real.exp c := h5.2
        rw [indicator_of_mem (show t ∈ homQtmPiece F w 1 from ⟨(hom_qtm_ideal_one F t).mpr ht, h6⟩)]
        rw [← h2, Real.exp_le_exp] at h7
        unfold homQtmCut
        rw [indicator_of_mem (show _ ∈ Iic c from h7)]
        show _ = (homQtmArch F ⁻¹' B).indicator _ _
        rw [indicator_of_mem h5, ← h3, h4, h2]
      · show _ = (homQtmArch F ⁻¹' B).indicator _ _
        rw [indicator_of_not_mem h5]
        by_cases h6 : t ∈ homQtmPiece F w 1
        · rw [indicator_of_mem h6]
          unfold homQtmCut
          refine indicator_of_not_mem (fun h7 => h5 ⟨h6.2, ?_⟩) _
          show mixedEmbedding.norm (homQtmMixed F t) ≤ _
          rw [← h2]
          exact Real.exp_le_exp.mpr h7
        · exact indicator_of_not_mem h6 _
    · rw [indicator_of_not_mem ht,
        indicator_of_not_mem fun h => ht ((hom_qtm_ideal_one F t).mp h.1)]
  have h2 : (fun v : T => (homQhnFactor F v : ℝ≥0∞) • homQhnTorus (homQhnDual F v)) =
      fun v : T => homQhnTorus (homQhnDual F v) := by
    funext v
    obtain ⟨w', rfl⟩ := (homQtmPlaces F).surjective v
    show ((1 : ℝ≥0) : ℝ≥0∞) • _ = _
    rw [ENNReal.coe_one, one_smul]
  have h3 := hom_qhn_pi_density (fun v : T => homQhnTorus (homQhnDual F v))
    (f := fun v t => homLmjAbs (t : HomOhcCompletion F v))
    (fun v => hom_lmj_abs_measurable.comp
      (hom_qhn_units_embedding (K := HomOhcCompletion F v)).measurable)
    fun v t => hom_lmj_abs_pos t.ne_zero
  have h4 : ∫⁻ y, H y ∂(Measure.pi fun v : T => homQhnTorus (homQhnDual F v)) =
      ENNReal.ofReal (Real.exp c) * homQtmInfinite F w := by
    rw [lintegral_indicator hB', ← withDensity_apply _ hB', ← h3]
    simp only [← hom_qtm_units_density]
    rw [← Measure.map_apply (hom_qtm_arch_measurable F) hB, hom_qtm_arch_map, Measure.smul_apply,
      smul_eq_mul, hom_qtm_reps_scale F w (Real.exp_pos c), homQtmInfinite]
    ring
  have h5 := (lintegral_map (μ := Measure.restrict (α := HomRmjSpace S) M (homRmjStage S T))
    hH hpr).symm
  refine h1.trans (h5.trans ((congrArg (fun m => ∫⁻ y, H y ∂m) (hM.stage T subset_rfl)).trans ?_))
  beta_reduce
  rw [h2, lintegral_smul_measure, h4, smul_eq_mul]
  show (homQtmTail F : ℝ≥0∞) * _ = _
  ring

/-- **The mass in terms of the volume at infinity.** For θ = ρ⁻¹ ∏ λ_v d^×t_v and the measure μ on
T(𝔸)¹ given by θ and da, the representatives have the mass ρ⁻¹ h ∏ N(𝔡_w)^{-1/2} 2^{r₂} V, with h
the class number. -/
theorem hom_qtm_domain_mass {ρ : ℝ≥0} {θ : Measure (homQhnIdeles (HomOhcCompletion F))}
    (hθ : HomQhnTorusHaar F ρ θ) {d : ℝ → homQhnIdeles (HomOhcCompletion F)} (hd : Measurable d)
    (hLd : ∀ a, homQhnLog (HomOhcCompletion F) (d a) = Multiplicative.ofAdd a)
    (hda : ∀ a b, d (a + b) = d a * d b) (w : InfinitePlace F) :
    homQhnKernel (homQhnLog (HomOhcCompletion F)) hLd θ (homQtmNormDomain F w) =
      ((ρ⁻¹ : ℝ≥0) : ℝ≥0∞) * (classNumber F * (homQtmTail F * homQtmInfinite F w)) := by
  classical
  let L := homQhnLog (HomOhcCompletion F)
  have hL : Measurable fun t => (L t).toAdd := hom_qhn_log_measurable
  haveI := hom_rhd_subgroup_mul (homQhnIdeles (HomOhcCompletion F))
  haveI := hom_rhd_subgroup_inv (homQhnIdeles (HomOhcCompletion F))
  haveI : θ.IsMulRightInvariant := by
    obtain ⟨dg, hg, -⟩ := (hom_qhn_specified F ρ).2.2
    exact (hom_qhn_invariant hθ hg).1
  haveI : SigmaFinite θ := by
    obtain ⟨dg, hg, -⟩ := (hom_qhn_specified F ρ).2.2
    obtain ⟨ν, hν, -⟩ := (hom_qhn_specified F ρ).1
    exact (hom_qhn_sigma hν hθ hg).2.1
  haveI : θ.IsMulLeftInvariant := ⟨fun g => by
    simpa only [mul_comm] using map_mul_right_eq_self θ g⟩
  have hD := hom_qtm_norm_domain_measurable F w
  let G : homQhnIdeles (HomOhcCompletion F) → ℝ≥0∞ := fun t => homQtmCut 0 (L t).toAdd
  have hG : Measurable G := (hom_qtm_cut_measurable 0).comp hL
  let E : Set (homQhnIdeles (HomOhcCompletion F)) := {t | t * (d (L t).toAdd)⁻¹ ∈ homQtmDomain F w}
  have hE : MeasurableSet E := (measurable_id.mul (hd.comp hL).inv) (hom_qtm_domain_measurable F w)
  -- the kernel measure, by the product formula da × μ = θ
  have h1 : homQhnKernel L hLd θ (homQtmNormDomain F w) = ∫⁻ t in E, G t ∂θ := by
    have h2 : Measurable fun x : ℝ × L.ker => (homQtmNormDomain F w).indicator 1 x.2 *
        homQtmCut 0 x.1 := ((measurable_one.indicator hD).comp measurable_snd).mul
          ((hom_qtm_cut_measurable 0).comp measurable_fst)
    have h3 := hom_qhn_kernel_lintegral L hL hd hLd hda θ h2
    simp only at h3
    rw [← lintegral_indicator hE]
    have h4 (k : L.ker) : ∫⁻ s : ℝ, (homQtmNormDomain F w).indicator (1 : L.ker → ℝ≥0∞) k *
        homQtmCut 0 s = (homQtmNormDomain F w).indicator 1 k := by
      rw [lintegral_const_mul _ (hom_qtm_cut_measurable 0), hom_qtm_cut_integral, mul_one]
    simp only [h4] at h3
    rw [lintegral_indicator_one hD] at h3
    rw [h3]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ E
    · rw [indicator_of_mem ht, indicator_of_mem (by exact ht), Pi.one_apply, one_mul]
    · rw [indicator_of_not_mem ht, indicator_of_not_mem (by exact ht), zero_mul]
  -- the two sets of representatives for F* in 𝔸ˣ
  have hlog (c : Fˣ) (t) : L (homQtmPrincipal F c * t) = L t := by
    rw [map_mul, hom_qtm_principal_log, one_mul]
  have hun {t} {X : Set (homQhnIdeles (HomOhcCompletion F))}
      (h : ∃! c : Fˣ, homQtmPrincipal F c * t ∈ X) : ∃! γ : homQtmGlobal F, γ.1 * t ∈ X := by
    obtain ⟨c, hc, hc'⟩ := h
    refine ⟨⟨_, ⟨c, rfl⟩⟩, hc, ?_⟩
    rintro ⟨_, ⟨c', rfl⟩⟩ h
    have h1 : c' = c := hc' c' h
    subst h1
    rfl
  have f1 : IsFundamentalDomain (homQtmGlobal F) E θ := by
    refine IsFundamentalDomain.mk' hE.nullMeasurableSet fun t => hun ?_
    have h2 := hom_qtm_domain_unique F w (t * (d (L t).toAdd)⁻¹)
    simpa only [E, mem_setOf_eq, hlog, mul_assoc] using h2
  have f2 : IsFundamentalDomain (homQtmGlobal F) (homQtmDomain F w) θ :=
    IsFundamentalDomain.mk' (hom_qtm_domain_measurable F w).nullMeasurableSet fun t =>
      hun (hom_qtm_domain_unique F w t)
  have h2 : ∫⁻ t in E, G t ∂θ = ∫⁻ t in homQtmDomain F w, G t ∂θ := by
    refine f1.setLIntegral_eq f2 G ?_
    rintro ⟨_, ⟨c, rfl⟩⟩ t
    show homQtmCut 0 (L (homQtmPrincipal F c * t)).toAdd = _
    rw [hlog]
  -- one piece
  obtain ⟨M, hM, hθM⟩ := id hθ
  have h3 (C : ClassGroup (𝓞 F)) : ∫⁻ t in homQtmPiece F w (homQtmClassRep F C).1, G t ∂θ =
      ((ρ⁻¹ : ℝ≥0) : ℝ≥0∞) * (homQtmTail F * homQtmInfinite F w) := by
    obtain ⟨s, hs, hsA⟩ := hom_qtm_ideal_idele ((homQtmClassRep F C).1 : FractionalIdeal (𝓞 F)⁰ F)
    have hp (t : homQhnIdeles (HomOhcCompletion F)) :
        t * s ∈ homQtmPiece F w (homQtmClassRep F C).1 ↔ t ∈ homQtmPiece F w 1 := by
      have e1 : homQtmMixed F (t * s) = homQtmMixed F t := by
        have e2 (v : InfinitePlace F) : (t * s).1 (.inl v) = t.1 (.inl v) := by
          show t.1 (.inl v) * s.1 (.inl v) = _
          rw [hs, mul_one]
        unfold homQtmMixed
        simp only [e2]
      have e3 : HomQtmIdeal (t * s) (homQtmClassRep F C).1 ↔ HomQtmIdeal t 1 := by
        refine forall_congr' fun v => ?_
        have hq : (homQhnNorm F v : ℝ) ≠ 0 := by
          exact_mod_cast (zero_lt_one.trans (hom_qhn_norm_one_lt F v)).ne'
        show homLmjAbs ((t.1 (.inr v) : HomOhcCompletion F (.inr v)) *
          (s.1 (.inr v) : HomOhcCompletion F (.inr v))) = _ ↔ _
        rw [map_mul, hsA v, FractionalIdeal.count_one, neg_zero, zpow_zero,
          mul_eq_right₀ (zpow_ne_zero _ hq)]
      show _ ∧ _ ↔ _ ∧ _
      rw [e1, e3]
    have hm := hom_qtm_piece_measurable F w (homQtmClassRep F C).1
    rw [← lintegral_indicator hm, ← lintegral_mul_right_eq_self _ s]
    let b := (L s).toAdd
    have hm1 := hom_qtm_piece_measurable F w 1
    have hm2 : Measurable ((homQtmPiece F w 1).indicator fun t => homQtmCut (-b) (L t).toAdd) :=
      ((hom_qtm_cut_measurable (-b)).comp hL).indicator hm1
    have e4 (t : homQhnIdeles (HomOhcCompletion F)) :
        (homQtmPiece F w (homQtmClassRep F C).1).indicator G (t * s) =
          ENNReal.ofReal (Real.exp b) * (homQtmPiece F w 1).indicator
            (fun t => homQtmCut (-b) (L t).toAdd) t := by
      by_cases ht : t ∈ homQtmPiece F w 1
      · rw [indicator_of_mem ((hp t).mpr ht), indicator_of_mem ht, ← hom_qtm_cut_shift]
        show homQtmCut 0 (L (t * s)).toAdd = _
        rw [map_mul, toAdd_mul]
      · rw [indicator_of_not_mem (mt (hp t).mp ht), indicator_of_not_mem ht, mul_zero]
    simp only [e4]
    rw [lintegral_const_mul _ hm2,
      lintegral_indicator hm1, hθM, Measure.restrict_smul, lintegral_smul_measure,
      hom_qtm_piece_integral F hM, smul_eq_mul, mul_left_comm, ← mul_assoc (ENNReal.ofReal _),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      ENNReal.ofReal_one, one_mul]
  show homQhnKernel L hLd θ (homQtmNormDomain F w) = _
  rw [h1, h2, homQtmDomain, lintegral_iUnion (fun C => hom_qtm_piece_measurable F w _),
    tsum_fintype, Finset.sum_congr rfl fun C _ => h3 C, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ]
  · rw [mul_left_comm]
    rfl
  · intro C C' hC
    refine disjoint_left.mpr fun t ht ht' => hC ?_
    have h5 := hom_qtm_ideal_unique (hom_qtm_rep_ne F C) (hom_qtm_rep_ne F C') ht.1 ht'.1
    have h6 : homQtmClassRep F C = homQtmClassRep F C' :=
      Subtype.ext (FractionalIdeal.coeIdeal_injective h5)
    rw [← hom_qtm_class_rep F C, h6, hom_qtm_class_rep]

end Mass

/-! ### The residue of ζ_F and τ(T) = 1 -/

section Residue
open scoped Real
variable (F : Type*) [Field F] [NumberField F]
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone NumberField.Units

/-- The Euler product is the Dirichlet series of the number of ideals of norm n. -/
theorem hom_qtm_euler_series {s : ℝ} (hs : 1 < s) :
    HasSum (fun n : ℕ => homQtmIdealCount F n * (n : ℝ) ^ (-s))
      (∏' w : HeightOneSpectrum (𝓞 F), (1 - (homQhnNorm F w : ℝ) ^ (-s))⁻¹) := by
  have h1 := (Equiv.sigmaFiberEquiv fun I : (Ideal (𝓞 F))⁰ => Ideal.absNorm I.1).hasSum_iff.mpr
    (hom_qhn_hasSum_euler F hs)
  refine h1.sigma fun n => ?_
  haveI : Finite {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm I.1 = n} := by
    haveI := hom_qtm_norm_finite F n
    exact Finite.of_injective (fun I => (⟨I.1, I.2.le⟩ :
      {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm I.1 ≤ n})) fun I I' h =>
        Subtype.ext (Subtype.mk.inj h)
  haveI := Fintype.ofFinite {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm I.1 = n}
  have h2 := hasSum_fintype fun _ : {I : (Ideal (𝓞 F))⁰ // Ideal.absNorm I.1 = n} =>
    (n : ℝ) ^ (-s)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card] at h2
  refine h2.congr_fun fun I => ?_
  show (Ideal.absNorm I.1.1 : ℝ) ^ (-s) = _
  rw [I.2]

/-- **The residue of ζ_F at 1** as the density of the ideals: (s − 1)ζ_F(s) → h·κ₀. -/
theorem hom_qtm_residue_tendsto : Tendsto (fun s : ℝ => (s - 1) * ∏' w : HeightOneSpectrum (𝓞 F),
    (1 - (homQhnNorm F w : ℝ) ^ (-s))⁻¹) (𝓝[>] 1) (𝓝 (classNumber F * homQtmClassDensity F)) := by
  have h1 := LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg (homQtmIdealCount F)
    (hom_qtm_count_tendsto F) fun n => Nat.cast_nonneg _
  refine tendsto_ofReal_iff.mp (h1.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s (hs : 1 < s)
  have h2 : HasSum (fun n : ℕ => LSeries.term (fun n => (homQtmIdealCount F n : ℂ)) s n)
      ((∏' w : HeightOneSpectrum (𝓞 F), (1 - (homQhnNorm F w : ℝ) ^ (-s))⁻¹ : ℝ) : ℂ) := by
    refine (Complex.hasSum_ofReal.mpr (hom_qtm_euler_series F hs)).congr_fun fun n => ?_
    by_cases hn : n = 0
    · subst hn
      rw [LSeries.term_zero, Nat.cast_zero, Real.zero_rpow (neg_ne_zero.mpr (by linarith)),
        mul_zero, Complex.ofReal_zero]
    · rw [LSeries.term_of_ne_zero hn, Complex.ofReal_mul, Complex.ofReal_cpow (Nat.cast_nonneg n),
        Complex.ofReal_neg, Complex.ofReal_natCast, Complex.cpow_neg, div_eq_mul_inv]
  rw [LSeries, h2.tsum_eq]
  push_cast
  rfl

/-- The constant of the class number formula: 2^{r₁}(2π)^{r₂} h R / (w |d_F|^{1/2}). -/
noncomputable def homQtmResidue : ℝ :=
  2 ^ InfinitePlace.nrRealPlaces F * (2 * π) ^ InfinitePlace.nrComplexPlaces F *
    (classNumber F * regulator F) / (torsionOrder F * √|(discr F : ℝ)|)

theorem hom_qtm_residue_pos : 0 < homQtmResidue F := by
  have h1 : (0 : ℝ) < classNumber F := Nat.cast_pos.mpr Fintype.card_pos
  have h2 : 0 < regulator F := (regulator_pos F)
  have h3 : (0 : ℝ) < torsionOrder F := Nat.cast_pos.mpr (torsionOrder F).pos
  have h4 : (discr F : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (discr_ne_zero F)
  have h5 : 0 < √|(discr F : ℝ)| := Real.sqrt_pos.mpr (abs_pos.mpr h4)
  unfold homQtmResidue
  positivity

theorem hom_qtm_cone_value : homQtmCone F = 2 ^ InfinitePlace.nrRealPlaces F *
    π ^ InfinitePlace.nrComplexPlaces F * regulator F := by
  rw [homQtmCone, volume_normLeOne, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (regulator_pos F).le]
  simp

theorem hom_qtm_residue_value : classNumber F * homQtmClassDensity F = homQtmResidue F := by
  have h3 : (torsionOrder F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (torsionOrder F).pos.ne'
  have h4 : (discr F : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (discr_ne_zero F)
  have h5 : √|(discr F : ℝ)| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr h4)).ne'
  rw [homQtmClassDensity, hom_qtm_cone_value, homQtmResidue, mul_pow, inv_pow]
  field_simp
  ring

/-- **The class number formula.** The residue ρ of #51 exists for every number field F, and
ρ = 2^{r₁}(2π)^{r₂} h R / (w |d_F|^{1/2}). -/
theorem hom_qtm_residue : HomQhnResidue F (homQtmResidue F).toNNReal := by
  have h1 := hom_qtm_residue_pos F
  refine ⟨(Real.toNNReal_pos.mpr h1).ne', ?_⟩
  rw [Real.coe_toNNReal _ h1.le, ← hom_qtm_residue_value]
  exact hom_qtm_residue_tendsto F

end Residue

section Tail
variable (F : Type*) [Field F] [NumberField F]
  [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)]
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone NumberField.Units

omit [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)] in
/-- ∏_w N(𝔡_w) = |d_F|. -/
theorem hom_qtm_different_prod :
    ((∏ᶠ w, homQhnDifferent F w : ℕ) : ℝ) = |(discr F : ℝ)| := by
  have h1 : (∏ᶠ w : HeightOneSpectrum (𝓞 F), homQhnDifferent F w) =
      Ideal.absNorm (differentIdeal ℤ (𝓞 F)) := by
    conv_rhs => rw [← Ideal.finprod_heightOneSpectrum_factorization (hom_qhn_different_ne F)]
    exact ((Ideal.absNorm : Ideal (𝓞 F) →*₀ ℕ).toMonoidHom.map_finprod
      (Ideal.finite_mulSupport (hom_qhn_different_ne F))).symm
  rw [h1]
  exact_mod_cast hom_qtm_different_discr F

/-- **The discriminant factor**: ∏_w N(𝔡_w)^{-1/2} = |d_F|^{-1/2}. -/
theorem hom_qtm_tail_value : (homQtmTail F : ℝ) = (√|(discr F : ℝ)|)⁻¹ := by
  classical
  let g : ℕ →* ℝ≥0 :=
    { toFun := fun n => NNReal.sqrt (n : ℝ≥0)⁻¹
      map_one' := by simp
      map_mul' := fun a b => by rw [Nat.cast_mul, mul_inv, NNReal.sqrt_mul] }
  have h1 (w : HeightOneSpectrum (𝓞 F)) : homQhnTail (homQhnUnits (HomOhcCompletion F))
      (fun v => (homQhnFactor F v : ℝ≥0∞) • homQhnTorus (homQhnDual F v)) (homQhnInfinite F)
        (.inr w) = g (homQhnDifferent F w) := by
    refine (if_neg fun h => ?_).trans ?_
    · obtain ⟨w', hw'⟩ := (hom_qhn_infinite_mem F _).mp h
      exact Sum.inr_ne_inl hw'
    · rw [(hom_qhn_finite_masses F w).2.1, ENNReal.toNNReal_coe]
      rfl
  have h2 : homQtmTail F = ∏' w : HeightOneSpectrum (𝓞 F), g (homQhnDifferent F w) := by
    simp only [← h1]
    refine (Function.Injective.tprod_eq Sum.inr_injective ?_).symm
    rintro (w | w) hw
    · exact absurd (if_pos ((hom_qhn_infinite_mem F _).mpr ⟨w, rfl⟩)) hw
    · exact ⟨w, rfl⟩
  have h3 : (Function.mulSupport fun w => homQhnDifferent F w).Finite := hom_qhn_different_finite F
  have h4 : (Function.mulSupport fun w => g (homQhnDifferent F w)).Finite :=
    h3.subset fun w hw h => hw (by show g _ = 1; rw [show homQhnDifferent F w = 1 from h, map_one])
  rw [h2, tprod_eq_finprod h4, ← g.map_finprod h3]
  show ((NNReal.sqrt ((∏ᶠ w, homQhnDifferent F w : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = _
  rw [Real.coe_sqrt, NNReal.coe_inv, NNReal.coe_natCast, hom_qtm_different_prod, Real.sqrt_inv]

omit [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)] in
theorem hom_qtm_infinite_value (w : InfinitePlace F) : homQtmInfinite F w =
    ENNReal.ofReal (2 ^ InfinitePlace.nrComplexPlaces F * homQtmCone F / torsionOrder F) := by
  classical
  have h1 := hom_qtm_reps_volume F w
  have h3 : (0 : ℝ) < torsionOrder F := Nat.cast_pos.mpr (torsionOrder F).pos
  have h4 : volume (normLeOne F) ≠ ∞ := by
    rw [volume_normLeOne]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
      (ENNReal.pow_ne_top ENNReal.coe_ne_top)) ENNReal.ofReal_ne_top
  have h5 : volume (homQtmReps F w ∩ {x | mixedEmbedding.norm x ≤ 1}) =
      ENNReal.ofReal (homQtmCone F / torsionOrder F) := by
    rw [ENNReal.ofReal_div_of_pos h3, homQtmCone, ENNReal.ofReal_toReal h4, ENNReal.ofReal_natCast,
      ENNReal.eq_div_iff (by exact_mod_cast h3.ne') (ENNReal.natCast_ne_top _), h1]
  rw [homQtmInfinite, h5, mul_div_assoc, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

end Tail

section Main
variable (F : Type*) [Field F] [NumberField F]
  [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)]

/-- **The covolume of T(F) in T(𝔸)¹.** For every ρ ≠ 0, and the measure μ on T(𝔸)¹ given by
θ = ρ⁻¹ ∏ λ_v d^×t_v and Lebesgue measure da, every measurable fundamental domain D of T(F) has the
mass μ(D) = ρ⁻¹ · 2^{r₁}(2π)^{r₂} h R / (w |d_F|^{1/2}). -/
theorem hom_qtm_covolume {ρ : ℝ≥0} (hρ : ρ ≠ 0) {θ : Measure (homQhnIdeles (HomOhcCompletion F))}
    (hθ : HomQhnTorusHaar F ρ θ) {d : ℝ → homQhnIdeles (HomOhcCompletion F)} (hd : Measurable d)
    (hLd : ∀ a, homQhnLog (HomOhcCompletion F) (d a) = Multiplicative.ofAdd a)
    (hda : ∀ a b, d (a + b) = d a * d b) {D : Set (homQhnLog (HomOhcCompletion F)).ker}
    (hD : IsFundamentalDomain (homQtmRational F) D
      (homQhnKernel (homQhnLog (HomOhcCompletion F)) hLd θ)) :
    homQhnKernel (homQhnLog (HomOhcCompletion F)) hLd θ D =
      ENNReal.ofReal ((ρ : ℝ)⁻¹ * homQtmResidue F) := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  haveI := hom_rhd_subgroup_mul (homQhnIdeles (HomOhcCompletion F))
  haveI := hom_rhd_subgroup_inv (homQhnIdeles (HomOhcCompletion F))
  haveI := hom_rhd_subgroup_mul (homQhnLog (HomOhcCompletion F)).ker
  obtain ⟨ν, hν, -⟩ := (hom_qhn_specified F ρ).1
  obtain ⟨dg, hg, -⟩ := (hom_qhn_specified F ρ).2.2
  have h1 := (hom_qhn_right_haar hρ hν hθ hg hd hLd hda).2.1
  haveI : (homQhnKernel (homQhnLog (HomOhcCompletion F)) hLd θ).IsMulLeftInvariant := ⟨fun g => by
    simpa only [mul_comm] using map_mul_right_eq_self
      (homQhnKernel (homQhnLog (HomOhcCompletion F)) hLd θ) g⟩
  have h3 : (0 : ℝ) < NumberField.Units.torsionOrder F :=
    Nat.cast_pos.mpr (NumberField.Units.torsionOrder F).pos
  have h5 : 0 < √|(discr F : ℝ)| := Real.sqrt_pos.mpr (abs_pos.mpr
    (Int.cast_ne_zero.mpr (discr_ne_zero F)))
  have h6 : (homQtmTail F : ℝ≥0∞) = ENNReal.ofReal (√|(discr F : ℝ)|)⁻¹ := by
    rw [← hom_qtm_tail_value, ENNReal.ofReal_coe_nnreal]
  have h7 : 0 ≤ homQtmCone F := ENNReal.toReal_nonneg
  rw [hD.measure_eq (hom_qtm_fundamental F w _), hom_qtm_domain_mass F hθ hd hLd hda w, h6,
    hom_qtm_infinite_value, ← ENNReal.ofReal_mul (inv_nonneg.mpr h5.le), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), NNReal.coe_inv]
  congr 2
  rw [hom_qtm_cone_value, homQtmResidue, mul_pow]
  field_simp
  ring

/-- **τ(T) = 1 for T = 𝔾_m over every number field F**, in the normalization of §13. Let ρ be the
residue of ζ_F at 1, θ = ρ⁻¹ ∏ λ_v d^×t_v on T(𝔸), formed with the self-dual measures, and μ the
measure on T(𝔸)¹ given by θ and da. Every measurable fundamental domain for T(F) in T(𝔸)¹ has the
mass one. -/
theorem hom_qtm_mass_one {ρ : ℝ≥0} (hρ : HomQhnResidue F ρ)
    {θ : Measure (homQhnIdeles (HomOhcCompletion F))}
    (hθ : HomQhnTorusHaar F ρ θ) {d : ℝ → homQhnIdeles (HomOhcCompletion F)} (hd : Measurable d)
    (hLd : ∀ a, homQhnLog (HomOhcCompletion F) (d a) = Multiplicative.ofAdd a)
    (hda : ∀ a b, d (a + b) = d a * d b) {D : Set (homQhnLog (HomOhcCompletion F)).ker}
    (hD : IsFundamentalDomain (homQtmRational F) D
      (homQhnKernel (homQhnLog (HomOhcCompletion F)) hLd θ)) :
    homQhnKernel (homQhnLog (HomOhcCompletion F)) hLd θ D = 1 := by
  have h1 := hom_qhn_residue_unique F hρ (hom_qtm_residue F)
  have h2 := hom_qtm_residue_pos F
  rw [hom_qtm_covolume F hρ.1 hθ hd hLd hda hD, h1, Real.coe_toNNReal _ h2.le,
    inv_mul_cancel₀ h2.ne', ENNReal.ofReal_one]

end Main

/-! ### The quotient of #51, the mass formula and the orbit identity of #60 -/

section Quotient
variable (F : Type*) [Field F] [NumberField F]

local notation "Pl" => homOhcNumberField F

/-- The subgroup T(F) of T(𝔸)¹ is the one of #51. -/
theorem hom_qtm_rational_stab (k : (homQhnLog (HomOhcCompletion F)).ker) : k ∈ homQtmRational F ↔
    homQhnTorusMap Pl (hom_rmj_abs_number_field F) k ∈ homQohStab Pl := by
  have h1 (c : Fˣ) : homQhnTorusMap Pl (hom_rmj_abs_number_field F) (homQtmPrincipal F c) =
      homOhcRational Pl (homQohTorus F c) := by
    refine Subtype.ext (funext fun v => Subtype.ext ?_)
    ext i j
    show (homQohTorus (HomOhcCompletion F v) ((homQtmPrincipal F c).1 v)).1 i j =
      homOhcEmb F v ((homQohTorus F c).1 i j)
    have h2 : (homQtmPrincipal F c).1 v = Units.map (homOhcEmb F v).toMonoidHom c := rfl
    rw [h2]
    fin_cases i <;> fin_cases j <;> simp [homQohTorus]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, (h1 c).symm⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, Subtype.ext (Subtype.ext (funext fun v => hom_qoh_torus_injective ?_))⟩
    have h2 := (h1 c).trans hc
    exact congrFun (congrArg Subtype.val h2) v

/-- The representative of the class of k ∈ T(𝔸)¹. -/
noncomputable def homQtmPoint (w : InfinitePlace F) (k : (homQhnLog (HomOhcCompletion F)).ker) :
    homQtmNormDomain F w :=
  ⟨(hom_qtm_norm_domain_unique F w k).choose.1 * k,
    (hom_qtm_norm_domain_unique F w k).choose_spec.1⟩

theorem hom_qtm_point_eq (w : InfinitePlace F) {k : (homQhnLog (HomOhcCompletion F)).ker}
    {γ : homQtmRational F} (h : γ.1 * k ∈ homQtmNormDomain F w) :
    homQtmPoint F w k = ⟨γ.1 * k, h⟩ :=
  Subtype.ext (congrArg (fun δ : homQtmRational F => δ.1 * k)
    ((hom_qtm_norm_domain_unique F w k).choose_spec.2 γ h).symm)

theorem hom_qtm_point_mem (w : InfinitePlace F) (x : homQtmNormDomain F w) :
    homQtmPoint F w x = x := by
  have h1 : (1 : homQtmRational F).1 * x.1 = x.1 := one_mul _
  rw [hom_qtm_point_eq F w (γ := 1) (by rw [h1]; exact x.2)]
  exact Subtype.ext h1

theorem hom_qtm_point_iff (w : InfinitePlace F) (k k' : (homQhnLog (HomOhcCompletion F)).ker) :
    homQtmPoint F w k = homQtmPoint F w k' ↔ ∃ γ ∈ homQtmRational F, γ * k = k' := by
  constructor
  · intro h
    have h1 : (hom_qtm_norm_domain_unique F w k).choose.1 * k =
        (hom_qtm_norm_domain_unique F w k').choose.1 * k' := congrArg Subtype.val h
    refine ⟨_, mul_mem (inv_mem (hom_qtm_norm_domain_unique F w k').choose.2)
      (hom_qtm_norm_domain_unique F w k).choose.2, ?_⟩
    rw [mul_assoc, h1, inv_mul_cancel_left]
  · rintro ⟨γ, hγ, rfl⟩
    obtain ⟨δ, hδ, -⟩ := hom_qtm_norm_domain_unique F w (γ * k)
    have h1 : (δ * ⟨γ, hγ⟩ : homQtmRational F).1 * k = δ.1 * (γ * k) := mul_assoc _ _ _
    have h2 : (δ * ⟨γ, hγ⟩ : homQtmRational F).1 * k ∈ homQtmNormDomain F w := by
      rw [h1]; exact hδ
    rw [hom_qtm_point_eq F w hδ, hom_qtm_point_eq F w h2]
    exact Subtype.ext h1

theorem hom_qtm_point_mul (w : InfinitePlace F) (k k' : (homQhnLog (HomOhcCompletion F)).ker) :
    homQtmPoint F w ((homQtmPoint F w k).1 * k') = homQtmPoint F w (k * k') := by
  obtain ⟨γ, hγ, h⟩ := (hom_qtm_point_iff F w (homQtmPoint F w k).1 k).mp
    (hom_qtm_point_mem F w _)
  exact (hom_qtm_point_iff F w _ _).mpr ⟨γ, hγ, by rw [← mul_assoc, h]⟩

variable [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)]

theorem hom_qtm_point_measurable (w : InfinitePlace F) : Measurable (homQtmPoint F w) := by
  haveI := hom_rhd_subgroup_mul (homQhnIdeles (HomOhcCompletion F))
  haveI := hom_rhd_subgroup_mul (homQhnLog (HomOhcCompletion F)).ker
  intro B hB
  have hB' : MeasurableSet (Subtype.val '' B) :=
    (MeasurableEmbedding.subtype_coe
      (hom_qtm_norm_domain_measurable F w)).measurableSet_image.mpr hB
  have h1 : homQtmPoint F w ⁻¹' B =
      ⋃ γ : homQtmRational F, (fun k => γ.1 * k) ⁻¹' (Subtype.val '' B) := by
    ext k
    simp only [mem_preimage, mem_iUnion, mem_image]
    constructor
    · intro h
      exact ⟨(hom_qtm_norm_domain_unique F w k).choose, _, h, rfl⟩
    · rintro ⟨γ, x, hx, h⟩
      have h2 : γ.1 * k ∈ homQtmNormDomain F w := by
        have h3 : γ.1 * k = x.1 := h.symm
        rw [h3]; exact x.2
      rw [hom_qtm_point_eq F w h2]
      have h4 : (⟨γ.1 * k, h2⟩ : homQtmNormDomain F w) = x := Subtype.ext h.symm
      rwa [h4]
  rw [h1]
  exact MeasurableSet.iUnion fun γ => measurable_const_mul γ.1 hB'

/-- Right translation on the quotient T(F)\T(𝔸)¹. -/
noncomputable def homQtmAct (w : InfinitePlace F) (k : (homQhnLog (HomOhcCompletion F)).ker) :
    homQtmNormDomain F w ≃ᵐ homQtmNormDomain F w where
  toFun x := homQtmPoint F w (x.1 * k)
  invFun x := homQtmPoint F w (x.1 * k⁻¹)
  left_inv x := by
    show homQtmPoint F w ((homQtmPoint F w (x.1 * k)).1 * k⁻¹) = x
    rw [hom_qtm_point_mul, mul_inv_cancel_right, hom_qtm_point_mem]
  right_inv x := by
    show homQtmPoint F w ((homQtmPoint F w (x.1 * k⁻¹)).1 * k) = x
    rw [hom_qtm_point_mul, inv_mul_cancel_right, hom_qtm_point_mem]
  measurable_toFun := by
    haveI := hom_rhd_subgroup_mul (homQhnIdeles (HomOhcCompletion F))
    haveI := hom_rhd_subgroup_mul (homQhnLog (HomOhcCompletion F)).ker
    exact (hom_qtm_point_measurable F w).comp (measurable_subtype_coe.mul_const k)
  measurable_invFun := by
    haveI := hom_rhd_subgroup_mul (homQhnIdeles (HomOhcCompletion F))
    haveI := hom_rhd_subgroup_mul (homQhnLog (HomOhcCompletion F)).ker
    exact (hom_qtm_point_measurable F w).comp (measurable_subtype_coe.mul_const k⁻¹)

/-- **The quotient T(F)\T(𝔸)¹ of #51 exists.** An invariant measure μ on T(𝔸)¹ for which the
representatives have mass one gives the data `HomQhnQuotient`. -/
noncomputable def homQtmQuotient (w : InfinitePlace F)
    (μ : Measure (homQhnLog (HomOhcCompletion F)).ker) [μ.IsMulRightInvariant]
    (hμ : μ (homQtmNormDomain F w) = 1) :
    HomQhnQuotient (F := F) (homQtmNormDomain F w) (μ.comap Subtype.val) Subtype.val where
  q := homQtmPoint F w
  act := homQtmAct F w
  section_measurable := measurable_subtype_coe
  range_measurable := by
    rw [Subtype.range_coe]; exact hom_qtm_norm_domain_measurable F w
  right_inverse := hom_qtm_point_mem F w
  translate k k' := hom_qtm_point_mul F w k k'
  probability := ⟨by
    rw [(MeasurableEmbedding.subtype_coe (hom_qtm_norm_domain_measurable F w)).comap_apply,
      image_univ, Subtype.range_coe, hμ]⟩
  invariant k := by
    haveI := hom_rhd_subgroup_mul (homQhnIdeles (HomOhcCompletion F))
    haveI := hom_rhd_subgroup_mul (homQhnLog (HomOhcCompletion F)).ker
    haveI : μ.IsMulLeftInvariant := ⟨fun g => by
      simpa only [mul_comm] using map_mul_right_eq_self μ g⟩
    have he := MeasurableEmbedding.subtype_coe (hom_qtm_norm_domain_measurable F w)
    refine ⟨(homQtmAct F w k).measurable, ?_⟩
    ext B hB
    let R := homQtmPoint F w ⁻¹' B
    have hR : MeasurableSet R := hom_qtm_point_measurable F w hB
    let D' : Set (homQhnLog (HomOhcCompletion F)).ker := {y | y * k⁻¹ ∈ homQtmNormDomain F w}
    have hD' : MeasurableSet D' := measurable_mul_const k⁻¹ (hom_qtm_norm_domain_measurable F w)
    have h1 : IsFundamentalDomain (homQtmRational F) D' μ :=
      IsFundamentalDomain.mk' hD'.nullMeasurableSet fun y => by
        obtain ⟨γ, h, h'⟩ := hom_qtm_norm_domain_unique F w (y * k⁻¹)
        refine ⟨γ, ?_, fun δ hδ => h' δ ?_⟩
        · show γ.1 * y * k⁻¹ ∈ homQtmNormDomain F w
          rwa [mul_assoc]
        · have h2 : δ.1 * y * k⁻¹ ∈ homQtmNormDomain F w := hδ
          rwa [mul_assoc] at h2
    have h3 := h1.measure_set_eq (hom_qtm_fundamental F w μ) hR fun γ => by
      ext y
      show homQtmPoint F w (γ.1 * y) ∈ B ↔ homQtmPoint F w y ∈ B
      rw [(hom_qtm_point_iff F w y (γ.1 * y)).mpr ⟨γ.1, γ.2, rfl⟩]
    rw [Measure.map_apply (homQtmAct F w k).measurable hB, he.comap_apply, he.comap_apply]
    have h4 : Subtype.val '' B = R ∩ homQtmNormDomain F w := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨by show homQtmPoint F w x.1 ∈ B; rwa [hom_qtm_point_mem], x.2⟩
      · rintro ⟨h, hy⟩
        refine ⟨⟨y, hy⟩, ?_, rfl⟩
        have h5 : homQtmPoint F w y ∈ B := h
        rwa [hom_qtm_point_mem F w ⟨y, hy⟩] at h5
    have h5 : Subtype.val '' (homQtmAct F w k ⁻¹' B) = (fun y => y * k) ⁻¹' (R ∩ D') := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨hx, ?_⟩
        show x.1 * k * k⁻¹ ∈ homQtmNormDomain F w
        rw [mul_inv_cancel_right]; exact x.2
      · rintro ⟨h, hy⟩
        have h6 : y * k * k⁻¹ ∈ homQtmNormDomain F w := hy
        rw [mul_inv_cancel_right] at h6
        exact ⟨⟨y, h6⟩, h, rfl⟩
    rw [h4, h5, ← h3, measure_preimage_mul_right]
  quotient k k' := by
    rw [hom_qtm_point_iff]
    have hi := (hom_qhn_torus_map_embedding Pl (hom_rmj_abs_number_field F)).injective
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      exact ⟨_, (hom_qtm_rational_stab F γ).mp hγ, (map_mul _ _ _).symm⟩
    · rintro ⟨γ, hγ, h⟩
      obtain ⟨k₀, hk₀, rfl⟩ := hom_qhn_rational_kernel hγ
      refine ⟨⟨k₀, hk₀⟩, (hom_qtm_rational_stab F ⟨k₀, hk₀⟩).mpr hγ, Subtype.ext (hi ?_)⟩
      rw [← h, Subgroup.coe_mul, map_mul]

end Quotient

section Final
variable (F : Type*) [Field F] [NumberField F]
  [∀ v, MeasurableSpace (HomOhcCompletion F v)] [∀ v, BorelSpace (HomOhcCompletion F v)]

/-- **τ(T) = 1, with no hypothesis, for every number field F.** The residue ρ of ζ_F exists. There
are the measure θ = ρ⁻¹ ∏ λ_v d^×t_v on T(𝔸), a homomorphism d that is a section of Log, and a
measurable fundamental domain D for T(F) in T(𝔸)¹. For the measure μ on T(𝔸)¹ given by θ and da,
μ(D) = 1. -/
theorem hom_qtm_number_field : ∃ (ρ : ℝ≥0) (θ : Measure (homQhnIdeles (HomOhcCompletion F)))
    (d : ℝ → homQhnIdeles (HomOhcCompletion F))
    (hLd : ∀ a, homQhnLog (HomOhcCompletion F) (d a) = Multiplicative.ofAdd a)
    (D : Set (homQhnLog (HomOhcCompletion F)).ker),
    HomQhnResidue F ρ ∧ HomQhnTorusHaar F ρ θ ∧ Measurable d ∧ (∀ a b, d (a + b) = d a * d b) ∧
      MeasurableSet D ∧ (∀ k, ∃! γ : homQtmRational F, γ.1 * k ∈ D) ∧
      IsFundamentalDomain (homQtmRational F) D
        (homQhnKernel (homQhnLog (HomOhcCompletion F)) hLd θ) ∧
      homQhnKernel (homQhnLog (HomOhcCompletion F)) hLd θ D = 1 := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  have hρ := hom_qtm_residue F
  obtain ⟨θ, hθ, -⟩ := (hom_qhn_specified F (homQtmResidue F).toNNReal).2.1
  obtain ⟨d, hd, hLd, hda⟩ := hom_qhn_scaling F
  have hD := hom_qtm_fundamental F w (homQhnKernel (homQhnLog (HomOhcCompletion F)) hLd θ)
  exact ⟨_, θ, d, hLd, homQtmNormDomain F w, hρ, hθ, hd, hda, hom_qtm_norm_domain_measurable F w,
    hom_qtm_norm_domain_unique F w, hD, hom_qtm_mass_one F hρ hθ hd hLd hda hD⟩

/-- **The mass formula of #51 with τ = 1, and no quotient data as a hypothesis.** Let ρ be the
residue and let ν, θ, dg be the specified measures. The restriction π of μ to the set of
representatives Q = D for T(F)\T(𝔸)¹ is a probability measure, and it has the data of
`HomQhnQuotient`. The elements k d(a) σ(y),
k ∈ D, form a fundamental domain for T(F) in SL₂(𝔸), and on it dg = exp(h_z(g)) dπ da dν. -/
theorem hom_qtm_disintegration {ρ : ℝ≥0} (hρ : HomQhnResidue F ρ)
    {ν : Measure (HomOhcAdelicQuadric (homOhcNumberField F))}
    {θ : Measure (homQhnIdeles (HomOhcCompletion F))}
    {dg : Measure (homOhcAdelicGroup (homOhcNumberField F))}
    (hν : HomQhnNu F ρ ν) (hθ : HomQhnTorusHaar F ρ θ) (hg : HomQhnTamagawa F dg)
    {d : ℝ → homQhnIdeles (HomOhcCompletion F)} (hd : Measurable d)
    (hLd : ∀ a, homQhnLog (HomOhcCompletion F) (d a) = Multiplicative.ofAdd a)
    (hda : ∀ a b, d (a + b) = d a * d b) (w : InfinitePlace F) :
    let ι := homQhnTorusMap (homOhcNumberField F) (hom_rmj_abs_number_field F)
    let σ := homQhnSection (homOhcNumberField F) (hom_rmj_abs_number_field F)
    let s : homQtmNormDomain F w → (homQhnLog (HomOhcCompletion F)).ker := Subtype.val
    let π := (homQhnKernel (homQhnLog (HomOhcCompletion F)) hLd θ).comap s
    Nonempty (HomQhnQuotient (F := F) (homQtmNormDomain F w) π s) ∧
      IsFundamentalDomain (homQohStab (homOhcNumberField F)) (homRhdDomain ι σ d s) dg ∧
      dg.restrict (homRhdDomain ι σ d s) = (((ν.prod volume).prod π).map
        fun x => ι (s x.2) * (ι (d x.1.2) * σ x.1.1)).withDensity
          fun g => ENNReal.ofReal (Real.exp (homQhnExponent (homOhcNumberField F) g)) := by
  intro ι σ s π
  have h1 := (hom_qhn_right_haar hρ.1 hν hθ hg hd hLd hda).2.1
  have h2 := hom_qtm_mass_one F hρ hθ hd hLd hda (hom_qtm_fundamental F w _)
  let R := homQtmQuotient F w (homQhnKernel (homQhnLog (HomOhcCompletion F)) hLd θ) h2
  obtain ⟨-, -, h3, h4⟩ := hom_qhn_mass hρ.1 hν hθ hg hd hLd hda R
  refine ⟨⟨R⟩, h3, h4.trans ?_⟩
  have h5 : homQhnKernel (homQhnLog (HomOhcCompletion F)) hLd θ (range s) = 1 := by
    rw [show range s = homQtmNormDomain F w from Subtype.range_coe]; exact h2
  rw [h5, one_smul]

/-- **The orbit identity of #60 with the actual mass.** Let D be a measurable fundamental domain for
T(F) in T(𝔸)¹. The weight of the orbit of z₀, which is the only rational orbit, is the
mass μ(D). The sum over the rational orbits is the sum over Pic(T) = 0, and both are one. No mass
is assumed. -/
theorem hom_qtm_orbit_identity {ρ : ℝ≥0} (hρ : HomQhnResidue F ρ)
    {θ : Measure (homQhnIdeles (HomOhcCompletion F))}
    (hθ : HomQhnTorusHaar F ρ θ) {d : ℝ → homQhnIdeles (HomOhcCompletion F)} (hd : Measurable d)
    (hLd : ∀ a, homQhnLog (HomOhcCompletion F) (d a) = Multiplicative.ofAdd a)
    (hda : ∀ a b, d (a + b) = d a * d b) {D : Set (homQhnLog (HomOhcCompletion F)).ker}
    (hD : IsFundamentalDomain (homQtmRational F) D
      (homQhnKernel (homQhnLog (HomOhcCompletion F)) hLd θ))
    (y : HomOhcAdelicQuadric (homOhcNumberField F)) :
    let τ : HomQboOrbits F → ℝ :=
      fun _ => (homQhnKernel (homQhnLog (HomOhcCompletion F)) hLd θ D).toReal
    HasSum (homQboTerm (homOhcNumberField F) τ y)
      (∑ b, homEval (hom_qbo_places (homOhcNumberField F).emb) (homQboBase F)
        (homQboPair (homOhcNumberField F)) b (homQboAdelic (homOhcNumberField F) y)) ∧
    ∑ b, homEval (hom_qbo_places (homOhcNumberField F).emb) (homQboBase F)
      (homQboPair (homOhcNumberField F)) b (homQboAdelic (homOhcNumberField F) y) = 1 := by
  intro τ
  refine hom_qbo_number_field F ?_ y
  show (homQhnKernel (homQhnLog (HomOhcCompletion F)) hLd θ D).toReal = 1
  rw [hom_qtm_mass_one F hρ hθ hd hLd hda hD, ENNReal.toReal_one]

end Final

/-- **The case F = ℚ.** With ρ = 1, every measurable fundamental domain for ℚ* in the ideles of
norm one has the mass one. -/
theorem hom_qtm_rational [∀ v, MeasurableSpace (HomOhcCompletion ℚ v)]
    [∀ v, BorelSpace (HomOhcCompletion ℚ v)] {θ : Measure (homQhnIdeles (HomOhcCompletion ℚ))}
    (hθ : HomQhnTorusHaar ℚ 1 θ) {d : ℝ → homQhnIdeles (HomOhcCompletion ℚ)} (hd : Measurable d)
    (hLd : ∀ a, homQhnLog (HomOhcCompletion ℚ) (d a) = Multiplicative.ofAdd a)
    (hda : ∀ a b, d (a + b) = d a * d b) {D : Set (homQhnLog (HomOhcCompletion ℚ)).ker}
    (hD : IsFundamentalDomain (homQtmRational ℚ) D
      (homQhnKernel (homQhnLog (HomOhcCompletion ℚ)) hLd θ)) :
    homQhnKernel (homQhnLog (HomOhcCompletion ℚ)) hLd θ D = 1 :=
  hom_qtm_mass_one ℚ hom_qhn_residue_rat hθ hd hLd hda hD

end Manin
