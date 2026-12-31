import Manin.BiquadLaw
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Algebra.Module.Rat

/-! Example 9.3. A chosen embedding of the rational algebraic
closure into a local algebraic closure gives a continuous restriction
homomorphism. Sign coordinates do not depend on the chosen square roots. -/
namespace Manin

variable {F : Type} [Field F] [CharZero F]

/-- For each finite rational subextension, adjoining the images of a
basis over the local field gives a finite subextension whose pointwise
stabilizer restricts into the prescribed stabilizer. -/
theorem biquad_embedding_continuous
    (e : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure F)
    (r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →*
      (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ))
    (he : ∀ σ x, e (r σ x) = σ (e x)) : Continuous r := by
  apply continuous_of_continuousAt_one _ (continuousAt_def.mpr _)
  intro N hN
  rw [map_one,krullTopology_mem_nhds_one_iff] at hN
  obtain ⟨L,hL,hO⟩ := hN
  let b := Module.finBasis ℚ L
  let Y := Set.range (fun i => e (b i).val)
  let E := IntermediateField.adjoin F Y
  have hE : FiniteDimensional F E :=
    IntermediateField.finiteDimensional_adjoin (S := Y)
      (fun x _ => Algebra.IsIntegral.isIntegral x)
  rw [krullTopology_mem_nhds_one_iff]
  refine ⟨E,hE,fun σ hσ => hO ?_⟩
  have hs := (IntermediateField.mem_fixingSubgroup_iff E σ).mp hσ
  apply (IntermediateField.mem_fixingSubgroup_iff L (r σ)).mpr
  have hfix : (r σ).toLinearEquiv.toLinearMap.comp L.val.toLinearMap = L.val.toLinearMap := by
    apply b.ext
    intro i
    change r σ (b i).val = (b i).val
    have hinj : Function.Injective e := e.injective
    apply hinj
    rw [he]
    exact hs _ (IntermediateField.subset_adjoin F Y ⟨i,rfl⟩)
  intro x hx
  exact DFunLike.congr_fun hfix (⟨x,hx⟩ : L)

theorem biquad_embedding_restrict (e : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure F) :
    ∃ r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →*
      (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
      Continuous r ∧ ∀ σ x, e (r σ x) = σ (e x) := by
  letI : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure F) := e.toRingHom.toAlgebra
  let a : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →*
      (AlgebraicClosure F ≃ₐ[ℚ] AlgebraicClosure F) :=
    MonoidHom.mk' (AlgEquiv.restrictScalars ℚ) (fun _ _ => AlgEquiv.ext (fun _ => rfl))
  let r := (AlgEquiv.restrictNormalHom (F := ℚ) (K₁ := AlgebraicClosure F)
    (AlgebraicClosure ℚ)).comp a
  have h (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (x : AlgebraicClosure ℚ) :
      e (r σ x) = σ (e x) :=
    AlgEquiv.restrictNormal_commutes (a σ) (AlgebraicClosure ℚ) x
  exact ⟨r,biquad_embedding_continuous e r h,h⟩

theorem biquad_embedding_sign (e : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure F)
    (r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →*
      (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ))
    (he : ∀ σ x, e (r σ x) = σ (e x)) (m : ℕ)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    biquadSign (biquadRadical ℚ m) (r σ) = biquadSign (biquadRadical F m) σ := by
  have hsq : e (biquadRadical ℚ m) ^ 2 = biquadRadical F m ^ 2 := by
    rw [← map_pow,biquad_radical_sq,biquad_radical_sq,map_natCast,map_natCast,map_natCast]
  have hfix : r σ (biquadRadical ℚ m) = biquadRadical ℚ m ↔
      σ (biquadRadical F m) = biquadRadical F m := by
    have hinj : Function.Injective e := e.injective
    rw [← hinj.eq_iff,he]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h|h
    · rw [h]
    · rw [h,map_neg,neg_inj]
  unfold biquadSign
  by_cases h : r σ (biquadRadical ℚ m) = biquadRadical ℚ m
  · rw [if_pos h,if_pos (hfix.mp h)]
  · rw [if_neg h,if_neg (mt hfix.mpr h)]

theorem biquad_local_restriction (F : Type) [Field F] [CharZero F] :
    ∃ r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →*
      (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
      Continuous r ∧ (∃ e : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure F,
        ∀ σ x, e (r σ x) = σ (e x)) ∧ ∀ m n : ℕ,
        (biquadSigns (biquad_radical_sq ℚ m) (biquad_radical_sq ℚ n)).comp r =
          biquadSigns (biquad_radical_sq F m) (biquad_radical_sq F n) := by
  let e := IsAlgClosed.lift (R := ℚ) (S := AlgebraicClosure ℚ) (M := AlgebraicClosure F)
  obtain ⟨r,hr,he⟩ := biquad_embedding_restrict e
  refine ⟨r,hr,⟨e,he⟩,fun m n => MonoidHom.ext (fun σ => ?_)⟩
  exact congrArg Multiplicative.ofAdd (Prod.ext
    (biquad_embedding_sign e r he m σ) (biquad_embedding_sign e r he n σ))

end Manin
