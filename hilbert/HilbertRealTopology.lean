import HilbertProductMajorant

/-! §24. The real projective group is locally compact Hausdorff
and second countable. Embed the units as pairs of mutually inverse
matrices before passing to the quotient by the closed scalar subgroup. -/
namespace QuadraticTwists.Hilbert.Hecke
theorem real_scalars_closed : IsClosed (realScalars : Set RealMatˣ) := by
  have he : (realScalars : Set RealMatˣ) =
      {g : RealMatˣ | g.val = (g.val 0 0) • (1 : RealMat)} := by
    ext g
    constructor
    · rintro ⟨a,ha⟩
      change g.val = _
      simp [ha]
    · intro h
      change g.val = g.val 0 0 • (1 : RealMat) at h
      have hn : g.val 0 0 ≠ 0 := by
        intro hz
        rw [hz,zero_smul] at h
        exact real_det_ne g (by rw [h, Matrix.det_zero]; infer_instance)
      exact ⟨Units.mk0 _ hn,h⟩
  rw [he]
  have hv : Continuous (fun g : RealMatˣ => g.val) := Units.continuous_val
  have hc : Continuous (fun g : RealMatˣ => g.val 0 0) :=
    (continuous_apply _).comp ((continuous_apply _).comp hv)
  exact isClosed_eq hv (hc.smul continuous_const)
theorem realPGLHausdorff : T2Space RealPGL := by
  letI := real_scalars_closed
  infer_instance
end QuadraticTwists.Hilbert.Hecke
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Topology
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff
theorem realPGLCompact : LocallyCompactSpace RealPGL := by
  letI : LocallyCompactSpace RealMat := inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  letI : LocallyCompactSpace RealMatᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
  have h : IsClosed (Set.range (Units.embedProduct RealMat)) := by
    have he : Set.range (Units.embedProduct RealMat) =
        {p : RealMat × RealMatᵐᵒᵖ | p.1 * p.2.unop = 1} ∩
        {p : RealMat × RealMatᵐᵒᵖ | p.2.unop * p.1 = 1} := by
      ext p
      constructor
      · rintro ⟨u,rfl⟩
        exact ⟨u.val_inv,u.inv_val⟩
      · rintro ⟨h,h'⟩
        exact ⟨⟨p.1,p.2.unop,h,h'⟩, rfl⟩
    rw [he]
    exact (isClosed_eq (continuous_fst.mul (MulOpposite.continuous_unop.comp continuous_snd)) continuous_const).inter
      (isClosed_eq ((MulOpposite.continuous_unop.comp continuous_snd).mul continuous_fst) continuous_const)
  have hh : IsClosedEmbedding (Units.embedProduct RealMat) := ⟨Units.isEmbedding_embedProduct,h⟩
  letI := hh.locallyCompactSpace
  infer_instance
theorem realPGLCountable : SecondCountableTopology RealPGL := by
  letI : SecondCountableTopology RealMat := inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  letI : SecondCountableTopology RealMatᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  letI : SecondCountableTopology RealMatˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  infer_instance
end QuadraticTwists.Hilbert.Hecke
