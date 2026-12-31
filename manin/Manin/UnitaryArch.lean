import Manin.NarrowIdele

/-! The positive diagonal and the archimedean factor of the idèle norm.
Real places have multiplicity one and complex places multiplicity two. -/

namespace Manin

open NumberField

variable {K : Type} [Field K] [NumberField K]

private noncomputable def archAdele (K : Type) [Field K] [NumberField K] (t : ℝ) :
    AdeleRing (𝓞 K) K :=
  ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm
    (fun _ => Real.exp t, fun _ => (Real.exp t : ℂ)), 1)

private theorem archAdele_inv (K : Type) [Field K] [NumberField K] (t : ℝ) :
    archAdele K t * archAdele K (-t) = 1 := by
  apply Prod.ext
  · change (archAdele K t).1 * (archAdele K (-t)).1 = 1
    simp only [archAdele, ← map_mul]
    apply (InfiniteAdeleRing.ringEquiv_mixedSpace K).injective
    rw [RingEquiv.apply_symm_apply, map_one]
    apply Prod.ext
    · funext v
      change Real.exp t * Real.exp (-t) = 1
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    · funext v
      change (Real.exp t : ℂ) * (Real.exp (-t) : ℂ) = 1
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  · exact one_mul _

/-- The idèle with value exp t at each infinite place and one at every finite place. -/
noncomputable def unitaryArch (K : Type) [Field K] [NumberField K] (t : ℝ) : NarrowIdele K :=
  ⟨archAdele K t, archAdele K (-t), archAdele_inv K t, (mul_comm _ _).trans (archAdele_inv K t)⟩

theorem unitaryArch_finite (K : Type) [Field K] [NumberField K] (t : ℝ) :
    (unitaryArch K t).val.2 = 1 := rfl

/-- Product of the normalized infinite absolute values. -/
noncomputable def unitaryArchNorm (x : NarrowIdele K) : ℝ :=
  mixedEmbedding.norm (InfiniteAdeleRing.ringEquiv_mixedSpace K x.val.1)

theorem unitaryArchNorm_mul (x y : NarrowIdele K) :
    unitaryArchNorm (x * y) = unitaryArchNorm x * unitaryArchNorm y := by
  change mixedEmbedding.norm (InfiniteAdeleRing.ringEquiv_mixedSpace K
    (x.val.1 * y.val.1)) = _
  rw [map_mul, map_mul]
  rfl

theorem unitaryArchNorm_pos (x : NarrowIdele K) : 0 < unitaryArchNorm x := by
  have h1 : unitaryArchNorm (1 : NarrowIdele K) = 1 := by
    simp only [unitaryArchNorm, Units.val_one, Prod.fst_one, map_one]
  refine lt_of_le_of_ne (mixedEmbedding.norm_nonneg _) ?_
  intro hz
  have he := unitaryArchNorm_mul x x⁻¹
  rw [mul_inv_cancel, h1, ← hz, zero_mul] at he
  exact one_ne_zero he

theorem unitaryArchNorm_arch (K : Type) [Field K] [NumberField K] (t : ℝ) :
    unitaryArchNorm (unitaryArch K t) = Real.exp (Module.finrank ℚ K * t) := by
  simp only [unitaryArchNorm, unitaryArch, archAdele, RingEquiv.apply_symm_apply,
    mixedEmbedding.norm_real, abs_of_pos (Real.exp_pos t), Real.exp_nat_mul]

end Manin
