import Manin.ScalarAffine
import Manin.SchubertOpen

/-! Corollaries 12.1 and 12.2. Pull back a nonempty Zariski open along
the affine-cell isomorphism and find a rational point over an infinite field. -/
namespace Manin

open AlgebraicGeometry CategoryTheory

universe u

variable {K : Type u} [Field K] {d : ℕ} {Y : Scheme.{u}}
    (e : Spec (.of (MvPolynomial (Fin d) K)) ≅ Y) (W : Y.Opens)

/-- The principal open witness for the affine parametrization of the cell. -/
theorem schubert_principal_chart (hW : Nonempty W) :
    ∃ p : MvPolynomial (Fin d) K, p ≠ 0 ∧
      ∀ x : Fin d → K, MvPolynomial.eval x p ≠ 0 →
        (Spec.map (CommRingCat.ofHom (MvPolynomial.eval x)) ≫ e.hom).base
          (⊥ : PrimeSpectrum K) ∈ W := by
  obtain ⟨y, hy⟩ := hW
  let V : Set (PrimeSpectrum (MvPolynomial (Fin d) K)) := e.hom.base ⁻¹' (W : Set Y)
  have ho : IsOpen V := W.isOpen.preimage e.hom.base.hom.2
  have hx : e.inv.base y ∈ V := by
    change (e.inv ≫ e.hom).base y ∈ W
    rw [e.inv_hom_id]
    exact hy
  obtain ⟨_, ⟨p, rfl⟩, hp, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx ho
  refine ⟨p, ?_, ?_⟩
  · rintro rfl
    exact hp (Ideal.zero_mem _)
  · intro x hx
    apply hsub (a := PrimeSpectrum.comap (MvPolynomial.eval x) (⊥ : PrimeSpectrum K))
    intro hz
    change MvPolynomial.eval x p ∈ (⊥ : Ideal K) at hz
    exact hx (Ideal.mem_bot.mp hz)

/-- If the chart is over the ground field, its evaluation in the given
open is a scalar point over that field. -/
theorem schubert_open_scalar_point [Infinite K] (hW : Nonempty W)
    (π : Y ⟶ Spec (.of K))
    (he : e.hom ≫ π = Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (Fin d) K)))) :
    ∃ y : ScalarPoint π (RingHom.id K), y.val.base (⊥ : PrimeSpectrum K) ∈ W := by
  obtain ⟨p, hp, hsub⟩ := schubert_principal_chart e W hW
  obtain ⟨x, hx⟩ := schubert_affine_open p hp
  refine ⟨⟨Spec.map (CommRingCat.ofHom (MvPolynomial.eval x)) ≫ e.hom, ?_⟩, hsub x hx⟩
  rw [Category.assoc, he, ← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext ?_))
  intro a
  change MvPolynomial.eval x (MvPolynomial.C a) = a
  exact MvPolynomial.eval_C a

end Manin
