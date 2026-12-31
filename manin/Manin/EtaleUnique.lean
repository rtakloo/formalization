import Mathlib.RingTheory.Unramified.Basic

/-! §6.3. Uniqueness of the value of a regular function in a formally
unramified chart modulo a power of the residue ideal. -/

namespace Manin

/-- Only the two reductions of the base map need to coincide at the
desired precision. Neither ring map is assumed to respect a fixed
algebra structure on the target. -/
theorem formally_unramified_congr {R A O : Type*} [CommRing R] [CommRing A] [CommRing O]
    [Algebra R A] [Algebra.FormallyUnramified R A] {I : Ideal O} {n : ℕ}
    {f g : A →+* O} (hI : ∀ a, f a - g a ∈ I)
    (hR : ∀ x : R, f (algebraMap R A x) - g (algebraMap R A x) ∈ I ^ n) :
    ∀ a, f a - g a ∈ I ^ n := by
  let ρ := Ideal.Quotient.mk (I ^ n)
  letI : Algebra R (O ⧸ I ^ n) := ((ρ.comp f).comp (algebraMap R A)).toAlgebra
  let F : A →ₐ[R] (O ⧸ I ^ n) := { ρ.comp f with commutes' := fun _ => rfl }
  let G : A →ₐ[R] (O ⧸ I ^ n) := { ρ.comp g with
    commutes' := fun x => (Ideal.Quotient.eq.mpr (hR x)).symm }
  have hnil : IsNilpotent (I.map ρ) := by
    refine ⟨n, ?_⟩
    rw [← Ideal.map_pow]
    exact Ideal.map_quotient_self (I ^ n)
  have he : F = G := by
    apply Algebra.FormallyUnramified.ext (I.map ρ) hnil
    intro a
    rw [Ideal.Quotient.eq]
    change ρ (f a) - ρ (g a) ∈ I.map ρ
    rw [← map_sub]
    exact Ideal.mem_map_of_mem ρ (hI a)
  exact fun a => Ideal.Quotient.eq.mp (AlgHom.congr_fun he a)

end Manin
