import Manin.NarrowIdele
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A finite-order character kills the positive archimedean subgroup. -/

namespace Manin

open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

/-- Each positive real and every complex component has an nth root.
Together with the finite identity they give an adèle whose nth power
is the given idèle, so the root itself is a unit. -/
theorem narrow_infinite_trivial (χ : NarrowIdele K →* ℂ)
    (hχ : ∃ n : ℕ, 0 < n ∧ ∀ x, χ x ^ n = 1) (x : NarrowIdele K)
    (hf : x.val.2 = 1) (hr : ∀ v, 0 < (InfiniteAdeleRing.ringEquiv_mixedSpace K x.val.1).1 v) :
    χ x = 1 := by
  obtain ⟨n, hn, hχ⟩ := hχ
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace K
  let a := e x.val.1
  let r : mixedEmbedding.mixedSpace K :=
    (fun v => (a.1 v) ^ ((n : ℝ)⁻¹), fun v => (a.2 v) ^ ((n : ℂ)⁻¹))
  have hrn : r ^ n = a := by
    apply Prod.ext
    · funext v
      exact Real.rpow_inv_natCast_pow (hr v).le hn.ne'
    · funext v
      exact Complex.cpow_nat_inv_pow (a.2 v) hn.ne'
  let y : AdeleRing (𝓞 K) K := (e.symm r, 1)
  have hy : y ^ n = x.val := by
    apply Prod.ext
    · change (e.symm r) ^ n = x.val.1
      rw [← map_pow, hrn]
      exact e.symm_apply_apply _
    · change (1 : FiniteAdeleRing (𝓞 K) K) ^ n = x.val.2
      exact (one_pow n).trans hf.symm
  have hu : IsUnit y := (isUnit_pow_iff hn.ne').mp (by rw [hy]; exact x.isUnit)
  have hx : hu.unit ^ n = x := Units.ext (by rw [Units.val_pow_eq_pow_val, hu.unit_spec, hy])
  rw [← hx, map_pow]
  exact hχ _

end Manin
