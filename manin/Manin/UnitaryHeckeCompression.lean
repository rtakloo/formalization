import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.Units.Equiv

/-! Provisional A153. arXiv:2612.37749v1, §31, lines 7283–7305 and 7334–7339.
The finite model uses the real inner product, which on a complex Hilbert space
is the real part of the Hermitian product. The Haar lift, the root group coset
representatives, GMO mixing and the slice Sobolev comparison require separate
application arguments. -/

namespace Manin

open scoped Classical InnerProductSpace

variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normalized left average of the translates by `u * a`. -/
noncomputable def unitaryHeckeAverage (U : Subgroup G) [Fintype U]
    (R : G →* E ≃ₗᵢ[ℝ] E) (a : G) (φ : E) : E :=
  (Fintype.card U : ℝ)⁻¹ • ∑ u : U, R (↑u * a) φ

/-- The right average in the double coset fixes a subgroup-invariant vector. -/
theorem unitary_hecke_right_average (U : Subgroup G) [Fintype U]
    (R : G →* E ≃ₗᵢ[ℝ] E) (a : G) (φ : E) (hfix : ∀ u : U, R u φ = φ) :
    (Fintype.card U : ℝ)⁻¹ • ∑ v : U, unitaryHeckeAverage U R (a * ↑v) φ =
      unitaryHeckeAverage U R a φ := by
  have hn : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have heq (v : U) : unitaryHeckeAverage U R (a * ↑v) φ = unitaryHeckeAverage U R a φ := by
    unfold unitaryHeckeAverage
    simp only [← mul_assoc, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, hfix]
  simp_rw [heq]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hn, one_smul]

/-- In the double sum, the relative translate is `v⁻¹ * u`. Left multiplication
by `v⁻¹` permutes the subgroup, cancelling one factor of its cardinality. -/
theorem unitary_hecke_compression (U : Subgroup G) [Fintype U]
    (R : G →* E ≃ₗᵢ[ℝ] E) (a : G) (φ : E) :
    ‖unitaryHeckeAverage U R a φ‖ ^ 2 =
      (Fintype.card U : ℝ)⁻¹ * ∑ u : U, ⟪R (a⁻¹ * ↑u * a) φ, φ⟫_ℝ := by
  let f := fun u : U ↦ ⟪R (a⁻¹ * ↑u * a) φ, φ⟫_ℝ
  have hrow (v : U) : ∑ u : U, ⟪R (↑u * a) φ, R (↑v * a) φ⟫_ℝ = ∑ u, f u := by
    refine Fintype.sum_equiv (Equiv.mulLeft v⁻¹) _ _ fun u ↦ ?_
    change _ = ⟪R (a⁻¹ * ↑(v⁻¹ * u) * a) φ, φ⟫_ℝ
    rw [← (R (↑v * a)).inner_map_map (R (a⁻¹ * ↑(v⁻¹ * u) * a) φ) φ]
    congr 1
    change _ = (R (↑v * a) * R (a⁻¹ * ↑(v⁻¹ * u) * a)) φ
    rw [← map_mul]
    simp [mul_assoc]
  have hn : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [← real_inner_self_eq_norm_sq, unitaryHeckeAverage, real_inner_smul_left,
    real_inner_smul_right, inner_sum]
  simp_rw [sum_inner, hrow]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hn]

/-- The subgroup of elements whose conjugates by `a⁻¹` lie in `U`. -/
noncomputable def unitaryHeckeExceptional (U : Subgroup G) (a : G) : Subgroup U :=
  U.comap ((MulAut.conj a⁻¹).toMonoidHom.comp U.subtype)

/-- Distinct left cosets give an injection of `Fin q × H` into the ambient group. -/
theorem unitary_hecke_exceptional_mass [Fintype G] (H : Subgroup G) {q : ℕ}
    (hq : 0 < q) (r : Fin q → G) (hsep : ∀ i j, i ≠ j → (r j)⁻¹ * r i ∉ H) :
    (Fintype.card H : ℝ) / Fintype.card G ≤ (q : ℝ)⁻¹ := by
  have hinj : Function.Injective (fun p : Fin q × H ↦ r p.1 * ↑p.2) := by
    rintro ⟨i, x⟩ ⟨j, y⟩ he
    change r i * ↑x = r j * ↑y at he
    have hij : i = j := by
      by_contra hne
      apply hsep i j hne
      have heq : (r j)⁻¹ * r i = ↑y * (↑x : G)⁻¹ := by
        rw [← mul_inv_cancel_right (r i) (↑x : G), he]
        simp [mul_assoc]
      rw [heq]
      exact H.mul_mem y.property (H.inv_mem x.property)
    subst j
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel he))
  have hc := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_prod, Fintype.card_fin] at hc
  rw [← one_div, div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_pos.mpr hq), one_mul, mul_comm]
  exact_mod_cast hc

/-- The exceptional coefficient is bounded by unitarity. The complement uses
the mixing estimate after the slice comparison, with the same constant `C`.
The result supplies the squared norm premise of the A150 orbit estimate. -/
theorem unitary_hecke_compression_bound (U : Subgroup G) [Fintype U]
    (R : G →* E ≃ₗᵢ[ℝ] E) (a : G) (φ : E)
    (q : ℕ) (C S : ℝ) (hSob : ‖φ‖ ^ 2 ≤ C * S ^ 2)
    (hmix : ∀ u : U, a⁻¹ * ↑u * a ∉ U →
      ⟪R (a⁻¹ * ↑u * a) φ, φ⟫_ℝ ≤ C * (q : ℝ) ^ (-(1 : ℝ) / 8) * S ^ 2) :
    let μ := (Fintype.card (unitaryHeckeExceptional U a) : ℝ) / Fintype.card U
    ‖unitaryHeckeAverage U R a φ‖ ^ 2 ≤
      C * (μ + (1 - μ) * (q : ℝ) ^ (-(1 : ℝ) / 8)) * S ^ 2 := by
  let H := unitaryHeckeExceptional U a
  let p := fun u : U ↦ u ∈ H
  let f := fun u : U ↦ ⟪R (a⁻¹ * ↑u * a) φ, φ⟫_ℝ
  let d := (q : ℝ) ^ (-(1 : ℝ) / 8)
  have hn : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hc : (Fintype.card {u // ¬p u} : ℝ) = Fintype.card U - (Fintype.card H : ℝ) := by
    rw [Fintype.card_subtype_compl, Nat.cast_sub (Fintype.card_subtype_le p)]
  rw [unitary_hecke_compression U R a φ]
  change (Fintype.card U : ℝ)⁻¹ * ∑ u, f u ≤
    C * ((Fintype.card H : ℝ) / Fintype.card U +
      (1 - (Fintype.card H : ℝ) / Fintype.card U) * d) * S ^ 2
  rw [← Fintype.sum_subtype_add_sum_subtype p f]
  calc
    _ ≤ (Fintype.card U : ℝ)⁻¹ *
        ((∑ _ : H, C * S ^ 2) + ∑ _ : {u // ¬p u}, C * d * S ^ 2) := by
      refine mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum ?_)
        (Finset.sum_le_sum ?_)) (by positivity)
      · intro u _
        refine (real_inner_le_norm _ _).trans ?_
        rw [LinearIsometryEquiv.norm_map, ← sq]
        exact hSob
      · intro u _
        apply hmix
        simpa [p, H, unitaryHeckeExceptional, Subgroup.mem_comap, MulAut.conj_apply]
          using u.property
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
      field_simp
      ring

end Manin
