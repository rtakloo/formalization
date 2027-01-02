import Manin.HomQuadricPicardGeometry
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Localization.Module

/-! The canonical cocycle on the four affine charts of the split quadric.
Use the frame convention eⱼ = gᵢⱼ eᵢ and keep the order of the two coordinates
fixed throughout. The conclusion is in the Čech group of `homQpgX4`. -/

namespace Manin
noncomputable section
open Module Multiplicative
open scoped KaehlerDifferential nonZeroDivisors

universe u

section Substitution
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

/-- On one factor the transition is identity or inversion. -/
def homQccChange (c d : Fin 2) (z : Fˣ) : Fˣ := if c = d then z else z⁻¹

def homQccSlope (c d : Fin 2) (z : Fˣ) : Fˣ := if c = d then 1 else -(z⁻¹ ^ 2)

theorem hom_qcc_derivative (c d : Fin 2) (z : Fˣ) :
    KaehlerDifferential.D k F (homQccChange c d z : F) =
      (homQccSlope c d z : F) • KaehlerDifferential.D k F (z : F) := by
  by_cases h : c = d
  · simp [homQccChange, homQccSlope, h]
  · simp only [homQccChange, homQccSlope, if_neg h, Units.val_inv_eq_inv_val,
      Units.val_neg, Derivation.leibniz_inv, pow_two, Units.val_mul]

/-- The two signs of the one-dimensional charts. -/
def homQccSign (F : Type u) [Field F] (c : Fin 2) : Fˣ := if c = 0 then 1 else -1

theorem hom_qcc_slope (c d : Fin 2) (z : Fˣ) :
    homQccSlope c d z = (homQccSign F d / homQccSign F c) * (homQccChange c d z / z) := by
  fin_cases c <;> fin_cases d <;>
    simp [homQccSign, homQccSlope, homQccChange, div_eq_mul_inv, pow_two]

end Substitution

section
variable (k F : Type u) [Field k] [Field F] [Algebra k F]
    [Algebra (MvPolynomial (Fin 2) k) F] [IsScalarTower k (MvPolynomial (Fin 2) k) F]
    [IsFractionRing (MvPolynomial (Fin 2) k) F]

private theorem hom_qcc_localized_basis :
    ∃ b : Basis (Fin 2) F (Ω[F⁄k]), ∀ j,
      b j = KaehlerDifferential.D k F (algebraMap (MvPolynomial (Fin 2) k) F (MvPolynomial.X j)) := by
  refine ⟨(KaehlerDifferential.mvPolynomialBasis k (Fin 2)).ofIsLocalizedModule F
    (MvPolynomial (Fin 2) k)⁰ (KaehlerDifferential.map k k (MvPolynomial (Fin 2) k) F), ?_⟩
  intro j
  rw [Basis.ofIsLocalizedModule_apply, KaehlerDifferential.mvPolynomialBasis_apply,
    KaehlerDifferential.map_D]
end

section Charts
variable (k F : Type u) [Field k] [Field F] [Algebra k F] [Algebra (HomQpgLaurent k) F]
  [IsScalarTower k (HomQpgLaurent k) F]

def homQccX (i : Fin 2 × Fin 2) := homQpgX F k (.ofAdd (homQpgSign i.1, 0))
def homQccY (i : Fin 2 × Fin 2) := homQpgX F k (.ofAdd (0, homQpgSign i.2))

theorem hom_qcc_change (i j : Fin 2 × Fin 2) :
    homQccChange i.1 j.1 (homQccX k F i) = homQccX k F j ∧
    homQccChange i.2 j.2 (homQccY k F i) = homQccY k F j := by
  have flip : ∀ c d : Fin 2, c ≠ d → -homQpgSign c = homQpgSign d := by decide
  constructor
  · unfold homQccChange homQccX
    split
    · next h => rw [h]
    · next h => rw [← map_inv, ← ofAdd_neg, Prod.neg_mk, neg_zero, flip _ _ h]
  · unfold homQccChange homQccY
    split
    · next h => rw [h]
    · next h => rw [← map_inv, ← ofAdd_neg, Prod.neg_mk, neg_zero, flip _ _ h]

def homQccDiff (i : Fin 2 × Fin 2) : Fin 2 → Ω[F⁄k] :=
  ![KaehlerDifferential.D k F (homQccX k F i : F),
    KaehlerDifferential.D k F (homQccY k F i : F)]

def homQccScales (i j : Fin 2 × Fin 2) : Fin 2 → Fˣ :=
  ![homQccSlope i.1 j.1 (homQccX k F i), homQccSlope i.2 j.2 (homQccY k F i)]

theorem hom_qcc_diff (i j : Fin 2 × Fin 2) (a : Fin 2) :
    homQccDiff k F j a = (homQccScales k F i j a : F) • homQccDiff k F i a := by
  obtain ⟨hx, hy⟩ := hom_qcc_change k F i j
  fin_cases a
  · simpa only [hx] using hom_qcc_derivative (k := k) i.1 j.1 (homQccX k F i)
  · simpa only [hy] using hom_qcc_derivative (k := k) i.2 j.2 (homQccY k F i)

def homQccJacobian (i j : Fin 2 × Fin 2) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.diagonal fun a => (homQccScales k F i j a : F)

def homQccJac (i j : Fin 2 × Fin 2) : Fˣ := ∏ a, homQccScales k F i j a

theorem hom_qcc_det (i j : Fin 2 × Fin 2) :
    (homQccJacobian k F i j).det = (homQccJac k F i j : F) := by
  simp [homQccJacobian, Matrix.det_diagonal, homQccJac, Fin.prod_univ_two]

/-- Ordered rational two-form duᵢ ∧ dvᵢ in the second exterior power. -/
def homQccForm (i : Fin 2 × Fin 2) :=
  exteriorPower.ιMulti F 2 (homQccDiff k F i)

theorem hom_qcc_form_change (i j : Fin 2 × Fin 2) :
    homQccForm k F j = (homQccJacobian k F i j).det • homQccForm k F i := by
  have h := (exteriorPower.ιMulti F 2).toMultilinearMap.map_smul_univ
    (fun a => (homQccScales k F i j a : F)) (homQccDiff k F i)
  unfold homQccForm homQccJacobian
  rw [Matrix.det_diagonal, funext (hom_qcc_diff k F i j)]
  exact h

/-- The orientation change of a chart, a unit even away from the common torus. -/
def homQccOrientation (F : Type u) [Field F] (i : Fin 2 × Fin 2) : Fˣ :=
  homQccSign F i.1 * homQccSign F i.2

theorem hom_qcc_orientation_unit (i : Fin 2 × Fin 2) :
    homQccOrientation F i ∈ homQpgUnits ((homQpgX4 k F).ring i i) := by
  have h (c : Fin 2) : homQccSign F c ∈ homQpgUnits ((homQpgX4 k F).ring i i) := by
    unfold homQccSign
    split
    · exact one_mem _
    · rw [hom_qpg_units_mem]
      simp [Subalgebra.one_mem]
  exact mul_mem (h i.1) (h i.2)

/-- The sign change is a coboundary of units on the four individual charts. -/
theorem hom_qcc_orientation_delta :
    homQpgDelta F _ (homQccOrientation F) ∈ homQpgCoboundaries (homQpgX4 k F) :=
  hom_qpg_coboundaries_mem.mpr ⟨_, hom_qcc_orientation_unit k F, rfl⟩

variable [IsFractionRing (HomQpgLaurent k) F]

/-- The signs remain in the determinant before passing to the class. -/
theorem hom_qcc_jac (i j : Fin 2 × Fin 2) :
    homQccJac k F i j = homQccOrientation F j / homQccOrientation F i *
      (homQpgTwistCocycle k F (.ofAdd (-2, -2))).1 i j := by
  have hm : (homQccX k F j * homQccY k F j) / (homQccX k F i * homQccY k F i) =
      (homQpgTwistCocycle k F (.ofAdd (-2, -2))).1 i j := by
    unfold homQccX homQccY
    rw [← map_mul (homQpgX F k), ← map_mul (homQpgX F k), ← map_div (homQpgX F k),
      ← ofAdd_add, ← ofAdd_add, ← ofAdd_sub,
      hom_qpg_twist_val]
    refine congrArg (fun d : ℤ × ℤ => homQpgX F k (.ofAdd d)) (Prod.ext ?_ ?_) <;>
      simp [homQpgShift, homQpgSign, homQpgVec] <;> ring
  obtain ⟨hx, hy⟩ := hom_qcc_change k F i j
  rw [homQccJac, Fin.prod_univ_two]
  change homQccSlope i.1 j.1 (homQccX k F i) * homQccSlope i.2 j.2 (homQccY k F i) = _
  rw [hom_qcc_slope, hom_qcc_slope, hx, hy, mul_mul_mul_comm, div_mul_div_comm,
    div_mul_div_comm, hm]
  rfl

open Function Set in
/-- The particular chart coordinates, with their prescribed exponents, give
a basis of the rational differentials after localization. -/
theorem hom_qcc_basis (i : Fin 2 × Fin 2) :
    ∃ b : Basis (Fin 2) F (Ω[F⁄k]),
      b 0 = KaehlerDifferential.D k F (homQpgX F k (.ofAdd (homQpgSign i.1, 0)) : Fˣ) ∧
      b 1 = KaehlerDifferential.D k F (homQpgX F k (.ofAdd (0, homQpgSign i.2)) : Fˣ) := by
  -- Adapt hom_qpg_chart_polynomial to retain the images of the indeterminates.
  have hs : ∀ c : Fin 2, homQpgSign c ≠ 0 := by unfold homQpgSign; decide
  let v : Fin 2 → HomQpgLaurent k := ![AddMonoidAlgebra.single (homQpgSign i.1, 0) 1,
    AddMonoidAlgebra.single (0, homQpgSign i.2) 1]
  let e : (Fin 2 →₀ ℕ) →+ ℤ × ℤ :=
    { toFun := fun m => (homQpgSign i.1 * m 0, homQpgSign i.2 * m 1)
      map_zero' := by simp
      map_add' := fun m m' => by ext <;> simp [mul_add] }
  have he : Injective e := fun m m' h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [e, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h1 h2
    ext j
    fin_cases j
    · exact_mod_cast mul_left_cancel₀ (hs i.1) h1
    · exact_mod_cast mul_left_cancel₀ (hs i.2) h2
  let φ : MvPolynomial (Fin 2) k →ₐ[k] HomQpgLaurent k := AddMonoidAlgebra.mapDomainAlgHom k k e
  have hφ : φ = MvPolynomial.aeval v := by
    refine MvPolynomial.algHom_ext fun j => ?_
    rw [MvPolynomial.aeval_X]
    have h0 : φ (MvPolynomial.X j) = AddMonoidAlgebra.single (e (Finsupp.single j 1)) 1 :=
      Finsupp.mapDomain_single
    rw [h0]
    fin_cases j <;> simp [e, v]
  have h1 : Injective φ := Finsupp.mapDomain_injective he
  have h2 : φ.range = homQpgChart k i := by
    rw [hφ, ← Algebra.adjoin_range_eq_range_aeval, homQpgChart]
    congr 1
    ext x
    simp only [v, mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, mem_insert_iff,
      mem_singleton_iff, eq_comm (a := x)]
  let ψ := (homQpgIncl k F).comp φ
  have hψ : ψ.range = (homQpgX4 k F).ring i i := by
    unfold ψ
    rw [AlgHom.range_comp, h2, ← hom_qpg_overlap_self]
    rfl
  letI : Algebra (MvPolynomial (Fin 2) k) F := ψ.toRingHom.toAlgebra
  letI : IsScalarTower k (MvPolynomial (Fin 2) k) F :=
    IsScalarTower.of_algebraMap_eq fun x => (ψ.commutes x).symm
  haveI : FaithfulSMul (MvPolynomial (Fin 2) k) F :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr ((hom_qpg_incl_injective k F).comp h1)
  haveI : IsFractionRing (MvPolynomial (Fin 2) k) F := by
    haveI := hom_qpg_chart_fraction (k := k) (F := F) i
    refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨x, y, _, hz⟩ := IsFractionRing.div_surjective (A := (homQpgX4 k F).ring i i) z
    have hxy (a : (homQpgX4 k F).ring i i) : (a : F) ∈ ψ.range := hψ.symm ▸ a.property
    obtain ⟨f, hf⟩ := hxy x
    obtain ⟨g, hg⟩ := hxy y
    exact ⟨f, g, hz.symm.trans (congrArg₂ (· / ·) hf.symm hg.symm)⟩
  obtain ⟨b, hb⟩ := hom_qcc_localized_basis k F
  have hh (j : Fin 2) : b j = KaehlerDifferential.D k F (homQpgIncl k F (v j)) := by
    rw [hb]
    change KaehlerDifferential.D k F (homQpgIncl k F (φ (MvPolynomial.X j))) = _
    rw [hφ, MvPolynomial.aeval_X]
  exact ⟨b, hh 0, hh 1⟩

/-- The columns of the Jacobian are the differentials of the new coordinates
expressed in the old coordinate basis. -/
theorem hom_qcc_jacobian (i : Fin 2 × Fin 2) :
    ∃ b : Basis (Fin 2) F (Ω[F⁄k]), ⇑b = homQccDiff k F i ∧
      ∀ j, b.toMatrix (homQccDiff k F j) = homQccJacobian k F i j := by
  obtain ⟨b, h₀, h₁⟩ := hom_qcc_basis k F i
  have hb : ⇑b = homQccDiff k F i := by
    funext a
    fin_cases a
    · exact h₀
    · exact h₁
  refine ⟨b, hb, fun j => ?_⟩
  ext a c
  rw [Basis.toMatrix_apply, hom_qcc_diff k F i j c, ← hb, map_smul, Basis.repr_self,
    homQccJacobian, Matrix.diagonal_apply]
  by_cases h : a = c
  · subst a
    simp
  · simp [h, Ne.symm h]

theorem hom_qcc_form_ne_zero (i : Fin 2 × Fin 2) : homQccForm k F i ≠ 0 := by
  obtain ⟨b, hb, _⟩ := hom_qcc_jacobian k F i
  unfold homQccForm
  rw [← hb]
  intro h
  have he := congrArg (exteriorPower.alternatingMapLinearEquiv b.det) h
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, Basis.det_self, map_zero] at he
  exact one_ne_zero he

/-- Relative to the common rational form, the chart coefficient is the signed
square of the local equation of the diagonal. -/
def homQccCoeff (i : Fin 2 × Fin 2) : Fˣ :=
  homQccOrientation F i * homQpgLocalF k F i ^ (2 : ℤ)

theorem hom_qcc_ratio (i j : Fin 2 × Fin 2) :
    homQccJac k F i j = homQccCoeff k F j / homQccCoeff k F i := by
  rw [hom_qcc_jac, ← hom_qpg_delta_local, hom_qpg_delta_apply, div_mul_div_comm]
  rfl

def homQccVolume (i : Fin 2 × Fin 2) :=
  ((homQccCoeff k F i : F)⁻¹) • homQccForm k F i

theorem hom_qcc_volume_glue (i j : Fin 2 × Fin 2) :
    homQccVolume k F j = homQccVolume k F i := by
  unfold homQccVolume
  rw [hom_qcc_form_change k F i j, hom_qcc_det, hom_qcc_ratio, Units.val_div_eq_div_val,
    smul_smul, div_eq_mul_inv, inv_mul_cancel_left₀ (homQccCoeff k F j).ne_zero]

theorem hom_qcc_volume_ne_zero (i : Fin 2 × Fin 2) : homQccVolume k F i ≠ 0 :=
  smul_ne_zero (inv_ne_zero (homQccCoeff k F i).ne_zero) (hom_qcc_form_ne_zero k F i)

/-- The actual determinants as units on every overlap. -/
def homQccCanonical : homQpgCocycles (homQpgX4 k F) :=
  ⟨homQccJac k F, by
    have h : homQccJac k F = homQpgDelta F _ (homQccOrientation F) *
        (homQpgTwistCocycle k F (.ofAdd (-2, -2))).1 :=
      funext fun i => funext fun j => hom_qcc_jac k F i j
    rw [h]
    exact mul_mem (hom_qpg_coboundaries_le _ (hom_qcc_orientation_delta k F))
      (homQpgTwistCocycle k F (.ofAdd (-2, -2))).2⟩

theorem hom_qcc_orientation_map {K : Type*} [Field K] [Algebra k K] (i : Fin 2 × Fin 2) :
    algebraMap k K (homQccOrientation k i : k) = (homQccOrientation K i : K) := by
  have h (c : Fin 2) : algebraMap k K (homQccSign k c : k) = (homQccSign K c : K) := by
    by_cases hc : c = 0 <;> simp [homQccSign, hc]
  rw [homQccOrientation, homQccOrientation, Units.val_mul, Units.val_mul, map_mul, h, h]

/-- Evaluate the signed determinant at any point of the overlap, including
points at infinity. Only the selected homogeneous coordinates need be units. -/
theorem hom_qcc_evaluation {K : Type*} [Field K] [Algebra k K]
    {i j : Fin 2 × Fin 2} {p q : Fin 2 → K} (hi : HomQpgOn i p q) (hj : HomQpgOn j p q) :
    ∃ J : homQpgOverlap k i j, homQpgIncl k F J = (homQccJac k F i j : F) ∧
      homQpgEval k hi hj J = (homQccOrientation K j : K) / (homQccOrientation K i : K) *
        ((p j.1 / p i.1) ^ (-2 : ℤ) * (q j.2 / q i.2) ^ (-2 : ℤ)) := by
  let c := (homQccOrientation k j : k) / (homQccOrientation k i : k)
  let M : HomQpgLaurent k := homQpgMono k (.ofAdd (homQpgShift (-2, -2) i j))
  have he : homQpgIncl k F (c • M) = (homQccJac k F i j : F) := by
    rw [map_smul, Algebra.smul_def, hom_qcc_jac, Units.val_mul, Units.val_div_eq_div_val]
    have hc : algebraMap k F c = (homQccOrientation F j : F) / (homQccOrientation F i : F) := by
      simp only [c, map_div₀, hom_qcc_orientation_map]
    rw [hc]
    rfl
  have hm : c • M ∈ homQpgOverlap k i j := by
    rw [← hom_qpg_ring_mem (F := F), he]
    exact ((homQccCanonical k F).2.1 i j).1
  refine ⟨⟨c • M, hm⟩, he, ?_⟩
  change homQpgValueLin k p q (c • M) = _
  have hc : algebraMap k K c = (homQccOrientation K j : K) / (homQccOrientation K i : K) := by
    simp only [c, map_div₀, hom_qcc_orientation_map]
  rw [map_smul, Algebra.smul_def, hc]
  exact congrArg (_ * ·) (hom_qpg_value_twist k hi hj (-2, -2))

/-- Express the chart frames in the common rational trivialization of volume forms. -/
def homQccData : homQpgData (homQpgX4 k F) :=
  ⟨homQccCoeff k F, by
    have h : homQpgDelta F _ (homQccCoeff k F) = homQccJac k F :=
      funext fun i => funext fun j => (hom_qcc_ratio k F i j).symm
    rw [homQpgData, Subgroup.mem_comap, h]
    exact (homQccCanonical k F).2⟩

theorem hom_qcc_data_cocycle :
    homQpgDataCocycle _ (homQccData k F) = homQccCanonical k F :=
  Subtype.ext (funext fun i => funext fun j => (hom_qcc_ratio k F i j).symm)

/-- In the cover's model of invertible submodules of the function field,
the inverse canonical family is already the square of the diagonal family. -/
theorem hom_qcc_subsheaf :
    (homQpgDataSheaf _ (homQccData k F))⁻¹ =
      homQpgDataSheaf _ (homQpgDiagonalData k F) ^ 2 := by
  apply Subtype.ext
  funext i
  change (homQpgSpan ((homQpgX4 k F).ring i i) (homQccCoeff k F i))⁻¹ =
    homQpgSpan ((homQpgX4 k F).ring i i) (homQpgLocalF k F i)⁻¹ ^ 2
  rw [homQccCoeff, map_mul, hom_qpg_span_eq_one.mpr (hom_qcc_orientation_unit k F i),
    one_mul, map_zpow, map_inv, show (2 : ℤ) = ↑(2 : ℕ) from rfl, zpow_natCast, inv_pow]

theorem hom_qcc_class :
    homQpgClass _ (homQccCanonical k F) =
      homQpgClass _ (homQpgTwistCocycle k F (.ofAdd (-2, -2))) := by
  rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
    Subgroup.mem_subgroupOf]
  have h : (homQccCanonical k F).1 = homQpgDelta F _ (homQccOrientation F) *
      (homQpgTwistCocycle k F (.ofAdd (-2, -2))).1 :=
    funext fun i => funext fun j => hom_qcc_jac k F i j
  rw [Subgroup.coe_mul, Subgroup.coe_inv, h, mul_inv, mul_assoc, inv_mul_cancel, mul_one]
  exact inv_mem (hom_qcc_orientation_delta k F)

abbrev homQccDiagonal := homQpgClass _ (homQpgDataCocycle _ (homQpgDiagonalData k F))
abbrev homQccLine := homQpgClass _ (homQpgDataCocycle _ (homQpgLineData k F))
abbrev homQccAnti := (homQpgClass _ (homQccCanonical k F))⁻¹

theorem hom_qcc_bidegrees :
    homQpgBidegree k F (homQpgClass _ (homQccCanonical k F)) = .ofAdd (-2, -2) ∧
    homQpgBidegree k F (homQccDiagonal k F) = .ofAdd (1, 1) := by
  rw [hom_qcc_class, hom_qpg_bidegree_twist]
  exact ⟨rfl, (hom_qpg_bidegrees k F).1⟩

/-- In the multiplicative cover group, the anticanonical class is twice the diagonal. -/
theorem hom_qcc_anticanonical :
    homQccAnti k F = homQccDiagonal k F ^ 2 := by
  apply (homQpgBidegree k F).injective
  rw [homQccAnti, map_inv, pow_two, map_mul, (hom_qcc_bidegrees k F).1,
    (hom_qcc_bidegrees k F).2]
  decide

theorem hom_qcc_coordinates (m n : ℤ) :
    homQccAnti k F = homQccDiagonal k F ^ m * homQccLine k F ^ n ↔ (m, n) = (2, 0) := by
  have he : homQccAnti k F = homQccDiagonal k F ^ (2 : ℤ) * homQccLine k F ^ (0 : ℤ) := by
    simpa using hom_qcc_anticanonical k F
  constructor
  · intro h
    exact (hom_qpg_basis k F (homQccAnti k F)).unique (y₁ := (m, n)) (y₂ := (2, 0)) h he
  · rintro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact he

/-- Evaluate a bidegree on the coordinates dual to the diagonal and the row line.
Indeed (a,b) = b(1,1) + (b-a)(-1,0). -/
def homQccPair (x : HomQpgCech (homQpgX4 k F)) (u a : ℝ) : ℝ :=
  let d := (homQpgBidegree k F x).toAdd
  d.2 * u + ((d.2 - d.1 : ℤ) : ℝ) * a

theorem hom_qcc_pair (u a : ℝ) : homQccPair k F (homQccAnti k F) u a = 2 * u := by
  unfold homQccPair homQccAnti
  rw [map_inv, (hom_qcc_bidegrees k F).1, ← ofAdd_neg]
  norm_num

/-- The pairing in the existing split quadric coordinates of §13.
No separate choice of a metric on the anticanonical bundle occurs. -/
theorem hom_qcc_height {I : Type*} {K : I → Type*} [∀ v, Field (K v)]
    (Pl : HomOhcPlaces k K) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : V ≃L[ℝ] (Unit ⊕ Unit → ℝ)) (g : homOhcAdelicGroup Pl) :
    let t := homOhcSplit b (homQohCoord Pl b g)
    homQccPair k F (homQccAnti k F) (t.1 ()) (t.2 ()) =
      2 * (homOhcRow Pl g 0 + homOhcRow Pl g 1) := by
  dsimp only
  rw [hom_qcc_pair, homQohCoord, ContinuousLinearEquiv.apply_symm_apply]
  exact congrArg (2 * ·) (hom_ohc_quadric_rows Pl g).1

end Charts
end
end Manin
