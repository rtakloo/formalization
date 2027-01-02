import Manin.HomQuadricCanonicalCover
import Manin.HomRestrictedMetricJacobian

/-! The max metric in the four frames of the split quadric cover.
The form is σᵛ in (1.7). Its dual σ has the metric of the square of the
diagonal section. Only the form itself needs the diagonal removed.
This compares evaluated cover data, without a scheme Picard comparison. -/

namespace Manin
noncomputable section
open scoped KaehlerDifferential

universe u

section Coordinates

variable {K : Type*} [Field K]

/-- Transition of the frame p_c q_d, with eⱼ = tᵢⱼ eᵢ. -/
def homQcmT (i j : Fin 2 × Fin 2) (p q : Fin 2 → K) : K :=
  (p j.1 / p i.1) * (q j.2 / q i.2)

/-- The signed transition of θᵢ = duᵢ ∧ dvᵢ. -/
def homQcmJ (i j : Fin 2 × Fin 2) (p q : Fin 2 → K) : K :=
  (homQccOrientation K j : K) / (homQccOrientation K i : K) * (homQcmT i j p q ^ 2)⁻¹

/-- Coefficient of s_D in the frame p_c q_d. -/
def homQcmLocal (i : Fin 2 × Fin 2) (p q : Fin 2 → K) : K :=
  homQpgDet p q / (p i.1 * q i.2)

/-- Coefficient of σ in the frame θᵢᵛ, including the sign. -/
def homQcmCoeff (i : Fin 2 × Fin 2) (p q : Fin 2 → K) : K :=
  (homQccOrientation K i : K) * homQcmLocal i p q ^ 2

variable {i j : Fin 2 × Fin 2} {p q : Fin 2 → K}

theorem hom_qcm_t_ne (hi : HomQpgOn i p q) (hj : HomQpgOn j p q) :
    homQcmT i j p q ≠ 0 :=
  mul_ne_zero (div_ne_zero hj.1 hi.1) (div_ne_zero hj.2 hi.2)

theorem hom_qcm_j_ne (hi : HomQpgOn i p q) (hj : HomQpgOn j p q) :
    homQcmJ i j p q ≠ 0 :=
  mul_ne_zero (div_ne_zero (Units.ne_zero _) (Units.ne_zero _))
    (inv_ne_zero (pow_ne_zero _ (hom_qcm_t_ne hi hj)))

theorem hom_qcm_coeff_ne (hi : HomQpgOn i p q) (hd : homQpgDet p q ≠ 0) :
    homQcmCoeff i p q ≠ 0 :=
  mul_ne_zero (Units.ne_zero _) (pow_ne_zero _ (div_ne_zero hd (mul_ne_zero hi.1 hi.2)))

theorem hom_qcm_local_change (_hi : HomQpgOn i p q) (hj : HomQpgOn j p q) :
    homQcmLocal j p q * homQcmT i j p q = homQcmLocal i p q := by
  rw [homQcmLocal, homQcmLocal, homQcmT, div_mul_div_comm,
    div_mul_div_cancel₀ (mul_ne_zero hj.1 hj.2)]

/-- The signed coefficient glues even at a zero of the section. -/
theorem hom_qcm_coeff_change (hi : HomQpgOn i p q) (hj : HomQpgOn j p q) :
    homQcmCoeff j p q = homQcmJ i j p q * homQcmCoeff i p q := by
  rw [homQcmCoeff, homQcmCoeff, homQcmJ, ← hom_qcm_local_change hi hj, mul_pow]
  have ht := hom_qcm_t_ne hi hj
  have he := (homQccOrientation K i).ne_zero
  field_simp
  ring

/-- In the map θᵢᵛ ↦ εᵢ⁻¹ eᵢ² the inverse Jacobian becomes the square transition. -/
theorem hom_qcm_square_change (hi : HomQpgOn i p q) (hj : HomQpgOn j p q) :
    (homQcmJ i j p q)⁻¹ * (homQccOrientation K i : K)⁻¹ =
      (homQccOrientation K j : K)⁻¹ * homQcmT i j p q ^ 2 := by
  have ht := hom_qcm_t_ne hi hj
  have he := (homQccOrientation K i).ne_zero
  have he' := (homQccOrientation K j).ne_zero
  unfold homQcmJ
  field_simp
  ring

theorem hom_qcm_square_section (i : Fin 2 × Fin 2) (p q : Fin 2 → K) :
    homQcmCoeff i p q * (homQccOrientation K i : K)⁻¹ = homQcmLocal i p q ^ 2 := by
  rw [homQcmCoeff, mul_comm, inv_mul_cancel_left₀ (homQccOrientation K i).ne_zero]

end Coordinates

section Evaluation

variable (k F : Type u) [Field k] [Field F] [Algebra k F] [Algebra (HomQpgLaurent k) F]
    [IsScalarTower k (HomQpgLaurent k) F] [IsFractionRing (HomQpgLaurent k) F]
    {K : Type*} [Field K] [Algebra k K] {p q : Fin 2 → K} {i j : Fin 2 × Fin 2}

theorem hom_qcm_twist (hi : HomQpgOn i p q) (hj : HomQpgOn j p q) (n : ℤ) :
    homQpgValueLin k p q (homQpgMono k (.ofAdd (homQpgShift (n, n) i j)) :
      (HomQpgLaurent k)ˣ) = homQcmT i j p q ^ n := by
  rw [hom_qpg_value_twist k hi hj, homQcmT, mul_zpow]

theorem hom_qcm_jacobian (hi : HomQpgOn i p q) (hj : HomQpgOn j p q) :
    ∃ J : homQpgOverlap k i j, homQpgIncl k F J = (homQccJac k F i j : F) ∧
      homQpgEval k hi hj J = homQcmJ i j p q := by
  obtain ⟨J, hJ, h⟩ := hom_qcc_evaluation k F hi hj
  refine ⟨J, hJ, ?_⟩
  rw [h, homQcmJ, homQcmT, ← mul_zpow, zpow_neg, zpow_ofNat]

/-- A single functional dual to the common volume form in all four charts. -/
theorem hom_qcm_dual :
    ∃ L : (⋀[F]^2 (Ω[F⁄k])) →ₗ[F] F, ∀ i,
      L (homQccForm k F i) = (homQccCoeff k F i : F) ∧
      L (homQccVolume k F i) = 1 := by
  let o : Fin 2 × Fin 2 := (0, 0)
  obtain ⟨b, hb, _⟩ := hom_qcc_jacobian k F o
  let D := exteriorPower.alternatingMapLinearEquiv b.det
  have hD : D (homQccForm k F o) = 1 := by
    unfold D homQccForm
    rw [← hb, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, Basis.det_self]
  let L := (homQccCoeff k F o : F) • D
  refine ⟨L, fun i => ?_⟩
  have hL : L (homQccForm k F i) = (homQccCoeff k F i : F) := by
    rw [hom_qcc_form_change k F o i, hom_qcc_det, hom_qcc_ratio, Units.val_div_eq_div_val,
      map_smul, smul_eq_mul]
    unfold L
    rw [LinearMap.smul_apply, hD, smul_eq_mul, mul_one,
      div_mul_cancel₀ _ (homQccCoeff k F o).ne_zero]
  exact ⟨hL, by rw [homQccVolume, map_smul, hL, smul_eq_mul,
    inv_mul_cancel₀ (homQccCoeff k F i).ne_zero]⟩

/-- The denominator of the nonzero rational form is regular on the chart.
Evaluate that denominator, without evaluating an arbitrary fraction. -/
theorem hom_qcm_evaluation (hi : HomQpgOn i p q) :
    ∃ A : homQpgOverlap k i i, homQpgIncl k F A = (homQccCoeff k F i : F) ∧
      homQpgEval k hi hi A = homQcmCoeff i p q ∧
      homQccVolume k F i = (homQpgIncl k F A)⁻¹ • homQccForm k F i ∧
      homQccVolume k F i ≠ 0 := by
  let f : homQpgOverlap k i i := ⟨homQpgLocal k i, by
    rw [hom_qpg_overlap_self]; exact hom_qpg_local_mem i⟩
  let A := (homQccOrientation k i : k) • f ^ 2
  have hA : homQpgIncl k F A = (homQccCoeff k F i : F) := by
    change homQpgIncl k F ((homQccOrientation k i : k) • homQpgLocal k i ^ 2) = _
    rw [map_smul, Algebra.smul_def, hom_qcc_orientation_map, map_pow, ← hom_qpg_localF_val,
      homQccCoeff, Units.val_mul, Units.val_zpow_eq_zpow_val, zpow_ofNat]
  refine ⟨A, hA, ?_, by rw [hA]; rfl, hom_qcc_volume_ne_zero k F i⟩
  have hf : homQpgEval k hi hi f = homQcmLocal i p q := hom_qpg_value_local k hi
  unfold A
  rw [map_smul, Algebra.smul_def, hom_qcc_orientation_map, map_pow, hf]
  rfl

end Evaluation

section Metric

variable {K : Type*} [Field K] (α : K →*₀ ℝ)

/-- Max norm of the frame eᵢ = p_c q_d of 𝒪(1,1). -/
def homQcmWeight (i : Fin 2 × Fin 2) (p q : Fin 2 → K) : ℝ :=
  α (p i.1 * q i.2) / (homOhcMax α p * homOhcMax α q)

/-- Norm of z eᵢⁿ. We use n = 1 for the diagonal and n = 2 for its square. -/
def homQcmNorm (n : ℕ) (i : Fin 2 × Fin 2) (p q : Fin 2 → K) (z : K) : ℝ :=
  α z * homQcmWeight α i p q ^ n

/-- Norm of z θᵢ for the inverse square metric. -/
def homQcmTop (i : Fin 2 × Fin 2) (p q : Fin 2 → K) (z : K) : ℝ :=
  α z * (homQcmWeight α i p q ^ 2)⁻¹

/-- Dual metric in the dual coordinate frame. -/
def homQcmAnti (i : Fin 2 × Fin 2) (p q : Fin 2 → K) (z : K) : ℝ :=
  α z * (homQcmTop α i p q 1)⁻¹

def homQcmDiagonal (i : Fin 2 × Fin 2) (p q : Fin 2 → K) : ℝ :=
  homQcmNorm α 1 i p q (homQcmLocal i p q)

variable {α} {i j : Fin 2 × Fin 2} {p q : Fin 2 → K}

theorem hom_qcm_weight_pos (h0 : ∀ x, 0 ≤ α x) (hi : HomQpgOn i p q) :
    0 < homQcmWeight α i p q :=
  div_pos (lt_of_le_of_ne (h0 _) ((map_ne_zero α).mpr (mul_ne_zero hi.1 hi.2)).symm)
    (mul_pos (hom_ohc_max_pos h0 fun h => hi.1 (by rw [h]; rfl))
      (hom_ohc_max_pos h0 fun h => hi.2 (by rw [h]; rfl)))

/-- The weight and the diagonal equation descend under both changes of representatives. -/
theorem hom_qcm_rescale (h0 : ∀ x, 0 ≤ α x) (i : Fin 2 × Fin 2) (p q : Fin 2 → K)
    (s t : Kˣ) :
    homQcmWeight α i ((s : K) • p) ((t : K) • q) = homQcmWeight α i p q ∧
    homQcmLocal i ((s : K) • p) ((t : K) • q) = homQcmLocal i p q := by
  have h : (s : K) * t ≠ 0 := mul_ne_zero s.ne_zero t.ne_zero
  have hd : homQpgDet ((s : K) • p) ((t : K) • q) = (s : K) * t * homQpgDet p q := by
    simp only [homQpgDet, Pi.smul_apply, smul_eq_mul]
    ring
  constructor
  · rw [homQcmWeight, homQcmWeight, hom_ohc_max_smul h0, hom_ohc_max_smul h0,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_mul_mul_comm,
      map_mul, mul_mul_mul_comm (α (s : K)), ← map_mul α (s : K) (t : K),
      mul_div_mul_left _ _ ((map_ne_zero α).mpr h)]
  · rw [homQcmLocal, homQcmLocal, hd, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_mul_mul_comm (s : K), mul_div_mul_left _ _ h]

theorem hom_qcm_sign (h0 : ∀ x, 0 ≤ α x) (i : Fin 2 × Fin 2) :
    α (homQccOrientation K i : K) = 1 := by
  have h (c : Fin 2) : α (homQccSign K c : K) = 1 := by
    unfold homQccSign
    split <;> simp [hom_ohc_abs_neg h0]
  rw [homQccOrientation, Units.val_mul, map_mul, h, h, mul_one]

theorem hom_qcm_weight_change (α : K →*₀ ℝ) (hi : HomQpgOn i p q) (j : Fin 2 × Fin 2) :
    homQcmWeight α j p q = α (homQcmT i j p q) * homQcmWeight α i p q := by
  rw [homQcmWeight, homQcmWeight, homQcmT, div_mul_div_comm, map_div₀, ← mul_div_assoc,
    div_mul_cancel₀ _ ((map_ne_zero α).mpr (mul_ne_zero hi.1 hi.2))]

theorem hom_qcm_norm_change (α : K →*₀ ℝ) (hi : HomQpgOn i p q) (_hj : HomQpgOn j p q)
    (n : ℕ) (z : K) :
    homQcmNorm α n j p q z = homQcmNorm α n i p q (z * homQcmT i j p q ^ n) := by
  rw [homQcmNorm, homQcmNorm, hom_qcm_weight_change α hi j, mul_pow, map_mul, map_pow, mul_assoc]

theorem hom_qcm_diagonal_change (α : K →*₀ ℝ) (hi : HomQpgOn i p q) (hj : HomQpgOn j p q) :
    homQcmDiagonal α j p q = homQcmDiagonal α i p q := by
  rw [homQcmDiagonal, homQcmDiagonal, hom_qcm_norm_change α hi hj, pow_one,
    hom_qcm_local_change hi hj]

theorem hom_qcm_diagonal (α : K →*₀ ℝ) (hi : HomQpgOn i p q) :
    homQcmDiagonal α i p q = α (homQpgDet p q) / (homOhcMax α p * homOhcMax α q) := by
  rw [homQcmDiagonal, homQcmNorm, pow_one, homQcmLocal, map_div₀, homQcmWeight,
    div_mul_div_cancel₀ ((map_ne_zero α).mpr (mul_ne_zero hi.1 hi.2))]

theorem hom_qcm_j_abs (h0 : ∀ x, 0 ≤ α x) (i j : Fin 2 × Fin 2) (p q : Fin 2 → K) :
    α (homQcmJ i j p q) = (α (homQcmT i j p q) ^ 2)⁻¹ := by
  rw [homQcmJ, map_mul, map_div₀, hom_qcm_sign h0, hom_qcm_sign h0, div_one, one_mul,
    map_inv₀, map_pow]

theorem hom_qcm_top_change (h0 : ∀ x, 0 ≤ α x) (hi : HomQpgOn i p q) (_hj : HomQpgOn j p q)
    (z : K) : homQcmTop α j p q z = homQcmTop α i p q (z * homQcmJ i j p q) := by
  rw [homQcmTop, homQcmTop, hom_qcm_weight_change α hi j, mul_pow, mul_inv,
    map_mul, hom_qcm_j_abs h0, mul_assoc]

/-- The isometry includes the sign on the vector. The metric factor is exactly one. -/
theorem hom_qcm_isometry (h0 : ∀ x, 0 ≤ α x) (i : Fin 2 × Fin 2) (p q : Fin 2 → K)
    (z : K) : homQcmAnti α i p q z =
      homQcmNorm α 2 i p q (z * (homQccOrientation K i : K)⁻¹) := by
  rw [homQcmAnti, homQcmTop, map_one, one_mul, inv_inv, homQcmNorm, map_mul, map_inv₀,
    hom_qcm_sign h0, inv_one, mul_one]

theorem hom_qcm_anti_change (h0 : ∀ x, 0 ≤ α x) (hi : HomQpgOn i p q) (hj : HomQpgOn j p q)
    (z : K) : homQcmAnti α j p q z = homQcmAnti α i p q (z * (homQcmJ i j p q)⁻¹) := by
  rw [hom_qcm_isometry h0, hom_qcm_isometry h0, hom_qcm_norm_change α hi hj, mul_assoc,
    mul_assoc, hom_qcm_square_change hi hj]

/-- Density transformation on the whole overlap, including points on the diagonal. -/
theorem hom_qcm_density_change (h0 : ∀ x, 0 ≤ α x) (hi : HomQpgOn i p q) (hj : HomQpgOn j p q) :
    homQcmAnti α j p q 1 * α (homQcmJ i j p q) = homQcmAnti α i p q 1 := by
  have hn := (map_ne_zero α).mpr (hom_qcm_j_ne hi hj)
  rw [hom_qcm_anti_change h0 hi hj, homQcmAnti, homQcmAnti, one_mul, map_inv₀, map_one, one_mul,
    mul_comm, mul_inv_cancel_left₀ hn]

/-- The anticanonical section extends across D with zero norm there. -/
theorem hom_qcm_anti (h0 : ∀ x, 0 ≤ α x) (i : Fin 2 × Fin 2) (p q : Fin 2 → K) :
    homQcmAnti α i p q (homQcmCoeff i p q) = homQcmDiagonal α i p q ^ 2 := by
  rw [hom_qcm_isometry h0, hom_qcm_square_section, homQcmNorm, map_pow, homQcmDiagonal,
    homQcmNorm, pow_one, mul_pow]

theorem hom_qcm_diagonal_zero (h0 : ∀ x, 0 ≤ α x) (hi : HomQpgOn i p q) :
    homQcmAnti α i p q (homQcmCoeff i p q) = 0 ↔ homQpgDet p q = 0 := by
  have hw := (hom_qcm_weight_pos h0 hi).ne'
  rw [hom_qcm_anti h0, sq_eq_zero_iff, homQcmDiagonal, homQcmNorm, pow_one,
    mul_eq_zero, or_iff_left hw, map_eq_zero, homQcmLocal, div_eq_zero_iff,
    or_iff_left (mul_ne_zero hi.1 hi.2)]

theorem hom_qcm_anti_glue (h0 : ∀ x, 0 ≤ α x) (hi : HomQpgOn i p q) (hj : HomQpgOn j p q) :
    homQcmAnti α j p q (homQcmCoeff j p q) = homQcmAnti α i p q (homQcmCoeff i p q) := by
  rw [hom_qcm_anti_change h0 hi hj, hom_qcm_coeff_change hi hj, mul_comm _ (homQcmCoeff i p q),
    mul_inv_cancel_right₀ (hom_qcm_j_ne hi hj)]

theorem hom_qcm_volume_glue (h0 : ∀ x, 0 ≤ α x) (hi : HomQpgOn i p q) (hj : HomQpgOn j p q)
    (_hd : homQpgDet p q ≠ 0) :
    homQcmTop α j p q (homQcmCoeff j p q)⁻¹ = homQcmTop α i p q (homQcmCoeff i p q)⁻¹ := by
  rw [hom_qcm_top_change h0 hi hj, hom_qcm_coeff_change hi hj, mul_inv_rev,
    inv_mul_cancel_right₀ (hom_qcm_j_ne hi hj)]

theorem hom_qcm_volume (h0 : ∀ x, 0 ≤ α x) (hi : HomQpgOn i p q) (hd : homQpgDet p q ≠ 0) :
    homQcmTop α i p q (homQcmCoeff i p q)⁻¹ = (homQcmDiagonal α i p q ^ 2)⁻¹ ∧
    homQcmAnti α i p q (homQcmCoeff i p q) * α (homQcmCoeff i p q)⁻¹ =
      homQcmAnti α i p q 1 := by
  rw [← hom_qcm_anti h0 i p q, homQcmAnti, homQcmAnti, homQcmTop, homQcmTop, map_one,
    one_mul, inv_inv, map_inv₀, mul_inv, one_mul]
  exact ⟨rfl, by rw [mul_comm, inv_mul_cancel_left₀ ((map_ne_zero α).mpr (hom_qcm_coeff_ne hi hd))]⟩

end Metric

section Matrix

variable {K : Type*} [Field K] {α : K →*₀ ℝ} {i : Fin 2 × Fin 2} {p q : Fin 2 → K}

/-- The diagonal norm is the one used by the orbit height API. -/
theorem hom_qcm_matrix (h0 : ∀ x, 0 ≤ α x) (hi : HomQpgOn i p q) (hd : homQpgDet p q ≠ 0) :
    homQcmDiagonal α i p q = (homOhcMatMax α (homQpgPoint p q hd).1)⁻¹ := by
  have h := hom_qpg_frame_norm (k := K) h0 i (homQpgFirst p q hd) (homQpgSecond p q hd) rfl hi
  change α ((homQpgValueLin K p q (homQpgLocal K i))⁻¹) /
    homOhcMatMax α (homQpgPoint p q hd).1 = α (p i.1) * α (q i.2) /
      (homOhcMax α p * homOhcMax α q) at h
  rw [hom_qpg_value_local K hi, ← map_mul, map_inv₀] at h
  have hn := (map_ne_zero α).mpr (div_ne_zero hd (mul_ne_zero hi.1 hi.2))
  rw [homQcmDiagonal, homQcmNorm, pow_one, homQcmWeight, ← h, homQcmLocal, ← mul_div_assoc,
    mul_inv_cancel₀ hn, one_div]

/-- Matrix expression for the norm of z σ. -/
def homQcmSigma (α : K →*₀ ℝ) (M : HomOhcQuadric K) (z : K) : ℝ :=
  α z * (homOhcMatMax α M.1 ^ 2)⁻¹

theorem hom_qcm_sigma (h0 : ∀ x, 0 ≤ α x) (hi : HomQpgOn i p q) (hd : homQpgDet p q ≠ 0)
    (z : K) :
    homQcmAnti α i p q (z * homQcmCoeff i p q) = homQcmSigma α (homQpgPoint p q hd) z := by
  have h : homQcmAnti α i p q (z * homQcmCoeff i p q) =
      α z * homQcmAnti α i p q (homQcmCoeff i p q) := by
    rw [homQcmAnti, homQcmAnti, map_mul, mul_assoc]
  rw [h, hom_qcm_anti h0, hom_qcm_matrix h0 hi hd, inv_pow]
  rfl

theorem hom_qcm_form (h0 : ∀ x, 0 ≤ α x) (hi : HomQpgOn i p q) (hd : homQpgDet p q ≠ 0)
    (z : K) :
    homQcmTop α i p q (z * (homQcmCoeff i p q)⁻¹) =
      α z * homOhcMatMax α (homQpgPoint p q hd).1 ^ 2 := by
  have h : homQcmTop α i p q (z * (homQcmCoeff i p q)⁻¹) =
      α z * homQcmTop α i p q (homQcmCoeff i p q)⁻¹ := by
    rw [homQcmTop, homQcmTop, map_mul, mul_assoc]
  rw [h, (hom_qcm_volume h0 hi hd).1, hom_qcm_matrix h0 hi hd, inv_pow, inv_inv]

/-- Evaluate the dual of the actual rational form. The same regular
coefficient A represents L in the dual frame and clears the pole of the form.
The norms of both evaluations use the matrix of the open-orbit point. -/
theorem hom_qcm_evaluated (k F : Type u) [Field k] [Field F] [Algebra k F]
    [Algebra (HomQpgLaurent k) F] [IsScalarTower k (HomQpgLaurent k) F]
    [IsFractionRing (HomQpgLaurent k) F] [Algebra k K] (h0 : ∀ x, 0 ≤ α x)
    (hi : HomQpgOn i p q) (hd : homQpgDet p q ≠ 0) :
    ∃ (L : (⋀[F]^2 (Ω[F⁄k])) →ₗ[F] F) (A : homQpgOverlap k i i),
      L (homQccVolume k F i) = 1 ∧ L (homQccForm k F i) = homQpgIncl k F A ∧
      homQccVolume k F i = (homQpgIncl k F A)⁻¹ • homQccForm k F i ∧
      homQpgEval k hi hi A ≠ 0 ∧
      homQcmTop α i p q (homQpgEval k hi hi A)⁻¹ = homOhcMatMax α (homQpgPoint p q hd).1 ^ 2 ∧
      homQcmAnti α i p q (homQpgEval k hi hi A) =
        (homOhcMatMax α (homQpgPoint p q hd).1 ^ 2)⁻¹ := by
  obtain ⟨L, hL⟩ := hom_qcm_dual k F
  obtain ⟨A, hA, he, hV, _⟩ := hom_qcm_evaluation k F hi
  refine ⟨L, A, (hL i).2, (hL i).1.trans hA.symm, hV, ?_⟩
  rw [he, (hom_qcm_volume h0 hi hd).1, hom_qcm_anti h0, hom_qcm_matrix h0 hi hd,
    inv_pow, inv_inv]
  exact ⟨hom_qcm_coeff_ne hi hd, rfl, rfl⟩

/-- The chart used for the measure in #47 is 11. Its tangent frame is
(u − w)⁻² σ. This equality keeps the sign before applying the absolute value. -/
theorem hom_qcm_chart {x : K × K} (h : x.1 ≠ x.2) :
    ∃ hd : homQpgDet ![x.1, 1] ![x.2, 1] ≠ 0,
      homRmjChart x = homQpgPoint ![x.1, 1] ![x.2, 1] hd ∧
      (homRmjScale x : K) = (homQcmCoeff (1, 1) ![x.1, 1] ![x.2, 1])⁻¹ := by
  refine ⟨by simpa [homQpgDet] using sub_ne_zero.mpr h, ?_, ?_⟩
  · apply Subtype.ext
    rw [hom_rmj_chart_val h]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [homQpgPoint, homQpgDet]
    ring
  · rw [hom_rmj_scale h]
    simp [homQcmCoeff, homQcmLocal, homQccOrientation, homQccSign, homQpgDet, inv_pow]

end Matrix

section LocalMeasure

open MeasureTheory
variable {K : Type*} [NontriviallyNormedField K] [ProperSpace K] [MeasurableSpace K]
    [BorelSpace K] (μ : Measure K) [μ.IsAddHaarMeasure]

/-- All nonzero multiples of σ have exactly the norm in the measure construction. -/
theorem hom_qcm_frames {i : Fin 2 × Fin 2} {p q : Fin 2 → K} (hi : HomQpgOn i p q)
    (hd : homQpgDet p q ≠ 0) (z : Kˣ) :
    homQcmAnti homLmjAbs i p q ((z : K) * homQcmCoeff i p q) =
      (homRmjFrames μ).N (homQpgPoint p q hd, z) :=
  hom_qcm_sigma hom_lmj_abs_nonneg hi hd z

theorem hom_qcm_density {x : K × K} (h : x.1 ≠ x.2) :
    homQcmAnti homLmjAbs (1, 1) ![x.1, 1] ![x.2, 1] 1 =
      (homRmjFrames μ).N ((homRmjFrames μ).s x) ∧
    (homRmjFrames μ).N ((homRmjFrames μ).s x) =
      (homLmjMax (x.1, 1) ^ 2)⁻¹ * (homLmjMax (x.2, 1) ^ 2)⁻¹ := by
  obtain ⟨hd, hx, hs⟩ := hom_qcm_chart h
  have hi : HomQpgOn (1, 1) ![x.1, 1] ![x.2, 1] := ⟨one_ne_zero, one_ne_zero⟩
  refine ⟨?_, hom_rmj_frame_norm μ h⟩
  change _ = (homRmjFrames μ).N (homRmjChart x, homRmjScale x)
  rw [hx, ← hom_qcm_frames μ hi hd, hs, inv_mul_cancel₀ (hom_qcm_coeff_ne hi hd)]

end LocalMeasure

section Heights

open Function
open scoped RightActions

variable {k : Type*} [Field k] {I : Type*} {K : I → Type*} [∀ v, Field (K v)]
    (Pl : HomOhcPlaces k K)

theorem hom_qcm_section (v : I) {i : Fin 2 × Fin 2} {p q : Fin 2 → K v}
    (hi : HomQpgOn i p q) (hd : homQpgDet p q ≠ 0) :
    homQcmDiagonal (Pl.abs v) i p q = (homOhcDiagonalBundle Pl).norm v
      ((homOhcDiagonalSection Pl).secV v (homQpgPoint p q hd)) := by
  rw [hom_qcm_matrix (Pl.nonneg v) hi hd]
  change _ = Pl.abs v 1 / _
  rw [map_one, one_div]
  rfl

/-- Negative logarithmic height of the section c σ. -/
def homQcmHeight (c : kˣ) (y : HomOhcAdelicQuadric Pl) : ℝ :=
  -∑ᶠ v, Real.log (homQcmSigma (Pl.abs v) (y.1 v) (Pl.emb v c))

theorem hom_qcm_log (c : kˣ) (y : HomOhcAdelicQuadric Pl) (v : I) :
    Real.log (homQcmSigma (Pl.abs v) (y.1 v) (Pl.emb v c)) =
      Real.log (Pl.abs v (Pl.emb v c)) + -(2 * Real.log (homOhcMatMax (Pl.abs v) (y.1 v).1)) := by
  have h : 0 < Pl.abs v (Pl.emb v c) :=
    hom_ohc_abs_pos Pl v (Units.map (Pl.emb v).toMonoidHom c)
  rw [homQcmSigma, Real.log_mul h.ne' (inv_ne_zero (pow_ne_zero _
    (hom_ohc_matMax_pos (Pl.nonneg v) _).ne')), Real.log_inv, Real.log_pow]
  norm_num

theorem hom_qcm_finite (c : kˣ) (y : HomOhcAdelicQuadric Pl) :
    (support fun v => Real.log (homQcmSigma (Pl.abs v) (y.1 v) (Pl.emb v c))).Finite := by
  simp only [hom_qcm_log]
  apply Set.Finite.subset _ (support_add _ _)
  apply Set.Finite.union (hom_ohc_log_finite (Pl.finite c c.ne_zero))
  rw [support_neg]
  exact (hom_ohc_quadric_boundary_finite Pl y).subset (support_mul_subset_right _ _)

/-- Rational rescaling does not change the height, for any adelic point.
Both logarithmic sums have finite support. -/
theorem hom_qcm_height (c : kˣ) (y : HomOhcAdelicQuadric Pl) :
    homQcmHeight Pl c y = 2 * homOhcQuadricBoundary Pl y () := by
  have hf := hom_ohc_quadric_boundary_finite Pl y
  have hc : ∑ᶠ v, Real.log (Pl.abs v (Pl.emb v c)) = 0 := hom_ohc_product_log Pl c
  rw [homQcmHeight, finsum_congr (hom_qcm_log Pl c y),
    finsum_add_distrib (hom_ohc_log_finite (Pl.finite c c.ne_zero))
      (by rw [support_neg]; exact hf.subset (support_mul_subset_right _ _)),
    hc, zero_add, finsum_neg_distrib, neg_neg, ← mul_finsum _ _ hf]
  rfl

theorem hom_qcm_pairing {k F : Type u} [Field k] [Field F] [Algebra k F]
    [Algebra (HomQpgLaurent k) F] [IsScalarTower k (HomQpgLaurent k) F]
    [IsFractionRing (HomQpgLaurent k) F] (Pl : HomOhcPlaces k K) (c : kˣ)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : V ≃L[ℝ] (Unit ⊕ Unit → ℝ)) (g : homOhcAdelicGroup Pl) :
    let t := homOhcSplit b (homQohCoord Pl b g)
    homQcmHeight Pl c (homQohDiag Pl (homOhcBase k).pt <• g) =
      homQccPair k F (homQccAnti k F) (t.1 ()) (t.2 ()) := by
  dsimp only
  rw [hom_qcm_height, hom_qcc_pair, homQohCoord, ContinuousLinearEquiv.apply_symm_apply]

end Heights

section NumberField

open MeasureTheory NumberField IsDedekindDomain
open scoped RightActions

variable (k : Type*) [Field k] [NumberField k]

theorem hom_qcm_product_formula (c : kˣ) (y : HomOhcAdelicQuadric (homOhcNumberField k)) :
    homQcmHeight (homOhcNumberField k) c y = homQcmHeight (homOhcNumberField k) 1 y := by
  rw [hom_qcm_height, hom_qcm_height]

variable [∀ v, MeasurableSpace (HomOhcCompletion k v)] [∀ v, BorelSpace (HomOhcCompletion k v)]
    (μ : ∀ v, Measure (HomOhcCompletion k v)) [∀ v, (μ v).IsAddHaarMeasure]

/-- The same normalized absolute values occur in the local measures and the global height. -/
theorem hom_qcm_place (v) (M : HomOhcQuadric (HomOhcCompletion k v)) (z : (HomOhcCompletion k v)ˣ) :
    homQcmSigma ((homOhcNumberField k).abs v) M z = (homRmjFrames (μ v)).N (M, z) := by
  have ha : (homOhcNumberField k).abs v = homLmjAbs :=
    MonoidWithZeroHom.ext (hom_rmj_abs_number_field k v)
  rw [ha]
  rfl

/-- Reuse the restricted-product law of #47 with exponent the negative log
of the chart metric on c σ. There is no identification of the global constant. -/
theorem hom_qcm_number_field (c : kˣ) :
    let Pl := homOhcNumberField k
    (∃ κ M, HomRmjAdelic Pl μ κ M ∧ M ≠ 0) ∧
    ∀ κ M, HomRmjAdelic Pl μ κ M →
      HomRhdMetric (fun g : homOhcAdelicGroup Pl => homQohDiag Pl (homOhcBase k).pt <• g)
        (fun g => homQcmHeight Pl c (homQohDiag Pl (homOhcBase k).pt <• g)) M := by
  intro Pl
  have hPl : HomRmjModuli Pl := hom_rmj_abs_number_field k
  refine ⟨?_, fun κ M hM => ?_⟩
  · obtain ⟨κ, M, hM⟩ := hom_rmj_adelic_exists Pl hPl μ
    exact ⟨κ, M, hM, hom_rmj_adelic_ne_zero Pl hM⟩
  · simpa only [hom_qcm_height] using hom_rmj_adelic_metric Pl hPl hM

end NumberField
end
end Manin
