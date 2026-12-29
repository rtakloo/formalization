import HilbertHarmonicAxisTranslate

/-! §22, line 5097. Passing from the normalized finite rational Hecke sum
to the classical translate law on the positive component. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Complex
open scoped Classical
set_option maxHeartbeats 1800000
local notation "G" => TraceGroup ℚ
local notation "Q" => TraceQuotient ℚ
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL ℚ))

/-- Inverse finite translate of the projective class of [1,b;0,d]. -/
def harmonicGoodRep (b d : ℚ) (hd : d ≠ 0) : G :=
  let a : (LocalMat ℚ)ˣ := Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![1,b;0,d] (by simpa [Matrix.det_fin_two] using hd)
  ((finiteDiagonal ℚ (localClass a))⁻¹,1)

theorem harmonic_good_project (b d : ℚ) (hd : d ≠ 0) (z w : ℂ)
    (hz : 0 < z.im) (hw : 0 < w.im)
    (hr : w.re * (d:ℝ) = z.re + (b:ℝ)) (hi : w.im * (d:ℝ) = z.im) :
    quotientRight (diagonalPGL ℚ).range (harmonicGoodRep b d hd)
      (q (harmonicRealLift (z-I))) = q (harmonicRealLift (w-I)) := by
  let a : (LocalMat ℚ)ˣ := Matrix.GeneralLinearGroup.mkOfDetNeZero
    !![1,b;0,d] (by simpa [Matrix.det_fin_two] using hd)
  let γ := localClass a
  have he : diagonalPGL ℚ γ * (harmonicRealLift (z-I) * harmonicGoodRep b d hd) =
      harmonicRealLift (w-I) := by
    apply Prod.ext
    · change finiteDiagonal ℚ γ * (1 * (finiteDiagonal ℚ γ)⁻¹) = 1
      simp
    funext j
    change realClass (mapUnits₂ (realEmbedding j) a) * ((harmonicAffine (z-I))⁻¹ * 1) =
      (harmonicAffine (w-I))⁻¹
    rw [mul_one, ← mul_eq_one_iff_eq_inv, mul_assoc]
    have hm : harmonicAffine (w-I) * realClass (mapUnits₂ (realEmbedding j) a) =
        harmonicAffine (z-I) := by
      rw [harmonicAffine, dif_pos (by simpa using hw), harmonicAffine,
        dif_pos (by simpa using hz), ← map_mul]
      apply congrArg realClass
      apply Units.ext
      rw [Units.val_mul, mapUnits₂_val]
      change harmonicAffineMat (w-I) * (realEmbedding j).mapMatrix (!![1,b;0,d]) =
        harmonicAffineMat (z-I)
      ext i k
      fin_cases i <;> fin_cases k <;>
        simp [harmonicAffineMat,Matrix.mul_apply,Fin.sum_univ_two] <;> linarith
    rw [← hm, mul_inv_rev]
    group
  rw [quotientRight_project, ← he]
  exact (leftProjection_smul (diagonalPGL ℚ).range ⟨_,⟨γ,rfl⟩⟩
    (harmonicRealLift (z-I) * harmonicGoodRep b d hd)).symm

theorem harmonic_good_weight (n : ℕ) (φ : Q → ℂ) (w : ℂ) (hw : 0 < w.im) :
    φ (q (harmonicRealLift (w-I))) = (w.im : ℂ)^(n+1) * harmonicUpperAxis n φ w := by
  have h : (Real.sqrt w.im : ℂ)^(2*n+1+1) = (w.im : ℂ)^(n+1) := by
    rw [show 2*n+1+1 = 2*(n+1) by omega,pow_mul, ← ofReal_pow, Real.sq_sqrt hw.le]
  unfold harmonicUpperAxis
  rw [h, mul_inv_cancel_left₀ (pow_ne_zero _ (ofReal_ne_zero.mpr hw.ne'))]

/-- The eigenvalue of the sum divided by sqrt(p) is l. In weight
2(n+1) the classical eigenvalue is p^n sqrt(p) l. -/
theorem harmonic_good_translate (n p : ℕ) (hp : 0 < p) (φ : Q → ℂ) (l : ℂ)
    (eigen : ∀ x : Q,
      (∑ j ∈ Finset.range p, φ (quotientRight (diagonalPGL ℚ).range
        (harmonicGoodRep j p (by positivity)) x)) +
      φ (quotientRight (diagonalPGL ℚ).range
        (harmonicGoodRep 0 (p:ℚ)⁻¹ (by positivity)) x) = (Real.sqrt p : ℂ) * l * φ x) :
    harmonicTranslateLaw (harmonicUpperAxis n φ) p ((p:ℂ)^(2*n+1))
      ((p:ℂ)^n * (Real.sqrt p : ℂ) * l) := by
  intro z hz
  have hr : (p:ℝ) ≠ 0 := by positivity
  have hc : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq (j : ℕ) : 0 < ((z+j)/p).im := by simp; positivity
  have hd : 0 < ((p:ℂ)*z).im := by simp; positivity
  have h (j : ℕ) :
      φ (quotientRight (diagonalPGL ℚ).range (harmonicGoodRep j p (by positivity))
        (q (harmonicRealLift (z-I)))) =
      ((z.im:ℂ)/p)^(n+1) * harmonicUpperAxis n φ ((z+j)/p) := by
    rw [harmonic_good_project _ _ _ z _ hz (hq j)
        (by simp [div_mul_cancel₀ _ hr]) (by simp [div_mul_cancel₀ _ hr]),
      harmonic_good_weight n φ _ (hq j)]
    simp
  have he := eigen (q (harmonicRealLift (z-I)))
  simp_rw [h] at he
  rw [← Finset.mul_sum, harmonic_good_project _ _ _ z _ hz hd
      (by simp [mul_comm (p:ℝ), mul_assoc, hr]) (by simp [mul_comm (p:ℝ), mul_assoc, hr]),
    harmonic_good_weight n φ _ hd, harmonic_good_weight n φ z hz] at he
  simp only [mul_im, natCast_re, natCast_im, zero_mul, add_zero, ofReal_mul,
    ofReal_natCast] at he
  apply mul_left_cancel₀ (show (z.im:ℂ)^(n+1) / (p:ℂ)^n ≠ 0 by
    exact div_ne_zero (pow_ne_zero _ (ofReal_ne_zero.mpr hz.ne')) (pow_ne_zero _ hc))
  convert he using 1 <;>
    simp only [div_pow,mul_pow,pow_succ,two_mul,pow_add] <;>
    field_simp <;> ring

end QuadraticTwists.Hilbert.Hecke
