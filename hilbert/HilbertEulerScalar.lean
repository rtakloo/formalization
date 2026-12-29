import HilbertEulerTest
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Oscillation
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "ι" => algebraMap F U
local notation "M₂" => Matrix (Fin 2) (Fin 2) U
variable {S : Set (Ideal (𝓞 F))} {K : ℝ}

theorem integral_scale (w : P) (M : Matrix (Fin 2) (Fin 2) (fieldAt w))
    (s : fieldAt w) (hs : s ≠ 0) (i : ℕ) :
    integralMatrix w (s • M) i ↔ integralMatrix w M i := by
  have aux (N : Matrix (Fin 2) (Fin 2) (fieldAt w)) (d : fieldAt w)
      (h : integralMatrix w (d • N) i) : integralMatrix w N i := by
    obtain ⟨a,ha,hh⟩ := h
    rw [Matrix.det_smul,norm_mul,norm_pow,Fintype.card_fin] at ha
    exact ⟨a*d,by rw [norm_mul,mul_pow,mul_assoc,ha],fun j k => by rw [mul_assoc]; exact hh j k⟩
  exact ⟨aux M s, fun h => aux (s • M) s⁻¹ (by rwa [inv_smul_smul₀ hs])⟩

theorem finite_scalar (r : Places S K → ℕ) (E : Finset P) (t : LocalTests F)
    (w : P) (M : Matrix (Fin 2) (Fin 2) (fieldAt w)) {s : fieldAt w} (hs : s ≠ 0) :
    finiteTest r E t w (s • M) = finiteTest r E t w M := by
  unfold finiteTest
  by_cases he : w ∈ E
  · rw [if_pos he,if_pos he]
    by_cases hd : M.det ≠ 0
    · have he' : (s • M).det ≠ 0 := by
        rw [Matrix.det_smul]; exact mul_ne_zero (pow_ne_zero _ hs) hd
      rw [dif_pos he',dif_pos hd]
      exact congrArg (t.test w) (Eq.symm (Quotient.sound (s:=scalarRel w)
        ⟨Units.mk0 s hs,rfl⟩))
    rw [dif_neg hd,dif_neg (by rw [Matrix.det_smul,not_not.mp hd,mul_zero]; simp)]
  rw [if_neg he,if_neg he]
  simp only [sphericalMatrix,integral_scale w M s hs]

theorem real_scalar (n : ℕ) (hn : Even (n+1)) (M : Matrix (Fin 2) (Fin 2) ℝ)
    {s : ℝ} (hs : s ≠ 0) : realProjector n (s • M) = realProjector n M := by
  unfold realProjector
  simp only [Matrix.det_smul,Fintype.card_fin,mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hs)]
  split
  · rw [Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq_eq_abs,Complex.ofReal_mul,mul_pow (↑|s|:ℂ),
      ← Complex.ofReal_pow,hn.pow_abs,Complex.ofReal_pow]
    simp only [Matrix.smul_apply,smul_eq_mul,Complex.ofReal_mul]
    rw [show -((s:ℂ) * M 0 1) + (s:ℂ) * M 1 0 +
        Complex.I * ((s:ℂ) * M 0 0 + (s:ℂ) * M 1 1) =
        (s:ℂ) * (-(M 0 1:ℂ) + M 1 0 + Complex.I * ((M 0 0:ℂ) + M 1 1)) by ring,
      mul_pow (s:ℂ),mul_left_comm _ ((s:ℂ)^(n+1)),
      mul_div_mul_left _ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs))]
  rfl

variable [IsTotallyReal F]
theorem euler_scalar (n : V → ℕ) (hn : ∀ j, Even (n j+1))
    (r : Places S K → ℕ) (E : Finset P) (t : LocalTests F) :
    scalarFixed (eulerTest n r E t) := by
  intro c M
  unfold eulerTest
  congr 1
  · apply finprod_congr
    intro w
    change finiteTest r E t w (FinitePlace.embedding w.maximalIdeal (c:F) • matrixFinite w M) = _
    exact finite_scalar r E t w _ ((map_ne_zero _).mpr c.ne_zero)
  apply prod_congr rfl
  intro j _
  let e := InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal j)
  have hm : matrixReal j (ι (c:F) • M) = e (c:F) • matrixReal j M := by
    ext i k
    change archCoord j (((c:F) : j.Completion) * (M i k).1 j) =
      e (c:F) * archCoord j ((M i k).1 j)
    rw [map_mul]
    exact congrArg (· * archCoord j ((M i k).1 j))
      (InfinitePlace.Completion.extensionEmbedding_of_isReal_coe (IsTotallyReal.isReal j) (c:F))
  rw [hm]
  exact real_scalar _ (hn j) _ ((map_ne_zero e).mpr c.ne_zero)

end QuadraticTwists.Hilbert.Hecke
