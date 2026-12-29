import HilbertHarmonicAtkinNormalizer

/-! §22, 5090–5091. The effective Atkin–Lehner normalizer. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Matrix MeasureTheory
open scoped Classical
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℤ
set_option maxHeartbeats 3000000

theorem harmonic_gamma_positive (A : Mat) (det : 0 < A.det) (z : ℂ) (hz : 0 < z.im) :
    (A 1 0:ℂ)*z + A 1 1 ≠ 0 ∧ 0 < (harmonicMobius A z).im := by
  let u := (A 0 0:ℂ)*z + A 0 1
  let v := (A 1 0:ℂ)*z + A 1 1
  have eq : u.im*v.re - u.re*v.im = (A.det:ℝ)*z.im := by
    simp [u,v,det_fin_two]
    ring
  have pos : 0 < u.im*v.re - u.re*v.im := eq.symm ▸
    mul_pos (show (0:ℝ) < A.det by exact_mod_cast det) hz
  have ne : v ≠ 0 := by
    intro he
    simp [he] at pos
  refine ⟨ne,?_⟩
  change 0 < (u/v).im
  rw [Complex.div_im,← sub_div]
  exact div_pos pos (Complex.normSq_pos.mpr ne)

theorem harmonic_gamma_positive_mul (A B : Mat) (hb : 0 < B.det) (z : ℂ) :
    harmonicGammaMap (A * B) z = harmonicGammaMap A (harmonicGammaMap B z) := by
  by_cases hz : 0 < z.im
  · obtain ⟨ne,pos⟩ := harmonic_gamma_positive B hb z hz
    simp only [harmonicGammaMap,if_pos hz,if_pos pos]
    unfold harmonicMobius
    rw [← div_div_div_cancel_right₀ ne]
    congr 1 <;> simp only [Matrix.mul_apply,Fin.sum_univ_two,Int.cast_add,Int.cast_mul] <;>
      field_simp <;> ring
  simp [harmonicGammaMap,hz]

theorem harmonic_gamma_scalar (r : ℤ) (hr : r ≠ 0) (A : Mat) (z : ℂ) :
    harmonicGammaMap (r • A) z = harmonicGammaMap A z := by
  have ne : (r:ℂ) ≠ 0 := by exact_mod_cast hr
  by_cases hz : 0 < z.im
  · simp only [harmonicGammaMap,if_pos hz,harmonicMobius,Matrix.smul_apply,
      smul_eq_mul,Int.cast_mul,mul_assoc,← mul_add,mul_div_mul_left _ _ ne]
  simp [harmonicGammaMap,hz]

theorem harmonic_gamma_positive_inverse (A : Mat) (det : 0 < A.det) :
    Function.LeftInverse (harmonicGammaMap (adjugate A)) (harmonicGammaMap A) ∧
    Function.RightInverse (harmonicGammaMap (adjugate A)) (harmonicGammaMap A) := by
  have hd : 0 < (adjugate A).det := by rw [det_adjugate]; exact pow_pos det _
  constructor
  · intro z
    rw [← harmonic_gamma_positive_mul _ _ det,adjugate_mul,
      harmonic_gamma_scalar _ det.ne',harmonic_gamma_one]
  intro z
  rw [← harmonic_gamma_positive_mul _ _ hd,mul_adjugate,
    harmonic_gamma_scalar _ det.ne',harmonic_gamma_one]

def harmonicPositivePerm (A : Mat) (det : 0 < A.det) : Equiv.Perm ℂ where
  toFun := harmonicGammaMap A
  invFun := harmonicGammaMap (adjugate A)
  left_inv := (harmonic_gamma_positive_inverse A det).1
  right_inv := (harmonic_gamma_positive_inverse A det).2

theorem harmonic_gamma_map_measurable (A : Mat) : Measurable (harmonicGammaMap A) := by
  unfold harmonicGammaMap
  apply Measurable.ite (measurableSet_lt measurable_const Complex.measurable_im)
  · unfold harmonicMobius
    fun_prop
  exact measurable_id

theorem harmonic_gamma_normalizer (p m : ℕ) (hp : p ≠ 0) (b d : ℤ)
    (bez : (p:ℤ)*d-m*b = 1) :
    ∃ W : Equiv.Perm ℂ, Measurable W ∧ Measurable ⇑(W⁻¹) ∧
      (∀ z : ℂ, W z = if 0 < z.im then harmonicAtkinPoint p m b d z else z) ∧
      W * W ∈ harmonicGamma (p*m) ∧
      ∀ g : Equiv.Perm ℂ, g ∈ harmonicGamma (p*m) ↔ W*g*W⁻¹ ∈ harmonicGamma (p*m) := by
  let U : Mat := !![p,b; (p:ℤ)*m,(p:ℤ)*d]
  obtain ⟨det,⟨C,⟨hc,dc⟩,square⟩,forward,backward⟩ :=
    harmonic_atkin_normalizer p m hp b d bez
  have pos : 0 < U.det := by rw [show U.det = p from det]; exact_mod_cast Nat.pos_of_ne_zero hp
  let W := harmonicPositivePerm U pos
  refine ⟨W,harmonic_gamma_map_measurable U,harmonic_gamma_map_measurable (adjugate U),?_,?_,?_⟩
  · intro z
    change harmonicGammaMap U z = _
    simp [harmonicGammaMap,harmonicMobius,harmonicAtkinPoint,U]
  · refine ⟨C,hc,dc,?_⟩
    intro z
    change harmonicGammaMap U (harmonicGammaMap U z) = _
    rw [← harmonic_gamma_positive_mul _ _ pos,← show (p:ℤ) • C = U*U from square,
      harmonic_gamma_scalar _ (by exact_mod_cast hp)]
  intro g
  constructor
  · rintro ⟨A,ha,da,act⟩
    obtain ⟨B,⟨hb,db⟩,_,comm⟩ := forward A ⟨ha,da⟩
    refine ⟨B,hb,db,?_⟩
    intro z
    change harmonicGammaMap U (g (W⁻¹ z)) = _
    rw [act,← harmonic_gamma_mul _ _ ha,show U*A = B*U from comm,
      harmonic_gamma_positive_mul _ _ pos]
    exact congrArg (harmonicGammaMap B) (Equiv.Perm.apply_inv_self W z)
  rintro ⟨A,ha,da,act⟩
  obtain ⟨B,⟨hb,db⟩,_,comm⟩ := backward A ⟨ha,da⟩
  refine ⟨B,hb,db,?_⟩
  intro z
  apply W.injective
  have h := act (W z)
  change W (g (W⁻¹ (W z))) = harmonicGammaMap A (harmonicGammaMap U z) at h
  rw [Equiv.Perm.inv_apply_self,← harmonic_gamma_positive_mul _ _ pos,
    show A*U = U*B from comm,harmonic_gamma_mul _ _ hb] at h
  exact h

end QuadraticTwists.Hilbert.Hecke
