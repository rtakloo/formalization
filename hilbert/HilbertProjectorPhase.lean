import HilbertWWTensor

/-! §24 real projector on the §25 open cell. The phase i^k survives
division by the diagonal and is retained in the finite product. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Complex Finset

def realProjector (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℝ) : ℂ :=
  if 0 < M.det then
    (n:ℂ)/(4*Real.pi) * (2*I)^(n+1) * (Real.sqrt M.det:ℂ)^(n+1) /
      (-(M 0 1:ℂ) + M 1 0 + I * ((M 0 0:ℂ) + M 1 1))^(n+1)
  else 0

theorem proj_real_diagonal (n : ℕ) :
    (projMass n:ℂ) * (Real.exp (-4*Real.pi):ℂ) =
      (n:ℂ)/(4*Real.pi) * 2^(n+1) * realDiagonal n := by
  rw [projMass,realDiagonal,gammaOne,ofReal_exp]
  unfold freq
  push_cast
  rw [show (-4:ℂ)*Real.pi = -(2*Real.pi:ℂ)*1 + -(2*Real.pi:ℂ) by ring,Complex.exp_add,
    show 4*(Real.pi:ℂ) = 2*(2*Real.pi) by ring,mul_pow (2:ℂ) (2*Real.pi:ℂ) (n+1)]
  ring

theorem projector_cell (n : ℕ) {b : ℝ} (hb : 0 < b) (x y : ℝ) :
    charOne (x+y) * realProjector n (cell x y b) =
      (projMass n:ℂ) * (Real.exp (-4*Real.pi):ℂ) * I^(n+1) *
        archTest n b⁻¹ (x,y) := by
  have hd : realDiagonal n ≠ 0 := mul_ne_zero (gammaOne_ne n) (exp_ne_zero _)
  have he : (-(↑(x*y-b):ℂ) + 1 + I * ((x:ℂ)+y)) = denom (Real.sqrt b) x y := by
    unfold denom line
    rw [← ofReal_pow,Real.sq_sqrt hb.le]
    push_cast
    linear_combination -(x:ℂ)*y * Complex.I_sq
  have hc : charOne (x+y) = charOne y * charOne x := by
    unfold charOne
    rw [← Complex.exp_add,ofReal_add]
    congr 1
    ring
  rw [realProjector,cell_det,if_pos hb,proj_real_diagonal,archTest,Real.sqrt_inv,
    one_div,inv_inv,rawWW,hc,mul_pow]
  rw [show -(↑(cell x y b 0 1):ℂ) + ↑(cell x y b 1 0) + I * (↑(cell x y b 0 0) + ↑(cell x y b 1 1)) = denom (Real.sqrt b) x y by simpa [cell] using he]
  rw [mul_assoc (_ * realDiagonal n),mul_assoc _ (realDiagonal n),← mul_assoc (realDiagonal n),mul_comm (realDiagonal n),mul_assoc _ (realDiagonal n),mul_div_cancel₀ _ hd]
  ring

variable {V : Type} [Fintype V]

def archPhase (n : V → ℕ) : ℂ := ∏ j, I^(n j + 1)
def wwPhase (n : V → ℕ) (D ZS : ℝ) : ℂ := archPhase n / (↑(Real.sqrt D * ZS):ℂ)

theorem phase_le (n : V → ℕ) {D ZS : ℝ} (hd : 1 ≤ D) (hz : 1 ≤ ZS) :
    ‖wwPhase n D ZS‖ ≤ 1 := by
  have hh : 1 ≤ Real.sqrt D * ZS := one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr hd) hz
  rw [wwPhase,norm_div,archPhase,norm_prod,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (zero_le_one.trans hh)]
  simp only [norm_pow,Complex.norm_I,one_pow,prod_const_one]
  exact div_le_one_of_le₀ hh (zero_le_one.trans hh)

theorem projector_arch (n : V → ℕ) (b : V → ℝ) (hb : ∀ j, 0 < b j) (z : V → ℝ × ℝ) :
    (∏ j, charOne ((z j).1+(z j).2) * realProjector (n j) (cell (z j).1 (z j).2 (b j))) =
      (↑((∏ j, projMass (n j)) * Real.exp (-2*Real.pi*Fintype.card V)^2):ℂ) *
        archPhase n * archPacket n (fun j => (b j)⁻¹) z := by
  simp_rw [fun j => projector_cell (n j) (hb j)]
  rw [prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,
    ofReal_mul,ofReal_prod,← ofReal_pow,← Real.exp_nat_mul,← Real.exp_nat_mul]
  rw [show (Fintype.card V:ℝ) * (-4*Real.pi) = (2:ℕ) * (-2*Real.pi*Fintype.card V) by push_cast; ring]
  rfl

theorem projector_division (n : V → ℕ) (hn : ∀ j, 1 ≤ n j) (D ZS : ℝ)
    (b : V → ℝ) (hb : ∀ j, 0 < b j) (z : V → ℝ × ℝ) (finite : ℂ) :
    finite * (∏ j, charOne ((z j).1+(z j).2) * realProjector (n j) (cell (z j).1 (z j).2 (b j))) /
      (↑(Real.sqrt D * ZS * (∏ j, projMass (n j)) * Real.exp (-2*Real.pi*Fintype.card V) *
        Real.exp (-2*Real.pi*Fintype.card V)):ℂ) =
      wwPhase n D ZS * (finite * archPacket n (fun j => (b j)⁻¹) z) := by
  let W := (∏ j, projMass (n j)) * Real.exp (-2*Real.pi*Fintype.card V)^2
  have hw : 0 < W := by
    apply mul_pos _ (by positivity)
    apply prod_pos
    intro j _
    have hj : 0 < n j := hn j
    unfold projMass
    positivity
  have hw' : (W:ℂ) ≠ 0 := ofReal_ne_zero.mpr hw.ne'
  rw [projector_arch n b hb z,show Real.sqrt D * ZS * (∏ j, projMass (n j)) *
      Real.exp (-2*Real.pi*Fintype.card V) * Real.exp (-2*Real.pi*Fintype.card V) =
      (Real.sqrt D * ZS) * W by unfold W; ring,ofReal_mul _ W]
  change finite * ((W:ℂ) * archPhase n * _) / _ = _
  rw [mul_assoc (W:ℂ),mul_left_comm finite (W:ℂ),mul_comm (↑(Real.sqrt D * ZS):ℂ),mul_div_mul_left _ _ hw']
  unfold wwPhase
  ring

end QuadraticTwists.Hilbert.Hecke
