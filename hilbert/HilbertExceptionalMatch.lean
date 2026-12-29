import HilbertKirillovLine

/-! §§24–25. The projective test on an exceptional place already
includes conjugation by the inverse different. The upper representative
uses −x, and consequently evaluates the unipotent at −x/Δ. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Matrix MeasureTheory
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "M₂" => Matrix (Fin 2) (Fin 2) K
attribute [local instance] localMeas localBorel localProper hHaar

def diagAt (a : K) : M₂ := !![a,0;0,1]

def conjugateRep (a : K) (ha : a ≠ 0) (m : InvertibleAt w) : InvertibleAt w :=
  ⟨diagAt w a⁻¹ * m.val * diagAt w a,by
    rw [det_mul,det_mul]
    exact mul_ne_zero (mul_ne_zero (by simp [diagAt,det_fin_two,ha]) m.property) (by simp [diagAt,det_fin_two,ha])⟩

def conjugateAt (a : K) (ha : a ≠ 0) : ProjectiveAt w → ProjectiveAt w :=
  Quotient.map (conjugateRep w a ha) (by
    rintro m n ⟨s,hs⟩
    exact ⟨s,by simp only [conjugateRep,← hs,Matrix.mul_smul,Matrix.smul_mul]⟩)

def unipAt (b : K) : ProjectiveAt w :=
  projAt w ⟨!![1,b;0,1],by simp [det_fin_two]⟩

theorem conjugate_upper (a : K) (ha : a ≠ 0) (x : K) :
    conjugateAt w a ha (projAt w ⟨upperAt w 1 x,by simp [upperAt,det_fin_two]⟩) =
      unipAt w (-(x/a)) := by
  apply congrArg (projAt w)
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conjugateRep,diagAt,upperAt,Matrix.mul_apply,Fin.sum_univ_two,ha,div_eq_mul_inv,mul_comm]

variable {τ : fieldAt w → ℂ} {d : ℕ} (M : KirillovModel (F:=F) w τ d)

theorem delta_ne : M.Δ ≠ 0 := by
  have hq : 0 < q := by
    exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  exact norm_pos_iff.mp (M.delta.symm ▸ (pow_pos hq d))

/-- Identification of the local representation group with the
matrix quotient, and specification of the test on every class. -/
structure TestRealization (t : LocalTests F) where
  e : ProjectiveAt w ≃ M.P.G
  mul : ∀ m n : InvertibleAt w,
    e (projAt w ⟨m.val*n.val,by rw [det_mul]; exact mul_ne_zero m.property n.property⟩) =
      e (projAt w m) * e (projAt w n)
  unip : ∀ b, M.N b = e (unipAt w b)
  test : ∀ g, t.test w g = M.P.f (e (conjugateAt w M.Δ (delta_ne w M) g))

theorem realized_exceptional (t : LocalTests F) (R : TestRealization w M t) (x : K) :
    exceptionalLine t w x = M.P.f (M.N (-(x/M.Δ))) := by
  rw [exceptionalLine,R.test,conjugate_upper,R.unip]

theorem realized_diagonal (h : BallConductor (F:=F) w τ d) (ht : Continuous τ)
    (t : LocalTests F) (R : TestRealization w M t) :
    (∫ x, τ (-x) * exceptionalLine t w x ∂localHaar w.maximalIdeal) =
      (↑(q^d * (1-q⁻¹)⁻¹):ℂ) * ∫ σ, M.P.A σ ∂M.P.pl :=
  kirillov_diagonal w M h ht t (realized_exceptional w M t R)

end QuadraticTwists.Hilbert.Hecke
