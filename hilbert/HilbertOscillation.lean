import QuadraticTwists.PlaneParts

/-! §27 (27.10), the oscillatory integral in one scaled real coordinate.
Use a differentiable extension of the phase off the cutoff. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Oscillation
open MeasureTheory Complex

def wave (p : ℝ → ℝ) (x : ℝ) := Complex.exp ((p x : ℂ) * I)
def osc (p : ℝ → ℝ) (f : ℝ → ℂ) := ∫ x, wave p x * f x

theorem wave_norm (p : ℝ → ℝ) (x : ℝ) : ‖wave p x‖ = 1 :=
  norm_exp_ofReal_mul_I _

theorem trivial_bound (p : ℝ → ℝ) (f : ℝ → ℂ) :
    ‖osc p f‖ ≤ ∫ x, ‖f x‖ := by
  unfold osc
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_mul,wave_norm,one_mul]

/-- Integration by parts with f = p' g. This formulation needs no lower
bound on the phase derivative outside the support of the cutoff. -/
theorem parts {p d : ℝ → ℝ} {f g h : ℝ → ℂ}
    (hp : ∀ x, HasDerivAt p (d x) x) (hg : ∀ x, HasDerivAt g (h x) x)
    (hf : Integrable f) (h₀ : Integrable g) (h₁ : Integrable h)
    (he : ∀ x, (d x : ℂ) * g x = f x) :
    ‖osc p f‖ = ‖osc p h‖ := by
  let u := fun x => wave p x * ((d x : ℂ) * I)
  have hu : ∀ x, HasDerivAt (wave p) (u x) x :=
    fun x => ((hp x).ofReal_comp.mul_const I).cexp
  have hw : Continuous (wave p) := continuous_iff_continuousAt.mpr fun x =>
    (hu x).continuousAt
  have wi (a : ℝ → ℂ) (ha : Integrable a) : Integrable (wave p * a) :=
    ha.bdd_mul hw.aestronglyMeasurable ⟨1,fun x => (wave_norm p x).le⟩
  have eq : u * g = fun x => wave p x * f x * I := by
    funext x
    rw [Pi.mul_apply, ← he]
    unfold u
    ring
  have hi : Integrable (u*g) := by
    rw [eq]
    exact (wi f hf).mul_const I
  have e := integral_mul_deriv_eq_deriv_mul_of_integrable hu hg (wi h h₁) hi (wi g h₀)
  have e' : osc p h = -(osc p f * I) := by
    unfold osc
    rw [e, ← integral_mul_const]
    exact congrArg Neg.neg (congrArg (fun F : ℝ → ℂ => ∫ x, F x) eq)
  rw [e',norm_neg,norm_mul,norm_I,mul_one]

/-- The zero mode gains the inverse bandwidth from the L¹ norm of
the differentiated quotient. -/
theorem zero_mode {p d : ℝ → ℝ} {f g h : ℝ → ℂ} {L A : ℝ}
    (hp : ∀ x, HasDerivAt p (d x) x) (hg : ∀ x, HasDerivAt g (h x) x)
    (hf : Integrable f) (h₀ : Integrable g) (h₁ : Integrable h)
    (he : ∀ x, (d x : ℂ) * g x = f x)
    (a : (∫ x, ‖f x‖) ≤ A) (b : 1 < L → (∫ x, ‖h x‖) ≤ A/L) :
    ‖osc p f‖ ≤ A / max 1 L := by
  by_cases hl : 1 < L
  · rw [max_eq_right hl.le, parts hp hg hf h₀ h₁ he]
    exact (trivial_bound p h).trans (b hl)
  rw [max_eq_left (le_of_not_gt hl), div_one]
  exact (trivial_bound p f).trans a

/-- Fourier decay from actual derivative data, in radians. -/
theorem repeat_parts (q : ℝ) (F : ℕ → ℝ → ℂ) (b : ℕ)
    (hi : ∀ j ≤ b, Integrable (F j))
    (hd : ∀ j < b, ∀ x, HasDerivAt (F j) (F (j+1) x) x) :
    ‖osc (fun x => q*x) (F 0)‖ * |q|^b ≤ ∫ x, ‖F b x‖ := by
  let p := fun x => q*x
  have hp (x) : HasDerivAt p q x := by simpa using (hasDerivAt_id' x).const_mul q
  suffices ∀ n ≤ b, ‖osc p (F 0)‖ * |q|^n = ‖osc p (F n)‖ by
    rw [this b le_rfl]
    exact trivial_bound _ _
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hn
    have hn' : n < b := hn
    have e := parts (d := fun _ => q) hp (hd n hn')
      ((hi n hn'.le).const_mul (q:ℂ)) (hi n hn'.le) (hi _ hn) (fun _ => rfl)
    have h : osc p (fun x => (q:ℂ) * F n x) = osc p (F n) * q := by
      unfold osc
      rw [← integral_mul_const]
      congr 1
      funext x
      ring
    rw [h,norm_mul, Complex.norm_real,Real.norm_eq_abs] at e
    rw [pow_succ,← mul_assoc,ih hn'.le,e]

end QuadraticTwists.Hilbert.Oscillation
