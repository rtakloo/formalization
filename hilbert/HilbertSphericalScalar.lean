import HilbertSphericalSet
import HilbertSatakeRecurrence
import HilbertDiagonal

/-! §24. Knightly–Li, Proposition 4.4 gives the positive-exponent
action of the unnormalized determinant shell. At exponent zero the
answer comes from compact invariance and the Haar normalization. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical

theorem satake_polynomial (α β : ℂ) (hm : α*β=1) (x : ℝ) (hx : α+β=(x:ℂ)) (r : ℕ) :
    satakeSum α β r = (Typical.U r x:ℂ) := by
  induction r using Nat.twoStepInduction with
  | zero => simp [satakeSum,Typical.U]
  | one =>
    rw [satake_step α β 0]
    simp [show satakeSum α β 0 = 1 by simp [satakeSum],Typical.U,hx]
  | more n ih ih' =>
    rw [satake_recurrence α β hm,ih,ih',hx,Typical.U,Complex.ofReal_sub,Complex.ofReal_mul]

theorem satake_laurent (α : ℂ) (ha : α ≠ 0) (r : ℕ) :
    satakeSum α α⁻¹ r = ∑ j ∈ range (r+1), α^(2*(j:ℤ)-(r:ℤ)) := by
  rw [satakeSum,← sum_range_reflect (fun i => α^(r-i) * α⁻¹^i)]
  apply sum_congr rfl
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [Nat.add_sub_cancel,Nat.sub_sub_self hj',inv_pow,
    show (2*(j:ℤ)-(r:ℤ)) = (j:ℤ)-((r-j:ℕ):ℤ) by omega,
    zpow_sub₀ ha,zpow_natCast,zpow_natCast,div_eq_mul_inv]

variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
attribute [local instance] projMeas projBorel localMeas localBorel localProper hHaar
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)

theorem shell_cancel (r : ℕ) : shellWeight w r * q^((r:ℝ)/2) = 1 := by
  have hq : 0 < q := by
    exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  rw [shellWeight,← Real.rpow_add hq,neg_div,neg_add_cancel,Real.rpow_zero]

variable (μ : Measure (ProjectiveAt w)) (b : ProjectiveAt w → ℂ)

/-- The coefficient of a spherical unit vector is one on the maximal compact. -/
structure SphericalInput (x : ℝ) (r : ℕ) : Prop where
  cont : Continuous b
  mass : μ (projAt w '' {m | levelRep w 0 m}) = 1
  fixed : ∀ m, levelRep w 0 m → b (projAt w m) = 1
  kl : 0 < r → ∃ α β : ℂ, α*β=1 ∧ α+β=(x:ℂ) ∧
    (∫ g in sphericalSet w r, b g ∂μ) = (↑(q^((r:ℝ)/2)):ℂ)*satakeSum α β r

theorem spherical_unit (mass : μ (projAt w '' {m | levelRep w 0 m}) = 1)
    (fixed : ∀ m, levelRep w 0 m → b (projAt w m) = 1) :
    (∫ g in sphericalSet w 0, b g ∂μ) = 1 := by
  rw [setIntegral_congr_fun (spherical_set_open w 0).measurableSet (g:=fun _ => (1:ℂ))
    (by rw [spherical_zero]; rintro _ ⟨m,hm,rfl⟩; exact fixed m hm),setIntegral_const]
  simp [measureReal_def,spherical_zero,mass]

theorem spherical_scalar [IsFiniteMeasureOnCompacts μ] (x : ℝ) (r : ℕ)
    (H : SphericalInput w μ b x r) :
    Integrable (fun g => sphericalTest w r g * b g) μ ∧
    (∫ g, sphericalTest w r g * b g ∂μ) = (Typical.U r x:ℂ) := by
  have ho := (spherical_set_open w r).measurableSet
  simp only [sphericalTest,← Set.indicator_mul_left _ _ b]
  refine ⟨(integrable_indicator_iff ho).mpr ((spherical_integrable w μ r b H.cont).const_mul _),?_⟩
  rw [integral_indicator ho,integral_const_mul]
  by_cases hr : r=0
  · subst r
    rw [spherical_unit w μ b H.mass H.fixed]
    simp [shellWeight,Typical.U]
  obtain ⟨α,β,hm,hx,he⟩ := H.kl (Nat.pos_of_ne_zero hr)
  rw [he,← mul_assoc,← Complex.ofReal_mul,shell_cancel,Complex.ofReal_one,one_mul,
    satake_polynomial α β hm x hx]

end QuadraticTwists.Hilbert.Hecke
