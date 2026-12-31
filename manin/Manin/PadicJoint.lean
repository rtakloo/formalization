import Manin.PadicCentered
import Manin.PadicLimits
import Mathlib.Algebra.MvPolynomial.Equiv

/-! Lemma 6.3. Centering all chart coordinates gives a common residue
for integral polynomials, regular quotients and pointwise limits. -/
namespace Manin
open Filter Topology

variable {p d : ℕ} [Fact p.Prime]

noncomputable def padicJointEval (P : MvPolynomial (Option (Fin (d - 1))) ℤ_[p])
    (y : PadicTangents p d) (x : ℤ_[p]) : ℤ_[p] :=
  MvPolynomial.eval (fun i : Option (Fin (d - 1)) => i.elim x (fun j => (y j).val)) P

theorem padic_joint_normal (P : MvPolynomial (Option (Fin (d - 1))) ℤ_[p])
    (y : PadicTangents p d) :
    ∃ Q : Polynomial ℤ_[p], ∀ x, Q.eval x = padicJointEval P y x := by
  exact ⟨Polynomial.map (MvPolynomial.eval (fun j => (y j).val))
    (MvPolynomial.optionEquivLeft _ _ P),
    fun x => (MvPolynomial.optionEquivLeft_elim_eval (R := ℤ_[p]) (S₁ := Fin (d - 1))
      (fun j => (y j).val) x P).symm⟩

theorem padic_joint_polynomial (P : MvPolynomial (Option (Fin (d - 1))) ℤ_[p]) :
    (∀ y, PadicNumerator (padicJointEval P y)) ∧
    (∀ y, PadicInt.toZMod (padicJointEval P y 0) =
      PadicInt.toZMod (MvPolynomial.eval (fun _ => 0) P)) := by
  constructor
  · intro y
    obtain ⟨Q,hQ⟩ := padic_joint_normal P y
    rw [← funext hQ]
    exact padic_numerator_polynomial Q
  · intro y
    unfold padicJointEval
    rw [MvPolynomial.eval₂_comp, MvPolynomial.eval₂_comp]
    have h : PadicInt.toZMod ∘ (fun i : Option (Fin (d - 1)) =>
        i.elim (0 : ℤ_[p]) (fun j => (y j).val)) = PadicInt.toZMod ∘ (fun _ => 0) := by
      funext i
      cases i with
      | none => rfl
      | some j => exact (y j).property.trans (map_zero PadicInt.toZMod).symm
    rw [h]

theorem padic_joint_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    (P : ι → MvPolynomial (Option (Fin (d - 1))) ℤ_[p])
    {B : PadicTangents p d → ℤ_[p] → ℤ_[p]}
    (h : ∀ y (w : ℤ_[p]), Tendsto (fun i => padicJointEval (P i) y (p * w)) l (𝓝 (B y (p * w)))) :
    (∀ y, PadicNumerator (B y)) ∧
    (∀ y, PadicInt.toZMod (B y 0) = PadicInt.toZMod (B (fun _ => ⟨0, map_zero _⟩) 0)) := by
  constructor
  · intro y
    choose Q hQ using fun i => padic_joint_normal (P i) y
    apply padic_numerator_limit (l := l) Q
    intro w
    simp only [hQ]
    exact h y w
  · have hr (z : PadicTangents p d) : ∀ᶠ i in l,
        PadicInt.toZMod (padicJointEval (P i) z 0) = PadicInt.toZMod (B z 0) := by
      have h0 := h z 0
      simp only [mul_zero] at h0
      exact h0.eventually ((padic_fiber_open (PadicInt.toZMod (B z 0))).eventually_mem rfl)
    intro y
    obtain ⟨i,hy,h0⟩ := ((hr y).and (hr (fun _ => ⟨0, map_zero _⟩))).exists
    rw [← hy, ← h0, (padic_joint_polynomial (P i)).2, (padic_joint_polynomial (P i)).2]

theorem padic_joint_quotient (P Q : MvPolynomial (Option (Fin (d - 1))) ℤ_[p])
    {B : PadicTangents p d → ℤ_[p] → ℤ_[p]}
    (hu : PadicInt.toZMod (MvPolynomial.eval (fun _ => 0) Q) ≠ 0)
    (he : ∀ y (w : ℤ_[p]), B y (p * w) * padicJointEval Q y (p * w) = padicJointEval P y (p * w)) :
    (∀ y, PadicNumerator (B y)) ∧
    (∀ y, PadicInt.toZMod (B y 0) =
      PadicInt.toZMod (MvPolynomial.eval (fun _ => 0) P) /
      PadicInt.toZMod (MvPolynomial.eval (fun _ => 0) Q)) := by
  constructor
  · intro y
    obtain ⟨P',hP⟩ := padic_joint_normal P y
    obtain ⟨Q',hQ⟩ := padic_joint_normal Q y
    apply padic_numerator_rational P' Q'
    · rw [hQ, ← IsLocalRing.not_mem_maximalIdeal, ← PadicInt.ker_toZMod,
        RingHom.mem_ker, (padic_joint_polynomial Q).2]
      exact hu
    · intro w
      rw [hP, hQ]
      exact he y w
  · intro y
    apply (eq_div_iff hu).mpr
    have h0 := congrArg PadicInt.toZMod (he y 0)
    simpa only [mul_zero, map_mul, (padic_joint_polynomial P).2,
      (padic_joint_polynomial Q).2] using h0

end Manin
