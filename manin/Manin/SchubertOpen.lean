import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Set.Card
import Manin.BigScale

/-! Corollaries 12.1 and 12.2. Obtain rational points from an affine
chart and transfer the asymptotic using the open orbit isomorphism. -/
namespace Manin
open Set Filter Asymptotics

variable {K ι N X : Type*} [Field K] [Infinite K]

theorem schubert_affine_open (p : MvPolynomial ι K) (hp : p ≠ 0) :
    ∃ x : ι → K, MvPolynomial.eval x p ≠ 0 := by
  by_contra! h
  exact hp (MvPolynomial.funext fun x => by rw [h x,map_zero])

theorem schubert_affine_inter {p q : MvPolynomial ι K} (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ x : ι → K, MvPolynomial.eval x p ≠ 0 ∧ MvPolynomial.eval x q ≠ 0 := by
  obtain ⟨x,hx⟩ := schubert_affine_open (p*q) (mul_ne_zero hp hq)
  rw [map_mul] at hx
  exact ⟨x,left_ne_zero_of_mul hx,right_ne_zero_of_mul hx⟩

variable (e : N ≃ X) (W : Set X) {H : X → ℝ} {h : N → ℝ}

theorem schubert_height_image (hp : ∀ n, h n = H (e n)) (s : ℝ) :
    e '' {n ∈ e ⁻¹' W | h n ≤ s} = {x ∈ W | H x ≤ s} := by
  ext x
  obtain ⟨n,rfl⟩ := e.surjective x
  rw [e.injective.mem_set_image]
  exact and_congr_right fun _ => by simp only [hp]

theorem schubert_count (hp : ∀ n, h n = H (e n)) {a c : ℝ} {b : ℕ}
    (hf : ∀ s, {n ∈ e ⁻¹' W | h n ≤ s}.Finite)
    (hc : (fun s => ({n ∈ e ⁻¹' W | h n ≤ s}.ncard : ℝ)) ~[atTop]
      (fun s => c * bigScale a b s)) :
    (∀ s, {x ∈ W | H x ≤ s}.Finite) ∧
      (fun s => ({x ∈ W | H x ≤ s}.ncard : ℝ)) ~[atTop]
        (fun s => c * bigScale a b s) := by
  constructor
  · intro s
    rw [← schubert_height_image e W hp]
    exact (hf s).image e
  · simp_rw [← schubert_height_image e W hp, Set.ncard_image_of_injective _ e.injective]
    exact hc

end Manin
