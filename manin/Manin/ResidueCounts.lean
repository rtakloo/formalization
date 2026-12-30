import Manin.FrobeniusAverage
import Manin.LiftIntegral

/-! §3, Lemma 3.2. Use a point count on the branch when the residue
is constant and on each torsor twist when it is nonconstant. -/

namespace Manin
open MeasureTheory Set

variable {A : Type} {T : Finset A} {θ : A → ℂ} {a Q : ℂ} {δ : ℝ}

def ResidueCount (T : Finset A) (θ : A → ℂ) (a Q : ℂ) (δ : ℝ) : Prop :=
  ((∀ x ∈ T, θ x = a) ∧ ‖(T.card : ℂ) - Q‖ ≤ δ) ∨
  (a = 0 ∧ ∃ (H : Type) (_ : CommGroup H) (_ : Fintype H) (_ : DecidableEq H)
    (c : A → H) (ψ : H →* ℂ) (z : ℂ) (k m : ℕ),
      ψ ≠ 1 ∧ ‖z‖ = 1 ∧ k = m * Fintype.card H ∧ 0 < m ∧
      (∀ x ∈ T, θ x = z * ψ (c x)) ∧
      ∀ h, ‖(k : ℂ) * ((T.filter fun x => c x = h).card : ℂ) - (m : ℂ) * Q‖ ≤ δ)

theorem norm_phase_of_residueCount (ha : ‖a‖ ≤ 1) (hδ : 0 ≤ δ)
    (h : ResidueCount T θ a Q δ) : ‖(∑ x ∈ T, θ x) - a * Q‖ ≤ δ := by
  rcases h with ⟨he,hc⟩ | ⟨rfl,H,hg,hf,hd,c,ψ,z,k,m,hψ,hz,hk,hm,he,hc⟩
  · rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul,
      mul_comm _ a, ← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hc
  · rw [zero_mul,sub_zero,Finset.sum_congr rfl he]
    exact (norm_frobenius_points_of_lifts T c hψ hz hk hm hc).trans
      (div_le_self hδ (by exact_mod_cast hm : (1 : ℝ) ≤ m))

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {χ : Y → ℂ} {C : Set Y} {q L : ℝ} {n : ℕ}

/-- Equal normal parts at each smooth residue point, with the exceptional
part removed. The point, residue and monodromy sets may vary by branch. -/
def BranchLifts (μ : Measure Y) (C : Set Y) (χ : Y → ℂ) (q L : ℝ)
    (n : ℕ) (a : ℂ) (δ : ℝ) : Prop :=
  ∃ (A U : Type) (_ : Fintype U) (T : Finset A) (D : A → Set Y)
    (P : A → U → Set Y) (e : A → U) (θ : A → ℂ),
    (Fintype.card U : ℝ) = q ∧ C = ⋃ x ∈ T, D x \ P x (e x) ∧
    (∀ x ∈ T, D x = ⋃ i, P x i) ∧ Set.PairwiseDisjoint (↑T) D ∧
    (∀ x ∈ T, Pairwise (fun i j => Disjoint (P x i) (P x j))) ∧
    (∀ x ∈ T, ∀ i, MeasurableSet (P x i)) ∧
    (∀ x ∈ T, ∀ i, μ.real (P x i) = μ.real (P x (e x))) ∧
    (∀ x ∈ T, μ.real (D x) = L / q ^ n) ∧
    (∀ x ∈ T, ∀ y ∈ D x \ P x (e x), χ y = θ x) ∧
    ResidueCount T θ a ((q : ℂ) ^ (n - 1)) δ

theorem phase_integral_of_branchLifts (hi : Integrable χ μ) (ha : ‖a‖ ≤ 1) (hδ : 0 ≤ δ)
    (h : BranchLifts μ C χ q L n a δ) :
    ∃ B : ℂ, (∫ y in C, χ y ∂μ) =
      (L : ℂ) * (1 - ((q⁻¹ : ℝ) : ℂ)) * B / (q : ℂ) ^ n ∧
      ‖B - a * (q : ℂ) ^ (n - 1)‖ ≤ δ := by
  obtain ⟨A,U,hf,T,D,P,e,θ,hq,hC,hD,hd,hparts,hm,he,hM,hχ,hc⟩ := h
  exact ⟨_,integral_lift_cell_of_equal_parts e hq hC hD hd hparts hm
    (fun _ _ => measure_ne_top _ _) he hM hi hχ,norm_phase_of_residueCount ha hδ hc⟩

end Manin
