import HilbertHeckeTrace

/-! §28. Transfer the smooth tilted moment directly from single-index
trace estimates. The expansion and the quadrature are both constructed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Finset Real QuadraticTwists.Hilbert.Primes QuadraticTwists.Typical
open scoped ContDiff

theorem spectral_bound (w : ℝ → ℝ) (hd : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hw : ∀ x, 1 ≤ x → w x = 0) (hn : ∀ x, |w x| ≤ 1) {A : ℝ} (ha : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {P ι : Type} [Fintype P] [DecidableEq P]
      (p : P → ℝ) (r : Finset P) (X Y R B ε : ℝ) (J : ℕ)
      (s : Finset ι) (v : ι → ℝ) (t : ι → P → ℝ),
      (∀ j, 2 ≤ p j) → 1 < X → 1 ≤ Y → (∀ j ∈ r, p j ≤ Y) →
      0 ≤ B → 0 ≤ ε → 1 ≤ R → 2*R ≤ J →
      (∑ j, 1/p j) ≤ R+A → (∑ j ∈ univ \ r, 1/p j) ≤ 4*log R+A →
      tiltConstant * (∑ j, 1/(p j)^(3/2:ℝ)) ≤ A →
      (∀ k : P → ℕ, size p k ≤ X^2 * Y^(2*J) →
        |(∑ i ∈ s, v i * basis k (t i)) - B * (if k = 0 then 1 else 0)| ≤ ε) →
      let a := fun j => 1/√(p j)
      let W := fun d => w (log (Squarefree.index p d)/log X)
      (∑ i ∈ s, v i * ((∑ m, Squarefree.coeff p W m *
        ∏ j, if m j then a j*t i j else 1) * amp J (∑ j ∈ r, a j*t i j))^2) ≤
        B * (C * exp (3*R) * R^8) +
        (cap p * √X * divCap p)^2 * (1+(2/J)*∑ j ∈ r, |a j|)^(2*J) * ε := by
  obtain ⟨C,hC,model⟩ := model_typical w hd hc ha
  refine ⟨C,hC,?_⟩
  intro P ι _ _ p r X Y R B ε J s v t hp hx hy hr hb he hR hJ h₁ h₂ h₃ trace a W
  have hp1 := fun j => lt_of_lt_of_le one_lt_two (hp j)
  have hs : ∀ d, X < Squarefree.index p d → W d = 0 := smooth_supported hx hw
  let F := amplified p a W r J
  obtain ⟨m,M,hm,ha',cmp⟩ := compare hp F (amplified_support hp1 a hs r J hy hr) s v t trace
  have hv (i : Fin m) : value F (fun j => M.T j i) =
      (smooth M X w i * amp J (short M r i))^2 := by
    unfold F
    rw [amplified_value]
    unfold smooth short
    rw [hm,ha']
  simp_rw [hv] at cmp
  have hmodel := model M r X R J hR hJ (by simpa [mass,hm] using h₁)
    (by simpa [mass,hm] using h₂) (by simpa [remainder,hm] using h₃)
  have hcost := amplified_cost p a W r J
  have hbudget := budget_bound (a:=a) hp1 (fun _ => rfl) (fun _ => hn _) hs
  have hpos : 0 ≤ budget (moll p a W) :=
    (sum_nonneg fun _ _ => abs_nonneg _).trans (absolute_sum _)
  have htotal := hcost.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hpos hbudget 2) (by positivity))
  have H := (sub_le_iff_le_add.mp (abs_le.mp cmp).2).trans
    (add_le_add (mul_le_mul_of_nonneg_right htotal he) (mul_le_mul_of_nonneg_left hmodel hb))
  rw [add_comm] at H
  simpa only [F, amplified_value] using H

end QuadraticTwists.Hilbert.Hecke
