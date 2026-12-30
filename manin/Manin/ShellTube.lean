import Manin.ShellData
import Manin.ShellExceptional

/-! Lemma 6.3, conditional on the residue charts and the two point counts.
The measure on the full local group can be infinite. -/
namespace Manin
open MeasureTheory Set
open scoped Classical

variable {D P B k R : Type*} [MeasurableSpace D] {μ : Measure D} [Fintype P]
    [AddGroup B] {O : AddSubgroup B} {f : D → B} {θ : B → ℂ}
    [Field k] [Fintype k] [CommRing R] {π : R →+* k} {ϖ : R}
    {U : Set D} {T : P → Set D} {A M N C p : ℝ} {m : ℕ}
    {ψ : AddChar k ℂ} {Ψ : AddChar R ℂ}

theorem shell_tube_bounds
    (hp : 2 ≤ p) (hk : (Fintype.card k : ℝ) = p) (hlarge : 2 * (2*C + 2) ≤ p)
    (hm : 0 < m) (hmk : (m : k) ≠ 0)
    (hϖ : ϖ ^ m = 0) (hψ : ψ ≠ 0) (hker : ∀ u, ψ u = 1 → u = 0)
    (hΨ : ∀ y, Ψ (ϖ ^ (m - 1) * y) = ψ (π y))
    (hU : U = ⋃ i, T i) (hd : Pairwise (fun i j => Disjoint (T i) (T j)))
    (hT : ∀ i, MeasurableSet (T i)) (hM : 0 < M) (he : ∀ i, μ.real (T i) = M)
    (hN : 0 < N) (ha : (2*A)^2 ≤ p)
    (hn : |(Fintype.card P : ℝ) - N| ≤ A * N * Real.sqrt p⁻¹)
    (hC : 0 ≤ C) (E : Finset P) (hb : (E.card : ℝ) ≤ C * N / p)
    (hi : Integrable (fun x => θ (f x)) (ProbabilityTheory.cond μ U))
    (h1 : ∀ x, ‖θ (f x)‖ ≤ 1)
    (h : ∀ i ∉ E, ShellPoint (ProbabilityTheory.cond μ U) f θ O m π ϖ ψ Ψ (T i)) :
    (∀ u, (ProbabilityTheory.cond μ U).real {x | f x - u ∈ O} ≤ (2*C + 2*m)/p) ∧
    ‖∫ x, θ (f x) ∂ProbabilityTheory.cond μ U‖ ≤ 1/2 := by
  have hp' : 0 < p := by linarith only [hp]
  have hlo := shell_point_lower hp' hN A ha hn
  letI : Nonempty P := Fintype.card_pos_iff.mp (Nat.cast_pos.mp ((half_pos hN).trans_le hlo))
  letI := isProbabilityMeasure_cond_tube hU hd hT hM he
  have hbad := shell_bad_probability hU hd hT hM he hp' hN hC E hb hlo
  exact shell_two_estimates (J := Eᶜ) (T := T) hp hk hlarge hm hmk hϖ hψ hker hΨ
    (fun _ _ _ _ hne => hd hne) (fun i _ => hT i) hbad hi h1
    (fun i hi' => h i (Finset.mem_compl.mp hi'))

end Manin
