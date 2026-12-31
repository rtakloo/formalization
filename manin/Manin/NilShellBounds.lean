import Manin.ShellTube
import Manin.TubeCondition

/-! §6. The same shell calculation bounds either kind of operator.
A larger fixed lower threshold on the residue field gives rate one half
in norm, including the square root in the higher layers. -/
namespace Manin
open MeasureTheory ProbabilityTheory Set
open scoped Classical

variable {D P B k R : Type*} [MeasurableSpace D] {μ ω : Measure D} [Fintype P]
    [AddGroup B] {O : AddSubgroup B} {f : D → B} {θ : B → ℂ}
    [Field k] [Fintype k] [CommRing R] {π : R →+* k} {ϖ : R}
    {U : Set D} {T : P → Set D} {A M N C p : ℝ} {m : ℕ}
    {ψ : AddChar k ℂ} {Ψ : AddChar R ℂ}

theorem nil_shell_bounds
    (hcond : cond ω U = cond μ U)
    (hp : 2 ≤ p) (hk : (Fintype.card k : ℝ) = p) (hlarge : 4 * (2*C + 2*m) ≤ p)
    (hm : 0 < m) (hmk : (m : k) ≠ 0)
    (hϖ : ϖ ^ m = 0) (hψ : ψ ≠ 0) (hker : ∀ u, ψ u = 1 → u = 0)
    (hΨ : ∀ y, Ψ (ϖ ^ (m - 1) * y) = ψ (π y))
    (hU : U = ⋃ i, T i) (hd : Pairwise (fun i j => Disjoint (T i) (T j)))
    (hT : ∀ i, MeasurableSet (T i)) (hM : 0 < M) (he : ∀ i, ω.real (T i) = M)
    (hN : 0 < N) (ha : (2*A)^2 ≤ p)
    (hn : |(Fintype.card P : ℝ) - N| ≤ A * N * Real.sqrt p⁻¹)
    (hC : 0 ≤ C) (E : Finset P) (hb : (E.card : ℝ) ≤ C * N / p)
    (hi : Integrable (fun x => θ (f x)) (cond ω U))
    (h1 : ∀ x, ‖θ (f x)‖ ≤ 1)
    (h : ∀ i ∉ E, ShellPoint (cond ω U) f θ O m π ϖ ψ Ψ (T i)) :
    (⨆ u, (cond μ U).real {x | f x - u ∈ O}) ≤ (1 / 2 : ℝ) ^ 2 ∧
    ‖∫ x, θ (f x) ∂cond μ U‖ ≤ 1 / 2 := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp' : 0 < p := by linarith only [hp]
  have hl : 2 * (2*C + 2) ≤ p := by linarith only [hm',hC,hlarge]
  obtain ⟨hcos,hph⟩ := shell_tube_bounds hp hk hl hm hmk hϖ hψ hker hΨ hU hd hT hM he
    hN ha hn hC E hb hi h1 h
  rw [← hcond]
  exact ⟨ciSup_le fun u => (hcos u).trans ((div_le_iff₀ hp').mpr
    (by linarith only [hlarge])),hph⟩

end Manin
