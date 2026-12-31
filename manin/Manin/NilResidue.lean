import Manin.NilOperator
import Manin.NilShellBounds
import Manin.TubeDensity

/-! §6. A residue model for one geometric component of a pole. The
mass formula and the two scalar estimates use the same partition. -/
namespace Manin
open MeasureTheory ProbabilityTheory Set
open scoped Classical

variable {X G Z : Type*} [TopologicalSpace X] [Group G] [MeasurableSpace G]
    {T : G → C(X,X)} {R : Z → X → X} {χ : Z → ℂ} {l : Set (X → X)}
    {μ ω : Measure G} {U : Set G} {p N J : ℝ} {d m : ℕ}

/-- Local character identities, including the integral direction in higher layers.
No integral estimate or bound on a coset probability is included. -/
def NilLayerAt (T : G → C(X,X)) (R : Z → X → X) (χ : Z → ℂ)
    (l : Set (X → X)) {F : Type} [Field F] (θ : F → ℂ) (f : G → F)
    (O : AddSubgroup F) : Prop :=
  (∀ g, ∃ z, (∀ x, T g x = R z x) ∧ χ z = θ (f g)) ∨
  ∃ (h : F → G) (S : Set G) (c : G → F),
    (∀ g k, f (g*k) = f g + f k) ∧ (∀ t ∈ O, ⇑(T (h t)) ∈ l) ∧
    (∀ g ∈ S, ∃ z, (∀ x, T g x = R z x) ∧ χ z = θ (c g)) ∧
    (∀ z ∈ S, ∀ k, k⁻¹ * z * k ∈ S ∧ c (k⁻¹ * z * k) = c z) ∧
    (∀ g t, t ∈ O → g * h t * g⁻¹ * (h t)⁻¹ ∈ S ∧
      c (g * h t * g⁻¹ * (h t)⁻¹) = t * f g) ∧
    (∀ x ∉ O, ∃ t ∈ O, θ (t * x) ≠ 1)

/-- N counts the residue points of the chosen component and J the exceptional
ones. The main term for N is p^(d-1). The measure ω is the raw metric measure. -/
def NilResidue (T : G → C(X,X)) (R : Z → X → X) (χ : Z → ℂ)
    (l : Set (X → X)) (ω : Measure G) (U : Set G) (d m : ℕ) (p N J : ℝ) : Prop :=
  ∃ (F : Type) (_ : Field F) (θ : F → ℂ) (f : G → F) (O : AddSubgroup F)
    (P : Type) (_ : Fintype P) (E : Finset P) (D : P → Set G)
    (k : Type) (_ : Field k) (_ : Fintype k) (B : Type) (_ : CommRing B)
    (π : B →+* k) (ϖ : B) (ψ : AddChar k ℂ) (Ψ : AddChar B ℂ),
    NilLayerAt T R χ l θ f O ∧ (Fintype.card P : ℝ) = N ∧ (E.card : ℝ) = J ∧
    (Fintype.card k : ℝ) = p ∧ (m : k) ≠ 0 ∧ ϖ ^ m = 0 ∧ ψ ≠ 0 ∧
    (∀ u, ψ u = 1 → u = 0) ∧ (∀ y, Ψ (ϖ ^ (m - 1) * y) = ψ (π y)) ∧
    U = ⋃ i, D i ∧ Pairwise (fun i j => Disjoint (D i) (D j)) ∧
    (∀ i, MeasurableSet (D i)) ∧ (∀ i, ω.real (D i) = (p - 1) / p ^ (d + 1)) ∧
    Integrable (fun x => θ (f x)) (cond ω U) ∧ (∀ x, ‖θ (f x)‖ ≤ 1) ∧
    ∀ i ∉ E, ShellPoint (cond ω U) f θ O m π ϖ ψ Ψ (D i)

theorem nil_shell_of_residue {A C : ℝ}
    (hcond : cond ω U = cond μ U) (hp : 2 ≤ p) (hlarge : 4 * (2*C + 2*m) ≤ p)
    (hm : 0 < m) (hN : 0 < p ^ (d - 1)) (ha : (2*A)^2 ≤ p)
    (hn : |N - p ^ (d - 1)| ≤ A * p ^ (d - 1) * Real.sqrt p⁻¹)
    (hC : 0 ≤ C) (hb : J ≤ C * p ^ (d - 1) / p)
    (h : NilResidue T R χ l ω U d m p N J) :
    ω.real U = N * (p - 1) / p ^ (d + 1) ∧ NilShellAction T R χ l μ U := by
  obtain ⟨F,_,θ,f,O,P,_,E,D,k,_,_,B,_,π,ϖ,ψ,Ψ,hl,rfl,rfl,hk,hmk,hϖ,hψ,hker,hΨ,hU,
    hd,hT,he,hi,h1,hs⟩ := h
  have hM : 0 < (p - 1) / p ^ (d + 1) :=
    div_pos (by linarith only [hp]) (pow_pos (by linarith only [hp]) _)
  obtain ⟨hcos,hph⟩ := nil_shell_bounds hcond hp hk hlarge hm hmk hϖ hψ hker hΨ hU hd
    hT hM he hN ha hn hC E hb hi h1 hs
  refine ⟨?_,F,inferInstance,θ,f,?_⟩
  · rw [measureReal_tube_partition hU hd hT hM he, mul_div_assoc]
  · rcases hl with heig | ⟨g,S,c,hf,hfix,hphase,hconj,hcomm,hchar⟩
    · exact Or.inl ⟨heig,hph⟩
    · exact Or.inr ⟨O,g,S,c,hf,hfix,hphase,hconj,hcomm,hchar,hcos⟩

end Manin
