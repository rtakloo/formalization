import Manin.NilResidue
import Mathlib.MeasureTheory.Group.Arithmetic

/-! Proposition 11.2. Apply the shell bounds to the regular function on the
ambient tube and transfer its law to the fiber. The layer identities, in
particular additivity in the higher layers, concern only the fiber group. -/

namespace Manin

open MeasureTheory ProbabilityTheory Set
open scoped Classical

variable {Y : Type*} [MeasurableSpace Y] {K : Type} [Field K]

/-- Residue data on the ambient tube for the tilted measure. At a critical
first contact the extra metric factors are one. Here N and J count all
residue points of the component and the exceptional points respectively. -/
def BigSharpResidue (ω : Measure Y) (D : Set Y) (θ : K → ℂ) (F : Y → K)
    (O : AddSubgroup K) (d m : ℕ) (p N J : ℝ) : Prop :=
  ∃ (P : Type) (_ : Fintype P) (E : Finset P) (W : P → Set Y)
    (k : Type) (_ : Field k) (_ : Fintype k) (B : Type) (_ : CommRing B)
    (π : B →+* k) (ϖ : B) (ψ : AddChar k ℂ) (Ψ : AddChar B ℂ),
    (Fintype.card P : ℝ) = N ∧ (E.card : ℝ) = J ∧
    (Fintype.card k : ℝ) = p ∧ (m : k) ≠ 0 ∧ ϖ ^ m = 0 ∧ ψ ≠ 0 ∧
    (∀ u, ψ u = 1 → u = 0) ∧ (∀ y, Ψ (ϖ ^ (m - 1) * y) = ψ (π y)) ∧
    D = ⋃ i, W i ∧ Pairwise (fun i j => Disjoint (W i) (W j)) ∧
    (∀ i, MeasurableSet (W i)) ∧ (∀ i, ω.real (W i) = (p - 1) / p ^ (d + 1)) ∧
    (∀ x, ‖θ (F x)‖ ≤ 1) ∧
    ∀ i ∉ E, ShellPoint (cond ω D) F θ O m π ϖ ψ Ψ (W i)

variable {X M Z : Type*} [TopologicalSpace X] [Group M] [MeasurableSpace M]
    [MeasurableSpace K] [MeasurableSub₂ K]
    {T : M → C(X,X)} {R : Z → X → X} {χ : Z → ℂ} {l : Set (X → X)}
    {ω dg : Measure Y} {dm : Measure M} {D : Set Y} {S : Set M}
    {θ : K → ℂ} {F : Y → K} {f : M → K} {O : AddSubgroup K}

/-- Both estimates depend only on the law of the scalar coordinate. -/
theorem big_sharp_transfer
    (hmap : (cond dg D).map F = (cond dm S).map f)
    (hF : Measurable F) (hf : Measurable f)
    (hO : MeasurableSet (O : Set K)) (hθ : Measurable θ)
    (hl : NilLayerAt T R χ l θ f O)
    (hcos : (⨆ u, (cond dg D).real {x | F x - u ∈ O}) ≤ (1 / 2 : ℝ) ^ 2)
    (hph : ‖∫ x, θ (F x) ∂cond dg D‖ ≤ 1 / 2) :
    NilShellAction T R χ l dm S := by
  refine ⟨K,inferInstance,θ,f,?_⟩
  rcases hl with heig | ⟨g,Z',c,hadd,hfix,hphase,hconj,hcomm,hchar⟩
  · refine Or.inl ⟨heig,?_⟩
    have he := congrArg (fun ν : Measure K => ∫ z, θ z ∂ν) hmap
    change (∫ z, θ z ∂(cond dg D).map F) = ∫ z, θ z ∂(cond dm S).map f at he
    rw [integral_map hF.aemeasurable hθ.aestronglyMeasurable,
      integral_map hf.aemeasurable hθ.aestronglyMeasurable] at he
    rw [← he]
    exact hph
  · refine Or.inr ⟨O,g,Z',c,hadd,hfix,hphase,hconj,hcomm,hchar,?_⟩
    have he (u : K) : (cond dm S).real {x | f x - u ∈ O} =
        (cond dg D).real {x | F x - u ∈ O} := by
      let A := {z : K | z - u ∈ O}
      have ha : MeasurableSet A := (measurable_id.sub (measurable_const (a := u))) hO
      change (cond dm S).real (f ⁻¹' A) = (cond dg D).real (F ⁻¹' A)
      rw [← map_measureReal_apply hf ha,← map_measureReal_apply hF ha,hmap]
    simp_rw [he]
    exact hcos

theorem big_sharp_shell {p N J A C : ℝ} {d m : ℕ}
    (hcond : cond ω D = cond dg D)
    (hmap : (cond ω D).map F = (cond dm S).map f)
    (hF : Measurable F) (hf : Measurable f)
    (hO : MeasurableSet (O : Set K)) (hθ : Measurable θ)
    (hl : NilLayerAt T R χ l θ f O)
    (hp : 2 ≤ p) (hlarge : 4 * (2*C + 2*m) ≤ p)
    (hm : 0 < m) (hN : 0 < p ^ (d - 1)) (ha : (2*A)^2 ≤ p)
    (hn : |N - p ^ (d - 1)| ≤ A * p ^ (d - 1) * Real.sqrt p⁻¹)
    (hC : 0 ≤ C) (hb : J ≤ C * p ^ (d - 1) / p)
    (h : BigSharpResidue ω D θ F O d m p N J) :
    ω.real D = N * (p - 1) / p ^ (d + 1) ∧ NilShellAction T R χ l dm S := by
  obtain ⟨P,_,E,W,k,_,_,B,_,π,ϖ,ψ,Ψ,rfl,rfl,hk,hmk,hϖ,hψ,hker,hΨ,hD,hd,hW,he,h1,hs⟩ := h
  have hM : 0 < (p - 1) / p ^ (d + 1) :=
    div_pos (by linarith only [hp]) (pow_pos (by linarith only [hp]) _)
  have hlo := shell_point_lower (show 0 < p by linarith only [hp]) hN A ha hn
  letI : Nonempty P := Fintype.card_pos_iff.mp (Nat.cast_pos.mp ((half_pos hN).trans_le hlo))
  letI := isProbabilityMeasure_cond_tube hD hd hW hM he
  have hi : Integrable (fun x => θ (F x)) (cond ω D) :=
    (integrable_const (1 : ℝ)).mono' (hθ.comp hF).aestronglyMeasurable
      (Filter.Eventually.of_forall h1)
  obtain ⟨hcos,hph⟩ := nil_shell_bounds hcond hp hk hlarge hm hmk hϖ hψ hker hΨ hD hd
    hW hM he hN ha hn hC E hb hi h1 hs
  rw [hcond] at hmap
  refine ⟨?_,big_sharp_transfer hmap hF hf hO hθ hl hcos hph⟩
  rw [measureReal_tube_partition hD hd hW hM he,mul_div_assoc]

end Manin
