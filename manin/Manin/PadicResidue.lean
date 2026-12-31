import Manin.PadicReduction
import Manin.NilResidue

/-! Lemma 6.3 and Corollary 6.4. Assemble the local residue data with
the same p-adic additive character on every good residue point. -/
namespace Manin
open MeasureTheory ProbabilityTheory Set

variable {p d m : ℕ} [Fact p.Prime] {X G Z : Type*} [TopologicalSpace X]
    [Group G] [MeasurableSpace G] {T : G → C(X,X)} {R : Z → X → X}
    {χ : Z → ℂ} {l : Set (X → X)} {θ : AddChar ℚ_[p] ℂ} {f : G → ℚ_[p]}

omit [MeasurableSpace G] in
theorem padic_higher_layer (hθ : ∀ x, θ x = 1 ↔ ‖x‖ ≤ 1)
    (h : ℚ_[p] → G) (S : Set G) (c : G → ℚ_[p])
    (hf : ∀ g k, f (g*k) = f g + f k)
    (hl : ∀ t, ‖t‖ ≤ 1 → ⇑(T (h t)) ∈ l)
    (hc : ∀ g ∈ S, ∃ z, (∀ x, T g x = R z x) ∧ χ z = θ (c g))
    (hs : ∀ z ∈ S, ∀ k, k⁻¹ * z * k ∈ S ∧ c (k⁻¹ * z * k) = c z)
    (hcomm : ∀ g t, ‖t‖ ≤ 1 → g * h t * g⁻¹ * (h t)⁻¹ ∈ S ∧
      c (g * h t * g⁻¹ * (h t)⁻¹) = t * f g) :
    NilLayerAt T R χ l θ f (PadicInt.subring p).toAddSubgroup := by
  refine Or.inr ⟨h,S,c,hf,hl,hc,hs,hcomm,?_⟩
  intro x hx
  refine ⟨1,(PadicInt.subring p).one_mem,?_⟩
  rw [one_mul]
  exact fun h => hx ((hθ x).mp h)

theorem nil_residue_of_padic {ω : Measure G} {U : Set G} {P : Type} [Fintype P]
    (E : Finset P) (D : P → Set G) (hm : 0 < m) (hlt : m < p)
    (hθ : ∀ x, θ x = 1 ↔ ‖x‖ ≤ 1) (h1 : ∀ x, ‖θ x‖ = 1)
    (hl : NilLayerAt T R χ l θ f (PadicInt.subring p).toAddSubgroup)
    (hU : U = ⋃ i, D i) (hd : Pairwise (fun i j => Disjoint (D i) (D j)))
    (ht : ∀ i, MeasurableSet (D i))
    (he : ∀ i, ω.real (D i) = ((p : ℝ) - 1) / (p : ℝ) ^ (d + 1))
    (hi : Integrable (fun x => θ (f x)) (cond ω U))
    (h : ∀ i ∉ E, PadicPoint (cond ω U) f m (D i)) :
    NilResidue T R χ l ω U d m p (Fintype.card P) E.card := by
  obtain ⟨ψ,Ψ,hmk,hpow,hne,hker,hcompat,hψ,hΨ⟩ := exists_padic_shell_parameters hθ hm hlt
  exact ⟨ℚ_[p],inferInstance,θ,f,(PadicInt.subring p).toAddSubgroup,
    P,inferInstance,E,D,ZMod p,inferInstance,inferInstance,ZMod (p ^ m),inferInstance,
    ZMod.castHom (dvd_pow_self p hm.ne') (ZMod p),p,ψ,Ψ,hl,rfl,rfl,by rw [ZMod.card],
    hmk,hpow,hne,hker,hcompat,hU,hd,ht,he,hi,fun x => (h1 (f x)).le,
    fun i hi => shell_point_of_padic hm hψ hΨ (h i hi)⟩

end Manin
