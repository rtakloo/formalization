import Manin.ShellEstimate
import Manin.ShellPhase

/-! Lemma 6.3. A common residue description at a good point
implies both local estimates. No additivity of the rational function
is used. -/
namespace Manin
open MeasureTheory Set
open scoped Classical

variable {D I B k R : Type*} [MeasurableSpace D] {μ : Measure D} [IsProbabilityMeasure μ]
    [AddGroup B] {O : AddSubgroup B} {f : D → B} {θ : B → ℂ}
    [Field k] [Fintype k] [CommRing R] {π : R →+* k} {ϖ : R}
    {J : Finset I} {T : I → Set D} {C p : ℝ} {m : ℕ}
    {ψ : AddChar k ℂ} {Ψ : AddChar R ℂ}

/-- The shift is only needed above a higher pole. The quotient ring R is
intended to be the ring of integers modulo the m-th power of the prime. -/
def ShellPoint (μ : Measure D) (f : D → B) (θ : B → ℂ) (O : AddSubgroup B)
    (m : ℕ) (π : R →+* k) (ϖ : R) (ψ : AddChar k ℂ) (Ψ : AddChar R ℂ) (U : Set D) : Prop :=
  ∃ (r : D → kˣ) (a : k), a ≠ 0 ∧
    (∀ t, MeasurableSet {x ∈ U | r x = t}) ∧
    (∀ t, μ.real {x ∈ U | r x = t} = μ.real U / Fintype.card kˣ) ∧
    (∀ u, ∃ b, ∀ x, f x - u ∈ O → x ∈ U → a * (((r x)⁻¹ : kˣ) : k) ^ m = b) ∧
    (m = 1 → ∀ x ∈ U, θ (f x) = ψ (a * (r x : k)⁻¹)) ∧
    (1 < m → ∃ (w : D → Rˣ) (f₀ : D → R),
      (∀ x ∈ U, π (w x : R) = (r x : k)) ∧ (∀ x ∈ U, π (f₀ x) = a) ∧
      (∀ x ∈ U, θ (f x) = Ψ (f₀ x * (↑(w x)⁻¹ : R) ^ m)) ∧
      ∀ b : kˣ, ∃ s : D → D,
        MeasurePreserving s (μ.restrict {x ∈ U | r x = b}) (μ.restrict {x ∈ U | r x = b}) ∧
        ∀ x ∈ U, r x = b → s x ∈ U ∧ (w (s x) : R) = (w x : R) + ϖ ^ (m - 1) ∧
          f₀ (s x) = f₀ x)

omit [IsProbabilityMeasure μ] in
theorem shell_point_bound {U : Set D}
    (hp : 2 ≤ p) (hk : (Fintype.card k : ℝ) = p) (hm : 0 < m) (hmk : (m : k) ≠ 0)
    (hϖ : ϖ ^ m = 0) (hψ : ψ ≠ 0) (hker : ∀ u, ψ u = 1 → u = 0)
    (hΨ : ∀ y, Ψ (ϖ ^ (m - 1) * y) = ψ (π y))
    (hi : Integrable (fun x => θ (f x)) μ)
    (h : ShellPoint μ f θ O m π ϖ ψ Ψ U) :
    ‖∫ x in U, θ (f x) ∂μ‖ ≤ 1/(p-1) * μ.real U := by
  classical
  obtain ⟨r,a,ha,hmeas,hr,_,hfirst,hhigher⟩ := h
  rcases (show 1 ≤ m from hm).eq_or_lt with he | ht
  · rw [norm_integral_shell_simple hmeas hr hi.integrableOn hψ ha (hfirst he.symm),hk]
  · obtain ⟨w,f₀,hw,hf,hF,hs⟩ := hhigher ht
    have he := shell_phase_shifts π ht hϖ hΨ hker hmk ha hw hf hF hs
    rw [integral_shell_higher hmeas hi.integrableOn he,norm_zero]
    exact mul_nonneg (div_nonneg zero_le_one (by linarith)) measureReal_nonneg

theorem shell_two_estimates
    (hp : 2 ≤ p) (hk : (Fintype.card k : ℝ) = p) (hlarge : 2 * (C + 2) ≤ p)
    (hm : 0 < m) (hmk : (m : k) ≠ 0)
    (hϖ : ϖ ^ m = 0) (hψ : ψ ≠ 0) (hker : ∀ u, ψ u = 1 → u = 0)
    (hΨ : ∀ y, Ψ (ϖ ^ (m - 1) * y) = ψ (π y))
    (hd : Set.PairwiseDisjoint (↑J) T) (hT : ∀ i ∈ J, MeasurableSet (T i))
    (hb : μ.real (⋃ i ∈ J, T i)ᶜ ≤ C / p)
    (hi : Integrable (fun x => θ (f x)) μ) (h1 : ∀ x, ‖θ (f x)‖ ≤ 1)
    (h : ∀ i ∈ J, ShellPoint μ f θ O m π ϖ ψ Ψ (T i)) :
    (∀ u, μ.real {x | f x - u ∈ O} ≤ (C + 2*m)/p) ∧
    ‖∫ x, θ (f x) ∂μ‖ ≤ 1/2 := by
  classical
  refine ⟨shell_coset_estimate hp hk hm hd hT hb ?_,shell_phase_estimate hp hlarge hd hT hb hi h1
    (fun i hi' => shell_point_bound hp hk hm hmk hϖ hψ hker hΨ hi (h i hi'))⟩
  intro i hi'
  obtain ⟨r,a,ha,_,hr,hc,_⟩ := h i hi'
  exact ⟨r,a,ha,fun t => (hr t).le,hc⟩

end Manin
