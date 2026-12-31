import Manin.NilSupport
import Manin.NilUnfold
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Proposition 8.4. A compactly supported periodization on the adelic quotient
can be unfolded against every continuous test, including a conjugate character. -/

namespace Manin

open MeasureTheory Topology

variable {G X : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    {q : G → X} {f : G → ℝ}

theorem exists_torus_periodization [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space X]
    (Γ : Subgroup G) [DiscreteTopology Γ] (hΓ : IsClosed (Γ : Set G))
    (hq : IsQuotientMap q) (hinv : ∀ (γ : Γ) g, q (γ • g) = q g)
    (hfiber : ∀ g g', q g = q g' → ∃ γ : Γ, γ • g = g')
    (hf : Continuous f) (hk : HasCompactSupport f) :
    ∃ P : X → ℂ, Continuous P ∧ HasCompactSupport P ∧
      ∀ g, P (q g) = ∑' γ : Γ, (f (γ • g) : ℂ) := by
  have hkc : HasCompactSupport (fun g => (f g : ℂ)) :=
    hk.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero
  obtain ⟨P, hP, hp⟩ := exists_nil_periodization Γ hΓ hkc
    (Complex.continuous_ofReal.comp hf) hq hfiber
  refine ⟨P, hP, ?_, hp⟩
  refine HasCompactSupport.intro (hk.isCompact.image hq.continuous) ?_
  intro x hx
  obtain ⟨g, rfl⟩ := hq.surjective x
  have hz (γ : Γ) : f (γ • g) = 0 := by
    by_contra hn
    exact hx ⟨γ • g, subset_tsupport f (show γ • g ∈ Function.support f from hn), hinv γ g⟩
  rw [hp]
  simp only [hz, Complex.ofReal_zero, tsum_zero]

variable [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableSpace X] [BorelSpace X]
    {dg : Measure G} [IsFiniteMeasureOnCompacts dg] {s : Set G} {π : Measure X}

theorem torus_periodization_integral {Γ : Subgroup G} [Countable Γ] [MeasurableSMul Γ G]
    [SMulInvariantMeasure Γ G dg] (hs : IsFundamentalDomain Γ s dg)
    (hq : Continuous q) (hinv : ∀ (γ : Γ) g, q (γ • g) = q g)
    (hπ : π = (dg.restrict s).map q) (hf : Continuous f) (hk : HasCompactSupport f)
    {P : X → ℂ} (hP : Continuous P) (hp : ∀ g, P (q g) = ∑' γ : Γ, (f (γ • g) : ℂ))
    {χ : X → ℂ} (hχ : Continuous χ) :
    (∫ x, P x * χ x ∂π) = ∫ g, (f g : ℂ) * χ (q g) ∂dg := by
  have hkc : HasCompactSupport (fun g => (f g : ℂ)) :=
    hk.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero
  have hi : Integrable (fun g => (f g : ℂ) * χ (q g)) dg :=
    ((Complex.continuous_ofReal.comp hf).mul (hχ.comp hq)).integrable_of_hasCompactSupport
      (hkc.mul_right (f' := fun g => χ (q g)))
  have hm : AEStronglyMeasurable (fun x => P x * χ x) π :=
    (hP.mul hχ).aestronglyMeasurable
  have he (g : G) : P (q g) * χ (q g) =
      ∑' γ : Γ, (f (γ • g) : ℂ) * χ (q (γ • g)) := by
    simp only [hinv, hp, tsum_mul_right]
  exact (nil_periodization_integral hs hq.measurable hπ hi hm he).2.symm

theorem exists_torus_unfold [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space X]
    (Γ : Subgroup G) [DiscreteTopology Γ] [Countable Γ] [MeasurableSMul Γ G]
    [SMulInvariantMeasure Γ G dg] (hΓ : IsClosed (Γ : Set G))
    (hq : IsQuotientMap q) (hinv : ∀ (γ : Γ) g, q (γ • g) = q g)
    (hfiber : ∀ g g', q g = q g' → ∃ γ : Γ, γ • g = g')
    (hs : IsFundamentalDomain Γ s dg) (hπ : π = (dg.restrict s).map q)
    (hf : Continuous f) (hk : HasCompactSupport f) :
    ∃ P : X → ℂ, Continuous P ∧ HasCompactSupport P ∧
      (∀ g, P (q g) = ∑' γ : Γ, (f (γ • g) : ℂ)) ∧
      ∀ χ : X → ℂ, Continuous χ →
        (∫ x, P x * χ x ∂π) = ∫ g, (f g : ℂ) * χ (q g) ∂dg := by
  obtain ⟨P, hP, hPk, hp⟩ := exists_torus_periodization Γ hΓ hq hinv hfiber hf hk
  exact ⟨P, hP, hPk, hp, fun _ hχ =>
    torus_periodization_integral hs hq.continuous hinv hπ hf hk hP hp hχ⟩

end Manin
