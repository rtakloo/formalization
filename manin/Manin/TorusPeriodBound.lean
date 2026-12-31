import Manin.Period
import Manin.TorusAbsolute
import Manin.TorusPeriod

/-! Proposition 8.4. Apply the uniform absolute bound to a compactly
supported periodization on the quotient in split coordinates. -/

namespace Manin

open MeasureTheory Topology

variable {K H L W V Y : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [LocallyCompactSpace K] [TopologicalSpace H] [CompactSpace H] [T2Space H]
    [MeasurableSpace H] [MeasurableSpace L] [NormedAddCommGroup L]
    [NormedSpace ℝ L] [BorelSpace L] [LocallyCompactSpace L]
    [OpensMeasurableSpace (H × L)] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W]
    [MeasurableSpace Y] {ν : Measure Y} {u : Y → W} {a : Y → H}
    {τ : Y → K} {q : K → H × L} {f : K → ℝ}
    {φ : Y → ℂ} {B : ℝ} {ψ : V → ℂ}

theorem torus_period_bound (D : W ≃L[ℝ] V × L) (Γ : Subgroup K) [DiscreteTopology Γ]
    (hΓ : IsClosed (Γ : Set K)) (hq : IsQuotientMap q)
    (hinv : ∀ (γ : Γ) k, q (γ • k) = q k)
    (hfiber : ∀ k k', q k = q k' → ∃ γ : Γ, γ • k = k')
    (hrel : ∀ y, q (τ y) = (a y, (D (u y)).2))
    (hb : VolumeBoxBound ν u) (hu : Measurable u) (ha : Measurable a)
    (hf : Continuous f) (hfk : HasCompactSupport f)
    (hφ : Measurable φ) (hB : ∀ y, ‖φ y‖ ≤ B)
    (hψ : Continuous ψ) (hk : HasCompactSupport ψ) :
    ∃ M : ℝ, ∀ t : V,
      Integrable (fun y => periodize Γ f (τ y) • (φ y * ψ ((D (u y)).1 - t))) ν ∧
      (∫ y, ‖periodize Γ f (τ y) • (φ y * ψ ((D (u y)).1 - t))‖ ∂ν) ≤ M := by
  obtain ⟨P, hP, hPk, hp⟩ := exists_torus_periodization Γ hΓ hq hinv hfiber hf hfk
  have he (y : Y) : P (a y, (D (u y)).2) = (periodize Γ f (τ y) : ℂ) := by
    rw [← hrel, hp]
    exact (Complex.ofReal_tsum (fun γ : Γ => f ((γ : K) * τ y))).symm
  simpa only [he, Complex.real_smul] using torus_absolute D hb hu ha hφ hB hψ hk hP hPk

end Manin
