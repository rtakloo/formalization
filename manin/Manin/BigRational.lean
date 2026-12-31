import Manin.BigUnfold
import Manin.BigRemove
import Manin.SmallBumps

/-! Proposition 11.2. The periodized tests are on the local model of
the entire fiber, with the translated height already pulled back. -/

namespace Manin
open MeasureTheory Filter Topology Set

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [T2Space K] [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K] [MeasurableMul K]
  {Γ : Subgroup K} {H : K → ℝ} {A : K → ℝ → Finset Γ} {W : ℝ → Finset Γ}
  (dg : Measure K) [dg.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts dg] [dg.IsOpenPosMeasure]
  {a L : ℝ} {b : ℕ} {V : ℝ → ℝ}

def BigPeriodLimit (Γ : Subgroup K) (H : K → ℝ) (V : ℝ → ℝ) (F : K → ℝ) (m : ℝ) : Prop :=
  ∀ f : K → ℝ, Continuous f → HasCompactSupport f → (∀ k, 0 ≤ f k) → (∫ k, f k ∂dg) = 1 →
    Tendsto (fun B => (∫ g in {g | H g ≤ B}, periodize Γ f g * F g ∂dg) / V B) atTop (𝓝 m)

theorem big_rational_test (hH : Measurable H)
    (ha : ∀ k B γ, γ ∈ A k B ↔ H ((γ : K) * k) ≤ B)
    (hw : ∀ B γ, γ ∈ W B ↔ H γ ≤ B)
    {F : K → ℝ} (hF : Continuous F) (hb : ∀ x, F x ∈ Icc (0 : ℝ) 1)
    (hL : 0 < L) (hV : Tendsto (fun B => V B / bigScale a b B) atTop (𝓝 L))
    (hd : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in 𝓝 (1 : K), ∀ γ : Γ,
      H ((γ : K) * k) ≤ Real.exp ε * H γ ∧ H γ ≤ Real.exp ε * H ((γ : K) * k))
    (ht : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in 𝓝 (1 : K), ∀ γ : Γ,
      |F ((γ : K) * k) - F γ| ≤ ε)
    {m : ℝ} (hp : BigPeriodLimit dg Γ H V F m)
    (hone : BigPeriodLimit dg Γ H V (fun _ => 1) 1) :
    Tendsto (fun B => (∑ γ ∈ W B, F γ) / V B) atTop (𝓝 m) := by
  refine big_smoothed_limit (W := W) (A := A) (H := fun γ : Γ => H γ)
    (q := fun k γ => H ((γ : K) * k)) (f := fun γ : Γ => F γ)
    (g := fun k γ => F ((γ : K) * k)) hw ha
    (fun γ => hH.comp (measurable_const_mul (γ : K)))
    (fun γ => hF.measurable.comp (measurable_const_mul (γ : K)))
    (fun γ => (hb γ).1) (fun k γ => hb _) hL hV ?_
  intro ε he
  obtain ⟨f,hf,hk,hn,hs,hi,hprob,hu⟩ := exists_group_bump dg
    (U := {k | (∀ γ : Γ, H ((γ : K) * k) ≤ Real.exp ε * H γ ∧ H γ ≤ Real.exp ε * H ((γ : K) * k)) ∧
      ∀ γ : Γ, |F ((γ : K) * k) - F γ| ≤ ε}) ((hd ε he).and (ht ε he))
  have hdist : ∀ k ∈ tsupport f, ∀ γ : Γ, H γ ≤ Real.exp ε * H ((γ : K) * k) :=
    fun k h γ => ((hs h).1 γ).2
  refine ⟨bumpMeasure dg f,hprob,hu.mono (fun _ h => h.1),hu.mono (fun _ h => h.2),?_,?_⟩
  · apply (hp f hf hk hn hi).congr'
    refine Eventually.of_forall fun B => ?_
    exact congrArg (fun r : ℝ => r / V B)
      (big_unfold_ball dg hf hn hk hF hH ha hdist (Real.exp_pos ε).le B).symm
  · apply (hone f hf hk hn hi).congr'
    refine Eventually.of_forall fun B => ?_
    simpa using congrArg (fun r : ℝ => r / V B)
      (big_unfold_ball dg hf hn hk (continuous_const (y := (1 : ℝ))) hH ha hdist
        (Real.exp_pos ε).le B).symm

end Manin
