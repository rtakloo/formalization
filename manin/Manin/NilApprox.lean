import Manin.NilBoundary
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! End of §6. A continuous majorant for the error lets us pass uniform
limits to bounded tests continuous away from a closed null set. -/

namespace Manin
open Filter MeasureTheory Topology Set

variable {A I J : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    [T2Space A] [CompactSpace A] {ω : Measure A} [IsFiniteMeasure ω] [ω.OuterRegular]
    {Z : Set A} {f : A → ℂ} {p : Filter I}
    {F G : (A → ℂ) → I → J → ℂ} {a b : ℂ}

theorem nil_uniform_of_majorants (hZ : IsClosed Z) (hz : ω Z = 0)
    (hf : ContinuousOn f Zᶜ) (hb : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C)
    (hF : ∀ g, Continuous g →
      TendstoUniformly (F g) (fun _ => a * ∫ x, g x ∂ω) p)
    (hG : ∀ c, Continuous c →
      TendstoUniformly (G c) (fun _ => b * ∫ x, c x ∂ω) p)
    (hd : ∀ g c : A → ℂ, (∀ x, ‖f x - g x‖ ≤ (c x).re) → (∀ x, (c x).im = 0) →
      ∀ᶠ i in p, ∀ j, ‖F f i j - F g i j‖ ≤ ‖G c i j‖) :
    TendstoUniformly (F f) (fun _ => a * ∫ x, f x ∂ω) p := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hε' : 0 < ε / 4 := by positivity
  have hpos : 0 < ‖a‖ + ‖b‖ + 1 := by positivity
  obtain ⟨g,c,hg,hc,he,him,hi⟩ := nil_boundary_approx hZ hz hf hb _ (div_pos hε' hpos)
  have hif := integrable_nil_boundary hZ hz hf hb
  have hig := hg.integrable_of_hasCompactSupport (μ := ω) (HasCompactSupport.of_compactSpace _)
  have hic := hc.integrable_of_hasCompactSupport (μ := ω) (HasCompactSupport.of_compactSpace _)
  have hint : ‖(∫ x, f x ∂ω) - ∫ x, g x ∂ω‖ ≤ ‖∫ x, c x ∂ω‖ := by
    rw [← integral_sub hif hig]
    refine (norm_integral_le_of_norm_le hic.re (Eventually.of_forall he)).trans ?_
    rw [integral_re hic]
    exact Complex.re_le_norm _
  have hsmall : (‖a‖ + ‖b‖ + 1) * ‖∫ x, c x ∂ω‖ < ε / 4 :=
    (mul_comm _ _).trans_lt ((lt_div_iff₀ hpos).mp hi)
  filter_upwards [Metric.tendstoUniformly_iff.mp (hF g hg) _ hε',
    Metric.tendstoUniformly_iff.mp (hG c hc) _ hε', hd g c he him] with i hiF hiG hdiff j
  have hh := hiG j
  rw [dist_comm, dist_eq_norm] at hh
  have h' := (sub_le_iff_le_add.mp (norm_sub_norm_le (G c i j) (b * ∫ x, c x ∂ω))).trans
    (add_le_add hh.le le_rfl)
  rw [norm_mul] at h'
  refine (dist_triangle _ (a * ∫ x, g x ∂ω) _).trans_lt ?_
  refine lt_of_le_of_lt (add_le_add le_rfl (dist_triangle _ (F g i j) _)) ?_
  rw [dist_eq_norm, ← mul_sub, norm_mul, dist_comm (F g i j), dist_eq_norm (F f i j)]
  have h₁ := mul_le_mul_of_nonneg_left hint (norm_nonneg a)
  have h₂ := (hdiff j).trans h'
  linarith only [hiF j, h₁, h₂, hsmall, norm_nonneg (∫ x, c x ∂ω), hε]

end Manin
