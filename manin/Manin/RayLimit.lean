import Manin.RayTest
import Manin.Variation

/-! The integrand in the transverse average has a fixed compact support
bound. For each ray we may replace the rescaled height test by its value
at the direction, with an error tending to zero. -/

namespace Manin

open Filter MeasureTheory Set Topology

variable {P A V W : Type*}

/-- A uniform absolute mass bound suffices even for complex summands.
The approximation must hold wherever the weight is nonzero. -/
theorem tendsto_weighted_sum {s : ℝ → Finset P} {w f : ℝ → P → ℂ} {c l : ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ B, ∑ x ∈ s B, ‖w B x‖ ≤ M)
    (hf : ∀ ε : ℝ, 0 < ε → ∀ᶠ B in atTop, ∀ x, w B x ≠ 0 → ‖f B x - c‖ < ε)
    (hw : Tendsto (fun B => ∑ x ∈ s B, w B x) atTop (𝓝 l)) :
    Tendsto (fun B => ∑ x ∈ s B, f B x * w B x) atTop (𝓝 (l * c)) := by
  have hd : Tendsto (fun B => ∑ x ∈ s B, (f B x - c) * w B x) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hp : 0 < M + 1 := by linarith
    have he := div_pos hε hp
    filter_upwards [hf _ he] with B hB
    rw [dist_zero_right]
    calc
      _ ≤ ∑ x ∈ s B, ‖(f B x - c) * w B x‖ := norm_sum_le _ _
      _ ≤ ∑ x ∈ s B, ε / (M + 1) * ‖w B x‖ := by
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : w B x = 0
        · simp [hx]
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hB x hx).le (norm_nonneg _)
      _ < ε := by
        rw [← Finset.mul_sum]
        exact (mul_lt_mul_of_pos_left ((hb B).trans_lt (by linarith : M < M + 1)) he).trans_eq
          (div_mul_cancel₀ _ hp.ne')
  have ht := hd.add (hw.const_mul c)
  rw [zero_add, mul_comm c l] at ht
  refine ht.congr' (Eventually.of_forall fun B => ?_)
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sub_add_cancel]

variable [MeasurableSpace A] [MeasurableSpace V] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {D : CountingData P A V} (e : V ≃L[ℝ] W × ℝ)
    {φ : A → ℂ} {ψ : V → ℂ} {q : ℝ → ℝ} {ρ : W → ℝ} {R M : ℝ}

/-- A compact set supports all the integrands for B ≥ 2. -/
theorem transverseSum_compact (D : CountingData P A V) (φ : A → ℂ) (q : ℝ → ℝ) (R : ℝ)
    (hc : HasCompactSupport ψ) (hr : HasCompactSupport ρ) :
    ∃ K : Set W, IsCompact K ∧ ∀ᶠ B : ℝ in atTop,
      ∀ v ∉ K, transverseSum D e φ ψ q ρ R B v = 0 := by
  obtain ⟨K, hK, _, h⟩ := exists_bump_compact e hc hr
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with B hB v hv
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hp : ψ ((Real.log B)⁻¹ • D.multiheight x) = 0
  · simp [hp]
  have hz := not_ne_iff.mp (fun hρ => hv (h B hB (D.multiheight x) v hp hρ))
  simp [hz]

theorem transverseSum_bound (he : ∀ x, (e (D.multiheight x)).2 = Real.log (D.height x))
    (hc : HasCompactSupport ψ) (hψ : Continuous ψ)
    (hb : ∀ (t : V) (s : Finset P), ∑ x ∈ s, ‖translatedWeight D φ (rayTest e q ρ) t x‖ ≤ M)
    (R : ℝ) : ∃ N : ℝ, ∀ (B : ℝ) (v : W), ‖transverseSum D e φ ψ q ρ R B v‖ ≤ N := by
  obtain ⟨U,hU⟩ := (show IsCompact (tsupport ψ) from hc).exists_bound_of_continuousOn
    hψ.continuousOn
  refine ⟨|U| * M, fun B v => ?_⟩
  rw [transverseSum_eq_sum e he]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left (hb (Real.log B • e.symm (v,1)) (D.window (B * Real.exp R)))
      (abs_nonneg U)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  by_cases hx : ψ ((Real.log B)⁻¹ • D.multiheight x) = 0
  · rw [hx, norm_zero]; exact abs_nonneg _
  exact (hU _ (subset_closure hx)).trans (le_abs_self U)

/-- Convergence on a ray in the interior of the effective dual cone. -/
theorem tendsto_transverseSum [TopologicalSpace A] [BorelSpace V] [MeasurableSpace W]
    [BorelSpace W] [FiniteDimensional ℝ W] {dt : Measure V} {ν : Measure W} [ν.IsAddHaarMeasure]
    (he : ∀ x, (e (D.multiheight x)).2 = Real.log (D.height x))
    (hdt : dt.map e = ν.prod volume)
    (hφ : Continuous φ) (hψ : Continuous ψ) (hq : Continuous q) (hqc : HasCompactSupport q)
    (hr : Continuous ρ) (hrc : HasCompactSupport ρ) (hn : (∫ w, ρ w ∂ν) = 1)
    (hR : ∀ z, R < z → q z = 0) (hM : 0 ≤ M)
    (hb : ∀ (t : V) (s : Finset P), ∑ x ∈ s, ‖translatedWeight D φ (rayTest e q ρ) t x‖ ≤ M)
    (v : W) (ht : TranslatedAt D dt (e.symm (v,1))) :
    Tendsto (fun B => transverseSum D e φ ψ q ρ R B v) atTop
      (𝓝 (((∫ z, q z : ℝ) : ℂ) * ((D.beta : ℂ) * (∫ a, φ a ∂D.omega)) * ψ (e.symm (v,1)))) := by
  have hl := ht φ _ hφ (continuous_rayTest e hq hr) (compact_rayTest e hqc hrc)
  rw [integral_rayTest e hdt hq hr hn, mul_comm _ ((∫ z, q z : ℝ) : ℂ)] at hl
  simp only [transverseSum_eq_sum e he]
  refine tendsto_weighted_sum hM (fun B => hb _ _) ?_ ?_
  · intro ε hε
    filter_upwards [eventually_close_on_bump e hψ hrc hqc v hε] with B hB x hx
    rw [translatedWeight_rayTest e he] at hx
    apply hB
    · intro hz; simp [hz] at hx
    · rw [he]; intro hz; simp [hz] at hx
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with B hB
  exact tsum_rayTest_eq_sum e he φ ρ hR hB v

end Manin
