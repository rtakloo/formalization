import Manin.NilApprox
import Manin.NilDominate
import Manin.NilSmoothMove

/-! End of §6. Extending the two uniform limits across a closed adelic
null boundary. Both the height measure and the finite sums are controlled. -/

namespace Manin
open MeasureTheory Filter Topology Set

variable {P A V J : Type*} [TopologicalSpace A] [CompactSpace A] [T2Space A]
    [MeasurableSpace A] [BorelSpace A] [TopologicalSpace V] [MeasurableSpace V] [SMul ℝ V]
    {D : CountingData P A V} (T : J → CountingData P A V)
    [D.omega.OuterRegular] {Z : Set A} {f : A → ℂ} {ψ : V → ℂ}
    (hZ : IsClosed Z) (hz : D.omega Z = 0) (hf : ContinuousOn f Zᶜ)
    (hb : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) (hψ : Continuous ψ)
    {W : ℝ → ℂ} {R : ℝ}

omit [TopologicalSpace A] [CompactSpace A] [T2Space A] [BorelSpace A] [TopologicalSpace V] in
theorem nil_smooth_change_cutoff {L : ℝ} (hL : ∀ z > L, W (Real.exp z) = 0)
    (hR : ∀ z > R, W (Real.exp z) = 0) {b : ℂ}
    (ht : TendstoUniformly (fun B k => nilSmooth (T k) f ψ W L B) (fun _ => b) atTop) :
    TendstoUniformly (fun B k => nilSmooth (T k) f ψ W R B) (fun _ => b) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop (0:ℝ), Metric.tendstoUniformly_iff.mp ht ε hε]
    with B hB h k
  have hh := h k
  rw [nil_smooth_enlarge _ _ _ hB (le_max_left L R) hL] at hh
  rw [nil_smooth_enlarge _ _ _ hB (le_max_right L R) hR]
  exact hh

include hZ hz hf hb hψ

theorem nil_angular_null
    (ht : ∀ g χ, Continuous g → Continuous χ →
      TendstoUniformly (fun B k => nilAngular (T k) g χ B)
        (fun _ => testConstant D g χ) atTop) :
    TendstoUniformly (fun B k => nilAngular (T k) f ψ B)
      (fun _ => testConstant D f ψ) atTop := by
  letI := D.omega_finite
  let χ := fun v => (‖ψ v‖ : ℂ)
  have hχ : Continuous χ := Complex.continuous_ofReal.comp hψ.norm
  have h (g : A → ℂ) (v : V → ℂ) : testConstant D g v =
      ((D.beta : ℂ) * ∫ x, v x ∂D.sigma) * ∫ x, g x ∂D.omega := by
    unfold testConstant
    ring
  simp_rw [h] at ht ⊢
  exact nil_uniform_of_majorants hZ hz hf hb
    (F := fun g B k => nilAngular (T k) g ψ B)
    (G := fun c B k => nilAngular (T k) c χ B)
    (fun g hg => ht g ψ hg hψ) (fun c hc => ht c χ hc hχ)
    fun g c he _ => Eventually.of_forall fun B k => nil_angular_dominate (T k) ψ B he

theorem nil_smooth_null
    (hW : ContinuousOn W (Ioi 0)) (hk : HasCompactSupport (fun x : Ioi (0:ℝ) => W x))
    (hR : ∀ z > R, W (Real.exp z) = 0)
    (ht : ∀ g χ, Continuous g → Continuous χ → ∀ U : ℝ → ℂ, ContinuousOn U (Ioi 0) →
      HasCompactSupport (fun r : Ioi (0:ℝ) => U r) →
      ∃ L : ℝ, 0 < L ∧ (∀ z > L, U (Real.exp z) = 0) ∧
        TendstoUniformly (fun B k => nilSmooth (T k) g χ U L B)
          (fun _ => (∫ r in Ioi 0, U r) * testConstant D g χ) atTop) :
    TendstoUniformly (fun B k => nilSmooth (T k) f ψ W R B)
      (fun _ => (∫ r in Ioi 0, W r) * testConstant D f ψ) atTop := by
  letI := D.omega_finite
  let χ := fun v => (‖ψ v‖ : ℂ)
  let U := fun x => (‖W x‖ : ℂ)
  have hχ : Continuous χ := Complex.continuous_ofReal.comp hψ.norm
  have hU : ContinuousOn U (Ioi 0) := Complex.continuous_ofReal.comp_continuousOn hW.norm
  have hUk : HasCompactSupport (fun r : Ioi (0:ℝ) => U r) :=
    hk.norm.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have hUR : ∀ z > R, U (Real.exp z) = 0 := by
    intro z hz
    simp [U,hR z hz]
  have h (g : A → ℂ) (v : V → ℂ) (w : ℝ → ℂ) :
      (∫ x in Ioi 0, w x) * testConstant D g v =
      ((∫ x in Ioi 0, w x) * (D.beta : ℂ) * ∫ x, v x ∂D.sigma) * ∫ x, g x ∂D.omega := by
    unfold testConstant
    ring
  simp_rw [h] at ht ⊢
  refine nil_uniform_of_majorants hZ hz hf hb
    (F := fun g B k => nilSmooth (T k) g ψ W R B)
    (G := fun c B k => nilSmooth (T k) c χ U R B)
    (b := (∫ x in Ioi 0, U x) * (D.beta : ℂ) * ∫ x, χ x ∂D.sigma) ?_ ?_ ?_
  · intro g hg
    obtain ⟨L,_,hL,hl⟩ := ht g ψ hg hψ W hW hk
    exact nil_smooth_change_cutoff T hL hR hl
  · intro c hc
    obtain ⟨L,_,hL,hl⟩ := ht c χ hc hχ U hU hUk
    exact nil_smooth_change_cutoff T hL hUR hl
  · exact fun g c he _ => Eventually.of_forall fun B k => nil_smooth_dominate (T k) ψ W R B he

end Manin
