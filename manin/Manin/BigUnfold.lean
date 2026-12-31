import Manin.Unfold
import Manin.Period
import Manin.BumpMeasure

/-! Proposition 11.2. Unfold a sharp measurable height ball by placing
its indicator on both sides of the finite-window identity of Section 4. -/

namespace Manin

open MeasureTheory Set Filter

variable {K E : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] [MeasurableMul K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Γ : Subgroup K} {F : K → E} {f : K → ℝ}

theorem big_unfold_indicator (dg : Measure K) [dg.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts dg] (hf : Continuous f) (hk : HasCompactSupport f)
    (hF : Continuous F) {D : Set K} (hd : MeasurableSet D) {s : Finset Γ}
    (hs : ∀ k ∈ tsupport f, ∀ γ : Γ, (γ : K) * k ∈ D → γ ∈ s) :
    (∫ k, f k • (∑' γ : Γ, D.indicator F ((γ : K) * k)) ∂dg) =
      ∫ g in D, periodize Γ f g • F g ∂dg := by
  rw [← integral_indicator hd]
  let p := fun (γ : Γ) (k : K) => f k • D.indicator F ((γ : K) * k)
  let q := fun (γ : Γ) (g : K) => f ((γ : K)⁻¹ * g) • D.indicator F g
  have hp (γ : Γ) : Integrable (p γ) dg := by
    have hc : Continuous (fun k => f k • F ((γ : K) * k)) :=
      hf.smul (hF.comp (continuous_const.mul continuous_id))
    have hi := hc.integrable_of_hasCompactSupport (μ := dg)
      (hk.smul_right (f' := fun k => F ((γ : K) * k)))
    convert hi.indicator (hd.preimage (measurable_const_mul (γ : K))) using 1
    funext k
    by_cases ht : (γ : K) * k ∈ D <;> simp [p,ht]
  have hq (γ : Γ) : Integrable (q γ) dg := by
    have hc : Continuous (fun g => f ((γ : K)⁻¹ * g) • F g) :=
      (hf.comp (continuous_const.mul continuous_id)).smul hF
    have hck : HasCompactSupport (fun g => f ((γ : K)⁻¹ * g)) :=
      hk.comp_homeomorph (Homeomorph.mulLeft (γ : K)⁻¹)
    have hi := hc.integrable_of_hasCompactSupport (μ := dg) (hck.smul_right (f' := F))
    convert hi.indicator hd using 1
    funext g
    by_cases ht : g ∈ D <;> simp [q,ht]
  have he (γ : Γ) : (∫ k, p γ k ∂dg) = ∫ g, q γ g ∂dg := by
    rw [← integral_mul_left_eq_self (μ := dg) (q γ) (γ : K)]
    simp [p, q]
  have hleft : (fun k => f k • (∑' γ : Γ, D.indicator F ((γ : K) * k))) = fun k => ∑ γ ∈ s, p γ k := by
    funext k
    by_cases hn : f k = 0
    · simp [p, hn]
    have hz : ∀ γ : Γ, γ ∉ s → D.indicator F ((γ : K) * k) = 0 :=
      fun γ hγ => indicator_of_not_mem (fun h => hγ (hs k (subset_closure hn) γ h)) _
    rw [tsum_eq_sum hz, Finset.smul_sum]
  have hright : D.indicator (fun g => periodize Γ f g • F g) = fun g => ∑ γ ∈ s, q γ g := by
    funext g
    by_cases hn : g ∈ D
    · have hz : ∀ γ : Γ, γ ∉ s → f ((γ : K)⁻¹ * g) = 0 := by
        intro γ hγ
        refine not_ne_iff.mp fun h => hγ (hs _ (subset_closure h) γ ?_)
        simpa only [mul_inv_cancel_left] using hn
      rw [indicator_of_mem hn,← periodize_inv_tsum,tsum_eq_sum hz,Finset.sum_smul]
      simp only [q,indicator_of_mem hn]
    · simp [q,hn]
  rw [hleft,hright,integral_finset_sum _ (fun γ _ => hp γ),integral_finset_sum _ (fun γ _ => hq γ)]
  exact Finset.sum_congr rfl fun γ _ => he γ

theorem big_unfold_ball (dg : Measure K) [dg.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts dg] (hf : Continuous f) (hfn : ∀ k, 0 ≤ f k)
    (hk : HasCompactSupport f) (hF : Continuous F) {H : K → ℝ} (hH : Measurable H)
    {A : K → ℝ → Finset Γ} (ha : ∀ k B γ, γ ∈ A k B ↔ H ((γ : K) * k) ≤ B)
    {L : ℝ} (hd : ∀ k ∈ tsupport f, ∀ γ : Γ, H γ ≤ L * H ((γ : K) * k))
    (hl : 0 ≤ L) (B : ℝ) :
    (∫ k, (∑ γ ∈ A k B, F ((γ : K) * k)) ∂bumpMeasure dg f) =
      ∫ g in {g | H g ≤ B}, periodize Γ f g • F g ∂dg := by
  let D := {g | H g ≤ B}
  have hs : ∀ k ∈ tsupport f, ∀ γ : Γ, (γ : K) * k ∈ D → γ ∈ A 1 (L * B) := by
    intro k hk γ hγ
    rw [ha,mul_one]
    exact (hd k hk γ).trans (mul_le_mul_of_nonneg_left hγ hl)
  have he (k : K) : (∑' γ : Γ, D.indicator F ((γ : K) * k)) =
      ∑ γ ∈ A k B, F ((γ : K) * k) := by
    rw [tsum_eq_sum (s := A k B) (fun γ hn => indicator_of_not_mem
      (show (γ : K) * k ∉ D from fun h => hn ((ha k B γ).mpr h)) F)]
    exact Finset.sum_congr rfl fun γ h => indicator_of_mem
      (show (γ : K) * k ∈ D from (ha k B γ).mp h) F
  rw [integral_bumpMeasure hf hfn,← big_unfold_indicator dg hf hk hF
    (measurableSet_le hH measurable_const) hs]
  exact integral_congr_ae (Eventually.of_forall fun k => congrArg (fun z : E => f k • z) (he k).symm)

end Manin
