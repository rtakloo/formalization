import Manin.NilShiftBounds
import Manin.NilCounting
import Manin.GroupUpper
import Manin.VagueSlice

/-! End of §6. Angular counting for each fixed translate. -/

namespace Manin
open MeasureTheory Filter Set

variable {G A E I : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G] [TopologicalSpace A]
    [MeasurableSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace (E →L[ℝ] ℝ)] [Fintype I]
    {Γ : Subgroup G} {D : CountingData Γ A (E →L[ℝ] ℝ)}
    {a : E} {u : G → (E →L[ℝ] ℝ)} {ξ : G → A}
    {dt : Measure (E →L[ℝ] ℝ)} {C : Set E} {d : I → E}
    (H : GroupHeight D (ContinuousLinearMap.apply ℝ ℝ a) u ξ)
    (e : (E →L[ℝ] ℝ) ≃L[ℝ] (I → ℝ))
    (he : ∀ t i, e t i = t (d i)) (hd : ∀ i, d i ∈ C ∧ d i ≠ 0)
    (hβ : D.beta = 1)
    (hw : ∀ (φ : A → ℂ) (ψ : (E →L[ℝ] ℝ) → ℂ),
      Continuous φ → Continuous ψ → HasCompactSupport ψ →
      TendstoUniformly (fun t g => ∑' γ : Γ, groupWeight (ContinuousLinearMap.apply ℝ ℝ a)
        u ξ φ ψ t ((γ : G) * g))
        (fun _ => (∫ z, φ z ∂D.omega) * ∫ w, ψ w ∂dt) (@atTop _ (Preorder.lift e)))

variable [BorelSpace (E →L[ℝ] ℝ)] [FiniteDimensional ℝ E] [CompactSpace A]
    [T2Space A] [OpensMeasurableSpace A] [dt.IsAddHaarMeasure]

include H he hd hβ hw

theorem nil_angular_fixed [D.omega.IsOpenPosMeasure]
    (b : (E →L[ℝ] ℝ) ≃L[ℝ] ((Fin (D.b-1) → ℝ) × ℝ)) (hb : ∀ t, (b t).2 = t a)
    (hσ : D.sigma = quotientSlice dt b C) (ha : a ∈ interior C)
    {S : Finset E}
    (hgen : C ⊆ closure {y | ∃ c : E → ℝ, (∀ g ∈ S, 0 ≤ c g) ∧ y = ∑ g ∈ S, c g • g})
    (hp : ∃ p : E →L[ℝ] ℝ, p ≠ 0 ∧ ∀ g ∈ S, 0 < p g)
    (hlow : ∀ g ∈ S, ∃ L : ℝ, ∀ x, L ≤ D.multiheight x g)
    (hbox : ∀ r : ℝ, BoxMass D (fun t => Metric.closedBall t r)) (k : G) :
    Formula5 (nilShift D (ContinuousLinearMap.apply ℝ ℝ a) u ξ H k) ∧
    VagueProducts (nilShift D (ContinuousLinearMap.apply ℝ ℝ a) u ξ H k) ∧
    CompactControl (nilShift D (ContinuousLinearMap.apply ℝ ℝ a) u ξ H k) := by
  let κ := ContinuousLinearMap.apply ℝ ℝ a
  let T := nilShift D κ u ξ H k
  have Hk := groupHeight_nilShift H k
  have hlow' := lower_nilShift H hlow k
  have hs := translatedConeSupport_of_generator_bounds hgen
    (hp.imp fun _ h => h.2) hlow'
  letI : T.omega.IsOpenPosMeasure := show D.omega.IsOpenPosMeasure from inferInstance
  have hbox' := boxMass_nilShift H hbox k
  have hw' : ∀ (φ : A → ℂ) (ψ : (E →L[ℝ] ℝ) → ℂ),
      Continuous φ → Continuous ψ → HasCompactSupport ψ →
      TendstoUniformly (fun t g => ∑' γ : Γ, groupWeight κ
        (fun x => u (x*k)) (fun x => ξ (x*k)) φ ψ t ((γ : G) * g))
        (fun _ => (∫ z, φ z ∂T.omega) * ∫ w, ψ w ∂dt) (@atTop _ (Preorder.lift e)) := by
    intro φ ψ hφ hψ hψk
    simpa only [Function.comp_apply, groupWeight, mul_assoc, T, κ, nilShift_omega] using
      (hw φ ψ hφ hψ hψk).comp (fun g => g * k)
  have hk := nil_counting_of_uniform Hk e he hd hβ hw' b hb hσ ha hgen hp hlow' hbox'
  have ht := (nil_deep_translated Hk e he hd hβ hw').2
  obtain ⟨ν,hν,hdt⟩ := exists_transverse_haar dt b
  rw [quotientSlice_eq dt b C hdt] at hσ
  have hslice : SliceSupport T C a := sliceSupport_of_map b hb hσ
  refine ⟨hk.1, ?_, compactControl_of_translatedCone ha hs Hk.pairing hslice⟩
  have hd' : Module.finrank ℝ (Fin (D.b-1) → ℝ) = D.b - 1 := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hx : ∀ x, (b (T.multiheight x)).2 = Real.log (T.height x) :=
    fun x => (hb _).trans (Hk.pairing x)
  exact vagueProducts_of_translated b hd' hx hdt hσ hs hbox' (translatedAt_of_compact ht)

end Manin
