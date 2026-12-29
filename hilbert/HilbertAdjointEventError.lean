import HilbertAdjointWeightCutoff
import QuadraticTwists.Hilbert

/-! §29, lines 6786–6808. Take the maximum over all events before
the weight limsup. The analytic mean absolute error estimate is open. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Filter Topology
open scoped Classical
attribute [local instance] localMeas localBorel localProper
variable {F : Type} [Field F] [NumberField F] {ι : Type*}
local notation "P" => FinitePlace F

def adjointEventError (s : Finset ι) (a : ℝ) (m : ι → ℝ) :=
  s.powerset.sup' s.powerset_nonempty (fun t => |a * t.card - ∑ i ∈ t, m i|)

theorem adjoint_event_le (s t : Finset ι) (a : ℝ) (m : ι → ℝ) (ht : t ⊆ s) :
    |a * t.card - ∑ i ∈ t, m i| ≤ adjointEventError s a m :=
  le_sup' (fun t : Finset ι => |a * t.card - ∑ i ∈ t, m i|) (mem_powerset.mpr ht)

def adjointCorrection (S : Finset P) (R : ℝ) (x : P → ℝ) :=
  ∏ w ∈ adjointCutoff S R \ S, adjointWeight (adjointQ w) (x w)

set_option maxHeartbeats 600000 in
theorem adjoint_event_error (s : Finset ι) (S : Finset P) (R : ℝ)
    (g : ∀ i ∈ s, ∀ w ∈ adjointCutoff S R \ S, AdjointGoodData w)
    (x A : ι → P → ℝ) (hx : ∀ i hi w hw, x i w = 2 * ((g i hi w hw).α : ℂ).re)
    (hA : ∀ i hi w hw, let r := (↑(adjointQ w) : ℂ)⁻¹
                       let a := ((g i hi w hw).α : ℂ)
                       (A i w : ℂ) = ((1-a^2*r)*(1-r)*(1-(a⁻¹)^2*r))⁻¹)
    (b : ι → Finset P → ℝ) (D a : ℝ) (W : ι → ℝ) (hD : D ≠ 0)
    (hd : ∀ i ∈ s, 0 ≤ adjointMass (b i) D S)
    (hw : ∀ i ∈ s, adjointMass (b i) D S * W i = a)
    (hn : ∀ i (hi : i ∈ s), ∀ T, S ⊆ T → T ⊆ adjointCutoff S R →
      ∀ w (h : w ∈ adjointCutoff S R \ S), w ∉ T →
      ∃ (C : ℝ) (τ : fieldAt w → ℂ) (d : ℕ) (L : TracePlace w τ d) (σ : L.D.Ω),
      (1 = C * b i T * (∫ y, ‖adjointNewvector w (g i hi w h).T (g i hi w h).u y‖^2
        ∂(g i hi w h).ν)) ∧
      (1 = C * b i (insert w T) * (∫ y, ‖whittakerAt w L σ (L.h σ) y‖^2 ∂L.P.ν))) :
    adjointEventError s a (fun i => adjointMass (b i) D (adjointCutoff S R)) ≤
      ∑ i ∈ s, adjointMass (b i) D S * |W i - adjointCorrection S R (x i)| := by
  apply Finset.sup'_le
  intro t ht
  have hts := mem_powerset.mp ht
  have e (i) (hi : i ∈ t) : adjointMass (b i) D (adjointCutoff S R) =
      adjointMass (b i) D S * adjointCorrection S R (x i) :=
    (adjoint_weight_cutoff S (adjointCutoff S R) subset_union_left (g i (hts hi))
      (x i) (A i) (hx i (hts hi)) (hA i (hts hi)) (b i) D hD (hn i (hts hi))).1
  rw [sum_congr rfl e]
  exact subset_error s t _ W _ hts hd hw

/-- An eventual estimate at each fixed R suffices. Its starting row
may depend on R. The weight index k follows any admissible sequence. -/
theorem adjoint_event_iterated (s : ℕ → Finset ι) (a : ℕ → ℝ)
    (m : ℝ → ℕ → ι → ℝ) (E : ℝ → ℕ → ℝ)
    (h : ∀ R ≥ (2:ℝ), ∀ᶠ k in atTop, adjointEventError (s k) (a k) (m R k) ≤ E R k)
    (hb : ∀ R ≥ (2:ℝ), IsBoundedUnder (· ≤ ·) atTop (E R))
    (he : Tendsto (fun R => limsup (E R) atTop) atTop (𝓝 0)) :
    Tendsto (fun R => limsup (fun k => adjointEventError (s k) (a k) (m R k)) atTop)
      atTop (𝓝 0) := by
  have hn (R k) : 0 ≤ adjointEventError (s k) (a k) (m R k) := by
    simpa using adjoint_event_le (s k) ∅ (a k) (m R k) (empty_subset _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_ ?_
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with R hR
    refine le_limsup_of_le ((hb R hR).mono_le (h R hR)) ?_
    intro c hc
    obtain ⟨k,hk⟩ := hc.exists
    exact (hn R k).trans hk
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with R hR
    exact limsup_le_limsup (h R hR)
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall (hn R))).isCoboundedUnder_le (hb R hR)

end QuadraticTwists.Hilbert.Hecke
