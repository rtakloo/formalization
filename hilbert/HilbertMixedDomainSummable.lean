import HilbertMixedStageNorm
import HilbertMixedStageValue
import HilbertMixedDomainActual

/-! §25, v1 lines 5669–5738. Remove the local measure comparison by
normalized Haar uniqueness before summing regular adelic integrals.
The identity and Weyl integrals are separate inputs to unfolding. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical ENNReal
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "A" => AdeleRing (𝓞 F) F
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] localMeas localBorel localProper mixedUnitBorel mixedUnitCountable
  mixedIdeleMeas mixedIdeleBorel
variable (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) (ρ : Measure ℝˣ)
variable [∀ w, (ν w).IsHaarMeasure] [ρ.IsHaarMeasure]
variable (μ : Measure (AdeleRing (𝓞 F) F)ˣ) [μ.IsHaarMeasure] [Countable F]
variable (h : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (hm : μ (mixedIdeleStd F) = (∏ _v : InfinitePlace F, ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)))
attribute [local instance] adelicMeas adelicBorel
variable (η : Measure (AdeleRing (𝓞 F) F)) [η.IsAddHaarMeasure]
open Oscillation
attribute [local instance] axisAction addA mixedTorusAction mixedTorusVAdd mixedPlaneAction
local notation "ι" => algebraMap F A
variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))

variable {S : Set (Ideal (𝓞 F))} {K : ℝ} (r : Places S K → ℕ)
variable (n : InfinitePlace F → ℕ)

variable (hρ : ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
  (hη : η (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
  (hE : ∀ w ∉ E, localExponent (differentIdeal ℤ (𝓞 F)) w = 0)
  (hc : ∀ w ∉ E, BallConductor (F:=F) w (τ w) 0)
  (hb : ∀ w ∈ E, BallConductor (F:=F) w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (hn : ∀ j, 3 ≤ n j) (he : ∀ j, Even (n j+1))


include h hm hρ hη hE hc hb hn he

theorem mixed_regular_absolute
    (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    (I : Ideal (𝓞 F)) (hl : 1 ≤ (Ideal.absNorm I:ℝ)) (hu : (Ideal.absNorm I:ℝ) ≤ K)
    (cop : ∀ w : P, w.maximalIdeal.asIdeal ∈ S → ¬ w.maximalIdeal.asIdeal ∣ I) :
    let r := heckeExponents (S:=S) (K:=K) I
    let g := mixedAdeleTest E τ L r n
    (∀ u : Fˣ, Integrable (g (some (u:F))) (μ.prod η) ∧
      (∫ p, ‖g (some (u:F)) p‖ ∂μ.prod η) =
      mixedFiniteMass E (fun w => (ν w).map Units.val) τ L r u * mixedArchMass n u) ∧
    Summable (fun u : Fˣ => ∫ p, ‖g (some (u:F)) p‖ ∂μ.prod η) := by
  intro r g
  have eq (w : P) (hw : w ∈ E) :=
    mixed_field_identification w (ν w) (h w) (L w hw).P.ν (L w hw).H.inv
      (mixed_excluded_mass w (L w hw))
  exact ⟨mixed_adele_norm ν ρ μ h hm η E τ L r n hρ hη hE eq hc hb hn he,
    mixed_adele_absolute_sum ν ρ μ h hm η E τ L n hρ hη hE eq hc hb hn he bad I hl hu cop⟩

theorem mixed_domain_summable {s : Set Aˣ} {t : Set A}
    (hs : IsAddFundamentalDomain (Additive Fˣ) s μ) (ht : IsAddFundamentalDomain F t η)
    (hp : ∀ y, mixedDomainChar τ (ι y) = 1)
    (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    (I : Ideal (𝓞 F)) (hl : 1 ≤ (Ideal.absNorm I:ℝ)) (hu : (Ideal.absNorm I:ℝ) ≤ K)
    (cop : ∀ w : P, w.maximalIdeal.asIdeal ∈ S → ¬ w.maximalIdeal.asIdeal ∣ I) :
    let r := heckeExponents (S:=S) (K:=K) I
    let g := mixedAdeleTest E τ L r n
    let J := fun δ => ∫ p, g δ p ∂μ.prod η
    Integrable (g none) (μ.prod η) →
    Integrable (g (some 0)) (μ.prod η) →
    Summable (fun δ => ∫ p, ‖g δ p‖ ∂μ.prod η) ∧
    Summable (fun u : Fˣ => J (some (u:F))) ∧
    (∫ p in s ×ˢ t, mixedDomainChar τ p.2 * (∑' q : RationalPGL F,
      eulerTest n r E (originalTests E τ L)
        (mixedOrbitMatrix ι p.1 (mixedAdeleRep q).val p.2 (mixedDomainDelta E τ L))) ∂μ.prod η) =
      J none + J (some 0) + ∑' u : Fˣ, J (some (u:F)) := by
  intro r g J hi hw
  letI := adelic_sigma F
  letI := mixed_idele_sigma_finite μ
  let v := fun w : P => (ν w).map Units.val
  have mass (w : P) (_ : w ∉ E) : v w (unitShell w) = 1 := by
    unfold v
    rw [Measure.map_apply (mixed_unit_embedding (fieldAt w)).measurable (shell_meas w)]
    exact h w
  obtain ⟨hr,hsum⟩ := mixed_regular_absolute ν ρ μ h hm η E τ L n hρ hη hE hc hb hn he bad I hl hu cop
  refine ⟨(mixed_cells_hasSum (fun δ => ∫ p, ‖g δ p‖ ∂μ.prod η) hsum).summable,?_⟩
  exact mixed_domain_actual E τ L hs ht hp v mass hc bad (fun w _ => mixed_field_dilation ν w)
    hb I hl hu cop n hn hi hw (fun u => (hr u).1) (fun u => (hr u).2.le)

end QuadraticTwists.Hilbert.Hecke
