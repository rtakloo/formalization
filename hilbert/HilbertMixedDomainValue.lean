import HilbertMixedDomainSummable
import HilbertMixedOrbitValue

/-! §25, v1 lines 5669–5766. The integral over the two fundamental
domains is the sum of the local products. Evaluate the special cells
separately and preserve absolute convergence before evaluation. -/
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

theorem mixed_domain_value {s : Set Aˣ} {t : Set A}
    (hs : IsAddFundamentalDomain (Additive Fˣ) s μ) (ht : IsAddFundamentalDomain F t η)
    (hp : ∀ y, mixedDomainChar τ (ι y) = 1)
    (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ S)
    (I : Ideal (𝓞 F)) (hl : 1 ≤ (Ideal.absNorm I:ℝ)) (hu : (Ideal.absNorm I:ℝ) ≤ K)
    (cop : ∀ w : P, w.maximalIdeal.asIdeal ∈ S → ¬ w.maximalIdeal.asIdeal ∣ I) :
    let r := heckeExponents (S:=S) (K:=K) I
    let g := mixedAdeleTest E τ L r n

    let J := mixedCellValue E τ L (fun w => (ν w).map Units.val) n r
    let D := ∫ p in s ×ˢ t, mixedDomainChar τ p.2 * (∑' q : RationalPGL F,
      eulerTest n r E (originalTests E τ L)
        (mixedOrbitMatrix ι p.1 (mixedAdeleRep q).val p.2 (mixedDomainDelta E τ L))) ∂μ.prod η
    Summable (fun δ => ∫ p, ‖g δ p‖ ∂μ.prod η) ∧
    Summable (fun u : Fˣ => J (some (u:F))) ∧
    HasSum J D ∧
    D = J none + J (some 0) +
      ∑' u : Fˣ, mixedRawTerm E (fun w => (ν w).map Units.val) τ L n r u := by
  intro r g J D
  have hv := mixed_adele_value ν ρ μ h hm η E τ L r n hρ hη hE hc hb hn he
  obtain ⟨ha,hsum,hd⟩ := mixed_domain_summable ν ρ μ h hm η E τ L n hρ hη hE hc hb hn he
    hs ht hp bad I hl hu cop (hv none).1 (hv (some 0)).1
  let G := fun δ => ∫ p, g δ p ∂μ.prod η
  have heq : G = J := funext fun δ => (hv δ).2
  change Summable (fun u : Fˣ => G (some (u:F))) at hsum
  change D = G none + G (some 0) + ∑' u : Fˣ, G (some (u:F)) at hd
  rw [heq] at hsum hd
  refine ⟨ha, hsum, hd.symm ▸ mixed_cells_hasSum J hsum, hd.trans ?_⟩
  exact congrArg (J none + J (some 0) + ·)
    (tsum_congr fun u => mixed_cell_value_regular E τ L _ n r u)

end QuadraticTwists.Hilbert.Hecke
