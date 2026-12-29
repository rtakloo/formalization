import HilbertCanonicalHaar
import HilbertLineHaar
import HilbertMixedFourAxes

/-! §25, v1 lines 5673–5766. Calibrate the single additive box mass
on any exceptional set containing the support of the different. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset
open scoped Classical ENNReal
variable {F : Type} [Field F] [NumberField F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "dF" => localExponent (differentIdeal ℤ (𝓞 F))
attribute [local instance] adelicMeas adelicBorel localMeas localBorel localProper hHaar
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

theorem mixed_different_mass (E : Finset P) (hE : ∀ w ∉ E, dF w = 0) :
    (∏ w ∈ E, differentScale dF w) =
      ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹ := by
  obtain ⟨S,hS,hs⟩ := ideal_places (trace_different_nonzero F)
  let f := fun w : P => w.maximalIdeal.asIdeal ^ dF w
  have he : (∏ w ∈ E, f w) = ∏ w ∈ E ∪ S, f w :=
    prod_subset subset_union_left (fun w _ hw => by simp [f,hE w hw])
  have ht : (∏ w ∈ S, f w) = ∏ w ∈ E ∪ S, f w :=
    prod_subset subset_union_right (fun w _ hw => by simp [f,hS w hw])
  have hi : (∏ w ∈ E, w.maximalIdeal.asIdeal ^ dF w) = differentIdeal ℤ (𝓞 F) :=
    he.trans (ht.symm.trans hs)
  rw [different_volume,hi]

variable [IsTotallyReal F]

theorem mixed_canonical_box (F : Type) [Field F] [NumberField F] [IsTotallyReal F] [Countable F] :
    ∃ μ : Measure (AdeleRing (𝓞 F) F), μ.IsAddHaarMeasure ∧ SigmaFinite μ ∧
      ∀ E : Finset (FinitePlace F), (∀ w ∉ E, localExponent (differentIdeal ℤ (𝓞 F)) w = 0) →
        μ (stdBox F) = ∏ w ∈ E, differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w := by
  obtain ⟨_,_,_,μ,hm,hs,hv,_⟩ := canonical_haar F
  exact ⟨μ,hm,hs,fun E hE => hv.trans (mixed_different_mass E hE).symm⟩

theorem mixed_calibrated_axes (T E : Finset P) (hE : ∀ w ∉ E, dF w = 0)
    (μ : Measure A)
    (hm : μ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
    (ν : ∀ w : P, Measure (fieldAt w)ˣ) [∀ w, SigmaFinite (ν w)]
    (ρ : Measure ℝˣ) [ρ.IsHaarMeasure]
    (hρ : ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (f : (∀ w : T, fieldAt w.val × fieldAt w.val) → ℂ) (g : V → ℝ × ℝ → ℂ)
    (hf : Integrable f (Measure.pi fun w : T =>
      (((ν w.val).map Units.val).restrict {0}ᶜ).prod (localHaar w.val.maximalIdeal)))
    (hg : ∀ j, Integrable (g j)
      ((volume.withDensity (fun z : ℝ => ENNReal.ofReal (|z|⁻¹))).prod volume)) :
    let m := ((Measure.pi fun w : T => ν w.val).prod (Measure.pi fun _ : V => ρ)).prod
      (μ (stdBox F) • lineHaar T)
    let M := Measure.pi fun w : T =>
      (((ν w.val).map Units.val).restrict {0}ᶜ).prod (localHaar w.val.maximalIdeal)
    let R := (volume.withDensity (fun z : ℝ => ENNReal.ofReal (|z|⁻¹))).prod (volume : Measure ℝ)
    let c := (∏ w ∈ E, differentScale dF w).toReal
    let H := fun p : ((∀ w : T, (fieldAt w.val)ˣ) × (V → ℝˣ)) × ((∀ w : T, fieldAt w.val) × (V → ℝ)) =>
      f (mixedFinitePair (fun w : T => fieldAt w.val) (p.1.1,p.2.1)) * ∏ j, g j ((p.1.2 j).val,p.2.2 j)
    Integrable H m ∧
    (∫ p, H p ∂m) = c • ((∫ x, f x ∂M) * ∏ j, ∫ y, g j y ∂R) ∧
    (∫ p, ‖H p‖ ∂m) = c • ((∫ x, ‖f x‖ ∂M) * ∏ j, ∫ y, ‖g j y‖ ∂R) := by
  rw [hm,mixed_different_mass E hE]
  exact mixed_four_axes (fun w : T => fieldAt w.val) (fun w => ν w.val)
    (fun w => localHaar w.val.maximalIdeal) ρ hρ _ ENNReal.ofReal_ne_top f g hf hg

end QuadraticTwists.Hilbert.Hecke
