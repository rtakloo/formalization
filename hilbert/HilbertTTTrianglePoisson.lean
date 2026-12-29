import HilbertTTTriangleMass
import HilbertTTDualWindow

/-! §26, v1 lines 5866–5908. On each fibre of the actual Euler test,
identify both unfolded sums and pass to the nonzero Fourier orbits.
The lower sum omits its rational zero. Both Weyl translates use
the same trace normalization and the same additive chart. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Oscillation Filter
open scoped Classical ENNReal
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel mixedUnitCountable
  mixedIdeleMeas mixedIdeleBorel mixedTorusAction mixedTorusVAdd finiteGroupTop
  adelicMeas adelicBorel ttAfMeas ttAfBorel fieldMeas addA axisAction axisConst axisMeas axisInv
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "I" => Ideal (𝓞 F)
local notation "A" => AdeleRing (𝓞 F) F
local notation "U" => (AdeleRing (𝓞 F) F)ˣ
local notation "Af" => FiniteAdeleRing (𝓞 F) F
local notation "dF" => localExponent (differentIdeal ℤ (𝓞 F))
local notation "ι" => algebraMap F A
local notation "Ψ" => (mixedDomainChar (F:=F) mixedTraceChar)
variable (E : Finset (FinitePlace F))
  (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (ν w).IsHaarMeasure]
  (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
  (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
  (ρ : Measure ℝˣ) [ρ.IsHaarMeasure]
  (hρ : ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
  (μ : Measure (AdeleRing (𝓞 F) F)ˣ) [μ.IsHaarMeasure]
  (hm : μ (mixedIdeleStd F) = (∏ _v : InfinitePlace F, ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)))
  {X : ℝ} {a : Ideal (𝓞 F)}
  (h : InfinitePlace F → ℕ) (hh : ∀ v, 2 ≤ h v)
local notation "n₀" => (fun v => 2*h v-1)
local notation "r₀" => heckeExponents (S:=mixedPrimeSet E) («K»:=X) a
local notation "f₀" => originalTests E mixedTraceChar L
local notation "Φ" => eulerTest n₀ r₀ E f₀

include mass hρ hm hh in
theorem tt_tri_direct (ha : a ≠ 0) (hx : (Ideal.absNorm a:ℝ) ≤ X) (i : Bool) (x : U) :
    let J := fun j => ttRadialTest false h (fun _ => if j then -1 else 1)
      (ttDirectTensor E L ν a h i j)
    let H := fun b : F => J false (ι b * (x⁻¹).val)
    let G := fun b : Fˣ => J true (ι (b:F) * x.val)
    Summable (fun b => ‖H b‖) ∧ Summable (fun b => ‖G b‖) ∧
      (∀ b : F, (∫ y, Φ (ttTriMatrix x i (.inl b) y) ∂μ) = H b) ∧
      (∀ b : Fˣ, (∫ y, Φ (ttTriMatrix x i (.inr b) y) ∂μ) = G b) ∧
      ttTriangularSum n₀ r₀ E f₀ μ x i = (∑' b, H b) + ttRadialSeries (J true) x := by
  intro J H G
  obtain ⟨hs,he⟩ := tt_tri_radial_sum E L ν mass ρ hρ μ hm h hh ha hx x i
  have hf := tt_tri_fibre E L ν mass ρ hρ μ hm h hh ha hx x i
  have hu := hs.comp_injective Sum.inl_injective
  have hl := hs.comp_injective Sum.inr_injective
  have h₁ := fun b : F => (hf (.inl b)).2.1
  have h₂ := fun b : Fˣ => (hf (.inr b)).2.1
  simp only [Function.comp_def,ttTriPoint,Sum.isRight] at hu hl he h₁ h₂
  dsimp only [G,H,J,ttDirectTensor,ttRadialSeries]
  exact ⟨hu,hl,h₁,h₂,he⟩

variable [Countable F]
  (η : Measure (FiniteAdeleRing (𝓞 F) F)) [η.IsAddHaarMeasure] [SigmaFinite η]
  (cal : η (integralAdeles F) =
    ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
attribute [local instance] ttTraceFiniteLocal


/- Absolute convergence on the dual side, including when the
exceptional factors vanish. Each summand is the actual positive-phase
Fourier integral of the corresponding direct test. -/
omit [Countable F] in
include mass cover hh cal in
theorem tt_tri_dual_absolute (ha : a ≠ 0) (i j : Bool) (x : U) :
    let J := ttRadialTest false h (fun _ => if j then -1 else 1)
      (ttDirectTensor E L ν a h i j)
    let K := fun (b : Additive Fˣ) (z : A) =>
      ttRadialPhase ttPeriodPhase (z*(b +ᵥ x).val) * J z
    (∀ b, Integrable (K b) (ttRadialAdditive η)) ∧
    Summable (fun b => ‖∫ z, K b z ∂ttRadialAdditive η‖) ∧
    (∑' b, ∫ z, K b z ∂ttRadialAdditive η) =
      ttDualOrbit (ttHTProduct E L ν a n₀ h i j) (x : mellinClass F) := by
  intro J K
  have hc := cal.trans (mixed_different_mass E (mixed_different_support E cover)).symm
  obtain ⟨_,_,hg,hgs⟩ := tt_ht_support E L ν mass cover η hc ha h i j
  have he (b : Additive Fˣ) := tt_ht_fourier E L ν mass cover η hc ha h hh i j (b +ᵥ x)
  have hv (b : Additive Fˣ) : (∫ z, K b z ∂ttRadialAdditive η) =
      ttHTProduct E L ν a n₀ h i j (b +ᵥ x) := (he b).2
  refine ⟨fun b => (he b).1,?_,(tsum_congr hv).trans (tt_dual_orbit _ x).symm⟩
  simp_rw [hv,tt_orbit_test E L ν a h hh i j]
  have ht := (tt_radial_full_sum true h hh (fun _ => if j then -1 else 1)
    (by intro v; cases j <;> simp) _ hg hgs x).1
  have hi : Function.Injective (fun b : Additive Fˣ => (b.toMul : F)) :=
    fun _ _ e => Additive.toMul.injective (Units.ext e)
  exact (ht.comp_injective hi).norm

include mass cover hρ hm hh cal in
theorem tt_tri_poisson
  (sep : ∀ x : A, (∀ b : F, Ψ (ι b*x) = 1) → ∃ b : F, ι b = x)
  (scale : ∀ z : U, (ttRadialAdditive η).map (fun x => x * (z⁻¹).val) =
      ENNReal.ofReal (mellinNorm z) • ttRadialAdditive η)
    (ha : a ≠ 0) (hx : (Ideal.absNorm a:ℝ) ≤ X) (i : Bool) (x : U) :
    let D := fun j => ttDualProfile (ttHTProduct E L ν a n₀ h i j)
    ttTriangularSum n₀ r₀ E f₀ μ x i = D false (x : mellinClass F) +
      D true ((x⁻¹ : U) : mellinClass F) - ttDirectTensor E L ν a h i false 0 := by
  intro D
  letI := tt_trace_chart_haar η
  have hs := trace_domain_fundamental (ttRadialAdditive η)
  have hv := tt_trace_chart_mass η cal hs
  obtain ⟨_,hr⟩ := tt_trace_measure η hv
  have uniq := tt_trace_unique hs hv sep
  have hc := cal.trans (mixed_different_mass E (mixed_different_support E cover)).symm
  have hd := (tt_tri_direct E L ν mass ρ hρ μ hm h hh ha hx i x).2.2.2.2
  have hp := tt_ht_pair E L ν mass cover η hc hs hv uniq
    scale ha h hh i x
  exact hd.trans hp


/-- The scaling law may be supplied for any additive Haar normalization.
Transfer it to the trace chart constructed from the finite factor. -/
theorem tt_tri_transfer (ω : Measure A) [ω.IsAddHaarMeasure]
    (law : ∀ z : U, ω.map (fun x => x * (z⁻¹).val) = ENNReal.ofReal (mellinNorm z) • ω)
    (z : U) :
    (ttRadialAdditive η).map (fun x => x * (z⁻¹).val) =
      ENNReal.ofReal (mellinNorm z) • ttRadialAdditive η := by
  letI := tt_trace_chart_haar η
  letI : T2Space A := by
    unfold AdeleRing InfiniteAdeleRing FiniteAdeleRing
    infer_instance
  letI := adelic_local F
  letI := tt_trace_second (F:=F)
  rw [Measure.isAddLeftInvariant_eq_smul (ttRadialAdditive η) ω,
    Measure.map_smul,law,smul_comm]

include mass cover hρ hm hh in
theorem tt_tri_cells
  (sep : ∀ x : A, (∀ b : F, Ψ (ι b*x) = 1) → ∃ b : F, ι b = x)
    (ω : Measure A) [ω.IsAddHaarMeasure]
    (law : ∀ z : U, ω.map (fun x => x * (z⁻¹).val) = ENNReal.ofReal (mellinNorm z) • ω)
    (ha : a ≠ 0) (hx : (Ideal.absNorm a:ℝ) ≤ X) (i : Bool) (x : U) :
    let D := fun j => ttDualProfile (ttHTProduct E L ν a n₀ h i j)
    let Z := ttDirectTensor E L ν a h i false 0
    (∑' b : F, ∫ y, Φ (ttTriMatrix x i (.inl b) y) ∂μ) = D false (x : mellinClass F) ∧
    (∑' b : Fˣ, ∫ y, Φ (ttTriMatrix x i (.inr b) y) ∂μ) = D true ((x⁻¹ : U) : mellinClass F) - Z ∧
    ttTriangularSum n₀ r₀ E f₀ μ x i = D false (x : mellinClass F) +
      D true ((x⁻¹ : U) : mellinClass F) - Z := by
  intro D Z
  obtain ⟨ξ,hξ,hσ,hcal⟩ := tt_trace_finite_exists F
  letI := tt_trace_chart_haar ξ
  have hs := trace_domain_fundamental (ttRadialAdditive ξ)
  have hv := tt_trace_chart_mass ξ hcal hs
  obtain ⟨_,hr⟩ := tt_trace_measure ξ hv
  have uniq := tt_trace_unique hs hv sep
  have hc := hcal.trans (mixed_different_mass E (mixed_different_support E cover)).symm
  have hscale := tt_tri_transfer ξ ω law
  have hp := tt_tri_poisson E L ν mass cover ρ hρ μ hm h hh ξ hcal sep hscale ha hx i x
  have hl := tt_ht_orbit E L ν mass cover ξ hc hs hv uniq
    hscale ha h hh i true x⁻¹
  dsimp only at hl hp
  rw [inv_inv] at hl
  have hg := (tt_tri_direct E L ν mass ρ hρ μ hm h hh ha hx i x).2.2.2.1
  have hlow : (∑' b : Fˣ, ∫ y, Φ (ttTriMatrix x i (.inr b) y) ∂μ) =
      D true ((x⁻¹ : U) : mellinClass F) - Z := by
    rw [tsum_congr hg]
    exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hl.symm)
  refine ⟨?_,hlow,hp⟩
  unfold ttTriangularSum at hp
  rw [hlow] at hp
  exact add_right_cancel (hp.trans (add_sub_assoc _ _ _))


/- This pointwise identity uses only the second variable. It needs no
joint integrability of either individual translate on the full window. -/
include mass hρ hm hh in
theorem tt_tri_band_direct (ha : a ≠ 0) (hx : (Ideal.absNorm a:ℝ) ≤ X)
    (i : Bool) (u : Set U) (hu : IsAddFundamentalDomain (Additive Fˣ) u μ) :
    (fun x => ttTriangularSum n₀ r₀ E f₀ μ x i) = ttBandDirect E L ν a h i ∧
    ∀ x : U, Integrable (fun y => ttPeriodSingular Φ i (x,y)) (μ.restrict u) ∧
      (∫ y in u, ttPeriodSingular Φ i (x,y) ∂μ) = ttBandDirect E L ν a h i x := by
  have he (x : U) : ttTriangularSum n₀ r₀ E f₀ μ x i = ttBandDirect E L ν a h i x :=
    (tt_tri_direct E L ν mass ρ hρ μ hm h hh ha hx i x).2.2.2.2
  refine ⟨funext he,fun x => ?_⟩
  have even (v : V) : Even (2*h v-1+1) := ⟨h v, by have := hh v; omega⟩
  obtain ⟨hi,hl⟩ := tt_tri_local E L ν mass ρ hρ μ hm h hh ha hx x i
  obtain ⟨hf,hv⟩ := tt_triangle_fiber n₀ even r₀ E f₀ μ u hu x i hi
    (tt_triangle_lattice (tt_triangle_estimate hl))
  exact ⟨hf,hv.trans (he x)⟩

end QuadraticTwists.Hilbert.Hecke
