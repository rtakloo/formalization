import HilbertTTHTMatch
import HilbertTTTriangleUnfold
import HilbertTTTraceMass
import HilbertMixedBoxCalibration

/-! §26, v1 lines 5910–5922. Compute the two translated pairs on
the first idèle window. The lower profile uses the inverse class
and each translate loses exactly one rational zero term. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Oscillation Filter Topology
open scoped Classical ENNReal
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel mixedUnitCountable
  mixedIdeleMeas mixedIdeleBorel mixedTorusAction mixedTorusVAdd finiteGroupTop
  adelicMeas adelicBorel ttAfMeas ttAfBorel fieldMeas addA axisAction axisConst axisMeas axisInv
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "I" => Ideal (𝓞 F)
local notation "A" => AdeleRing (𝓞 F) F
local notation "U" => (AdeleRing (𝓞 F) F)ˣ
local notation "Af" => FiniteAdeleRing (𝓞 F) F
local notation "Y" => mellinClass F
local notation "q" => (fun y : U => (y : Y))
variable (μ : Measure (AdeleRing (𝓞 F) F)ˣ) [μ.IsHaarMeasure]
    {u : Set (AdeleRing (𝓞 F) F)ˣ} (hu : IsAddFundamentalDomain (Additive Fˣ) u μ)
    (compact : IsCompact {y : mellinClass F | mellinClassNorm (F:=F) y = 1})

include hu in
theorem tt_band_projection (T : ℝ) :
    let m := (μ.restrict u).restrict (ttFirstBand (F:=F) T)
    let ω := ((μ.restrict u).map q).restrict (ttTorusWindow T)
    MeasurePreserving q m ω ∧
      MeasurePreserving (fun z : U => q z⁻¹) m ω := by
  intro m ω
  have hp : MeasurePreserving q m ω :=
    ⟨QuotientGroup.measurable_coe,(Measure.restrict_map QuotientGroup.measurable_coe
      (tt_torus_measurable _)).symm⟩
  have hi := tt_class_inv μ hu
  have hr : MeasurePreserving Inv.inv ω ω := by
    refine ⟨hi.measurable,?_⟩
    have he := Measure.restrict_map (μ:=(μ.restrict u).map q) hi.measurable
      (tt_torus_measurable T)
    rw [hi.map_eq,tt_window_inv] at he
    exact he.symm
  exact ⟨hp,hr.comp hp⟩

include hu compact in
theorem tt_band_integral (H G : Y → ℂ) (z : ℂ) {T : ℝ} (hT : 1 ≤ T)
    (hH : IntegrableOn H (ttTorusWindow T) ((μ.restrict u).map q))
    (hG : IntegrableOn G (ttTorusWindow T) ((μ.restrict u).map q)) :
    let f := fun x : U => H (q x) + G (q x⁻¹) - z
    let m := (μ.restrict u).restrict (ttFirstBand (F:=F) T)
    Integrable f m ∧ (∫ x, f x ∂m) =
      (∫ y in ttTorusWindow T, H y ∂(μ.restrict u).map q) +
      (∫ y in ttTorusWindow T, G y ∂(μ.restrict u).map q) -
      2 * ((ttClassFibre μ u).real Set.univ • z) * Real.log T := by
  intro f m
  let ω := ((μ.restrict u).map q).restrict (ttTorusWindow T)
  letI := tt_fibre_finite μ hu compact
  have hv : ω Set.univ < ⊤ := by
    unfold ω
    rw [Measure.restrict_apply_univ,tt_window_mass μ hu compact hT]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  letI : IsFiniteMeasure ω := ⟨hv⟩
  have hh (b : U → Y) (hp : MeasurePreserving b m ω)
      (k : Y → ℂ) (hk : Integrable k ω) :
      Integrable (fun x => k (b x)) m ∧ (∫ x, k (b x) ∂m) = ∫ y, k y ∂ω := by
    refine ⟨(hp.integrable_comp hk.aestronglyMeasurable).mpr hk,?_⟩
    rw [← hp.map_eq] at hk ⊢
    exact (integral_map hp.measurable.aemeasurable hk.aestronglyMeasurable).symm
  obtain ⟨p,p'⟩ := tt_band_projection μ hu T
  obtain ⟨hi,he⟩ := hh _ p H hH
  obtain ⟨hj,hj'⟩ := hh _ p' G hG
  obtain ⟨hk,hk'⟩ := hh _ p (fun _ => z) (integrable_const _)
  refine ⟨(hi.add hj).sub hk,?_⟩
  unfold f
  have hij : Integrable (fun x => H (q x) + G (q x⁻¹)) m := hi.add hj
  rw [integral_sub hij hk,integral_add hi hj,he,hj',hk']
  congr 1
  unfold ω
  rw [tt_window_constant μ hu compact hT]
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring
variable (E : Finset (FinitePlace F))
  (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (ν w).IsHaarMeasure]
  (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
  (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
  (ρ : Measure ℝˣ) [ρ.IsHaarMeasure]
  (hm : μ (mixedIdeleStd F) = (∏ _v : InfinitePlace F, ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)))
  (hρ : ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
  {X : ℝ} {a : Ideal (𝓞 F)}

def ttBandPair (a : I) (l : V → ℕ) (i : Bool) (x : U) : ℂ :=
  let D := fun j => ttDualProfile (ttHTProduct E L ν a (fun v => 2*l v-1) l i j)
  D false (q x) + D true (q x⁻¹) - ttDirectTensor E L ν a l i false 0

def ttBandAverage (u : Set U) (a : I) (l : V → ℕ) (i j : Bool) (r : ℝ) : ℂ :=
  ∫ y, ttRadialFibre l (fun _ => if j then -1 else 1)
    (ttOrbitTensor E L ν a l i j) (r,y) ∂ttClassFibre μ u

def ttBandResidue (u : Set U) (a : I) (l : V → ℕ) (i : Bool) : ℂ :=
  (ttClassFibre μ u).real Set.univ • ttDirectTensor E L ν a l i false 0

include hu compact mass cover hm hρ in
theorem tt_band_pair (ha : a ∈ awayIdeals (mixedPrimeSet E) X)
    (l : V → ℕ) (hl : ∀ v, 2 ≤ l v) (i : Bool) {T : ℝ} (hT : 1 ≤ T) :
    let m := (μ.restrict u).restrict (ttFirstBand (F:=F) T)
    let J := ttBandAverage μ E L ν u a l i
    Integrable (ttBandPair E L ν a l i) m ∧
      (∫ x, ttBandPair E L ν a l i x ∂m) =
        ttRadialCut (J false) T + ttRadialCut (J true) T -
          2 * ttBandResidue μ E L ν u a l i * Real.log T := by
  intro m J
  have H := tt_orbit_radial_window μ hu E L ν mass cover ρ hm hρ compact ha l hl i false hT
  have G := tt_orbit_radial_window μ hu E L ν mass cover ρ hm hρ compact ha l hl i true hT
  obtain ⟨hi,he⟩ := tt_band_integral μ hu compact _ _ (ttDirectTensor E L ν a l i false 0)
    hT H.1 G.1
  rw [H.2,G.2] at he
  exact ⟨hi,he⟩

include hu compact mass cover hm hρ in
theorem tt_dual_window_both (ha : a ∈ awayIdeals (mixedPrimeSet E) X)
    (l : V → ℕ) (hl : ∀ v, 2 ≤ l v) {T : ℝ} (hT : 1 ≤ T) :
    let m := (μ.restrict u).restrict (ttFirstBand (F:=F) T)
    let n := fun v => 2*l v-1
    let b := fun x => ttBandPair E L ν a l false x + ttBandPair E L ν a l true x
    Integrable b m ∧
      (∫ x, b x ∂m) / ((spectralDen E n * spectralGamma l ^ 2 : ℝ) : ℂ) =
        ttRadialBoth E n l (ttBandAverage μ E L ν u a l) (ttBandResidue μ E L ν u a l) T := by
  intro m n b
  obtain ⟨hi,he⟩ := tt_band_pair μ hu compact E L ν mass cover ρ hm hρ ha l hl false hT
  obtain ⟨hj,hf⟩ := tt_band_pair μ hu compact E L ν mass cover ρ hm hρ ha l hl true hT
  refine ⟨hi.add hj,?_⟩
  unfold b
  rw [integral_add hi hj,he,hf,add_div]
  rfl

local notation "ι" => algebraMap F A
local notation "Ψ" => (mixedDomainChar (F:=F) mixedTraceChar)

def ttBandDirect (a : I) (l : V → ℕ) (i : Bool) (z : U) : ℂ :=
  let J := fun j => ttRadialTest false l (fun _ => if j then -1 else 1)
    (ttDirectTensor E L ν a l i j)
  (∑' b : F, J false (ι b * (z⁻¹).val)) + ttRadialSeries (J true) z

variable (η : Measure (FiniteAdeleRing (𝓞 F) F)) [η.IsAddHaarMeasure] [SigmaFinite η]
  (cal : η (integralAdeles F) =
    ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
  (sep : ∀ x : AdeleRing (𝓞 F) F, (∀ a : F, (mixedDomainChar (F:=F) mixedTraceChar)
    ((algebraMap F (AdeleRing (𝓞 F) F)) a*x) = 1) → ∃ b : F, algebraMap F (AdeleRing (𝓞 F) F) b = x)
  (scale : ∀ z : (AdeleRing (𝓞 F) F)ˣ, (ttRadialAdditive η).map (fun x => x * (z⁻¹).val) =
      ENNReal.ofReal (mellinNorm z) • ttRadialAdditive η)

include hu compact mass cover cal sep scale in
theorem tt_band_direct_data (ha : a ≠ 0) (l : V → ℕ) (hl : ∀ v, 2 ≤ l v) (i : Bool) :
    ttBandDirect E L ν a l i = ttBandPair E L ν a l i ∧
    ∀ j : Bool, ttRadialTails (ttBandAverage μ E L ν u a l i j)
      (ttBandResidue μ E L ν u a l i) 1 (2/(Fintype.card V:ℝ)) := by
  letI := ttTraceFiniteLocal (F:=F)
  letI := tt_trace_chart_haar η
  have hs := trace_domain_fundamental (ttRadialAdditive η)
  have vol := tt_trace_chart_mass η cal hs
  obtain ⟨_,hr⟩ := tt_trace_measure η vol
  have uniq := tt_trace_unique hs vol sep
  have hm := cal.trans (mixed_different_mass E (mixed_different_support E cover)).symm
  constructor
  · exact funext fun x => tt_ht_pair E L ν mass cover η hm hs vol uniq scale ha l hl i x
  intro j
  simpa only [Nat.cast_zero,zero_add] using
    tt_ht_tails E L ν mass cover η hm hs vol uniq scale ha l hl i j compact μ hu 0

include hu compact mass cover hm hρ cal sep scale in
theorem tt_direct_window_both (ha : a ∈ awayIdeals (mixedPrimeSet E) X)
    (l : V → ℕ) (hl : ∀ v, 2 ≤ l v) {T : ℝ} (hT : 1 ≤ T) :
    let m := (μ.restrict u).restrict (ttFirstBand (F:=F) T)
    let n := fun v => 2*l v-1
    let b := fun x => ttBandDirect E L ν a l false x + ttBandDirect E L ν a l true x
    Integrable b m ∧
      (∫ x, b x ∂m) / ((spectralDen E n * spectralGamma l ^ 2 : ℝ) : ℂ) =
        ttRadialBoth E n l (ttBandAverage μ E L ν u a l) (ttBandResidue μ E L ν u a l) T := by
  have he (i : Bool) := (tt_band_direct_data μ hu compact E L ν mass cover η cal sep scale
    ((awayIdeals_mem _).mp ha).1 l hl i).1
  rw [he false,he true]
  exact tt_dual_window_both μ hu compact E L ν mass cover ρ hm hρ ha l hl hT

include hu compact mass cover hm hρ cal sep scale in
theorem tt_direct_paired_limit (ha : a ∈ awayIdeals (mixedPrimeSet E) X)
    (l : V → ℕ) (hl : ∀ v, 2 ≤ l v) (Z : ℂ → ℂ) (hZ : DifferentiableAt ℂ Z 0)
    (hz : ∀ᶠ x : ℝ in 𝓝[>] 0, Z x = x * ttDeletedZeta (F:=F) ∅ (1+x)) :
    let n := fun v => 2*l v-1
    let W := ttExceptionalQuotient E mixedTraceChar L ν false
    let m := fun T => (μ.restrict u).restrict (ttFirstBand (F:=F) T)
    let b := fun x => ttBandDirect E L ν a l false x + ttBandDirect E L ν a l true x
    (∀ i, ttCellNumerator E W Z n l X a i 0 = 2 * ttBandResidue μ E L ν u a l i) ∧
    ∃ D : ℂ, Tendsto (ttPairedCells E W Z n l X a) (𝓝[≠] 0) (𝓝 D) ∧
      Tendsto (fun T => (∫ x, b x ∂m T) / ((spectralDen E n * spectralGamma l ^ 2 : ℝ) : ℂ))
        atTop (𝓝 D) := by
  intro n W m b
  have hd (i j : Bool) (w : E) : DifferentiableAt ℂ (W i j w) 0 :=
    (tt_exceptional_quotient E mixedTraceChar L ν (fun w _ => mass w) false i j w).1.differentiableAt
  have hn (v : V) : 3 ≤ n v := by have := hl v; unfold n; omega
  have hp (v : V) : 0 < l v := lt_of_lt_of_le (by decide : 0 < 2) (hl v)
  have ht (i j : Bool) := (tt_band_direct_data μ hu compact E L ν mass cover η cal sep scale
    ((awayIdeals_mem _).mp ha).1 l hl i).2 j
  have hf := tt_orbit_radial_factorization μ hu E L ν mass cover ρ hm hρ compact ha l hl Z hz
  have hb : 0 < 2/(Fintype.card V:ℝ) := by positivity
  obtain ⟨hr,D,hc,hj⟩ := tt_actual_cell_limits E W Z n l X a hd hZ hn hp ha
    (ttBandAverage μ E L ν u a l) (ttBandResidue μ E L ν u a l) zero_lt_one hb ht hf
  refine ⟨hr,D,hc,hj.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
  exact (tt_direct_window_both μ hu compact E L ν mass cover ρ hm hρ η cal sep scale ha l hl hT).2.symm

end QuadraticTwists.Hilbert.Hecke
