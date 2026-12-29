import HilbertHarmonicIndexedCount
import HilbertHarmonicPolynomialTrace
import HilbertHarmonicShellRecurrence

/-! §29, lines 6988–7007. Polynomial weights on the image of the original row.
A single growing cap works for all fixed auxiliary sets. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Hilbert.Density
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel
variable {F ι : Type} [Field F] [NumberField F]
set_option maxHeartbeats 1500000
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open Polynomial QuadraticTwists.Arithmetic.Transfer QuadraticTwists.Typical

variable (H : ℕ → InfinitePlace F → ℕ) (b₀ : ℕ → ι → Finset (FinitePlace F) → ℝ)
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
variable [IsTotallyReal F] [Countable F]

local notation "V" => InfinitePlace F
variable   (η₀ : InfinitePlace F → Measure RealPGL) [∀ j, (η₀ j).IsHaarMeasure]
variable (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) (ρ₀ : Measure ℝˣ)
    [∀ w, (ν w).IsHaarMeasure] [ρ₀.IsHaarMeasure]
    (μ : Measure (AdeleRing (𝓞 F) F)ˣ) [μ.IsHaarMeasure]
    (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (hm : μ (mixedIdeleStd F) = (∏ _v : InfinitePlace F, ρ₀ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)))
    (hρ₀ : ρ₀ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (v : InfinitePlace F)
    (u : Set (AdeleRing (𝓞 F) F)ˣ) (hu₀ : IsAddFundamentalDomain (Additive Fˣ) u μ)

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
local notation "I" => Ideal (𝓞 F)

open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst axisMeas axisInv hHaar
variable (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (ha : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
attribute [local instance] trace_product_haar


include mass hm hρ₀ v axis ha hu₀ in
theorem harmonic_polynomial_shells
    (L : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
  (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (D : ∀ w : FinitePlace F, MixedFamily w (L w))
  (x : ∀ w : FinitePlace F, ι → (L w).D.Ω)
  (E : Finset (FinitePlace F)) (t : ∀ v : FinitePlace F, (L v).D.Ω → (L v).D.Ω)
  (r c : (FinitePlace F) → ℕ) (η : (FinitePlace F) → Bool) (e : (FinitePlace F) → Option Bool) (d : (FinitePlace F) → Option ℕ)
  (adm : ℕ → ι → Prop) (ρ : ℕ → Finset ι) (tw : ι → ι)
    (data : ∀ v, harmonicRelativeInput v (L v) (D v) (t v) (r v))
    (hl : ∀ v ∉ E, c v = 0)
    (ht : Function.Involutive tw)
    (hw : ∀ k i, adm k i ↔ adm k (tw i))
    (hp : ∀ k i, adm k i → ∀ v : (FinitePlace F), (D v).label (x v (tw i)) = (D v).label (t v (x v i)))
    (hu : ∀ k i, adm k i → ∀ v ∉ E, ((fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (x w i)) v (tw i)).1 = ((fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (x w i)) v i).1)
    (original : ∀ k i, i ∈ ρ k ↔ harmonicOriginal E c η e d adm (fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (x w i)) (fun (w : (FinitePlace F)) (i : ι) => MixedFamily.label (D w) (t w (x w i))) k i)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
    (hh₀ : ∀ k j, 2 ≤ H k j)
    (α : ℕ → ι → (FinitePlace F) → ℂˣ) (Lfin : ℕ → ℕ → ι → ℂ → ℂ)
    (ε : ℝ) (phase : ∀ᶠ k in atTop, (∏ j, (-1:ℝ)^((2*H k j-1+1)/2)) = ε)
    (Z : ℕ → ι → ℂ)
    (pos : ∀ k i T, 0 ≤ b₀ k i T)
    (models : ∀ n : ℕ, let U := adjointCutoff E (n:ℝ)
      ∀ B : ∀ w ∈ U, SpectralTest (L w).D (L w).h,
        let T := fun w hw => { L w with B := B w hw }
        ∀ᶠ k in atTop, harmonicCapShell U T η₀ ξ s (H k) (hh₀ k)
          (fun w _ => x w) (α k) (Lfin n k) (b₀ k)
          (fun i => adm k i ∧ ∀ w ∉ U, ((D w).label (x w i)).1 = 0))
    (euler : ∀ n : ℕ, let U := adjointCutoff E (n:ℝ)
      ∀ᶠ k in atTop, ∀ i ∈ (fun (n : ℕ) => Finset.image tw (ρ n)) k, ∃ a d : (FinitePlace F) → ℂ,
        (∀ w ∈ U, ‖a w‖ ≤ 1 ∧ ‖d w‖ ≤ 1) ∧
        Z k i = Lfin n k i (1/2) * ∏ w ∈ U, goodEuler w (a w) (d w) (1/2))
    (norm : ∀ v ∉ E, (L v).D.μ ((D v).family.levels 0) = 1)
    (sign : ε * (∏ v ∈ E, labelSign (η v)) = 1)
    (tests : ∀ v (n : ℕ), localTestConclusion (L v).D (D v).label (L v).h
      (t v) (r v) (c v) (harmonicJointRule E c η e d v) (1 / ((n:ℝ)+1)))
    (h : ℕ → ℝ) (hK : Tendsto (fun n => ∏ j, 2*(H n j:ℝ)) atTop atTop)
    (hh : Tendsto h atTop atTop) :
    let K := fun n => ∏ j, 2*(H n j:ℝ)
    let Ω := fun n => (ρ n).image tw
    let Q := harmonicJointRule E c η e d
    let component := fun w (_ : ℕ) => x w
    ∃ (active : ℕ → ι → Prop) (cap : ℕ → ℕ), Tendsto cap atTop atTop ∧
      (∀ k i, active k i → adm k i) ∧
      let bounded := fun k i => active k i ∧
        ∀ v, ((D v).label (x v i)).1 ≤ max (cap k) (max 2 (c v + 2*r v))
      (∀ k i, i ∈ Ω k ↔ bounded k i ∧ ∀ v, Q v (twistPair (D v).label (t v) (x v i))) ∧
      ∀ T : Finset (FinitePlace F), Disjoint E T → ∀ᶠ R in atTop,
      let U := adjointCutoff E R
      let wt := fun k i => adjointMass (b₀ k i) (harmonicScale (F:=F) (H k)) U
      E ∪ T ⊆ U ∧
      (∃ S : ℕ → Finset ι, (∀ k i, i ∈ S k ↔ bounded k i ∧
          ∀ v ∉ U, ((D v).label (x v i)).1 = 0) ∧
        harmonicLocalRows L D component U (idealClassResidue F) ε K S Ω wt Z) ∧
      ∀ (χ : FinitePlace F → ℝ) (_hχ : ∀ v, |χ v| = 1) (p : FinitePlace F → ℝ[X])
        (M : FinitePlace F → ℝ), (∀ v, 0 < M v) →
        (∀ v, ∀ y : ℝ, |y| ≤ 2 → (p v).eval y ^ 2 ≤ M v) →
    let μ := fun v => (L v).pl.real {x | Q v (twistPair (D v).label (t v) x)}
    let g := fun v => (∫ t : Set.Icc (-2:ℝ) 2, ((p v).eval t.val)^2
        ∂harmonicModel (Ideal.absNorm v.maximalIdeal.asIdeal)) / M v
    let G := fun k i => ∏ v ∈ T,
      ((p v).eval (χ v * ((Real.sqrt (Ideal.absNorm v.maximalIdeal.asIdeal) +
        (Real.sqrt (Ideal.absNorm v.maximalIdeal.asIdeal))⁻¹) *
          (D v).x (component v k i))))^2 / M v
    Tendsto (fun k => ∑ i ∈ Ω k, wt k i * G k i) atTop
      (𝓝 ((∏ v ∈ E, μ v) * ∏ v ∈ T, g v)) ∧
    Lower (fun k => ∑ i ∈ harmonicFullEvent K h Ω Z k, wt k i * G k i)
      (((∏ v ∈ E, μ v) * ∏ v ∈ T, g v) / 4) := by
  intro K Ω Q component
  obtain ⟨_,active,sub,keep,cap,grow,traces⟩ := harmonic_indexed_shells H b₀ η₀ ν ρ₀ μ mass
    hm hρ₀ v u hu₀ ξ s axis ha L D x E t r c η e d adm ρ tw data hl ht hw hp hu original
    cover hh₀ α Lfin ε phase Z pos models euler
  obtain ⟨_,level,_,matchRow⟩ := harmonic_indexed_carrier L D x E t r c η e d adm ρ tw
    data hl ht hw hp hu original
  refine ⟨active,cap,grow,sub,?_⟩
  intro bounded
  have packet : ∀ k i, i ∈ Ω k ↔ bounded k i ∧ ∀ v, Q v (twistPair (D v).label (t v) (x v i)) :=
    matchRow bounded (fun k i hi => sub k i hi.1)
      (fun k i hi => ⟨keep k i hi,fun w => ((level k i hi).2.2 w).trans (le_max_right _ _)⟩)
  refine ⟨packet,?_⟩
  intro T dis
  have aux : ∀ᶠ R in atTop, T ⊆ adjointCutoff E R := by
    have all := (eventually_all_finset T).mpr
      (fun w _ => eventually_ge_atTop (adjointQ w))
    filter_upwards [all] with R hR
    intro w hw'
    exact (mem_sdiff.mp ((adjoint_cutoff_mem E R w).2.mpr
      ⟨fun he => disjoint_left.mp dis he hw',hR w hw'⟩)).1
  filter_upwards [aux,traces] with R hT hR
  intro U wt
  obtain ⟨S,ambient,rows⟩ := hR
  have hE : E ⊆ U := subset_union_left
  refine ⟨union_subset hE hT,⟨S,ambient,rows⟩,?_⟩
  intro χ hχ p M hM bound
  obtain ⟨δ,hδ,hκ,_,C,hC,count,_⟩ := ideal_class_count_normalized F
  unfold ttIdealCount at count
  obtain ⟨_,mertens⟩ := ideal_mertens_of_count hκ δ hδ hC count
  refine harmonic_polynomial_trace_quarter L D component E t Q r c (fun n => 1 / ((n:ℝ)+1))
    ε (fun w => labelSign (η w)) bounded mixed_trace_exact (fun _ => by positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat tests norm ?_ ?_ sign T dis
    (harmonic_kl_auxiliary L D E T mixed_trace_exact norm dis) χ hχ p M hM bound
    hκ δ hδ hC count mertens K h hK hh hE hT ambient packet rows
  · intro w hw' y
    simp only [Q,harmonicJointRule,if_neg hw',twistPair]
  intro w hw' y hy
  rw [show Q = harmonicJointRule E c η e d from rfl,harmonicJointRule,if_pos hw'] at hy
  exact congrArg labelSign hy.2.1

end QuadraticTwists.Hilbert.Hecke
