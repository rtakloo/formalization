import HilbertHarmonicKirillovPowers
import HilbertHarmonicPositiveSubsequence
import HilbertHarmonicIndexedPair
import HilbertHarmonicClassEuler
import HilbertHarmonicProductDisk
import HilbertHarmonicBlockSlice

/-! §22, 5057–5069. Totally real weights with arbitrary joint prescriptions.
The adjoint lift keeps its exceptional set and general fiber parameter. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Hilbert.Density
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 200000

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst
  axisMeas axisInv hHaar trace_product_haar projMeas projBorel


attribute [local instance] localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
local notation "P" => FinitePlace F
local notation "m₀" => finitePGLHaar F
variable (E : Finset (FinitePlace F)) (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (Y₀ : ∀ w : FinitePlace F, HarmonicKirillovData w)
local notation "L" => (fun w => harmonicKirillovPlace w (Y₀ w))
variable (x : ∀ w, ι → (harmonicKirillovPlace w (Y₀ w)).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (D : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y₀ w)))
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
local notation "adm" => (fun k i => harmonicArchAdmission η (Q i) (H k))
local notation "n₀" => (fun k j => 2*H k j-1)
local notation "α₀" => (fun (_ : ℕ) i w => harmonicClassAlpha w (L w) (D w) (x w i))
local notation "a₁" => (fun i w => harmonicClassFirst w (L w) (D w) (x w i))
local notation "a₂" => (fun i w => harmonicClassSecond w (L w) (D w) (x w i))
variable (G : ι → ℂ → ℂ)
local notation "inc" => (fun T (_ : ℕ) i => harmonicIncomplete T (a₁ i) (a₂ i) (G i))

theorem harmonic_totally_real_quarter {Λ Χ : Type}
    (hh₀ : ∀ k j, 2 ≤ H k j)
    (t : ∀ w, (L w).D.Ω → (L w).D.Ω)
    (r c : P → ℕ) (γ : P → Bool) (e : P → Option Bool) (d : P → Option ℕ)
    (ρ : ℕ → Finset ι) (tw : ι → ι)
    (data : ∀ w, harmonicRelativeInput w (L w) (D w) (t w) (r w))
    (hl : ∀ w ∉ E, c w = 0)
    (ht : Function.Involutive tw)
    (hw : ∀ k i, adm k i ↔ adm k (tw i))
    (classes : ∀ k i, adm k i → ∀ w, x w (tw i) = t w (x w i))
    (hu : ∀ k i, adm k i → ∀ w ∉ E, ((D w).label (x w (tw i))).1 = ((D w).label (x w i)).1)
    (original : ∀ k i, i ∈ ρ k ↔ harmonicOriginal E c γ e d adm
      (fun w i => (D w).label (x w i)) (fun w i => (D w).label (t w (x w i))) k i)
    (compatible : ∀ v ∈ E, ∃ y, (harmonicJointRule E c γ e d) v (twistPair (D v).label (t v) y))
    (h : ℕ → ℝ) (hK : Tendsto (fun (n : ℕ) => ∏ j : InfinitePlace F, 2*(H n j:ℝ)) atTop atTop) (hh : Tendsto h atTop atTop)
    (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) (ρ₀ : Measure ℝˣ)
    [∀ w, (ν w).IsHaarMeasure] [ρ₀.IsHaarMeasure]
    (μ₀ : Measure (AdeleRing (𝓞 F) F)ˣ) [μ₀.IsHaarMeasure]
    (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (hm : μ₀ (mixedIdeleStd F) = (∏ _v : InfinitePlace F, ρ₀ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)))
    (hρ₀ : ρ₀ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (v : InfinitePlace F)
    (u : Set (AdeleRing (𝓞 F) F)ˣ) (hu₀ : IsAddFundamentalDomain (Additive Fˣ) u μ₀)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
    (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (ha₀ : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
    (η₁ : Measure (TraceGroup F)) [η₁.IsHaarMeasure]
    (m : InfinitePlace F → Measure ℝˣ) [∀ j, (m j).IsHaarMeasure]
    (μ : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]
    (hm₁ : ∀ j, m j (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) =
      differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w)
    (spec : HarmonicSpectrum (traceRight m₀ η) (harmonicCuspSpace m₀ η ξ s) Q)
    (ram : ∀ k i, adm k i → {w | ((D w).label (x w i)).1 ≠ 0}.Finite)
    (prod : ∀ T : Finset P, E ⊆ T → ∀ k i, adm k i →
      (∀ w ∉ T, ((D w).label (x w i)).1 = 0) → harmonicProductDisk T η Y₀ x H D Q k i)
    (analytic : ∀ k i, adm k i →
      Differentiable ℂ (G i) ∧ ∃ c d, harmonicFullRay c d (G i) ∧
        ∀ w, harmonicNewRoots w (L w) (D w) (x w i) (c w) (d w))
    (principal : ∀ w ∉ E, ∀ β : ℂˣ,
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ) →
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ)⁻¹ →
      ∀ W : Submodule ℂ (LocalPGL (fieldAt w) → ℂ), W ≠ ⊥ →
      (∀ f ∈ W, harmonicSmoothInduced w β f) →
      (∀ g : LocalPGL (fieldAt w), ∀ f ∈ W, (fun x => f (x*g)) ∈ W) →
      ∀ f, harmonicSmoothInduced w β f → f ∈ W)
    (ind : ∀ w ∉ E, harmonicUnitaryInductionCriterion w (harmonicKirillovPlace w (Y₀ w)))
    (bern : ∀ w : P, harmonicBernsteinBound w)

    (dim : ∀ k, ∀ J : Ideal (𝓞 F), J ≠ 0 → FiniteDimensional ℂ
      (KLFixed η (harmonicArchSpace η (n₀ k)) J))
    (model : ∀ k j, harmonicDiskModel (η j) (n₀ k j))
    (R : ℕ → ι → P → ℂ → ℂ) (Z₁ : ℕ → ι → ℂ → ℂ) (z : ℕ → ι → ℂ)
    (completed : ∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw,
      harmonicIndexedEuler E H α₀ k i (R k i) (Z₁ k i) (z k i))
    (first : ∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw,
      harmonicImageMV E η ξ s L H α₀ x η₁ (fun _ => Q) m μ k i (R k i) (Z₁ k i) (z k i)
        E (inc E k i))
    (last : ∀ᶠ cut in atTop, ∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw,
      harmonicImageMV E η ξ s L H α₀ x η₁ (fun _ => Q) m μ k i (R k i) (Z₁ k i) (z k i)
        (adjointCutoff E cut) (inc (adjointCutoff E cut) k i))
    (C : ℝ) (M : ℕ) (hc : 0 ≤ C)
    (HD HX HU : ℝ)
    (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ) (A : ℝ) (ha : 0 ≤ A)
    (series : ∀ Q u, u ∈ family Q → Differentiable ℂ (full u) ∧
      ∃ a : ℕ → ℂ, a 1 = 1 ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (full u s))
    (tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        A * (Q*T^(Module.finrank ℚ F))^(adjointTZPower * (1-σ)))
    (lifts : ∀ᶠ j in atTop, adjointImageLift (Χ:=Χ) E C M HD HX HU family full
      (∏ u, 2*(H j u:ℝ)) (ρ j) tw (α₀ j))
    (f : ℕ → ℕ) (hf : StrictMono f)
    (positive : ∀ᶠ n in atTop, (∏ j, (-1:ℝ)^(H (f n) j)) *
      (∏ v ∈ E, labelSign (γ v)) = 1) :
    let K := fun n => ∏ j, 2*(H n j:ℝ)
    let c₁ := adjointFieldConstant
      (adjointMVConstant (Measure.prod (finitePGLHaar F) (Measure.pi η)) η₁
        (adjointCompleteTwo F) (idealClassResidue F)) (fun _ : InfinitePlace F => Real.pi)
    let b := ∏ v ∈ E, (L v).pl.real {x | (harmonicJointRule E c γ e d) v (twistPair (D v).label (t v) x)}
    let scal := fun n => c₁ / (∏ u, ((↑(2*H n u:ℕ):ℝ)-1))
    let lo := b * (3 / 4) ^ Fintype.card (InfinitePlace F) / (2 * c₁)
    let hi := 2 * b / c₁
    let Z := fun (_ : ℕ) i => G i (1/2)
    let Y := fun (_ : ℕ) i => G (tw i) (1/2)
    let T := harmonicFullEvent K h (fun (n : ℕ) => Finset.image tw (ρ n)) Z
    let U := harmonicFullEvent K h ρ Y
    0 < b ∧ 0 < c₁ ∧ 0 < lo ∧ 0 < hi ∧
    Tendsto (fun n => scal (f n) * (ρ (f n)).card) atTop (𝓝 b) ∧
    (∀ᶠ n in atTop, lo * K (f n) ≤ ((ρ (f n)).card:ℝ) ∧ ((ρ (f n)).card:ℝ) ≤ hi * K (f n)) ∧
    (∀ n i, i ∈ U (f n) ↔ tw i ∈ T (f n)) ∧
    Lower (fun n => scal (f n) * (U (f n)).card) (b/4) ∧
    1/4 ≤ liminf (fun n => ((U (f n)).card : ℝ) / (ρ (f n)).card) atTop := by
  have tensor (T : Finset P) (sub : E ⊆ T) (k i) (hi : adm k i)
      (off : ∀ w ∉ T, ((D w).label (x w i)).1 = 0) :=
    harmonic_product_disk T η Y₀ x H D Q k i (prod T sub k i hi off)
  have slices := (harmonic_block_slices E η Y₀ x H D Q ram tensor).1
  have disks (T : Finset P) (sub : E ⊆ T) : ∀ᶠ k in atTop,
      harmonicDiskTensors T η Y₀ x H D Q k :=
    Eventually.of_forall fun k =>
      (harmonic_block_disk_realization T η Y₀ x H D Q k spec.orth (tensor T sub k)).1
  have inputs := data
  choose χ sq sep₀ cont exh fell irr bls maps using inputs
  obtain ⟨sep,_,base,large⟩ := harmonic_disk_shell E η Y₀ x H D Q v hh₀ ξ s axis ha₀ G
    spec (fun k i hi w => slices w i k hi) analytic principal ind (fun w _ => exh w)
    irr bern dim model disks
  have hp := fun k i hi w => congrArg (D w).label (classes k i hi w)
  obtain ⟨bound,hit,_⟩ := harmonic_indexed_carrier L D x E t r c γ e d adm ρ tw
    data hl ht hw hp hu original
  have sel (k i) (hi : i ∈ ρ k) := hit k (tw i) (mem_image_of_mem tw hi)
  have rays := (harmonic_class_packet L D x E ρ tw adm (fun _ => G) analytic
    (fun k i hi => ⟨(sel k i hi).1,(sel k i hi).2.1⟩)).1
  let W := fun k => harmonicLevelSum η (n₀ k)
  let L₁ := fun cut => inc (adjointCutoff E cut)
  have paired := (harmonic_indexed_pair E η v cover ξ s axis ha₀ L D H hh₀ α₀ adm c r x
    tw ρ (inc E) η₁ W (fun _ => Q) m μ sep bound L₁ base large R Z₁ z completed first last).1
  exact harmonic_positive_subsequence (Χ:=Χ) H hh₀ L D x E t r c γ e d adm ρ tw
    data hl ht hw hp hu original compatible (fun w _ => harmonic_kirillov_mass w (Y₀ w) (D w))
    h hK hh (fun _ i => G i (1/2)) (fun _ i => G (tw i) (1/2)) (fun _ _ _ => rfl)
    η ν ρ₀ μ₀ mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ α₀ W (fun _ => Q) η₁ m μ hm₁ hμ
    (inc E) sep L₁ base large rays C M hc HD HX HU family full A ha series tz lifts paired f hf positive

end QuadraticTwists.Hilbert.Hecke
