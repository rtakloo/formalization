import HilbertHarmonicPositiveAuxiliary
import HilbertHarmonicUnsignedContinuous
import HilbertHarmonicUnsignedShell

/-! §29, lines 7008–7015. On the full sequence, occurrence coefficients
on the twist image yield the product law for signed Hecke coordinates. -/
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

open Polynomial QuadraticTwists.Arithmetic.Transfer QuadraticTwists.Typical

theorem harmonic_image_means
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
    (compatible : ∀ w ∈ E, ∃ y, harmonicJointRule E c γ e d w (twistPair (D w).label (t w) y))
    (hK : Tendsto (fun (n : ℕ) => ∏ j : InfinitePlace F, 2*(H n j:ℝ)) atTop atTop)
    (v : InfinitePlace F)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
    (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (ha₀ : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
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
    (scale : ℕ → ℝ)
    (transfer :
      let W := fun k => harmonicLevelSum η (n₀ k)
      let occ := harmonicCoefficientAt η ξ s L x H α₀ W (fun _ => Q)
      ∀ a : ℕ → ι → Finset P → ℂ,
      (∀ k i U z, occ k i U z → ‖a k i U‖^2 = ‖z‖^2) →
      let Ω := fun n => (ρ n).image tw
      let m := fun n i U => adjointMass (fun T => ‖a n i T‖^2) (harmonicScale (F:=F) (H n)) U
      ∀ ε : ℝ, 0 < ε → ∀ᶠ cut in atTop, ∀ᶠ n in atTop,
        ∀ u : ι → ℂ, (∀ i ∈ Ω n, ‖u i‖ ≤ 1) →
          ‖(scale n:ℂ) * ∑ i ∈ Ω n, u i -
            ∑ i ∈ Ω n, u i * (m n i (adjointCutoff E cut):ℂ)‖ < ε) :
    let Ω := fun n => (ρ n).image tw
    ∀ T : Finset (FinitePlace F), Disjoint E T →
    ∀ θ : FinitePlace F → ℝ, (∀ w, |θ w| = 1) →
    let y : ℕ → ι → T → Set.Icc (-2:ℝ) 2 := fun _ i w =>
      Set.projIcc (-2:ℝ) 2 (by norm_num)
        (θ w.val * harmonicEigen w.val (L w.val) (D w.val) (x w.val i))
    let νT := Measure.pi fun w : T => harmonicModel (Ideal.absNorm w.val.maximalIdeal.asIdeal)
    IsProbabilityMeasure νT ∧
    ∀ f : C((T → Set.Icc (-2:ℝ) 2),ℝ),
      Tendsto (fun n => ∑ i ∈ Ω n, (1 / (Ω n).card:ℝ) * f (y n i)) atTop
        (𝓝 (∫ x, f x ∂νT)) := by
  intro Ω
  let W := fun k => harmonicLevelSum η (n₀ k)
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
  let K := fun n => ∏ j, 2*(H n j:ℝ)
  obtain ⟨_,event,_,selected⟩ := harmonic_indexed_carrier L D x E t r c γ e d adm ρ tw
    data hl ht hw hp hu original
  obtain ⟨a,_,_,eq,active,sub,hit,cap,_,products⟩ := harmonic_unsigned_shells
    E η v cover ξ s axis ha₀ L x H α₀ W (fun _ => Q) D hh₀ adm (inc E) sep
    (fun R => inc (adjointCutoff E R)) base large Ω r c event
  let eligible := fun n i => active n i ∧ ∀ w, ((D w).label (x w i)).1 ≤
    max (cap n) (max 2 (c w + 2*r w))
  have select := selected eligible (fun n i hi => sub n i hi.1)
    (fun n i hi => ⟨hit n i hi,fun w => ((event n i hi).2.2 w).trans (le_max_right _ _)⟩)
  let m := fun n i U => adjointMass (fun T => ‖a n i T‖^2) (harmonicScale (F:=F) (H n)) U
  refine harmonic_unsigned_continuous L D (fun w _ => x w) E t (harmonicJointRule E c γ e d)
    r c data (harmonic_joint_fixed E c γ e d hl) compatible
    (fun w _ => harmonic_kirillov_mass w (Y₀ w) (D w)) ?_ K hK Ω eligible m select
    products scale (transfer a eq)
  intro w hw' y
  simp only [harmonicJointRule,if_neg hw',twistPair]

end QuadraticTwists.Hilbert.Hecke
