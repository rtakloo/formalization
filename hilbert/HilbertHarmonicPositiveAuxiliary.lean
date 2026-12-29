import HilbertHarmonicJointAuxiliary
import HilbertHarmonicPolynomialShells

/-! §29, 6988–6997. A single coefficient choice for all test replacements
and every positive subsequence of the original exact-level family. -/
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

theorem harmonic_positive_auxiliary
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
    (model : ∀ k j, harmonicDiskModel (η j) (n₀ k j)) :
    let W := fun k => harmonicLevelSum η (n₀ k)
    let occ := harmonicCoefficientAt η ξ s L x H α₀ W (fun _ => Q)
    ∃ a : ℕ → ι → Finset P → ℂ,
    (∀ k i U, (∃ z, occ k i U z) → occ k i U (a k i U)) ∧
    (∀ k i U, (¬ ∃ z, occ k i U z) → a k i U = 0) ∧
    (∀ k i U z, occ k i U z → ‖a k i U‖^2 = ‖z‖^2) ∧
    (∀ U : Finset P, E ⊆ U → ∀ B : ∀ w ∈ U, SpectralTest (L w).D (L w).h,
      ∃ R : U → ℕ, ∀ w : U, ∀ y, (B w.val w.property).A y ≠ 0 →
        ((D w.val).label y).1 ≤ R w) ∧
    ∀ f : ℕ → ℕ, StrictMono f →
    (∀ᶠ n in atTop, (∏ j, (-1:ℝ)^(H (f n) j)) * (∏ v ∈ E, labelSign (γ v)) = 1) →
    ∃ ε : ℝ, ε * (∏ v ∈ E, labelSign (γ v)) = 1 ∧
    (∀ᶠ n in atTop, (∏ j, (-1:ℝ)^((2*H (f n) j-1+1)/2)) = ε) ∧
    let b₀ := fun k i U => ‖a (f k) i U‖^2
    let Z := fun (_ : ℕ) i => G i (1/2)
    let K := fun n => ∏ j, 2*(H (f n) j:ℝ)
    let Ω := fun n => (ρ (f n)).image tw
    let Q := harmonicJointRule E c γ e d
    let component := fun w (_ : ℕ) => x w
    ∃ (active : ℕ → ι → Prop) (cap : ℕ → ℕ), Tendsto cap atTop atTop ∧
      (∀ k i, active k i → adm (f k) i) ∧
      let bounded := fun k i => active k i ∧
        ∀ v, ((D v).label (x v i)).1 ≤ max (cap k) (max 2 (c v + 2*r v))
      (∀ k i, i ∈ Ω k ↔ bounded k i ∧ ∀ v, Q v (twistPair (D v).label (t v) (x v i))) ∧
      ∀ T : Finset (FinitePlace F), Disjoint E T → ∀ᶠ R in atTop,
      let U := adjointCutoff E R
      let wt := fun k i => adjointMass (b₀ k i) (harmonicScale (F:=F) (H (f k))) U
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
    Lower (fun k => ∑ i ∈ harmonicFullEvent K (h ∘ f) Ω Z k, wt k i * G k i)
      (((∏ v ∈ E, μ v) * ∏ v ∈ T, g v) / 4) := by
  intro W occ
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
  obtain ⟨sep,raw,base,large⟩ := harmonic_disk_shell E η Y₀ x H D Q v hh₀ ξ s axis ha₀ G
    spec (fun k i hi w => slices w i k hi) analytic principal ind (fun w _ => exh w)
    irr bern dim model disks
  have hp := fun k i hi w => congrArg (D w).label (classes k i hi w)
  obtain ⟨_,hit,_⟩ := harmonic_indexed_carrier L D x E t r c γ e d adm ρ tw
    data hl ht hw hp hu original
  have sel (k i) (hi : i ∈ ρ k) := hit k (tw i) (mem_image_of_mem tw hi)
  have restore := (harmonic_class_packet L D x E ρ tw adm (fun _ => G) analytic
    (fun k i hi => ⟨(sel k i hi).1,(sel k i hi).2.1⟩)).2
  obtain ⟨a,selA,zero,eq,_⟩ := harmonic_joint_shells E η v cover ξ s axis ha₀
    L x H α₀ W (fun _ => Q) D hh₀ adm (inc E) sep (fun R => inc (adjointCutoff E R)) base large
  have cov (U : Finset P) (sub : E ⊆ U) (w : P)
      (hw : w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F)) : w ∈ U := sub (cover w hw)
  have models (U : Finset P) (sub : E ⊆ U) :=
    (harmonic_base_models U η v (cov U sub) ξ s axis ha₀ L x H α₀ W (fun _ => Q)
      D hh₀ adm (inc U) (raw U sub) a (fun k i => selA k i U) (fun k i => eq k i U)).1
  refine ⟨a,selA,zero,eq,?_,?_⟩
  · intro U sub B
    let T := fun w hw => { L w with B := B w hw }
    let DT : ∀ w hw, MixedFamily w (T w hw) := fun w _ =>
      ⟨(D w).label,(D w).x,(D w).family,(D w).unram⟩
    obtain ⟨k,hk⟩ := (models U sub B).exists
    exact (harmonic_cap_shell U T η v (cov U sub) ξ s axis ha₀ DT (H k) (hh₀ k)
      (fun w _ => x w) (α₀ k) (inc U k) (fun i V => ‖a k i V‖^2)
      (fun i => adm k i ∧ ∀ w ∉ U, ((D w).label (x w i)).1 = 0) hk).1
  intro f hf positive
  have grow := hf.tendsto_atTop
  let σ := ∏ v ∈ E, labelSign (γ v)
  obtain ⟨j,hj⟩ := positive.exists
  let ε := ∏ u, (-1:ℝ)^(H (f j) u)
  have sign : ε * σ = 1 := hj
  have phase : ∀ᶠ n in atTop, (∏ u, (-1:ℝ)^((2*H (f n) u-1+1)/2)) = ε := by
    filter_upwards [positive] with n hn
    apply mul_right_cancel₀ (right_ne_zero_of_mul_eq_one sign)
    refine Eq.trans ?_ (hn.trans sign.symm)
    refine congrArg (· * σ) (prod_congr rfl fun u _ => ?_)
    have h₀ := hh₀ (f n) u
    rw [show (2*H (f n) u-1+1)/2 = H (f n) u by omega]
  refine ⟨ε,sign,phase,?_⟩
  intro b₀ Z
  have tests (w) (n : ℕ) := harmonic_joint_strict w (L w) (D w) (t w) (r w) (c w)
    (harmonicJointRule E c γ e d w) (data w) (harmonic_joint_fixed E c γ e d hl w)
    (1 / ((n:ℝ)+1)) (by positivity)
  refine harmonic_polynomial_shells (H ∘ f) b₀ η ν ρ₀ μ₀ mass hm hρ₀ v u hu₀ ξ s axis ha₀
    L D x E t r c γ e d (adm ∘ f) (ρ ∘ f) tw data hl ht
    (fun k => hw (f k)) (fun k => hp (f k)) (fun k => hu (f k)) (fun k => original (f k))
    cover (fun k => hh₀ (f k)) (α₀ ∘ f) (fun n : ℕ => inc (adjointCutoff E (n:ℝ)) ∘ f)
    ε phase Z (fun _ _ _ => sq_nonneg _) ?_ ?_
    (fun w _ => harmonic_kirillov_mass w (Y₀ w) (D w)) sign tests
    (h ∘ f) (hK.comp grow) (hh.comp grow)
  · intro n U B
    exact grow.eventually (models U subset_union_left B)
  intro n U
  refine Eventually.of_forall fun k i hi => ?_
  have inside (j) (hj : j ∈ (ρ (f k)).image tw) :
      adm (f k) j ∧ ∀ w ∉ U, ((D w).label (x w j)).1 = 0 :=
    ⟨(hit (f k) j hj).1,fun w hw' => (hit (f k) j hj).2.1 w
      (fun he => hw' (mem_union_left _ he))⟩
  have back := (restore U (f k) _ inside i hi).2.2.2.2.1
  refine ⟨a₁ i,a₂ i,fun w _ => harmonic_new_bounds w (L w) (D w) (x w i)
    (harmonic_class_roots w (L w) (D w) (x w i)),back _ ?_⟩
  norm_num

end QuadraticTwists.Hilbert.Hecke
