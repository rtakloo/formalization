import HilbertHarmonicLevelQuarter
import HilbertHarmonicExactPatterns
import HilbertHarmonicKirillovExactPacket
import HilbertHarmonicBlockDisk
import HilbertHarmonicCanonicalLine
import HilbertHarmonicDivisibleQuarter

/-! §30, 7040–7058. Classical continuations at levels dividing the discriminant. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField
local notation "P" => FinitePlace ℚ
local notation "R₀" => InfinitePlace ℚ
local notation "F₀" => finitePGLHaar ℚ

open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Hilbert.Density Asymptotics
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
variable {ι : Type}

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 30000000
set_option synthInstance.maxHeartbeats 500000

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst
  axisMeas axisInv hHaar trace_product_haar projMeas projBorel


variable (N : ℕ) (D : ℤ) (hN : Squarefree N) (hD : rationalFundamental D)
local notation "S" => patternPrimes N D
local notation "E" => harmonicRatSupport N D
local notation "ι₀" => (fun p : ↥S => harmonicRatPlace (Subtype.val p))
local notation "l" => (fun v : P => N.factorization (harmonicRatNorm v))

local notation "B₀" => D.natAbs.primeFactors
local notation "W₀" => harmonicRatPlace
attribute [local instance] localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
variable (Y₀ : ∀ w : P, HarmonicKirillovData w)
local notation "M" => (fun w => harmonicKirillovPlace w (Y₀ w))

include hN in
theorem harmonic_classical_quarter {Λ : Type} (dvd : (N:ℤ) ∣ D)
    (A : ∀ v, MixedFamily v (M v)) (t : ∀ v, (M v).D.Ω → (M v).D.Ω)
    (r : P → ℕ) (data : ∀ v, harmonicRelativeInput v (M v) (A v) (t v) (r v))
    (V : ∀ v i, (M v).D.X i ≃ₗᵢ[ℂ] (M v).D.X (t v i))
    (un : ∀ v (hd : ¬ (harmonicRatNorm v:ℤ) ∣ D) i m z,
      (M v).D.ρ (t v i) ((M v).H.e (projAt v m)) (V v i z) =
      harmonicRatUnram v (harmonic_rat_unit D hD v hd).unit m.val.det •
        V v i ((M v).D.ρ i ((M v).H.e (projAt v m)) z))
    (ram : ∀ p (hp : p ∈ B₀),
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      ∀ i m z, (M (W₀ p)).D.ρ (t (W₀ p) i) ((M (W₀ p)).H.e (projAt (W₀ p) m)) (V (W₀ p) i z) =
      harmonicPadicChar hD hp ((harmonic_completion (p:=p)).choose m.val.det) •
        V (W₀ p) i ((M (W₀ p)).D.ρ i ((M (W₀ p)).H.e (projAt (W₀ p) m)) z))

    (H : ℕ → InfinitePlace ℚ → ℕ)
    (x : ∀ v, ι → (M v).D.Ω)
    (H_eq : ∀ n j, H n j = n+2)
  (η : InfinitePlace ℚ → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (ν : ∀ w : FinitePlace ℚ, Measure (fieldAt w)ˣ) (ρ₀ : Measure ℝˣ)
    [∀ w, (ν w).IsHaarMeasure] [ρ₀.IsHaarMeasure]
    (μ₀ : Measure (AdeleRing (𝓞 ℚ) ℚ)ˣ) [μ₀.IsHaarMeasure]
    (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (hm : μ₀ (mixedIdeleStd ℚ) = (∏ _v : InfinitePlace ℚ, ρ₀ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)))
    (hρ₀ : ρ₀ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (v : InfinitePlace ℚ)
    (u : Set (AdeleRing (𝓞 ℚ) ℚ)ˣ) (hu₀ : IsAddFundamentalDomain (Additive ℚˣ) u μ₀)

    (cover : ∀ w : FinitePlace ℚ, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 ℚ) → w ∈ E)
    (ξ : Measure (AdeleRing (𝓞 ℚ) ℚ)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 ℚ) ℚ)) (axis : IsAddFundamentalDomain ℚ s ξ)
    (ha₀ : ξ (stdBox ℚ) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 ℚ)):ℝ))⁻¹)
    (η₁ : Measure (TraceGroup ℚ)) [η₁.IsHaarMeasure]
    (m : InfinitePlace ℚ → Measure ℝˣ) [∀ j, (m j).IsHaarMeasure]
    (μ : ∀ w : FinitePlace ℚ, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]
    (hm₁ : ∀ j, m j (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) =
      differentScale (localExponent (differentIdeal ℤ (𝓞 ℚ))) w)
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume F₀ η)))
    (spec : HarmonicSpectrum (traceRight F₀ η) (harmonicCuspSpace F₀ η ξ s) Q)
    (slices : ∀ w i k, harmonicArchAdmission η (Q i) (H k) →
      harmonicHasSlice w (M w) F₀ η (Q i) (x w i))
    (h : ℕ → ℝ) (hh : Tendsto h atTop atTop)
    (ind : ∀ w, harmonicUnitaryInductionCriterion w (M w))
    (principal : ∀ (w : P) (β : ℂˣ),
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ) →
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ)⁻¹ →
      ∀ Y : Submodule ℂ (LocalPGL (fieldAt w) → ℂ), Y ≠ ⊥ →
      (∀ f ∈ Y, harmonicSmoothInduced w β f) →
      (∀ g : LocalPGL (fieldAt w), ∀ f ∈ Y, (fun x => f (x*g)) ∈ Y) →
      ∀ f, harmonicSmoothInduced w β f → f ∈ Y)
    (model : ∀ n j, harmonicDiskModel (η j) (2*(n+1)+1))
    (bern : ∀ w : P, harmonicBernsteinBound w)
    (dim : ∀ k, ∀ J : Ideal (𝓞 ℚ), J ≠ 0 → FiniteDimensional ℂ
      (KLFixed η (harmonicArchSpace η (fun j => 2*H k j-1)) J))
    (tensor : ∀ T : Finset P, E ⊆ T → ∀ k i, harmonicArchAdmission η (Q i) (H k) →
      (∀ w ∉ T, ((A w).label (x w i)).1 = 0) → harmonicBlockDisk T η Y₀ x H A Q k i)
    (G : ι → ℂ → ℂ)
    (full : ∀ n i, harmonicArchAdmission η (Q i) (H n) →
      Differentiable ℂ (G i) ∧ ∃ c d : P → ℂ, harmonicFullRay c d (G i) ∧
        ∀ w, harmonicNewRoots w (M w) (A w) (x w i) (c w) (d w)) :
    ∃ s₀ : ℕ → Finset ι,
      (∀ n i, i ∈ s₀ n ↔ harmonicArchAdmission η (Q i) (H n) ∧
        ∀ w, ((A w).label (x w i)).1 = l w) ∧
    ∃ (tw : ι → ι) (χ : ℤˣ) (f : TraceQuotient ℚ → ℂ)
      (U : Lp ℂ 2 (traceVolume F₀ η) ≃ₗᵢ[ℂ] Lp ℂ 2 (traceVolume F₀ η)),
      Function.Involutive tw ∧ Function.Involutive U ∧
      (∀ i z, U z ∈ Q (tw i) ↔ z ∈ Q i) ∧
      (∀ z, ∀ᵐ y ∂traceVolume F₀ η, U z y = f y * z y) ∧
      (∀ y : (AdeleRing (𝓞 ℚ) ℚ)ˣ, f (leftProjection (diagonalPGL ℚ).range (mellinRepresentative y)) =
        (harmonicIdeleClass hD v (y:mellinClass ℚ)).val) ∧
      (∀ k i, (fun n i => harmonicArchAdmission η (Q i) (H n)) k i → (fun n i => harmonicArchAdmission η (Q i) (H n)) k (tw i)) ∧
      (∀ k i, (fun n i => harmonicArchAdmission η (Q i) (H n)) k i → ∀ w, x w (tw i) = t w (x w i)) ∧
      (χ:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p) ∧
    let F := fun (n : ℕ) (i : ι) (z : ℂ) => G (tw i) (z - (((n+1:ℕ):ℂ)+1/2))
    let K := fun n => ∏ u, 2*(H n u:ℝ)
    let cut := fun n : ℕ => 2*((n:ℝ)+2)
    (∀ n, ∀ i ∈ s₀ n, harmonicLineContinuation η N D M A x i (n+1) (F n i) ∧
      F n i ((n:ℂ)+2) = G (tw i) (1/2)) ∧
    (∀ ρ : ℕ → Finset ι, (∀ n, ρ n ⊆ s₀ n) → ∀ J : ℕ → ι → ℂ → ℂ,
      (∀ n, ∀ i ∈ ρ n, harmonicLineContinuation η N D M A x i (n+1) (J n i)) →
      (∀ n, ∀ i ∈ ρ n, J n i = F n i ∧
        ((-1:ℤ)^(n+2)*D < 0 → J n i ((n:ℂ)+2) = 0)) ∧
      ∀ b h', harmonicFullEvent b h' ρ (fun n i => J n i ((n:ℂ)+2)) =
        harmonicFullEvent b h' ρ (fun _ i => G (tw i) (1/2))) ∧
    ∀
    (_family : harmonicExactFamily N D Y₀ A x K s₀ Λ)
    (D₀ : ℕ → ι → P → ℂ → ℂ) (L : ℕ → ι → ℂ → ℂ) (c : ℕ → ι → ℂ)
    (_completed : ∀ᶠ k in atTop, ∀ i ∈ (s₀ k).image tw,
      harmonicIndexedEuler E H (fun (_ : ℕ) i w => harmonicClassAlpha w (M w) (A w) (x w i)) k i (D₀ k i) (L k i) (c k i))
    (_first : ∀ᶠ k in atTop, ∀ i ∈ (s₀ k).image tw,
      harmonicImageMV E η ξ s M H (fun (_ : ℕ) i w => harmonicClassAlpha w (M w) (A w) (x w i))
        x η₁ (fun _ => Q) m μ k i (D₀ k i) (L k i) (c k i) E ((fun T i => harmonicIncomplete T
          (fun w => harmonicClassFirst w (M w) (A w) (x w i))
          (fun w => harmonicClassSecond w (M w) (A w) (x w i)) (G i)) E i))
    (_last : ∀ᶠ cut in atTop, ∀ᶠ k in atTop, ∀ i ∈ (s₀ k).image tw,
      harmonicImageMV E η ξ s M H (fun (_ : ℕ) i w => harmonicClassAlpha w (M w) (A w) (x w i))
        x η₁ (fun _ => Q) m μ k i (D₀ k i) (L k i) (c k i)
        (adjointCutoff E cut) ((fun T i => harmonicIncomplete T
          (fun w => harmonicClassFirst w (M w) (A w) (x w i))
          (fun w => harmonicClassSecond w (M w) (A w) (x w i)) (G i)) (adjointCutoff E cut) i)),
    ∀ g : ℕ → ℕ, StrictMono g → (∀ j, 0 < (-1:ℤ)^(g j+2)*D) →
    (∀ J : ℕ → ι → ℂ → ℂ, (∀ n, ∀ i ∈ s₀ n,
      harmonicLineContinuation η N D M A x i (n+1) (J n i)) →
      1/4 ≤ liminf (fun j => ((harmonicFullEvent cut h s₀
        (fun n i => J n i ((n:ℂ)+2)) (g j)).card : ℝ) / (s₀ (g j)).card) atTop) ∧
    ∀ ε : ↥N.primeFactors → ℤˣ,
      let ρ := fun k => (s₀ k).filter (fun i => ∀ p : ↥N.primeFactors,
        squarefreeUnit ((A (W₀ p.val)).label (x (W₀ p.val) i)).2 = ε p)
      (∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ᶠ j in atTop,
        lo * cut (g j) ≤ ((ρ (g j)).card : ℝ) ∧ ((ρ (g j)).card : ℝ) ≤ hi * cut (g j)) ∧
      ∀ J : ℕ → ι → ℂ → ℂ, (∀ n, ∀ i ∈ ρ n,
        harmonicLineContinuation η N D M A x i (n+1) (J n i)) →
        1/4 ≤ liminf (fun j => ((harmonicFullEvent cut h ρ
          (fun n i => J n i ((n:ℂ)+2)) (g j)).card : ℝ) / (ρ (g j)).card) atTop := by
  let α₀ := fun (_ : ℕ) i w => harmonicClassAlpha w (M w) (A w) (x w i)
  let adm := fun n i => harmonicArchAdmission η (Q i) (H n)
  let inc := fun T i => harmonicIncomplete T
      (fun w => harmonicClassFirst w (M w) (A w) (x w i))
      (fun w => harmonicClassSecond w (M w) (A w) (x w i)) (G i)
  let K₀ := fun n => ∏ j, 2 * (H n j:ℝ)
  have build (T : Finset P) (ht : E ⊆ T) (k) :=
    (harmonic_block_disk_realization T η Y₀ x H A Q k spec.orth (tensor T ht k)).2
  have realize : ∀ T : Finset P, E ⊆ T → ∀ B, ∀ᶠ k in atTop,
      harmonicFiniteRealization T η Y₀ x H A Q B k :=
    fun T ht B => Eventually.of_forall (fun n => build T ht n B)
  have real₀ := fun n => build E (Subset.refl E) n (fun w _ => (M w).B)
  obtain ⟨norm,s₀,original,_,_,_⟩ := harmonic_kirillov_exact_packet N D hN hD η Y₀ A t r data
    H H_eq x Q ξ s spec slices model bern dim real₀
  obtain ⟨σ,hb,hs,phase⟩ := harmonic_pattern_phases N D hN hD
  let lab := fun (_ : ℕ) i p => squarefreeUnit ((A (ι₀ p)).label (x (ι₀ p) i)).2
  let χ := ∏ w ∈ E, σ w
  have hχ := (harmonic_pattern_eligibility N D hN hD σ hb hs s₀ lab).1
  have localInputs := data
  choose χ₀ sq₀ sep₀ cont exh fell irr bls maps using localInputs
  obtain ⟨tw,f,U,ψ,ht,iu,mem,mul,tor,un',ram',_,component,classes,hw,hp,away⟩ :=
    harmonic_arch_classes D hD η v Q ξ s spec M A t irr V un ram x H slices sep₀
  have hu := fun n i a w (hw' : w ∉ E) => away n i a w (harmonic_rat_away N D hN hD w hw')
  refine ⟨s₀,original,tw,χ,f,U,ht,iu,mem,mul,tor,fun n i => (hw n i).mp,classes,hχ,?_⟩
  intro F K cut
  have sel (n) (i) (hi : i ∈ s₀ n) : adm n (tw i) ∧
      ∀ w ∉ E, ((A w).label (x w (tw i))).1 = 0 := by
    obtain ⟨a,b⟩ := (original n i).mp hi
    exact ⟨(hw n i).mp a,fun w h' => (hu n i a w h').trans
      ((b w).trans (harmonic_rat_outside N D hN hD w h'))⟩
  have disk (k j) : harmonicDiskModel (η j) (2*H k j-1) := by
    rw [H_eq,show 2*(k+2)-1 = 2*(k+1)+1 by omega]
    exact model k j
  have admiss (w : E) (i) := harmonic_bernstein_transport w.val (M w.val) (bern w.val) i (irr _ i)
  obtain ⟨line,same⟩ := harmonic_canonical_line η N D hN hD Y₀ A x H H_eq Q spec s₀ original
    real₀ v exh fell irr ind principal admiss disk (fun n i a w => slices w i n a)
    χ hχ tw t classes V un ram (fun n i => (hw n i).mp) G full
  refine ⟨fun n i hi => ⟨(line n i hi).1,(line n i hi).2.1⟩,?_,?_⟩
  · intro ρ sub J hJ
    refine ⟨?_,same ρ sub J hJ⟩
    intro n i hi
    obtain ⟨_,_,_,zero,unique⟩ := line n i (sub n hi)
    have eq := unique _ (hJ n i hi)
    refine ⟨eq,fun hn => ?_⟩
    rw [eq]
    apply zero
    rcases Int.units_eq_one_or (patternRoot χ (n+1) * ∏ p, lab n i p) with pos|neg
    · exact (not_lt_of_ge hn.le ((harmonic_divisible_phase N D hD dvd χ hχ (lab n i) n).mp pos)).elim
    exact neg
  intro familyData D₀ L c completed first last
  obtain ⟨lift,cusp,central₀,cond,family,C,g,d,F,B,dihedral,ramified,univLaw,analytic,gpos,bpos,
    series,tz⟩ := familyData
  have hh₀ (k j) : 2 ≤ H k j := by rw [H_eq]; omega
  have vol : (ξ.restrict s).real Set.univ = 1 := by
    simp [measureReal_def,trace_domain_mass_one ξ ha₀ axis]
  have level (k) (w : P) (_ : w ∉ E) (J : Ideal (𝓞 ℚ)) :
      harmonicLevelBound w η (fun j => 2*H k j-1) J ⊤ := by
    have hj : 1 < 2*H k v-1+1 := by have := hh₀ k v; omega
    exact harmonic_spectral_bound w η (fun j => 2*H k j-1) J ξ axis vol v hj Q spec (M w) (A w)
      (fun i a => ⟨x w i,slices w i k a⟩)
  obtain ⟨sepBlock,_,base,large⟩ := harmonic_uniform_shell E η Y₀ x H A Q v hh₀ ξ s axis ha₀ G
    spec (fun n i a w => slices w i n a) full (fun w _ => principal w) (fun w _ => ind w)
    (fun w _ => exh w) irr bern dim disk level realize
  let W := fun n => harmonicLevelSum η (fun j => 2*H n j-1)
  let block := fun (_ : ℕ) => Q
  let L₀ := fun (_ : ℕ) => inc E
  let L₁ := fun R (_ : ℕ) => inc (adjointCutoff E R)
  have bound := harmonic_class_carrier N D hN hD σ hb hs M A t irr V un ram x adm s₀
    original tw ht hw classes r data
  have sq (w : P) (z : (fieldAt w)ˣ) : ψ w z.val ^ 2 = 1 :=
    (component w).1 _ z.ne_zero
  have act : ∀ w i g z, (M w).D.ρ (t w i) (originalEquiv w (M w) g) (V w i z) =
      harmonicLocalDet ((ψ w).toMonoidHom.comp (Units.coeHom _)) (sq w) g •
        V w i ((M w).D.ρ i (originalEquiv w (M w) g) z) := by
    intro w i g z
    obtain ⟨a,rfl⟩ := (pglAtHomeo w).surjective g
    obtain ⟨b,rfl⟩ := Quotient.exists_rep a
    have eq (a : ProjectiveAt w) : originalEquiv w (M w) (pglAtHomeo w a) = (M w).H.e a := by
      change (M w).H.e ((pglAtHomeo w).symm (pglAtHomeo w a)) = _
      rw [Homeomorph.symm_apply_apply]
    rw [eq]
    exact (component w).2 i b z
  have hK : Tendsto (fun n => ∏ j : R₀, 2*(H n j:ℝ)) atTop atTop := by
    letI : Unique R₀ := ⟨⟨Rat.infinitePlace⟩,fun _ => Subsingleton.elim _ _⟩
    simp only [Fintype.prod_unique,H_eq,Nat.cast_add,Nat.cast_ofNat]
    refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have estimates := (harmonic_squarefree_lifts N D hN hD M A t V un x adm s₀ original tw ht
    classes (harmonicRamifiedTwist M) (harmonic_no_squarefree_twist N hN M A irr)
    K₀ hK lift cusp dihedral ramified central₀ cond family univLaw C g d F analytic gpos B bpos
    series tz).2
  have fullRay := (harmonic_class_packet M A x E s₀ tw adm (fun _ => G) full sel).1
  have onePair := (harmonic_indexed_pair E η v cover ξ s axis ha₀ M A H hh₀ α₀ adm l r x
    tw s₀ L₀ η₁ W block m μ sepBlock bound L₁ base large D₀ L c completed first last).1
  let Z := fun (_ : ℕ) i => G i (1/2)
  let Y := fun (_ : ℕ) i => G (tw i) (1/2)
  have central : ∀ n, ∀ i ∈ s₀ n, Z n (tw i) = Y n i := fun _ _ _ => rfl
  intro g hg pos
  let e : ↥S → ℤˣ := fun _ => 1
  have weight : K = cut := by
    letI : Unique R₀ := ⟨⟨Rat.infinitePlace⟩,fun _ => Subsingleton.elim _ _⟩
    funext n
    simp only [K,cut,Fintype.prod_unique,H_eq,Nat.cast_add,Nat.cast_ofNat]
  have estimates₀ := estimates e
  rw [harmonic_divisible_row N D dvd] at estimates₀
  have whole : ∀ J : ℕ → ι → ℂ → ℂ, (∀ n, ∀ i ∈ s₀ n,
      harmonicLineContinuation η N D M A x i (n+1) (J n i)) →
      1/4 ≤ liminf (fun j => ((harmonicFullEvent cut h s₀
        (fun n i => J n i ((n:ℂ)+2)) (g j)).card : ℝ) / (s₀ (g j)).card) atTop := by
    intro J hJ
    rw [same s₀ (fun _ => Subset.refl _) J hJ cut h]
    have quarter := harmonic_rational_quarter (Λ:=Λ) (Χ:=Unit) N D hN hD M A t r data ψ sq V act
      un' (fun p hp => ram' ⟨p,hp⟩) H hh₀ x adm s₀ tw ht hw hp hu original norm H_eq hK
      η ν ρ₀ μ₀ mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ α₀ W block η₁ m μ hm₁ hμ L₀ sepBlock
      L₁ base large h hh Z Y χ hχ e (estimates e)
    simp only [harmonic_divisible_row N D dvd] at quarter
    rw [← weight]
    exact quarter central fullRay onePair g hg
      (fun j => (harmonic_divisible_phase N D hD dvd χ hχ e (g j)).mpr (pos j))
  refine ⟨whole,?_⟩
  intro ε ρ
  obtain ⟨size,quarter⟩ := harmonic_level_quarter (Λ:=Λ) (Χ:=Unit) N D hN hD dvd ε
    M A t r data ψ sq V act un' (fun p hp => ram' ⟨p,hp⟩) H hh₀ x adm s₀ tw ht hw hp hu
    original norm H_eq hK η ν ρ₀ μ₀ mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ α₀ W block η₁
    m μ hm₁ hμ L₀ sepBlock L₁ base large h hh Z Y estimates₀ central fullRay onePair g hg pos
  refine ⟨size,?_⟩
  intro J hJ
  rw [same ρ (fun _ => filter_subset _ _) J hJ cut h]
  exact quarter

end QuadraticTwists.Hilbert.Hecke
