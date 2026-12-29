import HilbertHarmonicCompatibleQuarter
import HilbertHarmonicAllClassicalQuarter

/-! §30, lines 7036–7046. Intrinsic signed newform counts for arbitrary
overlap, with the threshold evaluated at classical weight. -/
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

local notation "Cχ" => mellinClass ℚ →* ℂˣ

local notation "Forms" => ({z : ℂ // 0 < Complex.im z} → ℂ)

set_option maxRecDepth 6000
local notation "extU" => harmonicUpperExtension

theorem harmonic_tuple_negative (χ : ℤˣ)
    (hc : (χ:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p))
    (δ : ↥N.primeFactors → ℤˣ) (k : ℕ)
    (hn : ¬ (-1:ℤ)^(k+2) * (Int.sign D * rationalKronecker D (∏ p ∈ S, p) *
        ((∏ p, harmonicResidualSigns N D δ p : ℤˣ):ℤ)) = 1) :
    patternRoot χ (k+1) * ∏ p, harmonicResidualSigns N D δ p = -1 := by
  apply (Int.units_eq_one_or _).resolve_left
  intro eq
  apply hn
  rw [← hc]
  rw [patternRoot,mul_assoc] at eq
  simpa only [Units.val_mul,Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one] using
    congrArg Units.val eq

include hN in
theorem harmonic_full_tuple_quarter {Λ : Type}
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
    (support : ∀ k i, harmonicArchAdmission η (Q i) (H k) →
      {w | ((A w).label (x w i)).1 ≠ 0}.Finite)
    (h₀ : ℝ → ℝ) (hh₀ : Tendsto h₀ atTop atTop)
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
    (products : ∀ T : Finset P, E ⊆ T → ∀ k i, harmonicArchAdmission η (Q i) (H k) →
      (∀ w ∉ T, ((A w).label (x w i)).1 = 0) → harmonicProductDisk T η Y₀ x H A Q k i)
    (G : ι → ℂ → ℂ)
    (input : ∀ n i, harmonicArchAdmission η (Q i) (H n) →
      Differentiable ℂ (G i) ∧ ∃ c d : P → ℂ, harmonicFullRay c d (G i) ∧
        ∀ w, harmonicNewRoots w (M w) (A w) (x w i) (c w) (d w))
    (Γ : Type) [Group Γ] [Countable Γ] [MeasurableSpace Γ]
    [MulAction Γ ℂ] [MeasurableSMul Γ ℂ] (vol : Measure ℂ) [SMulInvariantMeasure Γ ℂ vol]
    (eff : harmonicEffectiveLevel Γ N) (dom : Set ℂ) (hs : IsFundamentalDomain Γ dom vol)
    (tiles : ∀ p : ℕ, p.Prime → p ∣ N → harmonicPrimeTiling Γ vol p (N/p))
    (int : ∀ n f a, harmonicNormalizedCusp N (2*(n+2)) f a →
      ∀ p : ℕ, p.Prime → p ∣ N → ∀ g : harmonicCuspSubspace (N/p) n,
        IntegrableOn (harmonicPetersson (n+1) (extU f) (extU g.val)) dom vol ∧
        IntegrableOn (harmonicPetersson (n+1) (extU f) (fun z => extU g.val (p*z))) dom vol) :
    let U := fun n => harmonicPeterssonNew N n (vol.restrict dom)
    let eig := fun i p => (harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p)) (x (W₀ p) i):ℂ)
    ∀ (_adel : ∀ n f b, harmonicClassicalNew N n (U n) f b →
      ∃ i, harmonicArchAdmission η (Q i) (fun _ => n+2) ∧
        (∀ w, ((A w).label (x w i)).1 = l w) ∧
        ∀ᶠ p : ℕ in cofinite, p.Prime → ¬ p ∣ N →
          b p = (p:ℂ)^(n+1) * (Real.sqrt p:ℂ) * eig i p)
    (_mult : ∀ n f g b c, harmonicClassicalNew N n (U n) f b → harmonicClassicalNew N n (U n) g c →
      (∀ᶠ p : ℕ in cofinite, p.Prime → ¬ p ∣ N → b p = c p) → f = g),
    let h := fun n : ℕ => h₀ (2*((n:ℝ)+2))
    ∃ s₀ : ℕ → Finset ι,
      (∀ n i, i ∈ s₀ n ↔ harmonicArchAdmission η (Q i) (H n) ∧
        ∀ w, ((A w).label (x w i)).1 = l w) ∧
    ∃ tw : ι → ι, Function.Involutive tw ∧
      (∀ k i, harmonicArchAdmission η (Q i) (H k) →
        ∀ w, x w (tw i) = t w (x w i)) ∧
    ((∀ n (i j : s₀ n), (∀ p : ℕ, p.Prime → ¬ p ∣ N →
        harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p)) (x (W₀ p) i.val) =
        harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p)) (x (W₀ p) j.val)) → i = j) →
    ∀ T : Set ℂ, IsFundamentalDomain Γ T vol →
    let W := fun n => harmonicPeterssonNew N n (vol.restrict T)
    let K := fun n : ℕ => 2*((n:ℝ)+2)
    let P₀ := fun (δ σ : ↥N.primeFactors → ℤˣ) => ∀ p, σ p = δ p
    let count := fun δ k => (harmonicSignedClassical N k (W k) (P₀ δ)).ncard
    let hit := fun δ k => (harmonicClassicalEvent N k D (h k) (W k) (P₀ δ)).ncard
    let phase := fun (δ : ↥N.primeFactors → ℤˣ) (k : ℕ) =>
      (-1:ℤ)^(k+2) * (Int.sign D * rationalKronecker D (∏ p ∈ S, p) *
        ((∏ p, harmonicResidualSigns N D δ p : ℤˣ):ℤ)) = 1
    (∀ δ k, ∀ f ∈ harmonicSignedClassical N k (W k) (P₀ δ), ∀ b,
      harmonicClassicalNew N k (W k) f b →
      ∃! J, harmonicClassicalTwistRay D b J ∧ (¬phase δ k → J ((k:ℂ)+2) = 0)) ∧
    (∀ δ k, ¬ phase δ k → ∀ f ∈ harmonicSignedClassical N k (W k) (P₀ δ),
      ∀ b J, harmonicClassicalNew N k (W k) f b → harmonicClassicalTwistRay D b J →
        J ((k:ℂ)+2) = 0) ∧
    let K₀ := fun n => ∏ u, 2*(H n u:ℝ)
    ∀
    (_family : harmonicExactFamily N D Y₀ A x K₀ s₀ Λ)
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
    ∀ δ, ∀ g : ℕ → ℕ, StrictMono g → (∀ᶠ j in atTop, phase δ (g j)) →
      (∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ᶠ j in atTop,
        lo * K (g j) ≤ (count δ (g j) : ℝ) ∧ (count δ (g j) : ℝ) ≤ hi * K (g j)) ∧
      1/4 ≤ liminf (fun j => (hit δ (g j):ℝ) / count δ (g j)) atTop) := by
  intro U eig adel mult h
  have hh : Tendsto h atTop atTop := by
    apply hh₀.comp
    refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have tensor (T : Finset P) (ht : E ⊆ T) k i a b :=
    harmonic_product_disk T η Y₀ x H A Q k i (products T ht k i a b)
  have slices := (harmonic_block_slices E η Y₀ x H A Q support tensor).1
  obtain ⟨s₀,original,tw,χ,_,_,inv,_,_,_,_,_,classes,hχ,line,unique,estimate⟩ :=
    harmonic_all_classical_quarter (Λ:=Λ) N D hN hD Y₀ A t r data V un ram H x H_eq η ν ρ₀ μ₀
      mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ η₁ m μ hm₁ hμ Q spec slices h hh ind principal
      model bern dim tensor G input
  refine ⟨s₀,original,tw,inv,classes,?_⟩
  intro sep T ht W K P₀ count hit phase
  let F := fun (n : ℕ) (i : ι) (z : ℂ) => G (tw i) (z - (((n+1:ℕ):ℂ)+1/2))
  have hF : ∀ n, ∀ i ∈ s₀ n, harmonicLineContinuation η N D M A x i (n+1) (F n i) :=
    fun n i hi => (line n i hi).1
  obtain ⟨⟨forms,e,J,a,ε,fam,act,matchJ⟩,_,transfer⟩ :=
    harmonic_compatible_quarter N D hN hD Y₀ A t r data V un ram H x H_eq η ν ρ₀ μ₀
      mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ η₁ m μ hm₁ hμ Q spec support h₀ hh₀ ind principal
      model bern dim products G input Γ vol eff dom hs tiles int adel mult s₀ tw G original
      hF sep T ht
  have vanish (δ k) (hn : ¬ phase δ k) (f) (hf : f ∈ harmonicSignedClassical N k (W k) (P₀ δ)) :
      J k f ((k:ℂ)+2) = 0 := by
    have mem := ((fam k).1 f).mpr hf.1
    obtain ⟨i,hi⟩ := (e k).surjective ⟨f,mem⟩
    obtain ⟨eq,_,labels⟩ := matchJ k i
    rw [hi] at eq labels
    change J k f = F k i.val at eq
    rw [eq]
    apply ((unique s₀ (fun _ => Subset.refl _) F hF).1 k i.val i.property).2
    have sign : (fun p : ↥S => squarefreeUnit ((A (ι₀ p)).label (x (ι₀ p) i.val)).2) =
        harmonicResidualSigns N D δ := by
      funext p
      obtain ⟨σ,law,hσ⟩ := hf.2
      have hp := (mem_filter.mp p.property).1
      have he := harmonic_atkin_unique hN ((fam k).2 f mem).1.2.1 (act k f mem) law p.val
        (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
      change ε k f = _ at labels
      exact (congrFun labels p.val).symm.trans (he.trans (hσ ⟨p.val,hp⟩))
    rw [sign]
    exact harmonic_tuple_negative N D χ hχ δ k hn
  have intrinsic (k f) (hf : f ∈ forms k) (b) (hb : harmonicClassicalNew N k (W k) f b) :
      harmonicClassicalTwistRay D b (J k f) := by
    obtain ⟨new,⟨dj,B,ray⟩,_⟩ := (fam k).2 f hf
    have same := harmonic_packet_unique _ _ _ hb.2.1.2.2.1 new.2.1.2.2.1
    refine ⟨dj,B,fun y hy => ?_⟩
    convert ray y hy using 1
    funext m
    rw [same _ (Nat.succ_pos _)]
  refine ⟨?_,?_,?_⟩
  · intro δ k f hf b hb
    have ray := intrinsic k f (((fam k).1 f).mpr hf.1) b hb
    exact ⟨J k f,⟨ray,fun hn => vanish δ k hn f hf⟩,
      fun _ hx => (harmonic_classical_ray_unique hb.2.1 hb.2.1 hx.1 ray).2⟩
  · intro δ k hn f hf b L hb hl
    have ray := intrinsic k f (((fam k).1 f).mpr hf.1) b hb
    rw [(harmonic_classical_ray_unique hb.2.1 hb.2.1 hl ray).2]
    exact vanish δ k hn f hf
  intro K₀ family D₀ L c completed first last
  exact transfer (estimate family D₀ L c completed first last)

end QuadraticTwists.Hilbert.Hecke
