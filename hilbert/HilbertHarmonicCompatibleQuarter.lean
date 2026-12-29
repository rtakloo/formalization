import HilbertHarmonicAllLevelFilter
import HilbertHarmonicTraceCuspImage
import HilbertHarmonicPeterssonCoverage
import HilbertHarmonicClassicalDensity
import HilbertHarmonicIntrinsicQuarter

/-! §30, 7036–7039. Intrinsic estimates independent of the chosen line twist. -/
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
include hN in
theorem harmonic_compatible_quarter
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
    ∀ (s₀ : ℕ → Finset ι) (tw : ι → ι) (L : ι → ℂ → ℂ),
    (∀ n i, i ∈ s₀ n ↔ harmonicArchAdmission η (Q i) (H n) ∧
      ∀ w, ((A w).label (x w i)).1 = l w) →
    (∀ n, ∀ i ∈ s₀ n, harmonicLineContinuation η N D M A x i (n+1)
      (fun z => L (tw i) (z - (((n+1:ℕ):ℂ)+1/2)))) →
    (∀ n (i j : s₀ n), (∀ p : ℕ, p.Prime → ¬ p ∣ N →
        harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p)) (x (W₀ p) i.val) =
        harmonicEigen (W₀ p) (M (W₀ p)) (A (W₀ p)) (x (W₀ p) j.val)) → i = j) →
    ∀ T : Set ℂ, IsFundamentalDomain Γ T vol →
    let W := fun n => harmonicPeterssonNew N n (vol.restrict T)
    let K := fun n : ℕ => 2*((n:ℝ)+2)
    let Y := fun (_ : ℕ) i => L (tw i) (1/2)
    let P₀ := fun (δ σ : ↥N.primeFactors → ℤˣ) => ∀ p, σ p = δ p
    let count := fun δ k => (harmonicSignedClassical N k (W k) (P₀ δ)).ncard
    let hit := fun δ k => (harmonicClassicalEvent N k D (h k) (W k) (P₀ δ)).ncard
    let ρ := fun (δ : ↥N.primeFactors → ℤˣ) k => (s₀ k).filter fun i => ∀ p : ↥N.primeFactors,
      squarefreeUnit ((A (W₀ p.val)).label (x (W₀ p.val) i)).2 = δ p
    let phase := fun (δ : ↥N.primeFactors → ℤˣ) (k : ℕ) =>
      (-1:ℤ)^(k+2) * (Int.sign D * rationalKronecker D (∏ p ∈ S, p) *
        ((∏ p, harmonicResidualSigns N D δ p : ℤˣ):ℤ)) = 1
    (∃ (forms : ℕ → Finset Forms) (e : ∀ n, ↥(s₀ n) ≃ ↥(forms n))
       (J : ℕ → Forms → ℂ → ℂ) (a : ℕ → Forms → ℕ → ℂ) (ε : ℕ → Forms → ℕ → ℤˣ),
      (∀ n, harmonicClassicalFamily N n D (W n) (forms n) (a n) (J n) (ε n)) ∧
      (∀ n, ∀ f ∈ forms n, harmonicAtkinSigns N n f (ε n f)) ∧
      ∀ n (i : s₀ n),
        J n (e n i).val = (fun z => L (tw i.val) (z - (((n+1:ℕ):ℂ)+1/2))) ∧
        J n (e n i).val ((n:ℂ)+2) = Y n i.val ∧
        ε n (e n i).val = fun p => squarefreeUnit ((A (W₀ p)).label (x (W₀ p) i.val)).2) ∧
    (∀ δ k, count δ k = (ρ δ k).card ∧ hit δ k = (harmonicFullEvent K h (ρ δ) Y k).card) ∧
    ((∀ δ, ∀ g : ℕ → ℕ, StrictMono g → (∀ᶠ j in atTop, phase δ (g j)) →
      (∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ᶠ j in atTop,
        lo * K (g j) ≤ ((ρ δ (g j)).card : ℝ) ∧ ((ρ δ (g j)).card : ℝ) ≤ hi * K (g j)) ∧
      1/4 ≤ liminf (fun j => ((harmonicFullEvent K h (ρ δ) Y (g j)).card:ℝ) /
        (ρ δ (g j)).card) atTop) →
    ∀ δ, ∀ g : ℕ → ℕ, StrictMono g → (∀ᶠ j in atTop, phase δ (g j)) →
      (∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ᶠ j in atTop,
        lo * K (g j) ≤ (count δ (g j) : ℝ) ∧ (count δ (g j) : ℝ) ≤ hi * K (g j)) ∧
      1/4 ≤ liminf (fun j => (hit δ (g j):ℝ) / count δ (g j)) atTop) := by
  intro U eig adel mult h s₀ tw L member line sep T ht' W K Y P₀ count hit ρ phase
  have hh : Tendsto h atTop atTop := by
    apply hh₀.comp
    refine tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ)) ?_ tendsto_natCast_atTop_atTop
    intro n
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨_,s₁,original,_,_,_,_,result⟩ :=
    harmonic_trace_cusp_image (Λ:=Unit) N D hN hD Y₀ A t r data V un ram H x H_eq η ν ρ₀ μ₀
      mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ η₁ m μ hm₁ hμ Q spec support h hh ind principal
      model bern dim products G input
  have equal : s₁ = s₀ := funext fun k => Finset.ext fun i =>
    (original k i).trans (member k i).symm
  subst s₁
  obtain ⟨forms,e,J,a,ε,_,trace,ent,act,cusp,_,_,series,_⟩ := result sep
  have fam (n) : harmonicClassicalFamily N n D (W n) (forms n) (a n) (J n) (ε n) := by
    have row := original n
    rw [show H n = fun _ => n+2 from funext (H_eq n)] at row
    refine (harmonic_petersson_coverage Y₀ A x Γ vol N n D hN eff dom hs tiles
      η Q (s₀ n) row (forms n) (e n) (a n) (J n) (ε n) ?_
      (fun f hf => int n f _ (cusp n f hf)) (fun i => ent n _ (e n i).property)
      (fun i => (series n i).2.2.2.2.2) (adel n) (mult n) T ht').1
    intro f hf
    obtain ⟨i,hi⟩ := (e n).surjective ⟨f,hf⟩
    have eq : (e n i).val = f := congrArg Subtype.val hi
    exact ⟨i,eq,eq ▸ (trace n i).1⟩
  let Z := fun n j => J n j ((n:ℂ)+2)
  have matchLine (n) (i : s₀ n) : J n (e n i).val =
      (fun z => L (tw i.val) (z - (((n+1:ℕ):ℂ)+1/2))) := by
    have law := (series n i).2.2.1
    have sig := (series n i).2.1
    refine (harmonic_classical_match η N D M A x hN.ne_zero i.val n _ _
      (line n i.val i.property) (a n (e n i).val) (eig i.val) (ε n (e n i).val)
      (fun _ _ _ => rfl) (fun p _ => congrFun sig p) ?_ (ent n _ (e n i).property)
      ⟨((n+1:ℕ):ℝ)+3,fun y hy => (series n i).2.2.2.2.2 y hy⟩).1
    rw [sig]
    exact law
  have center (n) (i : s₀ n) : Z n (e n i).val = Y n i.val := by
    unfold Z Y
    rw [matchLine n i]
    apply congrArg (L (tw i.val))
    push_cast
    ring
  let label := fun i (p : ↥N.primeFactors) =>
    squarefreeUnit ((A (W₀ p.val)).label (x (W₀ p.val) i)).2
  have signs (n) (i : s₀ n) : label i.val = fun p => ε n (e n i).val p.val :=
    funext fun p => (congrFun (series n i).2.1 p.val).symm
  have paired (R : (↥N.primeFactors → ℤˣ) → Prop) (k : ℕ) :
      let src := fun n => (s₀ n).filter fun i => R (label i)
      (harmonicSignedClassical N k (W k) R).ncard = (src k).card ∧
      (harmonicClassicalEvent N k D (h k) (W k) R).ncard =
        (harmonicFullEvent K h src Y k).card := by
    intro src
    obtain ⟨hc,he⟩ := harmonic_intrinsic_counts hN W forms ε J h (fun n => (fam n).1) act
      (fun n f hf => ⟨a n f,cusp n f hf,((fam n).2 f hf).2.1⟩) R k
    rw [hc,he,Set.ncard_coe_Finset,Set.ncard_coe_Finset]
    constructor
    · symm
      exact harmonic_classical_filter_card (e k) _ _ fun i => by rw [signs k i]
    symm
    unfold harmonicFullEvent src
    rw [filter_filter,filter_filter]
    apply harmonic_classical_filter_card (e k)
    intro i
    change R (label i.val) ∧ centralThreshold (K k) (h k) < ‖Y k i.val‖ ↔
      R (fun p => ε k (e k i).val p.val) ∧ centralThreshold (K k) (h k) < ‖Z k (e k i).val‖
    rw [signs k i,center k i]
  have cards (δ k) : count δ k = (ρ δ k).card ∧
      hit δ k = (harmonicFullEvent K h (ρ δ) Y k).card := by
    have align (R : (↥N.primeFactors → ℤˣ) → Prop) (hr : ∀ σ, R σ ↔ P₀ δ σ) :
        (fun n => (s₀ n).filter fun i => R (label i)) = ρ δ := by
      funext n
      exact filter_congr fun i _ => hr (label i)
    rw [← align (P₀ δ) (fun _ => Iff.rfl)]
    exact paired (P₀ δ) k
  refine ⟨⟨forms,e,J,a,ε,fam,act,fun n i => ⟨matchLine n i,center n i,(series n i).2.1⟩⟩,
    cards,?_⟩
  intro estimates δ g hg pos
  simp_rw [show ∀ k, count δ k = (ρ δ k).card from fun k => (cards δ k).1,
    show ∀ k, hit δ k = (harmonicFullEvent K h (ρ δ) Y k).card from fun k => (cards δ k).2]
  exact estimates δ g hg pos

end QuadraticTwists.Hilbert.Hecke
