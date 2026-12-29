import HilbertHarmonicSpectralPatterns

/-! §22, lines 5090–5097. The residual pattern disappears when N divides D.
The independent prescriptions at the primes of N use the original slot. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField
local notation "P" => FinitePlace ℚ
local notation "R₀" => InfinitePlace ℚ
local notation "F₀" => finitePGLHaar ℚ

open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Hilbert.Density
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

theorem harmonic_divisible_empty (dvd : (N:ℤ) ∣ D) : S = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨p,hp⟩
  obtain ⟨hn,hd⟩ := mem_filter.mp hp
  exact hd (dvd_trans (by exact_mod_cast Nat.dvd_of_mem_primeFactors hn : (p:ℤ) ∣ N) dvd)

theorem harmonic_divisible_row (dvd : (N:ℤ) ∣ D)
    (s : ℕ → Finset ι) (lab : ℕ → ι → ↥S → ℤˣ) (e : ↥S → ℤˣ) :
    patternRow s lab e = s := by
  have emp (p : ↥S) : False := by
    exact not_nonempty_iff_eq_empty.mpr (harmonic_divisible_empty N D dvd) ⟨p.val,p.property⟩
  funext n
  exact filter_true_of_mem (fun i _ => funext fun p => (emp p).elim)

include hD in
theorem harmonic_divisible_phase (dvd : (N:ℤ) ∣ D)
    (χ : ℤˣ) (hχ : (χ:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p))
    (e : ↥S → ℤˣ) (n : ℕ) :
    patternRoot χ (n+1) * ∏ p, e p = 1 ↔ 0 < (-1:ℤ)^(n+2) * D := by
  have empty := harmonic_divisible_empty N D dvd
  have prod : (∏ p, e p) = 1 := prod_eq_one fun p _ => by
    exact (not_nonempty_iff_eq_empty.mpr empty ⟨p.val,p.property⟩).elim
  obtain ⟨ξ,_,_,ev,_⟩ := harmonic_primitive_kronecker hD
  have e1 := ev 1 one_pos
  rw [Nat.cast_one,map_one] at e1
  have one : rationalKronecker D 1 = 1 := by exact_mod_cast e1.symm
  rw [empty,prod_empty,one,mul_one] at hχ
  have ux (u : ℤˣ) : u = 1 ↔ (u:ℤ) = ((1:ℤˣ):ℤ) := ⟨congrArg Units.val,fun h => Units.ext h⟩
  rw [prod,mul_one,patternRoot,ux,Units.val_mul,hχ]
  norm_cast
  try simp
  have sign : (-1:ℤ)^(n+2) = 1 ∨ (-1:ℤ)^(n+2) = -1 := by
    have h := Int.units_eq_one_or ((-1:ℤˣ)^(n+2))
    exact h.imp (fun t => by simpa using congrArg Units.val t)
      (fun t => by simpa using congrArg Units.val t)
  have ne : D ≠ 0 := by rcases hD with h|⟨d,rfl,h,_⟩ <;> omega
  change (-1:ℤ)^(n+2) * D.sign = 1 ↔ _
  rcases lt_or_gt_of_ne ne with h|h
  · rw [Int.sign_eq_neg_one_of_neg h]
    rcases sign with t|t <;> rw [t] <;> simp <;> omega
  rw [Int.sign_eq_one_of_pos h]
  rcases sign with t|t <;> rw [t] <;> simp <;> omega

def harmonicLevelSigns (ε : ↥N.primeFactors → ℤˣ) (v : P) : Option Bool :=
  if h : harmonicRatNorm v ∈ N.primeFactors then
    some (squarefreeBool (ε ⟨harmonicRatNorm v,h⟩)) else none

include hN hD in
theorem harmonic_prescribed_original (ε : ↥N.primeFactors → ℤˣ) (η : P → Bool)
    (adm : ℕ → ι → Prop) (L T : P → ι → LocalLabel) (k : ℕ) (i : ι) :
    harmonicOriginal E l η (harmonicLevelSigns N ε) (fun _ => none) adm L T k i ↔
    harmonicOriginal E l η (fun _ => none) (fun _ => none) adm L T k i ∧
      ∀ p : ↥N.primeFactors, squarefreeUnit (L (W₀ p.val) i).2 = ε p := by
  constructor
  · rintro ⟨ha,hc,hs⟩
    refine ⟨⟨ha,hc,fun v hv => ⟨(hs v hv).1,by simp⟩⟩,?_⟩
    intro p
    have hp := (harmonic_rat_place p.val (Nat.prime_of_mem_primeFactors p.property)).2
    have mem : W₀ p.val ∈ E := by
      rw [harmonic_rat_support_iff N D hN hD,harmonic_rat_dvd,hp]
      exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors p.property) _
    have he : harmonicLevelSigns N ε (W₀ p.val) = some (squarefreeBool (ε p)) := by
      simp only [harmonicLevelSigns,hp,dif_pos p.property]
    rw [(hs _ mem).2.1 _ he,squarefree_unit_bool]
  rintro ⟨⟨ha,hc,hs⟩,hf⟩
  refine ⟨ha,hc,fun v hv => ⟨(hs v hv).1,?_,(hs v hv).2.2⟩⟩
  intro b hb
  unfold harmonicLevelSigns at hb
  split at hb
  · rename_i h
    have ht := hf ⟨harmonicRatNorm v,h⟩
    simp only [harmonic_rat_inverse] at ht
    rw [← Option.some.inj hb,← ht]
    cases (L v i).2 <;> decide
  contradiction
variable (Y₀ : ∀ w : P, HarmonicKirillovData w)
local notation "M" => (fun w => harmonicKirillovPlace w (Y₀ w))

include hN in
theorem harmonic_divisible_quarter {Λ Χ : Type} (dvd : (N:ℤ) ∣ D)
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

    (H : ℕ → InfinitePlace ℚ → ℕ) (hh₀ : ∀ k j, 2 ≤ H k j)
    (x : ∀ v, ι → (M v).D.Ω)
    (s₀ : ℕ → Finset ι)
    (norm : ∀ v ∉ E, (M v).D.μ ((A v).family.levels 0) = 1)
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
    (original : ∀ n i, i ∈ s₀ n ↔ harmonicArchAdmission η (Q i) (H n) ∧
      ∀ w, ((A w).label (x w i)).1 = l w)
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
    (packets : ∀ n, ∀ i ∈ s₀ n,
      let σ := fun w => x w i
      let a := fun w : E => harmonicAxisNew M A σ w
      ∃ (p : Finset ι) (hi : i ∈ p) (B : Set (Ideal (𝓞 ℚ))) (K : ℝ)
        (d : Places B K → ℕ) (b : ι → Places B K → ℝ)
        (T : PacketModel E mixedTraceChar (fun w _ => M w) (fun w _ => x w)
          p d b η (fun _ => 2*(n+1)+1) (Lp ℂ 2 (traceVolume F₀ η))),
        T.ρ = traceRight F₀ η ∧ (∀ w ∈ E, w.maximalIdeal.asIdeal ∈ B) ∧
        T.vector ⟨i,hi⟩ (fun w => (‖a w‖ : ℂ)⁻¹ • a w) ∈ Q i ∧
        ∀ w : E, harmonicAdmissible (M w).D (σ w))
    (bern : ∀ w : P, harmonicBernsteinBound w)
    (dim : ∀ k, ∀ J : Ideal (𝓞 ℚ), J ≠ 0 → FiniteDimensional ℂ
      (KLFixed η (harmonicArchSpace η (fun j => 2*H k j-1)) J))
    (level : ∀ k, ∀ w ∉ E, ∀ N : Ideal (𝓞 ℚ), harmonicLevelBound w η (fun j => 2*H k j-1) N ⊤)
    (realize : ∀ T : Finset P, E ⊆ T → ∀ B, ∀ᶠ k in atTop,
      harmonicFiniteRealization T η Y₀ x H A Q B k)
    (G : ι → ℂ → ℂ)
    (full : ∀ n i, harmonicArchAdmission η (Q i) (H n) →
      Differentiable ℂ (G i) ∧ ∃ c d : P → ℂ, harmonicFullRay c d (G i) ∧
        ∀ w, harmonicNewRoots w (M w) (A w) (x w i) (c w) (d w)) :
    let α₀ := fun (_ : ℕ) i w => harmonicClassAlpha w (M w) (A w) (x w i)
    let adm := fun n i => harmonicArchAdmission η (Q i) (H n)
    let inc := fun T i => harmonicIncomplete T
      (fun w => harmonicClassFirst w (M w) (A w) (x w i))
      (fun w => harmonicClassSecond w (M w) (A w) (x w i)) (G i)
    ∃ (tw : ι → ι) (χ : ℤˣ) (f : TraceQuotient ℚ → ℂ)
      (U : Lp ℂ 2 (traceVolume F₀ η) ≃ₗᵢ[ℂ] Lp ℂ 2 (traceVolume F₀ η)),
      Function.Involutive tw ∧ Function.Involutive U ∧
      (∀ i z, U z ∈ Q (tw i) ↔ z ∈ Q i) ∧
      (∀ z, ∀ᵐ y ∂traceVolume F₀ η, U z y = f y * z y) ∧
      (∀ y : (AdeleRing (𝓞 ℚ) ℚ)ˣ, f (leftProjection (diagonalPGL ℚ).range (mellinRepresentative y)) =
        (harmonicIdeleClass hD v (y:mellinClass ℚ)).val) ∧
      (∀ k i, adm k i → ∀ w, x w (tw i) = t w (x w i)) ∧
      (χ:ℤ) = Int.sign D ∧
    let F := fun (n : ℕ) i (z : ℂ) => G (tw i) (z - ((n:ℂ)+2-1/2))
    let Y := fun (n : ℕ) i => F n i ((n:ℂ)+2)
    let lab := fun v i => (A v).label (x v i)
    (∀ n, ∀ i ∈ s₀ n, harmonicComparedValue η N D M A x i (n+1) (Y n i)) ∧
    (∃ δ : P → Bool, ∀ ε : ↥N.primeFactors → ℤˣ, ∀ n i,
      (i ∈ s₀ n ∧ ∀ p : ↥N.primeFactors, squarefreeUnit (lab (W₀ p.val) i).2 = ε p) ↔
      harmonicOriginal E l δ (harmonicLevelSigns N ε) (fun _ => none) adm lab
        (fun v i => (A v).label (t v (x v i))) n i) ∧
    ∀
    (_estimates :
      ∃ (C : ℝ) (d : ℕ) (HD HX HU : ℝ) (family : ℝ → Finset Λ)
        (full : Λ → ℂ → ℂ) (a : ℝ), 0 ≤ C ∧ 0 ≤ a ∧
      (∀ Q u, u ∈ family Q → Differentiable ℂ (full u) ∧
        ∃ f : ℕ → ℂ, f 1 = 1 ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum f s (full u s)) ∧
      (∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
        (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
          a * (Q*T^(Module.finrank ℚ ℚ))^(adjointTZPower * (1-σ))) ∧
      ∀ᶠ j in atTop, adjointImageLift (Χ:=Χ) E C d HD HX HU family full
        (∏ u, 2*(H j u:ℝ)) (s₀ j) tw (α₀ j))
    (D₀ : ℕ → ι → P → ℂ → ℂ) (L : ℕ → ι → ℂ → ℂ) (c : ℕ → ι → ℂ)
    (_completed : ∀ᶠ k in atTop, ∀ i ∈ (s₀ k).image tw,
      harmonicIndexedEuler E H α₀ k i (D₀ k i) (L k i) (c k i))
    (_first : ∀ᶠ k in atTop, ∀ i ∈ (s₀ k).image tw,
      harmonicImageMV E η ξ s M H α₀ x η₁ (fun _ => Q) m μ k i (D₀ k i) (L k i) (c k i) E (inc E i))
    (_last : ∀ᶠ cut in atTop, ∀ᶠ k in atTop, ∀ i ∈ (s₀ k).image tw,
      harmonicImageMV E η ξ s M H α₀ x η₁ (fun _ => Q) m μ k i (D₀ k i) (L k i) (c k i)
        (adjointCutoff E cut) (inc (adjointCutoff E cut) i)),
    ∀ g : ℕ → ℕ, StrictMono g → (∀ j, 0 < (-1:ℤ)^(g j+2)*D) →
      1/4 ≤ liminf (fun j =>
        ((harmonicFullEvent (fun n => 2*((n:ℝ)+2)) h s₀ Y (g j)).card:ℝ) /
          (s₀ (g j)).card) atTop := by
  intro α₀ adm inc
  obtain ⟨tw,χ,f,U,ht,iu,mem,mul,tor,classes,hχ,comp,quarter⟩ :=
    harmonic_spectral_patterns (Λ:=Λ) (Χ:=Χ) N D hN hD Y₀ A t r data V un ram H hh₀ x s₀
      norm H_eq η ν ρ₀ μ₀ mass hm hρ₀ v u hu₀ cover ξ s axis ha₀ η₁ m μ hm₁ hμ Q spec
      slices original h hh ind principal model packets bern dim level realize G full
  have sign := hχ
  obtain ⟨ξ',_,_,ev,_⟩ := harmonic_primitive_kronecker hD
  have e1 := ev 1 one_pos
  rw [Nat.cast_one,map_one] at e1
  have one : rationalKronecker D 1 = 1 := by exact_mod_cast e1.symm
  rw [harmonic_divisible_empty N D dvd,prod_empty,one,mul_one] at sign
  refine ⟨tw,χ,f,U,ht,iu,mem,mul,tor,classes,sign,?_⟩
  intro F Y lab
  have val : Y = fun (_ : ℕ) i => G (tw i) (1/2) := by
    funext n i
    simp only [Y,F,sub_sub_cancel]
  let lab' := fun (_ : ℕ) i p => squarefreeUnit ((A (ι₀ p)).label (x (ι₀ p) i)).2
  have row := harmonic_divisible_row N D dvd s₀ lab'
  refine ⟨by rw [val]; exact fun n i hi => (comp n i hi).1,?_,?_⟩
  · obtain ⟨σ,hb,hs,_⟩ := harmonic_pattern_phases N D hN hD
    choose χ₀ sq₀ sep₀ cont exh fell irr bls maps using data
    let e : ↥S → ℤˣ := fun _ => 1
    have indexed := harmonic_pattern_row N D hN hD σ hb hs M A t irr V un ram x adm s₀ original
    refine ⟨squarefreeSigns ι₀ σ e,?_⟩
    intro ε n i
    rw [harmonic_prescribed_original N D hN hD]
    refine and_congr ?_ Iff.rfl
    have hrow := indexed e n i
    rw [row e] at hrow
    exact hrow
  intro estimates D₀ L c completed first last g hg hg'
  let e : ↥S → ℤˣ := fun _ => 1
  have bound := (quarter (by
    intro e'
    simpa only [harmonic_divisible_row N D dvd] using estimates) D₀ L c completed first last).1 e g hg
      (fun j => (harmonic_divisible_phase N D hD dvd χ hχ e (g j)).mpr (hg' j))
  have weight : (fun n => ∏ j : R₀, 2*(H n j:ℝ)) = fun n : ℕ => 2*((n:ℝ)+2) := by
    letI : Unique R₀ := ⟨⟨Rat.infinitePlace⟩,fun _ => Subsingleton.elim _ _⟩
    funext n
    simp only [Fintype.prod_unique,H_eq,Nat.cast_add,Nat.cast_ofNat]
  rw [val]
  simpa only [harmonic_divisible_row N D dvd,weight] using bound

end QuadraticTwists.Hilbert.Hecke
