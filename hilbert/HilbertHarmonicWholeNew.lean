import HilbertHarmonicReverseNew

/-! §30, lines 7039–7041. The unrestricted pattern counts all normalized
canonical newforms. The reverse lift provides the signs of the original
form, independently of any choice of entire twisted series. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset QuadraticTwists.Moments
open scoped Classical
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar projMeas projBorel localPGLMeas localPGLBorel
  placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 500000
set_option maxRecDepth 6000

variable {ι : Type} (N : ℕ) (D : ℤ)
local notation "P" => FinitePlace ℚ
local notation "F₀" => finitePGLHaar ℚ
local notation "S" => patternPrimes N D
local notation "E" => harmonicRatSupport N D
local notation "Forms" => ({z : ℂ // 0 < Complex.im z} → ℂ)

/-- The manuscript condition on the residual level includes the empty
product convention, with no squarefreeness or discriminant restriction. -/
theorem harmonic_whole_pattern_iff :
    1 < (∏ p ∈ S, p) ↔ (patternPrimes N D).Nonempty := by
  constructor
  · intro h
    obtain ⟨p,_,_,_⟩ := pattern_coordinate h
    exact ⟨p.val,p.property⟩
  rintro ⟨p,hp⟩
  have prime : ∀ j ∈ S, Nat.Prime j :=
    fun j hj => Nat.prime_of_mem_primeFactors (mem_filter.mp hj).1
  exact lt_of_lt_of_le (prime p hp).one_lt (Nat.le_of_dvd
    (prod_pos fun j hj => (prime j hj).pos) (dvd_prod_of_mem _ hp))

variable (hN : Squarefree N) (hD : rationalFundamental D)
variable (Y₀ : ∀ w : P, HarmonicKirillovData w)
local notation "M" => (fun w => harmonicKirillovPlace w (Y₀ w))

include hD in
/-- The exact-conductor labels supply a unique pattern on the primes
of N. Removing the unrestricted sign condition preserves each set of
forms, also for an arbitrary test of the central value. -/
theorem harmonic_whole_new
    (A : ∀ w, MixedFamily w (M w))
    (H : ℕ → InfinitePlace ℚ → ℕ) (x : ∀ w, ι → (M w).D.Ω)
    (H_eq : ∀ n j, H n j = n+2)
    (η : InfinitePlace ℚ → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (ξ : Measure (AdeleRing (𝓞 ℚ) ℚ)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 ℚ) ℚ))
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume F₀ η)))
    (spec : HarmonicSpectrum (traceRight F₀ η) (harmonicCuspSpace F₀ η ξ s) Q)
    (support : ∀ k i, harmonicArchAdmission η (Q i) (H k) →
      {w | ((A w).label (x w i)).1 ≠ 0}.Finite)
    (dim : ∀ k, ∀ J : Ideal (𝓞 ℚ), J ≠ 0 → FiniteDimensional ℂ
      (KLFixed η (harmonicArchSpace η (fun j => 2*H k j-1)) J))
    (products : ∀ T : Finset P, E ⊆ T → ∀ k i, harmonicArchAdmission η (Q i) (H k) →
      (∀ w ∉ T, ((A w).label (x w i)).1 = 0) → harmonicProductDisk T η Y₀ x H A Q k i) :
    let U := harmonicCanonicalNew N hN
    let d := fun w : ↥E => N.factorization (harmonicRatNorm w.val)
    let I := wwLevelIdeal E d
    let k := fun n : ℕ => fun _ : InfinitePlace ℚ => 2*(n+1)+1
    let V₀ := fun n => KLFixed η (harmonicArchSpace η (k n)) I
    (∀ n f b, harmonicClassicalNew N n (U n) f b →
      ∃ i, ∃ z : harmonicFiniteSmooth η (k n),
        z.val ∈ V₀ n ∧ z.val ∈ Q i ∧
        ∃ c : ℂ, c ≠ 0 ∧ ∀ u : {u : ℂ // 0 < Complex.im u},
          harmonicUpperAxis (n+1) (harmonicRealization η (k n) z) u.val = c * f u) →
    let ε := fun i (p : ℕ) =>
      squarefreeUnit ((A (harmonicRatPlace p)).label (x (harmonicRatPlace p) i)).2
    ∀ n : ℕ,
      (∀ f b, harmonicClassicalNew N n (U n) f b →
        ∃ i, harmonicArchAdmission η (Q i) (H n) ∧
          (∀ w, ((A w).label (x w i)).1 = N.factorization (harmonicRatNorm w)) ∧
          harmonicAtkinSigns N n f (ε i)) ∧
      (∀ f b, harmonicClassicalNew N n (U n) f b →
        ∃! δ : ↥N.primeFactors → ℤˣ,
          f ∈ harmonicSignedClassical N n (U n) (fun σ => ∀ p, σ p = δ p)) ∧
      harmonicSignedClassical N n (U n) (fun _ => True) =
        {f | ∃ a, harmonicClassicalNew N n (U n) f a} ∧
      (∀ h : ℝ, harmonicClassicalEvent N n D h (U n) (fun _ => True) =
        {f | ∃ a J, harmonicClassicalNew N n (U n) f a ∧ harmonicClassicalTwistRay D a J ∧
          centralThreshold (2*((n:ℝ)+2)) h < ‖J ((n:ℂ)+2)‖}) ∧
      (∀ p : ℂ → Prop, harmonicPatternObserved N n D (U n) (fun _ => True) p =
        {f | ∃ a J, harmonicClassicalNew N n (U n) f a ∧ harmonicClassicalTwistRay D a J ∧
          p (J ((n:ℂ)+2))}) ∧
      ∀ p : ℂ → Prop, harmonicObserved N n D (U n) p =
        {f | ∃ a J, harmonicClassicalNew N n (U n) f a ∧ harmonicClassicalTwistRay D a J ∧
          p (J ((n:ℂ)+2))} := by
  intro U d I k V₀ reverse ε n
  have ne : I ≠ 0 := wwLevelIdeal_ne E d
  have lev (w : P) : localExponent I w = N.factorization (harmonicRatNorm w) := by
    rw [show I = wwLevelIdeal E d from rfl,wwLevelIdeal_exponent]
    split
    · rfl
    next hw => exact (harmonic_rat_outside N D hN hD w hw).symm
  have dim0 := dim n I ne
  have eq : (fun j => 2*H n j-1) = k n := by
    funext j
    change 2*H n j-1 = 2*(n+1)+1
    have hj := H_eq n j
    omega
  rw [eq] at dim0
  have tensor (T : Finset P) (ht : E ⊆ T) j i a b :=
    harmonic_product_disk T η Y₀ x H A Q j i (products T ht j i a b)
  have slices := (harmonic_block_slices E η Y₀ x H A Q support tensor).1
  have signs (f : Forms) (b : ℕ → ℂ) (hf : harmonicClassicalNew N n (U n) f b) :
      ∃ i, harmonicArchAdmission η (Q i) (H n) ∧
        (∀ w, ((A w).label (x w i)).1 = N.factorization (harmonicRatNorm w)) ∧
        harmonicAtkinSigns N n f (ε i) := by
    obtain ⟨i,z,fixed,mem,c,cn,upper⟩ := reverse n f b hf
    obtain ⟨nz,adm⟩ := harmonic_reverse_axis_admission η N n f b hf.2.1 (Q i) z mem c cn upper
    have weight : H n = fun _ => n+2 := funext (H_eq n)
    have admH : harmonicArchAdmission η (Q i) (H n) := weight.symm ▸ adm
    have slice := fun w => slices w i n admH
    have red : harmonicReducing η (Q i) := ⟨spec.closed i,spec.inv i⟩
    have ir : ∀ Y, Y ≤ Q i → Y ≠ ⊥ → harmonicReducing η Y → Y = Q i :=
      fun Y sub ny hr => spec.irr i Y sub ny hr.1 hr.2
    have noLower := harmonic_new_exclusion η n I (Q i) N hN f b hf ne lev dim0 red ir
      M A (fun w => x w i) slice z fixed mem c cn upper
    let v : V₀ n := ⟨z.val,fixed⟩
    have cond (w : P) := harmonic_reverse_exact_level η N hN (k n) I lev (Q i) red ir
      v mem nz w (M w) (A w) (x w i) (slice w) (noLower w)
    let φ := harmonicRealization η (k n) z
    refine ⟨i,admH,fun w => (cond w).trans (lev w),?_⟩
    exact harmonic_reverse_atkin_axis η N n hN f I lev M A (fun w => x w i)
      (Q i) red ir slice cond v mem φ φ.continuous (harmonic_realization_ae η (k n) z) c cn upper
  have whole (f : Forms) (b : ℕ → ℂ) (hf : harmonicClassicalNew N n (U n) f b) :
      f ∈ harmonicSignedClassical N n (U n) (fun _ => True) := by
    obtain ⟨i,_,_,law⟩ := signs f b hf
    exact ⟨⟨b,hf⟩,ε i,law,trivial⟩
  have obs (p : ℂ → Prop) : harmonicPatternObserved N n D (U n) (fun _ => True) p =
      {f | ∃ a J, harmonicClassicalNew N n (U n) f a ∧ harmonicClassicalTwistRay D a J ∧
        p (J ((n:ℂ)+2))} := by
    apply Set.ext
    intro f
    refine ⟨fun h => h.2,?_⟩
    rintro ⟨a,J,ha,hJ,hp⟩
    exact ⟨whole f a ha,a,J,ha,hJ,hp⟩
  refine ⟨signs,?_,?_,fun h => obs (fun z => centralThreshold (2*((n:ℝ)+2)) h < ‖z‖),obs,obs⟩
  · intro f b hf
    obtain ⟨i,_,_,law⟩ := signs f b hf
    refine ⟨fun p => ε i p.val,⟨⟨b,hf⟩,ε i,law,fun _ => rfl⟩,?_⟩
    rintro δ ⟨_,σ,hσ,matchSign⟩
    funext p
    exact (matchSign p).symm.trans (harmonic_atkin_unique hN hf.2.1 hσ law p.val
      (Nat.prime_of_mem_primeFactors p.property) (Nat.dvd_of_mem_primeFactors p.property))
  apply Set.ext
  intro f
  refine ⟨fun h => h.1,?_⟩
  rintro ⟨a,ha⟩
  exact whole f a ha

end QuadraticTwists.Hilbert.Hecke
