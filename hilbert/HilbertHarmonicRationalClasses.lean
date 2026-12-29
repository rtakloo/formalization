import HilbertHarmonicPatternEligibility

/-! §22, lines 5100–5112. Project the global twist on each pair of actual
slices. Local separation identifies the image class even when distinct
classes have identical conductor and Fricke sign. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 400000
local notation "P" => FinitePlace ℚ
local notation "W" => harmonicRatPlace
variable (N : ℕ) (D : ℤ) (hN : Squarefree N) (hD : rationalFundamental D)
local notation "S" => patternPrimes N D
local notation "B" => D.natAbs.primeFactors
local notation "E" => harmonicRatSupport N D
local notation "w" => (fun p : ↥S => W (Subtype.val p))
local notation "l" => (fun v : P => N.factorization (harmonicRatNorm v))
variable (σ : P → ℤˣ)
    (hb : ∀ p ∈ D.natAbs.primeFactors, (σ (W p):ℤ) = rationalUnitChar D p (-1))
    (hs : ∀ p ∈ patternPrimes N D, (σ (W p):ℤ) = rationalKronecker D p)


attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable trace_product_haar trace_product_right
  adelicMeas adelicBorel
local notation "R" => InfinitePlace ℚ
local notation "Y" => AdeleRing (𝓞 ℚ) ℚ
variable (μ : Measure (FinitePGL ℚ)) (ν : R → Measure RealPGL)
  [μ.IsHaarMeasure] [∀ v, (ν v).IsHaarMeasure]
local notation "H" => Lp ℂ 2 (traceVolume μ ν)


include hD in
theorem harmonic_class_components
    (M : ∀ v : P, TracePlace v (mixedTraceChar v) (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (t : ∀ v, (M v).D.Ω → (M v).D.Ω)
    (V : ∀ v i, (M v).D.X i ≃ₗᵢ[ℂ] (M v).D.X (t v i))
    (un : ∀ v (hd : ¬ (harmonicRatNorm v:ℤ) ∣ D) i m z,
      (M v).D.ρ (t v i) ((M v).H.e (projAt v m)) (V v i z) =
      harmonicRatUnram v (harmonic_rat_unit D hD v hd).unit m.val.det •
        V v i ((M v).D.ρ i ((M v).H.e (projAt v m)) z))
    (ram : ∀ p (hp : p ∈ B),
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      ∀ i m z, (M (W p)).D.ρ (t (W p) i) ((M (W p)).H.e (projAt (W p) m)) (V (W p) i z) =
      harmonicPadicChar hD hp ((harmonic_completion (p:=p)).choose m.val.det) •
        V (W p) i ((M (W p)).D.ρ i ((M (W p)).H.e (projAt (W p) m)) z))
    (ψ : ∀ v : P, fieldAt v →*₀ ℂ)
    (hu : ∀ v (hd : ¬ (harmonicRatNorm v:ℤ) ∣ D),
      ψ v = harmonicRatUnram v (harmonic_rat_unit D hD v hd).unit)
    (hr : ∀ r : D.natAbs.primeFactors,
      letI : Fact r.val.Prime := ⟨Nat.prime_of_mem_primeFactors r.property⟩
      ∀ x, ψ (W r.val) x = harmonicPadicChar hD r.property
        ((harmonic_completion (p:=r.val)).choose x)) :
    ∀ v : P, (∀ z ≠ 0, ψ v z ^ 2 = 1) ∧
      ∀ i m z, (M v).D.ρ (t v i) ((M v).H.e (projAt v m)) (V v i z) =
        ψ v m.val.det • V v i ((M v).D.ρ i ((M v).H.e (projAt v m)) z) := by
  have ne : D.natAbs ≠ 0 := by
    rcases hD with h | ⟨d,rfl,_,hd⟩
    · exact h.2.ne_zero
    rw [Int.natAbs_mul]
    exact mul_ne_zero (by decide) hd.ne_zero
  intro v
  by_cases hd : (harmonicRatNorm v:ℤ) ∣ D
  · have hp : harmonicRatNorm v ∈ B := Nat.mem_primeFactors.mpr
      ⟨harmonic_rat_prime v,by simpa using Int.natAbs_dvd_natAbs.mpr hd,ne⟩
    suffices hh : ∀ p ∈ B, (∀ z ≠ 0, ψ (W p) z ^ 2 = 1) ∧
        ∀ i m z, (M (W p)).D.ρ (t (W p) i) ((M (W p)).H.e (projAt (W p) m)) (V (W p) i z) =
          ψ (W p) m.val.det • V (W p) i ((M (W p)).D.ρ i ((M (W p)).H.e (projAt (W p) m)) z) by
      rw [← harmonic_rat_inverse v]
      exact hh _ hp
    intro p h
    letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors h⟩
    have e : ∀ x, ψ (W p) x = harmonicPadicChar hD h ((harmonic_completion (p:=p)).choose x) :=
      hr ⟨p,h⟩
    constructor
    · intro z hz
      rw [e]
      exact harmonic_padic_sq hD h _ ((map_ne_zero _).mpr hz)
    intro i m z
    rw [ram p h,e]
  rw [hu v hd]
  exact ⟨(harmonic_rat_unram v _).1,un v hd⟩

include hN hD hb hs in
theorem harmonic_rational_classes {ι : Type} (j : R)
    (Q : ι → Submodule ℂ H) (ξ : Measure Y) (C : Set Y)
    (spec : HarmonicSpectrum (traceRight μ ν) (harmonicCuspSpace μ ν ξ C) Q)
    (M : ∀ v : P, TracePlace v (mixedTraceChar v) (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (A : ∀ v, MixedFamily v (M v)) (t : ∀ v, (M v).D.Ω → (M v).D.Ω)
    (irr : ∀ v i, harmonicHilbertIrred (M v).D i)
    (V : ∀ v i, (M v).D.X i ≃ₗᵢ[ℂ] (M v).D.X (t v i))
    (un : ∀ v (hd : ¬ (harmonicRatNorm v:ℤ) ∣ D) i m z,
      (M v).D.ρ (t v i) ((M v).H.e (projAt v m)) (V v i z) =
      harmonicRatUnram v (harmonic_rat_unit D hD v hd).unit m.val.det •
        V v i ((M v).D.ρ i ((M v).H.e (projAt v m)) z))
    (ram : ∀ p (hp : p ∈ B),
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      ∀ i m z, (M (W p)).D.ρ (t (W p) i) ((M (W p)).H.e (projAt (W p) m)) (V (W p) i z) =
      harmonicPadicChar hD hp ((harmonic_completion (p:=p)).choose m.val.det) •
        V (W p) i ((M (W p)).D.ρ i ((M (W p)).H.e (projAt (W p) m)) z))

    (x : ∀ v, ι → (M v).D.Ω)
    (slices : ∀ v i k, harmonicWeight μ ν (Q i) k →
      harmonicHasSlice v (M v) μ ν (Q i) (x v i))
    (sep : ∀ v i b, ∀ T : (M v).D.X i ≃ₗᵢ[ℂ] (M v).D.X b,
      (∀ g z, (M v).D.ρ b g (T z) = T ((M v).D.ρ i g z)) → i = b)
    (k : ℕ → R → ℕ) (s : ℕ → Finset ι)
    (base : ∀ n i, i ∈ s n ↔ harmonicWeight μ ν (Q i) (k n) ∧
      ∀ v, ((A v).label (x v i)).1 = l v) :
    let adm := fun n i => harmonicWeight μ ν (Q i) (k n)
    let L := fun v i => (A v).label (x v i)
    let T := fun v i => (A v).label (t v (x v i))
    let lab := fun (_ : ℕ) i p => squarefreeUnit (L (w p) i).2
    ∃ (tw : ι → ι) (f : TraceQuotient ℚ → ℂ) (U : H ≃ₗᵢ[ℂ] H)
      (ψ : ∀ v : P, fieldAt v →*₀ ℂ),
      Function.Involutive tw ∧ Function.Involutive U ∧
      (∀ i z, U z ∈ Q (tw i) ↔ z ∈ Q i) ∧
      (∀ z, ∀ᵐ y ∂traceVolume μ ν, U z y = f y * z y) ∧
      (∀ y : Yˣ, f (leftProjection (diagonalPGL ℚ).range (mellinRepresentative y)) =
        (harmonicIdeleClass hD j (y:mellinClass ℚ)).val) ∧
      (∀ v (hd : ¬ (harmonicRatNorm v:ℤ) ∣ D),
        ψ v = harmonicRatUnram v (harmonic_rat_unit D hD v hd).unit) ∧
      (∀ r : D.natAbs.primeFactors,
        letI : Fact r.val.Prime := ⟨Nat.prime_of_mem_primeFactors r.property⟩
        ∀ z, ψ (W r.val) z = harmonicPadicChar hD r.property
          ((harmonic_completion (p:=r.val)).choose z)) ∧
      (∀ v m z, traceRight μ ν (harmonicInsert v m) (U z) =
        ψ v m.val.det • U (traceRight μ ν (harmonicInsert v m) z)) ∧
      (∀ v, (∀ z ≠ 0, ψ v z ^ 2 = 1) ∧
        ∀ i m z, (M v).D.ρ (t v i) ((M v).H.e (projAt v m)) (V v i z) =
          ψ v m.val.det • V v i ((M v).D.ρ i ((M v).H.e (projAt v m)) z)) ∧
      (∀ r i, harmonicWeight μ ν (Q i) r → ∀ v, x v (tw i) = t v (x v i)) ∧
      (∀ n i, adm n i ↔ adm n (tw i)) ∧
      (∀ n i, adm n i → ∀ v, L v (tw i) = T v i) ∧
      (∀ n i, adm n i → ∀ v ∉ E, (L v (tw i)).1 = (L v i).1) ∧
      ∀ e, (∀ n i, i ∈ patternRow s lab e n ↔ harmonicSelected E l (squarefreeSigns w σ e)
        (fun _ => none) (fun _ => none) adm L T n (tw i)) ∧
        ∀ Z : ι → ℂ → ℂ, harmonicIndexedPacket E l (squarefreeSigns w σ e)
          (fun _ => none) (fun _ => none) adm L T (Z ∘ tw) Z tw s (patternRow s lab e)
          (fun n => (patternRow s lab e n).image tw) := by
  intro adm L T lab
  obtain ⟨tw,f,U,ψ,_,_,inv,iu,mem,mul,tor,hw,hu,hr,act,_,_,_,_,_,away⟩ :=
    harmonic_rational_action hD j μ ν Q ξ C spec M A x slices (fun v i _ _ => irr v (x v i))
  have localact := harmonic_class_components D hD M t V un ram ψ hu hr
  have classes (r i) (hi : harmonicWeight μ ν (Q i) r) (v) :
      x v (tw i) = t v (x v i) := by
    obtain ⟨Z,hZ⟩ := harmonic_action_project v (M v) (A v) μ ν _ Q spec i (tw i)
      (x v i) (x v (tw i)) (irr v _) (irr v _) (slices v i r hi)
      (slices v _ r ((hw r i).mp hi)) U (fun z => (mem i z).mpr)
      (fun m => ψ v m.val.det) (fun m => (localact v).1 _ m.prop) (act v)
    apply sep v _ _ (Z.symm.trans (V v (x v i)))
    intro g z
    obtain ⟨m,rfl⟩ := harmonic_action_surj v (M v) g
    obtain ⟨y,rfl⟩ := Z.surjective z
    rw [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply,
      (localact v).2,hZ,map_smul,LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_apply_apply]
  have wt (n i) : adm n i ↔ adm n (tw i) := hw (k n) i
  have labels (n i) (h : adm n i) (v) : L v (tw i) = T v i :=
    congrArg (A v).label (classes (k n) i h v)
  have out (n i) (h : adm n i) (v) (hv : v ∉ E) : (L v (tw i)).1 = (L v i).1 :=
    away (k n) i h v (harmonic_rat_away N D hN hD v hv)
  have row := harmonic_pattern_row N D hN hD σ hb hs M A t irr V un ram x adm s base
  refine ⟨tw,f,U,ψ,inv,iu,mem,mul,tor,hu,hr,act,localact,classes,wt,labels,out,fun e => ?_⟩
  have ch := harmonic_index_change E l (squarefreeSigns w σ e) (fun _ => none) (fun _ => none)
    adm L T (harmonic_rat_outside N D hN hD) tw inv wt labels out
  refine ⟨fun n i => (row e n i).trans (ch n i),?_⟩
  intro Z
  obtain ⟨ρ,Ω,h⟩ := harmonic_index_sets E l (squarefreeSigns w σ e) (fun _ => none)
    (fun _ => none) adm L T (Z ∘ tw) Z tw s (harmonic_rat_outside N D hN hD)
    base inv wt labels out (fun _ _ _ => rfl)
  have src : patternRow s lab e = ρ := funext fun n => Finset.ext fun i =>
    (row e n i).trans (h.1 n i).symm
  rw [src]
  have dst : (fun n => (ρ n).image tw) = Ω := by
    funext n
    ext i
    rw [mem_image]
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact (h.2.2.1 n a).mp ha
    exact fun hi => ⟨tw i,(h.2.2.1 n _).mpr (by rwa [inv]),inv i⟩
  rw [dst]
  exact h

end QuadraticTwists.Hilbert.Hecke
