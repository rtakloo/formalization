import HilbertHarmonicPatternRow
import HilbertHarmonicRationalAction

/-! §30, lines 7030–35 and 7040–42. The positive part of the entire level and
the same global involution on all residual rows. -/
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

include hN hD hb hs in
theorem harmonic_pattern_eligibility {ι : Type} (s : ℕ → Finset ι)
    (lab : ℕ → ι → ↥S → ℤˣ) :
    let χ := ∏ v ∈ E, σ v
    let root := fun n => (∏ _ : R, (-1:ℤˣ)^(n+1)) * χ
    let phase := fun n e => (∏ _ : R, (-1:ℝ)^(n+1)) *
      ∏ v ∈ E, labelSign (squarefreeSigns w σ e v)
    (χ:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p) ∧
    root = patternRoot χ ∧
    (∀ n e, phase n e = 1 ↔ patternRoot χ n * ∏ p, e p = 1) ∧
    ∀ n, ((s n).filter fun i => phase n (lab n i) = 1) =
      (s n).filter fun i => patternRoot χ n * ∏ p, lab n i p = 1 := by
  intro χ root phase
  letI : Unique R := ⟨⟨Rat.infinitePlace⟩,fun _ => Subsingleton.elim _ _⟩
  have sub : (B ∪ S).image W ⊆ E := by rw [harmonic_rat_support N D hN hD]
  obtain ⟨τ,b,c,_,prod⟩ := harmonic_squarefree_units N D hD W (harmonic_rat_support_inj N D) E sub
  have same : χ = ∏ v ∈ E, τ v := by
    refine prod_congr rfl fun v hv => ?_
    rw [harmonic_rat_support N D hN hD] at hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    apply Units.ext
    rcases mem_union.mp hp with h|h
    · exact (hb _ h).trans (b _ h).symm
    exact (hs _ h).trans (c _ h).symm
  have val := (congrArg Units.val same).trans prod
  have pos (n : ℕ) (e : ↥S → ℤˣ) : phase n e = 1 ↔ patternRoot χ n * ∏ p, e p = 1 := by
    unfold phase
    rw [Fintype.prod_unique,harmonic_pattern_positive_iff N D hN hD σ hb hs,← val,
      patternRoot,mul_assoc]
    exact ⟨fun h => Units.ext (by simpa only [Units.val_mul,Units.val_neg,
      Units.val_one] using h),fun h => by
        simpa only [Units.val_mul,Units.val_neg,Units.val_one] using congrArg Units.val h⟩
  refine ⟨val,funext fun n => ?_,pos,fun n => filter_congr fun i _ => pos n (lab n i)⟩
  simp only [root,Fintype.prod_unique,patternRoot]

variable (μ : Measure (FinitePGL ℚ)) (ν : R → Measure RealPGL)
  [μ.IsHaarMeasure] [∀ v, (ν v).IsHaarMeasure]
local notation "H" => Lp ℂ 2 (traceVolume μ ν)

include hN hD hb hs in
theorem harmonic_pattern_global {ι : Type} (j : R)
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
    (agree : ∀ v (a b : (M v).D.Ω) (U : (M v).D.X a ≃ₗᵢ[ℂ] (M v).D.X b),
      (∀ (m : InvertibleAt v) (y : Yˣ), (∀ k, 0 < (mellinRealUnit k y).val) →
        (mellinFiniteUnit v y).val = m.val.det → (∀ r : P, r ≠ v → mellinFiniteUnit r y = 1) →
        ∀ z, (M v).D.ρ b ((M v).H.e (projAt v m)) (U z) =
          (harmonicIdeleClass hD j (y:mellinClass ℚ)).val • U ((M v).D.ρ a ((M v).H.e (projAt v m)) z)) →
        t v a = b)
    (k : ℕ → R → ℕ) (s : ℕ → Finset ι)
    (base : ∀ n i, i ∈ s n ↔ harmonicWeight μ ν (Q i) (k n) ∧
      ∀ v, ((A v).label (x v i)).1 = l v) :
    let adm := fun n i => harmonicWeight μ ν (Q i) (k n)
    let L := fun v i => (A v).label (x v i)
    let T := fun v i => (A v).label (t v (x v i))
    let lab := fun (_ : ℕ) i p => squarefreeUnit (L (w p) i).2
    ∃ tw : ι → ι, Function.Involutive tw ∧
      (∀ n i, adm n i ↔ adm n (tw i)) ∧
      (∀ n i, adm n i → ∀ v, L v (tw i) = T v i) ∧
      (∀ n i, adm n i → ∀ v ∉ E, (L v (tw i)).1 = (L v i).1) ∧
      ∀ e, (∀ n i, i ∈ patternRow s lab e n ↔ harmonicSelected E l (squarefreeSigns w σ e)
        (fun _ => none) (fun _ => none) adm L T n (tw i)) ∧
        ∀ Z : ι → ℂ → ℂ, harmonicIndexedPacket E l (squarefreeSigns w σ e)
          (fun _ => none) (fun _ => none) adm L T (Z ∘ tw) Z tw s (patternRow s lab e)
          (fun n => (patternRow s lab e n).image tw) := by
  intro adm L T lab
  obtain ⟨tw,_,_,_,u,U,inv,_,_,_,_,hw,_,_,_,_,inter,_,_,ht,away⟩ :=
    harmonic_rational_action hD j μ ν Q ξ C spec M A x slices (fun v i _ _ => irr v (x v i))
  have wt (n i) : adm n i ↔ adm n (tw i) := hw (k n) i
  have labels (n i) (h : adm n i) (v) : L v (tw i) = T v i :=
    (ht (k n) i h v).trans (congrArg (A v).label
      (agree v _ _ (U v (x v i)) (inter v i (k n) h)).symm)
  have out (n i) (h : adm n i) (v) (hv : v ∉ E) : (L v (tw i)).1 = (L v i).1 :=
    away (k n) i h v (harmonic_rat_away N D hN hD v hv)
  have row := harmonic_pattern_row N D hN hD σ hb hs M A t irr V un ram x adm s base
  refine ⟨tw,inv,wt,labels,out,fun e => ?_⟩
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
