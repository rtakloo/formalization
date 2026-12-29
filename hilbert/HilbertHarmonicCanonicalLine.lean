import HilbertHarmonicVaryingCompared
import HilbertHarmonicRealizationIndependence

/-! §30, lines 7036–7039. A canonical classical continuation for each
original member, independent of the normalized realization even on subfamilies. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Finset ContinuousLinearMap
open scoped Classical InnerProductSpace ComplexConjugate
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
local notation "P" => FinitePlace ℚ
variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) ν)
local notation "R" => traceRight (finitePGLHaar ℚ) ν
variable (Nlev : ℕ) (D : ℤ) (hN : Squarefree Nlev) (hD : rationalFundamental D)
local notation "S" => patternPrimes Nlev D
local notation "B₀" => D.natAbs.primeFactors
local notation "W" => harmonicRatPlace



local notation "E" => harmonicRatSupport Nlev D
variable (A : ∀ w : P, HarmonicKirillovData w)
local notation "M" => (fun w => harmonicKirillovPlace w (A w))
variable (J : ∀ w, MixedFamily w (harmonicKirillovPlace w (A w)))
variable {ι : Type} (component : ∀ w, ι → (harmonicKirillovPlace w (A w)).D.Ω)
local notation "k" => (fun n : ℕ => fun _ : InfinitePlace ℚ => 2*(n+1)+1)
local notation "u₀" => (fun (i : ι) (v : E) => harmonicAxisNew M J (fun w => component w i) v)
local notation "u₂" => (fun (i : ι) (v : E) => (‖u₀ i v‖ : ℂ)⁻¹ • u₀ i v)

variable (H₀ : ℕ → InfinitePlace ℚ → ℕ)
local notation "K" => (fun n => ∏ j, 2 * (H₀ n j : ℝ))
set_option quotPrecheck false
local notation "sat" => (fun n i (q : Places (mixedPrimeSet E) (K n)) =>
    2 * (harmonicClassAlpha (goodPlace q) (M (goodPlace q)) (J (goodPlace q))
      (component (goodPlace q) i) : ℂ).re)
local notation "B" => (fun (w : P) (_ : w ∈ E) => (M w).B)

set_option autoImplicit false
set_option maxRecDepth 4000
include hN hD in
theorem harmonic_canonical_line [DecidableEq ι]
    (wt : ∀ n j, H₀ n j = n+2)
    (T : ι → Submodule ℂ H) {C : Submodule ℂ H}
    (spec : HarmonicSpectrum R C T)
    (s : ℕ → Finset ι)
    (original : ∀ n i, i ∈ s n ↔ harmonicArchAdmission ν (T i) (H₀ n) ∧
      ∀ w, ((J w).label (component w i)).1 = Nlev.factorization (harmonicRatNorm w))
    (realize : ∀ n, harmonicFiniteRealization E ν A component H₀ J T B n)
    (j : InfinitePlace ℚ)
    (exh : ∀ w, harmonicExhaustiveTemperedDual w (M w))
    (fell : ∀ w i, harmonicFell (M w).D i)
    (ir : ∀ w i, harmonicHilbertIrred (M w).D i)
    (ind : ∀ w, harmonicUnitaryInductionCriterion w (M w))
    (principal : ∀ (w : P) (β : ℂˣ),
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ) →
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ)⁻¹ →
      ∀ Y : Submodule ℂ (LocalPGL (fieldAt w) → ℂ), Y ≠ ⊥ →
      (∀ f ∈ Y, harmonicSmoothInduced w β f) →
      (∀ g : LocalPGL (fieldAt w), ∀ f ∈ Y, (fun x => f (x*g)) ∈ Y) →
      ∀ f, harmonicSmoothInduced w β f → f ∈ Y)
    (admiss : ∀ w : E, ∀ i, harmonicAdmissible (M w).D i)
    (model : ∀ n j, harmonicDiskModel (ν j) (2*H₀ n j-1))
    (slice : ∀ n i, harmonicArchAdmission ν (T i) (H₀ n) → ∀ w,
      harmonicHasSlice w (M w) (finitePGLHaar ℚ) ν (T i) (component w i))
    (ε : ℤˣ) (he : (ε:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p))
    (tw : ι → ι) (t : ∀ v, (M v).D.Ω → (M v).D.Ω)
    (classes : ∀ n i, harmonicArchAdmission ν (T i) (H₀ n) → ∀ w, component w (tw i) = t w (component w i))
    (V : ∀ v i, (M v).D.X i ≃ₗᵢ[ℂ] (M v).D.X (t v i))
    (un : ∀ v (hd : ¬ (harmonicRatNorm v:ℤ) ∣ D) i m z,
      (M v).D.ρ (t v i) ((M v).H.e (projAt v m)) (V v i z) =
      harmonicRatUnram v (harmonic_rat_unit D hD v hd).unit m.val.det •
        V v i ((M v).D.ρ i ((M v).H.e (projAt v m)) z))
    (ram : ∀ p (hp : p ∈ B₀),
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      ∀ i m z, (M (W p)).D.ρ (t (W p) i) ((M (W p)).H.e (projAt (W p) m)) (V (W p) i z) =
      harmonicPadicChar hD hp ((harmonic_completion (p:=p)).choose m.val.det) •
        V (W p) i ((M (W p)).D.ρ i ((M (W p)).H.e (projAt (W p) m)) z))

    (transport : ∀ n i, harmonicArchAdmission ν (T i) (H₀ n) →
      harmonicArchAdmission ν (T (tw i)) (H₀ n))
    (L : ι → ℂ → ℂ)
    (full : ∀ n i, harmonicArchAdmission ν (T i) (H₀ n) → Differentiable ℂ (L i) ∧
      ∃ c d, harmonicFullRay c d (L i) ∧
        ∀ w, harmonicNewRoots w (M w) (J w) (component w i) (c w) (d w)) :
    let F := fun (n : ℕ) (i : ι) (z : ℂ) => L (tw i) (z - (((n+1:ℕ):ℂ)+1/2))
    (∀ n, ∀ i ∈ s n, harmonicLineContinuation ν Nlev D M J component i (n+1) (F n i) ∧
      F n i ((n:ℂ)+2) = L (tw i) (1/2) ∧
      harmonicComparedValue ν Nlev D M J component i (n+1) (F n i ((n:ℂ)+2)) ∧
      (patternRoot ε (n+1) *
        (∏ p : S, squarefreeUnit ((J (W p)).label (component (W p) i)).2) = -1 →
        F n i ((n:ℂ)+2) = 0) ∧
      ∀ G : ℂ → ℂ, harmonicLineContinuation ν Nlev D M J component i (n+1) G →
        G = F n i) ∧
    ∀ (r : ℕ → Finset ι), (∀ n, r n ⊆ s n) → ∀ G : ℕ → ι → ℂ → ℂ,
      (∀ n, ∀ i ∈ r n, harmonicLineContinuation ν Nlev D M J component i (n+1) (G n i)) →
      ∀ (cut h : ℕ → ℝ),
        harmonicFullEvent cut h r (fun n i => G n i ((n:ℂ)+2)) =
        harmonicFullEvent cut h r (fun _ i => L (tw i) (1/2)) := by
  intro F
  obtain ⟨Y,central,comp,neg,packets⟩ :=
    harmonic_varying_compared ν Nlev D hN hD A J component H₀ wt T spec s original realize j
      exh fell ir ind principal admiss model slice ε he tw t classes V un ram transport L full
  have bad (w) (hw : w ∈ E) : w.maximalIdeal.asIdeal ∈ mixedPrimeSet E := ⟨w,hw,rfl⟩
  have red (i) : harmonicReducing ν (T i) := ⟨spec.closed i,spec.inv i⟩
  have irr (i) : ∀ X, X ≤ T i → X ≠ ⊥ → harmonicReducing ν X → X = T i :=
    fun X sub ne h => spec.irr i X sub ne h.1 h.2
  have weight (n) : (fun j => 2*H₀ n j-1) = k n := by
    funext j
    change 2*H₀ n j-1 = 2*(n+1)+1
    rw [wt]
    omega
  have disk (n j) : harmonicDiskModel (ν j) (k n j) := by
    rw [← weight]
    exact model n j
  have cont (n : ℕ) (i : ι) (hi : i ∈ s n) :
      harmonicLineContinuation ν Nlev D M J component i (n+1) (F n i) := by
    obtain ⟨Q,u,G,hr,_,row⟩ := packets n
    let a : s n := ⟨i,hi⟩
    obtain ⟨eq,mem,_,diff,series,shift,_⟩ := row a
    have same : F n i = G a := by
      funext z
      change L (tw a.val) (z - (((n+1:ℕ):ℂ)+1/2)) = G a z
      rw [← shift,sub_add_cancel]
    rw [same]
    obtain ⟨ha,hc⟩ := (original n i).mp hi
    have law := harmonic_line_row ν Nlev D hN hD M J component i (n+1) hi (u a) 1 one_ne_zero
      Q hr bad j exh (fun w => fell w _) ir ind principal hc (T i) (red i) (irr i)
      (by rw [one_smul]; exact eq) mem (fun w => admiss w _) (disk n)
      (fun w _ => slice n i ha w) ε he
    refine ⟨diff,u a,law,((n+1:ℕ):ℝ)+3,?_⟩
    intro x hx
    exact series x (by simpa using hx)
  have center (n : ℕ) (i : ι) : F n i ((n:ℂ)+2) = L (tw i) (1/2) := by
    dsimp only [F]
    congr 1
    push_cast
    ring
  constructor
  · intro n i hi
    have val := (center n i).trans (central n i hi)
    refine ⟨cont n i hi,center n i,?_,?_,fun G hG =>
      harmonic_line_unique ν Nlev D M J component i (n+1) hG (cont n i hi)⟩
    · rw [val]
      exact comp n i hi
    · rw [val]
      exact neg n i hi
  intro r sub G hG cut h
  funext n
  apply filter_congr
  intro i hi
  dsimp only
  rw [harmonic_line_unique ν Nlev D M J component i (n+1) (hG n i hi)
    (cont n i (sub n hi)),center]

end QuadraticTwists.Hilbert.Hecke
