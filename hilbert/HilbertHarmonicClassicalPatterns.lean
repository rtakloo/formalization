import HilbertHarmonicClassicalDensity
import HilbertHarmonicExactPatterns

/-! §30, lines 7036–7039. Restrict the original Atkin–Lehner signs
to the residual primes and transport the moving sign conditions. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Finset QuadraticTwists.Moments
open scoped Classical
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
local notation "P" => FinitePlace ℚ
local notation "W" => harmonicRatPlace
variable {ι κ : Type} (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
    (N : ℕ) (D : ℤ) (M : ∀ v : P, TracePlace v (mixedTraceChar v)
    (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (J : ∀ v, MixedFamily v (M v)) (x : ∀ v, ι → (M v).D.Ω)
set_option quotPrecheck false
local notation "sign" => (fun i p => squarefreeUnit ((J (W p)).label (x (W p) i)).2)
local notation "eig" => (fun i p => (harmonicEigen (W p) (M (W p)) (J (W p)) (x (W p) i):ℂ))
open Topology
local notation "S" => patternPrimes N D

theorem harmonic_classical_patterns (hN : Squarefree N)
    (s : ℕ → Finset ι) (t : ℕ → Finset κ)
    (e : ∀ n, ↥(s n) ≃ ↥(t n))
    (tw : ι → ι) (L : ι → ℂ → ℂ)
    (line : ∀ n, ∀ i ∈ s n, harmonicLineContinuation ν N D M J x i (n+1)
      (fun z => L (tw i) (z - (((n+1:ℕ):ℂ)+1/2))))
    (G : ℕ → κ → ℂ → ℂ) (a l : ℕ → κ → ℕ → ℂ) (ε : ℕ → κ → ℕ → ℤˣ)
    (good : ∀ n (i : s n), ∀ p : ℕ, p.Prime → ¬ p ∣ N → l n (e n i).val p = eig i.val p)
    (bad : ∀ n (i : s n), ∀ p ∈ N.primeFactors, ε n (e n i).val p = sign i.val p)
    (law : ∀ n, ∀ j ∈ t n, harmonicEulerRow (a n j)
      (harmonicPrimeClassical N (n+1) (l n j) (fun p => (ε n j p:ℂ)))
      (harmonicSecondClassical N (n+1)))
    (diff : ∀ n, ∀ j ∈ t n, Differentiable ℂ (G n j))
    (series : ∀ n, ∀ j ∈ t n, ∃ C : ℝ, ∀ y : ℝ, C < y → HasSum
      (fun m : ℕ => ((rationalKronecker D (m+1):ℂ) * a n j (m+1)) /
        (↑((m:ℝ)+1):ℂ)^(y:ℂ)) (G n j y))
    (H : ℕ → InfinitePlace ℚ → ℕ) (H_eq : ∀ n j, H n j = n+2)
    (h : ℕ → ℝ) (χ : ℤˣ) :
    let Y := fun (_ : ℕ) i => L (tw i) (1/2)
    let Z := fun n j => G n j ((n:ℂ)+2)
    let lab := fun (_ : ℕ) i (p : ↥S) => sign i p.val
    let labels := fun n j (p : ↥S) => ε n j p.val
    let K := fun n => ∏ u, 2*(H n u:ℝ)
    let K' := fun n : ℕ => 2*((n:ℝ)+2)
    let root := fun n : ℕ => patternRoot χ (n+1)
    (∀ b : ℕ → (↥S → ℤˣ) → Prop,
      let src := fun n => (s n).filter fun i => b n (lab n i)
      let dst := fun n => (t n).filter fun j => b n (labels n j)
      ∀ n, (src n).card = (dst n).card ∧
        (harmonicFullEvent K h src Y n).card = (harmonicFullEvent K' h dst Z n).card) ∧
    ((∀ n, ∀ i ∈ s n, root n * ∏ p, lab n i p = -1 → Y n i = 0) →
      ∀ n, ∀ j ∈ t n, root n * ∏ p, labels n j p = -1 → Z n j = 0) ∧
    ((∀ b : ↥S → ℤˣ, ∀ f : ℕ → ℕ, StrictMono f →
      (∀ j, root (f j) * ∏ p, b p = 1) →
      1/4 ≤ liminf (fun j => ((harmonicFullEvent K h (patternRow s lab b) Y (f j)).card:ℝ) /
        (patternRow s lab b (f j)).card) atTop) →
      ∀ b : ↥S → ℤˣ, ∀ f : ℕ → ℕ, StrictMono f →
      (∀ j, root (f j) * ∏ p, b p = 1) →
      1/4 ≤ liminf (fun j => ((harmonicFullEvent K' h (patternRow t labels b) Z (f j)).card:ℝ) /
        (patternRow t labels b (f j)).card) atTop) ∧
    ((1 < (∏ p ∈ S, p) →
      Tendsto (fun n => (((s n).filter fun i => root n * ∏ p, lab n i p = 1).card:ℝ) /
        (s n).card) atTop (𝓝 (1/2)) ∧
      Tendsto (fun n => (((s n).filter fun i => root n * ∏ p, lab n i p = -1).card:ℝ) /
        (s n).card) atTop (𝓝 (1/2)) ∧
      1/8 ≤ liminf (fun n => ((harmonicFullEvent K h s Y n).card:ℝ) / (s n).card) atTop) →
      1 < (∏ p ∈ S, p) →
      Tendsto (fun n => (((t n).filter fun i => root n * ∏ p, labels n i p = 1).card:ℝ) /
        (t n).card) atTop (𝓝 (1/2)) ∧
      Tendsto (fun n => (((t n).filter fun i => root n * ∏ p, labels n i p = -1).card:ℝ) /
        (t n).card) atTop (𝓝 (1/2)) ∧
      1/8 ≤ liminf (fun n => ((harmonicFullEvent K' h t Z n).card:ℝ) / (t n).card) atTop) := by
  intro Y Z lab labels K K' root
  have weight : K = K' := by
    letI : Unique (InfinitePlace ℚ) := ⟨⟨Rat.infinitePlace⟩,fun _ => Subsingleton.elim _ _⟩
    funext n
    simp only [K,Fintype.prod_unique,H_eq,Nat.cast_add,Nat.cast_ofNat,K']
  obtain ⟨matched,_⟩ := harmonic_classical_density ν N D M J x hN s t e tw L line G a l ε
    good bad law diff series
  have center (n) (i : s n) : Z n (e n i).val = Y n i.val := (matched n i).2.1
  have pres (n) (i : s n) : lab n i.val = labels n (e n i).val := by
    funext p
    exact (bad n i p.val (mem_filter.mp p.property).1).symm
  have cards (b : ℕ → (↥S → ℤˣ) → Prop) :
      let src := fun n => (s n).filter fun i => b n (lab n i)
      let dst := fun n => (t n).filter fun j => b n (labels n j)
      ∀ n, (src n).card = (dst n).card ∧
        (harmonicFullEvent K h src Y n).card = (harmonicFullEvent K' h dst Z n).card := by
    intro src dst n
    constructor
    · exact harmonic_classical_filter_card (e n) _ _ fun i => by rw [pres n i]
    unfold harmonicFullEvent src dst
    rw [weight,filter_filter,filter_filter]
    apply harmonic_classical_filter_card (e n)
    intro i
    rw [pres n i,center n i]
  refine ⟨cards,?_,?_,?_⟩
  · intro vanish n j hj
    obtain ⟨i,hi⟩ := (e n).surjective ⟨j,hj⟩
    have eq : (e n i).val = j := congrArg Subtype.val hi
    rw [← eq,← pres n i,center n i]
    exact vanish n i.val i.property
  · intro quarter b f hf pos
    have eq (n) : (patternRow s lab b n).card = (patternRow t labels b n).card ∧
        (harmonicFullEvent K h (patternRow s lab b) Y n).card =
          (harmonicFullEvent K' h (patternRow t labels b) Z n).card := by
      constructor
      · unfold patternRow
        exact harmonic_classical_filter_card (e n) _ _ fun i => by rw [pres n i]
      unfold harmonicFullEvent patternRow
      rw [weight,filter_filter,filter_filter]
      apply harmonic_classical_filter_card (e n)
      intro i
      rw [pres n i,center n i]
    have q := quarter b f hf pos
    simp_rw [show ∀ n, (patternRow s lab b n).card = (patternRow t labels b n).card from
      fun n => (eq n).1,show ∀ n, (harmonicFullEvent K h (patternRow s lab b) Y n).card =
        (harmonicFullEvent K' h (patternRow t labels b) Z n).card from fun n => (eq n).2] at q
    exact q
  intro whole nontrivial
  have allRows (n) : (s n).card = (t n).card ∧
      (harmonicFullEvent K h s Y n).card = (harmonicFullEvent K' h t Z n).card := by
    simpa using cards (fun _ _ => True) n
  have split (u : ℤˣ) (n) :
      ((s n).filter fun i => root n * ∏ p, lab n i p = u).card =
        ((t n).filter fun j => root n * ∏ p, labels n j p = u).card := by
    exact harmonic_classical_filter_card (e n) _ _ fun i => by rw [pres n i]
  have q := whole nontrivial
  simp_rw [split,show ∀ n, (s n).card = (t n).card from fun n => (allRows n).1,
    show ∀ n, (harmonicFullEvent K h s Y n).card = (harmonicFullEvent K' h t Z n).card from
      fun n => (allRows n).2] at q
  exact q

end QuadraticTwists.Hilbert.Hecke
