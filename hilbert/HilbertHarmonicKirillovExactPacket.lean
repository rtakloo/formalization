import HilbertHarmonicExactRationalLevel
import HilbertHarmonicUniformShell
import HilbertHarmonicPacketCompared
import HilbertHarmonicKirillovPowers

/-! §24, lines 5504–5515. Use the original Kirillov spectral tests
at every weight. The exact row provides one packet simultaneously
for all normalized newvector tuples in the central comparison. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable trace_product_right
  trace_product_haar adelicMeas adelicBorel localMeas localBorel localProper hHaar mixedUnitBorel
  projMeas projBorel localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 400000
local notation "P" => FinitePlace ℚ
local notation "F₀" => finitePGLHaar ℚ
variable {ι : Type} (N : ℕ) (D : ℤ) (hN : Squarefree N) (hD : rationalFundamental D)
local notation "E" => harmonicRatSupport N D
local notation "S" => mixedPrimeSet E
local notation "l" => (fun w : P => N.factorization (harmonicRatNorm w))
variable (η : InfinitePlace ℚ → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (Y₀ : ∀ w : P, HarmonicKirillovData w)
local notation "M" => (fun w => harmonicKirillovPlace w (Y₀ w))
local notation "Ω" => Lp ℂ 2 (traceVolume F₀ η)

include hN hD in
theorem harmonic_kirillov_exact_packet
    (A : ∀ w, MixedFamily w (M w))
    (t : ∀ w, (M w).D.Ω → (M w).D.Ω)
    (r : P → ℕ) (data : ∀ w, harmonicRelativeInput w (M w) (A w) (t w) (r w))
    (H : ℕ → InfinitePlace ℚ → ℕ) (H_eq : ∀ n j, H n j = n+2)
    (x : ∀ w, ι → (M w).D.Ω)
    (Q : ι → Submodule ℂ Ω)
    (ξ : Measure (AdeleRing (𝓞 ℚ) ℚ)) (s : Set (AdeleRing (𝓞 ℚ) ℚ))
    (spec : HarmonicSpectrum (traceRight F₀ η) (harmonicCuspSpace F₀ η ξ s) Q)
    (slices : ∀ w i k, harmonicArchAdmission η (Q i) (H k) →
      harmonicHasSlice w (M w) F₀ η (Q i) (x w i))
    (model : ∀ n j, harmonicDiskModel (η j) (2*(n+1)+1))
    (bern : ∀ w : P, harmonicBernsteinBound w)
    (dim : ∀ k, ∀ J : Ideal (𝓞 ℚ), J ≠ 0 → FiniteDimensional ℂ
      (KLFixed η (harmonicArchSpace η (fun j => 2*H k j-1)) J))
    (realize : ∀ n, harmonicFiniteRealization E η Y₀ x H A Q (fun w _ => (M w).B) n) :
    let K₀ := fun n => ∏ j, 2 * (H n j:ℝ)
    let b₀ := fun n i (q : Places S (K₀ n)) =>
      2 * (harmonicClassAlpha (goodPlace q) (M (goodPlace q)) (A (goodPlace q))
        (x (goodPlace q) i) : ℂ).re
    (∀ w ∉ E, (M w).D.μ ((A w).family.levels 0) = 1) ∧
    ∃ s₀ : ℕ → Finset ι,
      (∀ n i, i ∈ s₀ n ↔ harmonicArchAdmission η (Q i) (H n) ∧
        ∀ w, ((A w).label (x w i)).1 = l w) ∧
      (∀ n, (s₀ n).card ≤ Module.finrank ℂ
        (KLFixed η (harmonicArchSpace η (fun j => 2*H n j-1)) (wwLevelIdeal E (fun _ => 2)))) ∧
      (∀ n, ∃ T : PacketModel E mixedTraceChar (fun w _ => M w) (fun w _ => x w)
          (s₀ n) (fun _ => 0) (b₀ n) η (fun _ => 2*(n+1)+1) Ω,
        T.ρ = traceRight F₀ η ∧ ∀ i u, T.vector i u ∈ Q i.val) ∧
      ∀ n, ∀ i ∈ s₀ n,
        let σ := fun w => x w i
        let a := fun w : E => harmonicAxisNew M A σ w
        ∃ (p : Finset ι) (hi : i ∈ p) (B : Set (Ideal (𝓞 ℚ))) (K : ℝ)
          (d : Places B K → ℕ) (b : ι → Places B K → ℝ)
          (T : PacketModel E mixedTraceChar (fun w _ => M w) (fun w _ => x w)
            p d b η (fun _ => 2*(n+1)+1) Ω),
          T.ρ = traceRight F₀ η ∧ (∀ w ∈ E, w.maximalIdeal.asIdeal ∈ B) ∧
          T.vector ⟨i,hi⟩ (fun w => (‖a w‖ : ℂ)⁻¹ • a w) ∈ Q i ∧
          ∀ w : E, harmonicAdmissible (M w).D (σ w) := by
  intro K₀ b₀
  have weight (n) : (fun j => 2*H n j-1) = fun _ : InfinitePlace ℚ => 2*(n+1)+1 := by
    funext j
    rw [H_eq]
    omega
  have disk (n j) : harmonicDiskModel (η j) (2*H n j-1) := by
    rw [congrFun (weight n) j]
    exact model n j
  have build (n) (p : Finset ι)
      (hp : ∀ i ∈ p, (harmonicArchAdmission η (Q i) (H n) ∧
          ∀ w ∉ E, ((A w).label (x w i)).1 = 0) ∧
          ∀ w : E, ((A w.val).label (x w.val i)).1 ≤ 2) :
      ∃ T : PacketModel E mixedTraceChar (fun w _ => M w) (fun w _ => x w)
          p (fun _ => 0) (b₀ n) η (fun j => 2*H n j-1) Ω,
        T.ρ = traceRight F₀ η ∧ ∀ i u, T.vector i u ∈ Q i.val := by
    obtain ⟨T,he,hm,_⟩ := realize n p (fun i hi => (hp i hi).1)
    exact ⟨T,he,hm⟩
  obtain ⟨s₀,p,original,_,_,cards,_,models⟩ := harmonic_exact_rational_level η N D hN hD
    M A x Q ξ s spec H K₀ b₀ (fun n i hi w => slices w i n hi)
    (fun n => dim n _ (wwLevelIdeal_ne E (fun _ => 2))) disk build
  have ready (n) : ∃ T : PacketModel E mixedTraceChar (fun w _ => M w) (fun w _ => x w)
      (s₀ n) (fun _ => 0) (b₀ n) η (fun _ => 2*(n+1)+1) Ω,
      T.ρ = traceRight F₀ η ∧ ∀ i u, T.vector i u ∈ Q i.val := by
    rw [← weight n]
    obtain ⟨T,he,hm,_⟩ := models n
    exact ⟨T,he,hm⟩
  refine ⟨fun w _ => harmonic_kirillov_mass w (Y₀ w) (A w),s₀,original,
    fun n => (cards n).2.1.trans (cards n).2.2,ready,?_⟩
  intro n i hi σ a
  obtain ⟨T,he,hm⟩ := ready n
  refine ⟨s₀ n,hi,S,K₀ n,fun _ => 0,b₀ n,T,he,fun w => (mixed_prime_mem E w).mpr,
    hm ⟨i,hi⟩ _,?_⟩
  intro w
  obtain ⟨_,_,_,_,_,_,irr,_⟩ := data w.val
  exact harmonic_bernstein_transport w.val (M w.val) (bern w.val) _ (irr _)

end QuadraticTwists.Hilbert.Hecke
