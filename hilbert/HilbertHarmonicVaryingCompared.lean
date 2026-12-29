import HilbertHarmonicPacketCompared
import HilbertHarmonicUniformShell
import HilbertHarmonicArchAdmission

/-! §30, lines 7036–7039. Use the original Kirillov tests at the varying
cutoff, with a single simultaneous realization at each weight. -/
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
theorem harmonic_varying_compared [DecidableEq ι]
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
    ∃ Y : ℕ → ι → ℂ,
      (∀ n, ∀ i ∈ s n, L (tw i) (1/2) = Y n i) ∧
      (∀ n, ∀ i ∈ s n, harmonicComparedValue ν Nlev D M J component i (n+1) (Y n i)) ∧
      (∀ n, ∀ i ∈ s n, patternRoot ε (n+1) *
        (∏ p : S, squarefreeUnit ((J (W p)).label (component (W p) i)).2) = -1 → Y n i = 0) ∧
      ∀ n, ∃ (Q : PacketModel E mixedTraceChar (fun w _ => M w) (fun w _ => component w)
          (s n) (fun _ => 0) (sat n) ν (k n) H)
        (u : ↥(s n) → harmonicFiniteSmooth ν (k n)) (F : ↥(s n) → ℂ → ℂ),
        Q.ρ = R ∧ Orthonormal ℂ (fun a => (u a).val) ∧
        ∀ a : s n, (u a).val = Q.vector a (u₂ a.val) ∧ (u a).val ∈ T a.val ∧
          let f := harmonicAxisPositive (harmonicUpperAxis (n+1) (harmonicRealization ν (k n) (u a)))
          f 1 ≠ 0 ∧ Differentiable ℂ (F a) ∧
          (∀ z : ℂ, ((n+1:ℕ):ℝ)+3 < z.re → HasSum
            (fun i : ℕ => (rationalKronecker D (i+1):ℂ) * (f (i+1) / f 1) /
              (↑((i:ℝ)+1):ℂ)^z) (F a z)) ∧
          (∀ z : ℂ, F a (z+(((n+1:ℕ):ℂ)+1/2)) = L (tw a.val) z) ∧
          F a ((n:ℂ)+2) = Y n a.val := by
  let Y := fun (_ : ℕ) i => L (tw i) (1/2)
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
  have packet (n) : ∃ Q : PacketModel E mixedTraceChar (fun w _ => M w) (fun w _ => component w)
        (s n) (fun _ => 0) (sat n) ν (k n) H,
      Q.ρ = R ∧ ∀ a z, Q.vector a z ∈ T a.val := by
    rw [← weight]
    have admitAll (i) (hi : i ∈ s n) : harmonicArchAdmission ν (T i) (H₀ n) ∧
        ∀ w ∉ E, ((J w).label (component w i)).1 = 0 := by
      obtain ⟨ha,hc⟩ := (original n i).mp hi
      exact ⟨ha,fun w hw => (hc w).trans (harmonic_rat_outside Nlev D hN hD w hw)⟩
    obtain ⟨Q,hr,mem,_⟩ := realize n (s n) admitAll
    exact ⟨Q,hr,mem⟩
  choose Q hr mem using packet
  have row (n : ℕ) (a : s n) :
      harmonicComparedValue ν Nlev D M J component a.val (n+1) (Y n a.val) ∧
      ∃ (u : harmonicFiniteSmooth ν (k n)) (F : ℂ → ℂ),
        u.val = (Q n).vector a (u₂ a.val) ∧ ‖u.val‖ = 1 ∧
        let f := harmonicAxisPositive (harmonicUpperAxis (n+1) (harmonicRealization ν (k n) u))
        f 1 ≠ 0 ∧ Differentiable ℂ F ∧
        (∀ z : ℂ, ((n+1:ℕ):ℝ)+3 < z.re → HasSum
          (fun i : ℕ => (rationalKronecker D (i+1):ℂ) * (f (i+1) / f 1) /
            (↑((i:ℝ)+1):ℂ)^z) (F z)) ∧
        (∀ z : ℂ, F (z+(((n+1:ℕ):ℂ)+1/2)) = L (tw a.val) z) ∧
        F (((n+1:ℕ):ℂ)+1) = Y n a.val ∧
        (patternRoot ε (n+1) *
          (∏ p : S, squarefreeUnit ((J (W p)).label (component (W p) a.val)).2) = -1 →
          Y n a.val = 0) := by
    obtain ⟨ha,hc⟩ := (original n a.val).mp a.property
    obtain ⟨diff,c,d,ray,roots⟩ := full n (tw a.val) (transport n a.val ha)
    exact harmonic_packet_compared ν Nlev D hN hD M J component a (n+1) (Q n) (hr n) bad
      j exh (fun w => fell w _) ir ind principal hc (T a.val) (red _) (irr _) (mem n a _)
      (fun w => admiss w _) (disk n) (fun w _ => slice n a.val ha w) ε he tw t (classes n a.val ha)
      V un ram _ diff (harmonic_class_ray M J (fun w => component w (tw a.val)) roots ray)
  refine ⟨Y,fun _ _ _ => rfl,fun n i hi => (row n ⟨i,hi⟩).1,?_,?_⟩
  · intro n i hi neg
    obtain ⟨_,_,_,_,_,_,_,_,_,zero⟩ := (row n ⟨i,hi⟩).2
    exact zero neg
  intro n
  choose u F hu using fun a => (row n a).2
  refine ⟨Q n,u,F,hr n,⟨fun a => (hu a).2.1,?_⟩,?_⟩
  · intro a b hab
    change ⟪(u a).val,(u b).val⟫_ℂ = 0
    rw [(hu a).1,(hu b).1]
    exact (Q n).vector_orth a b hab _ _
  intro a
  obtain ⟨eq,_,first,diff,series,shift,center,_⟩ := hu a
  refine ⟨eq,eq.symm ▸ mem n a (u₂ a.val),first,diff,series,shift,?_⟩
  rw [← center]
  congr 1
  push_cast
  ring

end QuadraticTwists.Hilbert.Hecke
