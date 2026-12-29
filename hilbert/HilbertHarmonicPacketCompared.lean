import HilbertHarmonicPacketEigen
import HilbertHarmonicClassEuler
import HilbertHarmonicRationalEighth
import HilbertHarmonicPacketHol

/-! §30, lines 7036–7039. Identify the member's classical central value
using the full table ray at the actual twisted index. -/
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
variable (M : ∀ v : P, TracePlace v (mixedTraceChar v)
    (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (J : ∀ v, MixedFamily v (M v))
variable {ι : Type} (component : ∀ w, ι → (M w).D.Ω) {L₀ : Finset ι}
    {B : Set (Ideal (𝓞 ℚ))} {K : ℝ} {r : Places B K → ℕ} {x : ι → Places B K → ℝ}
    (a : L₀)
local notation "σ₀" => (fun w => component w a.val)
local notation "u₁" => (fun v : E => harmonicAxisNew M J σ₀ v)
local notation "u₂" => (fun i : E => (‖u₁ i‖ : ℂ)⁻¹ • u₁ i)

local notation "G" => TraceGroup ℚ
set_option quotPrecheck false
local notation "signs" => (fun p => (labelSign ((J (W p)).label (σ₀ (W p))).2 : ℂ))

local notation "eig" => (fun p => (harmonicEigen (W p) (M (W p)) (J (W p)) (σ₀ (W p)):ℂ))

include hN hD in
theorem harmonic_packet_compared
    (n : ℕ)
    (Q : PacketModel E mixedTraceChar (fun w _ => M w) (fun w _ => component w)
      L₀ r x ν (fun _ => 2*n+1) H)
    (hr : Q.ρ = R) (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ B)
    (j : InfinitePlace ℚ)
    (exh : ∀ w, harmonicExhaustiveTemperedDual w (M w))
    (fell : ∀ w, harmonicFell (M w).D (σ₀ w))
    (ir : ∀ w i, harmonicHilbertIrred (M w).D i)
    (ind : ∀ w, harmonicUnitaryInductionCriterion w (M w))
    (principal : ∀ (w : P) (β : ℂˣ),
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ) →
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ)⁻¹ →
      ∀ Y : Submodule ℂ (LocalPGL (fieldAt w) → ℂ), Y ≠ ⊥ →
      (∀ f ∈ Y, harmonicSmoothInduced w β f) →
      (∀ g : LocalPGL (fieldAt w), ∀ f ∈ Y, (fun x => f (x*g)) ∈ Y) →
      ∀ f, harmonicSmoothInduced w β f → f ∈ Y)
    (cond : ∀ v, ((J v).label (σ₀ v)).1 = Nlev.factorization (harmonicRatNorm v))
    (T : Submodule ℂ H) (red : harmonicReducing ν T)
    (irr : ∀ Y, Y ≤ T → Y ≠ ⊥ → harmonicReducing ν Y → Y = T)
    (image : Q.vector a u₂ ∈ T)
    (adm : ∀ i : E, harmonicAdmissible (M i).D (σ₀ i))
    (model : ∀ j, harmonicDiskModel (ν j) (2*n+1))
    (slice : ∀ w, ((J w).label (σ₀ w)).1 = 0 →
      harmonicHasSlice w (M w) (finitePGLHaar ℚ) ν T (σ₀ w))
    (ε : ℤˣ) (he : (ε:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p))
    (tw : ι → ι) (t : ∀ v, (M v).D.Ω → (M v).D.Ω)
    (classes : ∀ w, component w (tw a.val) = t w (σ₀ w))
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

    (Z : ℂ → ℂ) (diff : Differentiable ℂ Z)
    (ray : harmonicFullRay
      (fun w => harmonicClassFirst w (M w) (J w) (component w (tw a.val)))
      (fun w => harmonicClassSecond w (M w) (J w) (component w (tw a.val))) Z) :
    let Y := Z (1/2)
    harmonicComparedValue ν Nlev D M J component a.val n Y ∧
    ∃ (u : harmonicFiniteSmooth ν (fun _ => 2*n+1)) (F : ℂ → ℂ),
      u.val = Q.vector a u₂ ∧ ‖u.val‖ = 1 ∧
      let f := harmonicAxisPositive (harmonicUpperAxis n (harmonicRealization ν (fun _ => 2*n+1) u))
      f 1 ≠ 0 ∧ Differentiable ℂ F ∧
      (∀ s : ℂ, (n:ℝ)+3 < s.re → HasSum
        (fun i : ℕ => (rationalKronecker D (i+1):ℂ) * (f (i+1) / f 1) /
          (↑((i:ℝ)+1):ℂ)^s) (F s)) ∧
      (∀ s : ℂ, F (s+((n:ℂ)+1/2)) = Z s) ∧ F ((n:ℂ)+1) = Y ∧
      (patternRoot ε n * (∏ p : S, squarefreeUnit ((J (W p)).label (σ₀ (W p))).2) = -1 →
        Y = 0) := by
  intro Y
  let η := fun p => squarefreeUnit ((J (W p)).label (σ₀ (W p))).2
  have sign : ∀ p : ℕ, p.Prime → p ∣ Nlev → signs p = ((η p:ℤ):ℂ) := by
    intro p _ _
    dsimp [η]
    cases ((J (W p)).label (σ₀ (W p))).2 <;> norm_num [labelSign,squarefreeUnit]
  have sm := harmonic_packet_arch ν _ Q hr model a u₂
  obtain ⟨laws,_,_,_,_,u,y,_,_,_,hu,unit,_,hf,_,twist,compare⟩ :=
    harmonic_packet_eigen ν Nlev D hN hD η M J component a n Q hr bad j exh fell ir ind
      principal cond sign T red irr image adm sm slice ε he
  have cover (w : P) (hw : w ∉ E) : ¬ harmonicRatNorm w ∣ Nlev ∧ ¬ (harmonicRatNorm w:ℤ) ∣ D := by
    refine ⟨?_,harmonic_rat_away Nlev D hN hD w hw⟩
    intro hd
    apply hw
    rw [harmonic_rat_support_iff Nlev D hN hD,harmonic_rat_dvd]
    exact dvd_mul_of_dvd_left hd _
  simp only [classes] at ray
  let z := fun w => harmonicClassAlpha w (M w) (J w) (t w (σ₀ w))
  obtain ⟨c,d,roots,hz,good,bd,full⟩ :=
    harmonic_class_twisted M J σ₀ (fun w => t w (σ₀ w)) Nlev hN D hD cond ir
      (fun w => V w (σ₀ w)) (fun w hd => un w hd (σ₀ w))
      (by
        intro p hp
        letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
        intro w m b
        rw [← RingHom.map_det]
        exact ram p hp (σ₀ w) m b) E cover Z ray
  obtain ⟨F,hF,series,shift,central,zero⟩ := compare c d roots E z hz good bd Z diff full
  refine ⟨⟨L₀,a.property,B,K,r,x,Q,j,T,eig,c,d,E,z,Z,hr,bad,exh,fell,ir,ind,principal,cond,
    red,irr,image,adm,sm,fun p pr hp => (laws p pr hp).1,fun p pr hp _ => (laws p pr hp).2,
    roots,hz,good,bd,diff,full,rfl⟩,u,F,hu,unit,hf,hF,?_,shift,central,zero⟩
  intro s hs
  have h := series s hs
  simp only [twist _ (Nat.succ_pos _)] at h
  exact h

end QuadraticTwists.Hilbert.Hecke
