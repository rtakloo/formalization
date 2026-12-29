import HilbertHarmonicPacketCentral
import HilbertHarmonicSliceMoment

/-! §30, lines 7036–7039. Transfer the local spherical eigenvalue along the
irreducible summand to the original packet, including primes in D away from N. -/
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

variable (η : ℕ → ℤˣ)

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

theorem harmonic_packet_spherical
    (n : ℕ)
    (Q : PacketModel E mixedTraceChar (fun w _ => M w) (fun w _ => component w)
      L₀ r x ν (fun _ => 2*n+1) H)
    (hr : Q.ρ = R) (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ B)
    (w : P) (hs : ((J w).label (σ₀ w)).1 = 0) :
    Q.vector a u₂ ∈ harmonicUnitSpace w ν := by
  intro y hy
  have cyl : ttFiniteInsert w y ∈ finiteCylinder E := by
    intro j _
    by_cases h : j = w
    · subst j
      rw [tt_finsert_same]
      exact hy
    rw [tt_finsert_other w j h]
    exact (integralPGL _).one_mem
  rw [harmonic_packet_cylinder ν _ Q hr bad a u₂ _ cyl]
  apply congrArg (Q.vector a)
  funext i
  by_cases h : i.val = w
  · subst w
    rw [tt_finsert_same]
    rw [← kOneImage_zero,← hs,kOneImage_eq] at hy
    obtain ⟨m,hm,e⟩ := hy
    rw [← e,Function.comp_apply,map_smul]
    have eq : originalEquiv i.val (M i) (pglAtHomeo i.val (projAt i.val m)) =
        (M i).H.e (projAt i.val m) := by
      change (M i).H.e ((pglAtHomeo i.val).symm (pglAtHomeo i.val _)) = _
      rw [Homeomorph.symm_apply_apply]
    rw [eq]
    exact congrArg (fun z => (‖u₁ i‖ : ℂ)⁻¹ • z) (((J i).family.table (σ₀ i)).fixed m hm)
  rw [tt_finsert_other w i.val h,map_one,packetBad_one]

include hN hD in
theorem harmonic_packet_eigen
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
    (sign : ∀ p : ℕ, p.Prime → p ∣ Nlev →
      (labelSign ((J (W p)).label (σ₀ (W p))).2 : ℂ) = ((η p:ℤ):ℂ))
    (T : Submodule ℂ H) (red : harmonicReducing ν T)
    (irr : ∀ Y, Y ≤ T → Y ≠ ⊥ → harmonicReducing ν Y → Y = T)
    (image : Q.vector a u₂ ∈ T)
    (adm : ∀ i : E, harmonicAdmissible (M i).D (σ₀ i))
    (sm : Q.vector a u₂ ∈ harmonicArchSpace ν (fun _ => 2*n+1))
    (slice : ∀ w, ((J w).label (σ₀ w)).1 = 0 →
      harmonicHasSlice w (M w) (finitePGLHaar ℚ) ν T (σ₀ w))
    (ε : ℤˣ) (he : (ε:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p))
    : (∀ p : ℕ, p.Prime → ¬ p ∣ Nlev →
        harmonicDegreeOne (W p) ν (Q.vector a u₂) = ((Real.sqrt p:ℂ)*eig p) • Q.vector a u₂ ∧
        ‖eig p‖ ≤ 2) ∧
      ∃ (Ξ : G →* ℂ) (U : H ≃ₗᵢ[ℂ] H) (σ : ∀ w, (M w).D.Ω)
      (V : ∀ w, (M w).D.X (σ₀ w) ≃ₗᵢ[ℂ] (M w).D.X (σ w))
      (x y : harmonicFiniteSmooth ν (fun _ => 2*n+1)),
      (∀ w (m : InvertibleAt w) v, (M w).D.ρ (σ w) ((M w).H.e (projAt w m)) (V w v) =
        Ξ (harmonicInsert w m) • V w ((M w).D.ρ (σ₀ w) ((M w).H.e (projAt w m)) v)) ∧
      (∀ g v, R g (U v) = Ξ g • U (R g v)) ∧
      (∀ b : (AdeleRing (𝓞 ℚ) ℚ)ˣ, Ξ (mellinRepresentative b) =
        (harmonicIdeleClass hD j (b : mellinClass ℚ)).val) ∧
      x.val = Q.vector a u₂ ∧ ‖x.val‖ = 1 ∧ y.val = U (Q.vector a (fun i => (V i).symm (harmonicAxisNew M J σ i))) ∧
      let a := harmonicAxisPositive (harmonicUpperAxis n (harmonicRealization ν (fun _ => 2*n+1) x))
      let b := harmonicAxisPositive (harmonicUpperAxis n (harmonicRealization ν (fun _ => 2*n+1) y))
      a 1 ≠ 0 ∧ b 1 ≠ 0 ∧
      (∀ i : ℕ, 0 < i → b i / b 1 = (rationalKronecker D i:ℂ) * (a i / a 1)) ∧
      ∀ (c d : P → ℂ), harmonicRayRoots Nlev D eig signs (c ∘ W) (d ∘ W) →
      ∀ (T : Finset P) (z : P → ℂˣ), (∀ v ∉ T, ‖(z v:ℂ)‖ = 1) →
        (∀ v ∉ T, c v + d v = (z v:ℂ)+(z v:ℂ)⁻¹ ∧ c v * d v = 1) →
        (∀ v ∈ T, ‖c v‖ ≤ 1 ∧ ‖d v‖ ≤ 1) →
      ∀ L : ℂ → ℂ, Differentiable ℂ L → harmonicFullRay c d L →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
        (∀ s : ℂ, (n:ℝ)+3 < s.re → HasSum
          (fun i : ℕ => (b (i+1) / b 1) / (↑((i:ℝ)+1):ℂ)^s) (F s)) ∧
        (∀ s : ℂ, F (s+((n:ℂ)+1/2)) = L s) ∧ F ((n:ℂ)+1) = L (1/2) ∧
        (patternRoot ε n * (∏ p : S, η p.val) = -1 → L (1/2) = 0) := by
  suffices laws : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev →
        harmonicDegreeOne (W p) ν (Q.vector a u₂) = ((Real.sqrt p:ℂ)*eig p) • Q.vector a u₂ ∧
        ‖eig p‖ ≤ 2 from
    ⟨laws,harmonic_packet_central ν Nlev D hN hD η M J component a n Q hr bad j exh fell ir ind
      principal cond sign T red irr image adm sm eig (fun p pr hp => (laws p pr hp).1)
      (fun p pr hp _ => (laws p pr hp).2) ε he⟩
  intro p pr hp
  let w := W p
  have hw : harmonicRatNorm w = p := (harmonic_rat_place p pr).2
  have hs : ((J w).label (σ₀ w)).1 = 0 := by
    rw [cond,hw,Nat.factorization_eq_zero_of_not_dvd hp]
  have bd : |harmonicEigen w (M w) (J w) (σ₀ w)| ≤ 2 :=
    (harmonic_satake_coordinate w (M w) (J w) (σ₀ w) hs).1
  refine ⟨?_,by rw [Complex.norm_real,Real.norm_eq_abs]; exact bd⟩
  obtain ⟨z,hz,fz,ne,heig⟩ := harmonic_slice_new_eigen w ν (M w) (J w) (σ₀ w) T (slice w hs) hs
  have all := (harmonic_cartan_occurrence w ν (M w) (J w) (σ₀ w) hs T z hz ne fz heig).2
  have sph := harmonic_packet_spherical ν Nlev D M J component a n Q hr bad w hs
  let q := (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
  have hq : 0 < q := by
    change (0:ℝ) < (harmonicRatNorm w:ℝ)
    rw [hw]
    exact_mod_cast pr.pos
  have scale : ((q:ℂ)+1)*((J w).x (σ₀ w):ℂ) =
      (Real.sqrt q:ℂ)*(harmonicEigen w (M w) (J w) (σ₀ w):ℂ) := by
    have hr' := Real.sqrt_pos.mpr hq
    rw [← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_mul,← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    rw [harmonicEigen,← mul_assoc,mul_add,← pow_two,Real.sq_sqrt hq.le,mul_inv_cancel₀ hr'.ne']
  refine (all red.1 red.2 (fun Y h ne cl inv => irr Y h ne ⟨cl,inv⟩) _ image sph).trans ?_
  have eq : q = (p:ℝ) := congrArg Nat.cast hw
  rw [show Real.sqrt p = Real.sqrt q by rw [eq],← scale]

end QuadraticTwists.Hilbert.Hecke
