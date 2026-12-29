import HilbertHarmonicLocalPattern
import HilbertHarmonicGaussScalar

/-! §30, lines 7036–7039. Transfer a single irreducible summand by the
quadratic isometry and compare the good-place eigenvalues in its image. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Finset
open scoped Classical
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
local notation "P" => FinitePlace ℚ
local notation "G" => TraceGroup ℚ
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL ℚ))

variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "Q" => TraceQuotient ℚ


local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) ν)
local notation "R" => traceRight (finitePGLHaar ℚ) ν
local notation "Λ" => MonoidHom.range (diagonalPGL ℚ)

theorem harmonic_twist_summand (Ξ : G →* ℂ) (U : H ≃ₗᵢ[ℂ] H)
    (inv : Function.Involutive U)
    (tr : ∀ g z, R g (U z) = Ξ g • U (R g z))
    (T : Submodule ℂ H) (red : harmonicReducing ν T)
    (irr : ∀ Y, Y ≤ T → Y ≠ ⊥ → harmonicReducing ν Y → Y = T) :
    let Z := T.map U.toLinearEquiv.toLinearMap
    harmonicReducing ν Z ∧
      (∀ Y, Y ≤ Z → Y ≠ ⊥ → harmonicReducing ν Y → Y = Z) ∧
      ∀ x, x ∈ Z ↔ U x ∈ T := by
  let F := fun Y : Submodule ℂ H => Y.map U.toLinearEquiv.toLinearMap
  have preserves (Y : Submodule ℂ H) (h : harmonicReducing ν Y) :
      harmonicReducing ν (F Y) := by
    refine ⟨U.toHomeomorph.isClosedMap _ h.1,?_⟩
    rintro g _ ⟨z,hz,rfl⟩
    change R g (U z) ∈ F Y
    rw [tr]
    exact (F Y).smul_mem _ ⟨_,h.2 g z hz,rfl⟩
  have mem (Y : Submodule ℂ H) (x : H) : x ∈ F Y ↔ U x ∈ Y := by
    constructor
    · rintro ⟨z,hz,rfl⟩
      change U (U z) ∈ Y
      rwa [inv]
    exact fun h => ⟨_,h,inv x⟩
  have twice (Y : Submodule ℂ H) : F (F Y) = Y := by
    ext x
    rw [mem,mem,inv]
  refine ⟨preserves T red,?_,mem T⟩
  intro Y le nz hy
  have sub : F Y ≤ T := by
    rw [← twice T]
    exact Submodule.map_mono le
  have ne : F Y ≠ ⊥ := by
    intro e
    apply nz
    rw [← twice Y,e]
    exact Submodule.map_bot _
  exact (twice Y).symm.trans (congrArg F (irr _ sub ne (preserves Y hy)))

variable {τ : ∀ v : P, fieldAt v → ℂ} {d : P → ℕ}
    (M : ∀ v, TracePlace v (τ v) (d v)) (J : ∀ v, MixedFamily v (M v))
    (σ : ∀ v, (M v).D.Ω) (E : Finset P)
local notation "u₀" => (fun v : E => harmonicAxisNew M J σ v)
variable (Φ : TraceQuotient ℚ → MultilinearMap ℂ (fun v : E => (M v).D.X (σ v)) ℂ)

variable (Nlev : ℕ) (D : ℤ) (hN : Squarefree Nlev) (hD : rationalFundamental D)
local notation "S" => patternPrimes Nlev D
local notation "B₀" => D.natAbs.primeFactors
local notation "W" => harmonicRatPlace

variable (η : ℕ → ℤˣ)

variable (σ₀ : ∀ v, (M v).D.Ω) (E₀ : Finset P)
local notation "u₁" => (fun v : E₀ => harmonicAxisNew M J σ₀ v)
variable (Ψ : TraceQuotient ℚ → MultilinearMap ℂ (fun v : E₀ => (M v).D.X (σ₀ v)) ℂ)

include hN in
theorem harmonic_image_pattern [NeZero D.natAbs]
    (model : ∀ p (hp : p ∈ D.natAbs.primeFactors),
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      letI : NeZero (rationalModulus D p) :=
        ⟨by rw [rational_modulus_pow]; exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero⟩
      let T := harmonicRamifiedAction (M (W p)) (σ (W p)) hD hp
      harmonicHilbertIrred (M (W p)).D (σ (W p)) ∧
      ∃ z : (M (W p)).D.X (σ (W p)), harmonicIwahoriFixed (p:=p) T z ∧
        ∃ ℓ : (M (W p)).D.X (σ (W p)) →ₗ[ℂ] ℂ,
          ∀ x : ℤ_[p], ℓ (T (harmonicShear D p x) z) = ZMod.stdAddChar (rationalReduction D p x))
    (orig : ∀ p : ℕ, p.Prime → p ∣ Nlev → W p ∈ E₀ ∧
      ((J (W p)).label (σ₀ (W p))).1 = 1 ∧
      (labelSign ((J (W p)).label (σ₀ (W p))).2 : ℂ) = ((η p:ℤ):ℂ))
    (inter : ∀ p ∈ patternPrimes Nlev D,
      ∃ (u : ℤˣ), (u:ℤ) = rationalKronecker D p ∧
      ∃ U : (M (W p)).D.X (σ₀ (W p)) ≃ₗᵢ[ℂ] (M (W p)).D.X (σ (W p)),
        ∀ m y, (M (W p)).D.ρ (σ (W p)) ((M (W p)).H.e (projAt (W p) m)) (U y) =
          harmonicRatUnram (W p) u m.val.det •
            U ((M (W p)).D.ρ (σ₀ (W p)) ((M (W p)).H.e (projAt (W p) m)) y))
    (act₀ : ∀ (g : G) (v : E₀) (m : InvertibleAt v.val),
      Ψ (q (g * harmonicInsert v.val m)) u₁ =
      Ψ (q g) (Function.update (β := fun v : E₀ => (M v).D.X (σ₀ v)) u₁ v
        ((M v).D.ρ (σ₀ v) ((M v).H.e (projAt v.val m))
        (harmonicAxisNew M J σ₀ v))))
    (outside : ∀ g : G, ∀ y ∈ omittedUnits E, Φ (q (g*(y,1))) u₀ = Φ (q g) u₀)
    (act : ∀ (g : G) (v : E) (m : InvertibleAt v.val),
      Φ (q (g * harmonicInsert v.val m)) u₀ =
      Φ (q g) (Function.update (β := fun v : E => (M v).D.X (σ v)) u₀ v
        ((M v).D.ρ (σ v) ((M v).H.e (projAt v.val m))
        (harmonicAxisNew M J σ v))))
    (n : ℕ)
    (unram : ∀ v ∉ E, ((J v).label (σ v)).1 = 0)
    (N : Ideal (𝓞 ℚ)) (hn : N ≠ 0)
    (v : KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) N)
    (hc : Continuous (fun y => Φ y u₀))
    (rep : ⇑v.val =ᵐ[traceVolume (finitePGLHaar ℚ) ν] fun y => Φ y u₀)
    (A : Ideal (𝓞 ℚ)) (hA : A ≠ 0)
    (u : KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) A) (hu : u ≠ 0)
    (cont : Continuous (fun y => Ψ y u₁))
    (repr₀ : ⇑u.val =ᵐ[traceVolume (finitePGLHaar ℚ) ν] (fun y => Ψ y u₁))
    (hv : v ≠ 0) (l : ℕ → ℂ)
    [FiniteDimensional ℂ (KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) N)]
    (j : InfinitePlace ℚ)
    (base : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev → localExponent A (W p) = 0 ∧
      harmonicDegreeOne (W p) ν u.val = ((Real.sqrt p:ℂ)*l p) • u.val)
    (level : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev → ¬ p ∣ D.natAbs → localExponent N (W p) = 0)
    (L : ∀ w : P, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 ℚ)) w))
    (K : ∀ w, MixedFamily w (L w))
    (coverage : ∀ w, harmonicCircleCoverage w (L w) (K w))
    (T : Submodule ℂ H) (red : harmonicReducing ν T)
    (irr : ∀ Y, Y ≤ T → Y ≠ ⊥ → harmonicReducing ν Y → Y = T)
    (mem : u.val ∈ T)
    (resid : ∀ p ∈ S, W p ∈ E)
    (sub : (B₀).image W ⊆ E)
    (away : ∀ v ∉ harmonicRatSupport Nlev D, ((fun w => (J w).label (σ w)) v).1 = 0)
    (ε : ℤˣ) (he : (ε:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p))
    (neg : patternRoot ε n * (∏ p : S, η p.val) = -1) :
    ∃ (Ξ : G →* ℂ) (f : Q → ℂ) (U : H ≃ₗᵢ[ℂ] H),
      Continuous Ξ ∧ (∀ x, Ξ x ^ 2 = 1) ∧
      (∀ y : (AdeleRing (𝓞 ℚ) ℚ)ˣ, Ξ (mellinRepresentative y) =
        (harmonicIdeleClass hD j (y : mellinClass ℚ)).val) ∧
      (∀ (w : P) (hd : ¬ (harmonicRatNorm w:ℤ) ∣ D) (b : InvertibleAt w),
        Ξ (harmonicInsert w b) =
          harmonicRatUnram w (harmonic_rat_unit D hD w hd).unit b.val.det) ∧
      (∀ r : D.natAbs.primeFactors,
        letI : Fact r.val.Prime := ⟨Nat.prime_of_mem_primeFactors r.property⟩
        ∀ b : InvertibleAt (W r.val), Ξ (harmonicInsert (W r.val) b) =
          harmonicPadicChar hD r.property ((harmonic_completion (p:=r.val)).choose b.val.det)) ∧
      Continuous f ∧ (∀ g : G, f (q g) = Ξ g) ∧
      (∀ z, ∀ᵐ y ∂(traceVolume (finitePGLHaar ℚ) ν), U z y = f y * z y) ∧
      Function.Involutive U ∧
      (∀ g z, R g (U z) = Ξ g • U (R g z)) ∧
      let Z := T.map U.toLinearEquiv.toLinearMap
      harmonicReducing ν Z ∧
      (∀ Y, Y ≤ Z → Y ≠ ⊥ → harmonicReducing ν Y → Y = Z) ∧
      ((∀ p : ℕ, p.Prime → ¬ p ∣ Nlev → ¬ p ∣ D.natAbs →
        harmonicLevelBound (W p) ν (fun _ => 2*n+1) N Z) →
      U v.val ∈ T →
        let a := harmonicAxisPositive (harmonicUpperAxis n (fun y => Ψ y u₁))
        let term := fun (s : ℂ) (i : ℕ) =>
          (rationalKronecker D (i+1):ℂ) * (a (i+1) / a 1) / (↑((i:ℝ)+1):ℂ)^s
        ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
          (∀ s : ℂ, (n:ℝ)+3 < s.re →
            Summable (fun i => ‖term s i‖) ∧ HasSum (term s) (L s)) ∧
          L (n+1:ℕ) = 0 ∧
          ∀ L' : ℂ → ℂ, Differentiable ℂ L' → ∀ B : ℝ,
            (∀ x : ℝ, B < x → HasSum (term x) (L' x)) → L' = L) := by
  obtain ⟨Ξ,ψ,hΞ,sq,diag,tor,_,det,un,ram,_⟩ := harmonic_rational_components hD j
  obtain ⟨f,U,hf,hl,hU,hm,tr,_⟩ := harmonic_automorphic_twist Λ
    ((finitePGLHaar ℚ).prod (Measure.pi ν)) Ξ hΞ sq diag
  have ins (w : P) (hd : ¬ (harmonicRatNorm w:ℤ) ∣ D) (b : InvertibleAt w) :
      Ξ (harmonicInsert w b) = harmonicRatUnram w (harmonic_rat_unit D hD w hd).unit b.val.det := by
    rw [det,un w hd]
  obtain ⟨rz,iz,mz⟩ := harmonic_twist_summand ν Ξ U hU tr T red irr
  refine ⟨Ξ,f,U,hΞ,sq,tor,ins,?_,hf,hl,hm,hU,tr,rz,iz,?_⟩
  · intro r
    letI : Fact r.val.Prime := ⟨Nat.prime_of_mem_primeFactors r.property⟩
    intro b
    exact (det _ b).trans (ram r _)
  intro bound pre
  refine harmonic_local_pattern ν M J σ E Φ Nlev D hN hD η σ₀ E₀ Ψ model orig inter
    act₀ outside act n unram N hn v hc rep A hA u hu cont repr₀ hv l ?_ resid sub away ε he neg
  intro p pr hp
  obtain ⟨lev,e⟩ := base p pr hp
  refine ⟨lev,e,fun hd => ⟨level p pr hp hd,?_⟩⟩
  obtain ⟨ξ,hξ,hq,_,_⟩ := harmonic_primitive_kronecker hD
  have hw : ¬ (harmonicRatNorm (W p):ℤ) ∣ D := by
    rw [(harmonic_rat_place p pr).2]
    exact fun h => hd (by simpa using Int.natAbs_dvd_natAbs.mpr h)
  have lift (z : ℂ) (hz : 0 < z.im) : f (q (harmonicRealLift (z-Complex.I))) = 1 := by
    obtain ⟨g,hg⟩ := harmonic_lift_square z hz
    rw [hl,hg,map_pow,sq]
  refine (harmonic_gauss_scalar ν ξ (W p) hD rfl hξ hq Ξ f U hf lift hm tr hw
    (ins _ hw) n A hA u hu ?_ lev p (harmonic_rat_place p pr).2 (l p) e _ rz iz
    ⟨_,mem,rfl⟩ N v hv ((mz _).mpr pre) (L _) (K _) (coverage _) (bound p pr hp hd)).2
      (level p pr hp hd)
  let φ := fun y => Ψ y u₁
  have origU (r : ℕ) (hr : r.Prime) (hd : r ∣ Nlev) (x : Q) :
      (∑ i ∈ Finset.range r, φ (quotientRight Λ
        (harmonicGoodRep i r (by exact_mod_cast hr.ne_zero)) x)) = -((η r:ℤ):ℂ) * φ x := by
    obtain ⟨hi,lv,sg⟩ := orig r hr hd
    rw [← sg]
    exact harmonic_steinberg_slot_U ν M J σ₀ E₀ Ψ act₀ n A hA u cont repr₀
      ⟨W r,hi⟩ r hr (harmonic_rat_place r hr).2 lv x
  intro y
  have he : ⇑(harmonicRealization ν (fun _ => 2*n+1) y) = φ :=
    Measure.eq_of_ae_eq ((harmonic_realization_ae ν (fun _ => 2*n+1) y).symm.trans repr₀)
      (harmonicRealization ν (fun _ => 2*n+1) y).continuous cont
  rw [he]
  intro r hr
  by_cases h : r ∣ Nlev
  · have hn : (Real.sqrt r:ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast hr.pos)).ne'
    exact ⟨_,_,harmonic_level_U_translate n r hr.pos φ (-((η r:ℤ):ℂ) / (Real.sqrt r:ℂ))
      (by intro x; rw [origU r hr h,mul_div_cancel₀ _ hn])⟩
  obtain ⟨h₁,h₂⟩ := base r hr h
  exact ⟨_,_,harmonic_good_pointwise ν (W r) A n u φ cont repr₀ h₁ r hr
    (harmonic_rat_place r hr).2 _ h₂⟩

end QuadraticTwists.Hilbert.Hecke
