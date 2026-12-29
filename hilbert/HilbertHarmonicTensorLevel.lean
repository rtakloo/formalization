import HilbertHarmonicTensorPattern
import HilbertHarmonicGaussSmooth
import HilbertHarmonicLevelEigen

/-! §30, lines 7036–7039. Construct the nonzero twisted vector at the
ideal determined by its local newvector exponents. -/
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
variable {τ : ∀ v : P, fieldAt v → ℂ} {d : P → ℕ}
    (M : ∀ v, TracePlace v (τ v) (d v)) (J : ∀ v, MixedFamily v (M v))
    (σ : ∀ v, (M v).D.Ω) (E : Finset P)
local notation "u₀" => (fun v : E => harmonicAxisNew M J σ v)
variable (Nlev : ℕ) (D : ℤ) (hN : Squarefree Nlev) (hD : rationalFundamental D)
local notation "S" => patternPrimes Nlev D
local notation "B₀" => D.natAbs.primeFactors
local notation "W" => harmonicRatPlace

variable (η : ℕ → ℤˣ)

variable (σ₀ : ∀ v, (M v).D.Ω)
local notation "u₁" => (fun v : E => harmonicAxisNew M J σ₀ v)
variable (Ψ : TraceQuotient ℚ → MultilinearMap ℂ (fun v : E => (M v).D.X (σ₀ v)) ℂ)


variable (V : ∀ w : E, (M w).D.X (σ₀ w) ≃ₗᵢ[ℂ] (M w).D.X (σ w))
    (Ξ : G →* ℂ) (f : Q → ℂ)

local notation "Φ" => harmonicTwistTensor M σ E σ₀ Ψ V f

variable (lift : ∀ g, f (q g) = Ξ g)
    (det : ∀ (w : E) (m : InvertibleAt w.val) y,
      (M w).D.ρ (σ w) ((M w).H.e (projAt w.val m)) (V w y) =
        Ξ (harmonicInsert w.val m) •
          V w ((M w).D.ρ (σ₀ w) ((M w).H.e (projAt w.val m)) y))
    (act : ∀ (g : G) (w : E) (m : InvertibleAt w.val) (x : ∀ i : E, (M i).D.X (σ₀ i)),
      Ψ (q (g * harmonicInsert w.val m)) x =
      Ψ (q g) (Function.update x w ((M w).D.ρ (σ₀ w) ((M w).H.e (projAt w.val m)) (x w))))
    (off : ∀ y ∈ omittedUnits E, Ξ (y,1) = 1)
    (outside : ∀ g : G, ∀ y ∈ omittedUnits E, ∀ x, Ψ (q (g*(y,1))) x = Ψ (q g) x)


local notation "Λ" => MonoidHom.range (diagonalPGL ℚ)
local notation "Ω" => traceVolume (finitePGLHaar ℚ) ν

include lift det act off outside in
theorem harmonic_tensor_level_fixed (N : Ideal (𝓞 ℚ))
    (lev : ∀ w ∈ E, localExponent N w = ((J w).label (σ w)).1)
    (a : FinitePGL ℚ) (ha : a ∈ KLLevelSet N) (y : Q) :
    Φ (quotientRight Λ (a,1) y) u₀ = Φ y u₀ := by
  obtain ⟨oo,aa⟩ := harmonic_twist_tensor_action M σ E σ₀ Ψ V Ξ f lift det act off outside
  obtain ⟨g,rfl⟩ := leftProjection_surj Λ y
  rw [quotientRight_project]
  have cyl : a ∈ finiteCylinder E := fun w _ => harmonic_level_unit_mem w N ha
  have slot (w : P) (hw : w ∈ E) (x : G) :
      Φ (q (x*(ttFiniteInsert w (a w),1))) u₀ = (1:ℂ) * Φ (q x) u₀ := by
    have h := ha w
    rw [lev w hw,kOneImage_eq] at h
    obtain ⟨m,hm,he⟩ := h
    rw [← he,one_mul]
    let i : E := ⟨w,hw⟩
    have fix : (M i).D.ρ (σ i) ((M i).H.e (projAt i.val m)) (u₀ i) = u₀ i :=
      ((J w).family.table (σ w)).fixed m hm
    have fact := aa x i m u₀
    rw [fix,Function.update_eq_self] at fact
    exact fact
  simpa only [prod_const_one,one_mul] using
    harmonic_axis_strip E (fun x => Φ (q x) u₀) (fun _ => 1) a cyl
      (fun x b hb => oo x b hb u₀) slot g

theorem harmonic_axis_new_nonzero (w : P) : harmonicAxisNew M J σ w ≠ 0 := by
  let B := ((J w).family.table (σ w)).table
  change oldVector B 0 ≠ 0
  intro hz
  have hzero : B.W 0 = 0 := B.embedding (hz.trans (map_zero B.embed).symm)
  obtain ⟨u⟩ := B.u
  have hv := B.values 0 0 u
  simp [hzero,B.zero] at hv

include hN lift det act off outside in
theorem harmonic_tensor_level_pattern [NeZero D.natAbs]
    (model : ∀ p (hp : p ∈ D.natAbs.primeFactors),
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      letI : NeZero (rationalModulus D p) :=
        ⟨by rw [rational_modulus_pow]; exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero⟩
      let T := harmonicRamifiedAction (M (W p)) (σ (W p)) hD hp
      harmonicHilbertIrred (M (W p)).D (σ (W p)) ∧
      ∃ z : (M (W p)).D.X (σ (W p)), harmonicIwahoriFixed (p:=p) T z ∧
        ∃ ℓ : (M (W p)).D.X (σ (W p)) →ₗ[ℂ] ℂ,
          ∀ x : ℤ_[p], ℓ (T (harmonicShear D p x) z) = ZMod.stdAddChar (rationalReduction D p x))
    (orig : ∀ p : ℕ, p.Prime → p ∣ Nlev → W p ∈ E ∧
      ((J (W p)).label (σ₀ (W p))).1 = 1 ∧
      (labelSign ((J (W p)).label (σ₀ (W p))).2 : ℂ) = ((η p:ℤ):ℂ))
    (U : H ≃ₗᵢ[ℂ] H) (inv : Function.Involutive U)
    (tr : ∀ g z, R g (U z) = Ξ g • U (R g z))
    (hm : ∀ z, ∀ᵐ y ∂(traceVolume (finitePGLHaar ℚ) ν), U z y = f y * z y)
    (hf : Continuous f)
    (ins : ∀ (w : P) (hd : ¬ (harmonicRatNorm w:ℤ) ∣ D) (b : InvertibleAt w),
      Ξ (harmonicInsert w b) =
        harmonicRatUnram w (harmonic_rat_unit D hD w hd).unit b.val.det)
    (n : ℕ)
    (unram : ∀ v ∉ E, ((J v).label (σ v)).1 = 0)
    (hc : Continuous Ξ) (sq : ∀ x, Ξ x ^ 2 = 1)
    (A : Ideal (𝓞 ℚ)) (hA : A ≠ 0)
    (u : KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) A) (hu : u ≠ 0)
    (cont : ∀ x, Continuous (fun y => Ψ y x))
    (repr₀ : ⇑u.val =ᵐ[traceVolume (finitePGLHaar ℚ) ν] (fun y => Ψ y u₁))
    (l : ℕ → ℂ)
    (base : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev → localExponent A (W p) = 0 ∧
      harmonicDegreeOne (W p) ν u.val = ((Real.sqrt p:ℂ)*l p) • u.val)
    (L : ∀ w : P, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 ℚ)) w))
    (K : ∀ w, MixedFamily w (L w))
    (bound : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev → ¬ p ∣ D.natAbs → ‖l p‖ ≤ 2)
    (coverage : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev → ¬ p ∣ D.natAbs →
      harmonicCircleCoverage (W p) (L (W p)) (K (W p)))
    (T : Submodule ℂ H) (red : harmonicReducing ν T)
    (irr : ∀ Y, Y ≤ T → Y ≠ ⊥ → harmonicReducing ν Y → Y = T)
    (B : (∀ i : E, (M i).D.X (σ₀ i)) → H)
    (image : ∀ x, B x ∈ T)
    (ae : ∀ x, ⇑(B x) =ᵐ[Ω] fun y => Ψ y x)
    (norm : ∀ x, ‖B x‖ = ∏ i, ‖x i‖)
    (smooth : B (fun i : E => (V i).symm (u₀ i)) ∈ harmonicFiniteSmooth ν (fun _ => 2*n+1))
    (sub : (B₀).image W ⊆ E)
    (away : ∀ v ∉ harmonicRatSupport Nlev D, ((fun w => (J w).label (σ w)) v).1 = 0)
    (ε : ℤˣ) (he : (ε:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p))
    (neg : patternRoot ε n * (∏ p : S, η p.val) = -1) :
    let a := harmonicAxisPositive (harmonicUpperAxis n (fun y => Ψ y u₁))
    let term := fun (s : ℂ) (i : ℕ) =>
      (rationalKronecker D (i+1):ℂ) * (a (i+1) / a 1) / (↑((i:ℝ)+1):ℂ)^s
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ s : ℂ, (n:ℝ)+3 < s.re →
        Summable (fun i => ‖term s i‖) ∧ HasSum (term s) (L s)) ∧
      L (n+1:ℕ) = 0 ∧
      ∀ L' : ℂ → ℂ, Differentiable ℂ L' → ∀ B : ℝ,
        (∀ x : ℝ, B < x → HasSum (term x) (L' x)) → L' = L := by
  let r := fun w : E => ((J w).label (σ w)).1
  let N := wwLevelIdeal E r
  have lev (w : P) (hw : w ∈ E) : localExponent N w = ((J w).label (σ w)).1 := by
    rw [show N = wwLevelIdeal E r from rfl,wwLevelIdeal_exponent,dif_pos hw]
  have level (p : ℕ) (pr : p.Prime) (hn : ¬ p ∣ Nlev) (hd : ¬ p ∣ D.natAbs) :
      localExponent N (W p) = 0 := by
    by_cases h : W p ∈ E
    · rw [lev _ h]
      apply away
      rw [harmonicRatSupport,mem_image]
      rintro ⟨k,hk,eq⟩
      have hp : k = p := (harmonic_rat_place k (Nat.prime_of_mem_primeFactors hk)).2.symm.trans
        ((congrArg harmonicRatNorm eq).trans (harmonic_rat_place p pr).2)
      subst k
      exact (pr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hk)).elim hn hd
    rw [show N = wwLevelIdeal E r from rfl,wwLevelIdeal_exponent,dif_neg h]
  let x := fun i : E => (V i).symm (u₀ i)
  have nz : B x ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [norm]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => norm_ne_zero_iff.mpr ?_
    exact (map_ne_zero_iff (V i).symm (V i).symm.injective).mpr
      (harmonic_axis_new_nonzero M J σ i)
  let k : InfinitePlace ℚ → ℕ := fun _ => 2*n+1
  let z : harmonicFiniteSmooth ν k := ⟨B x,smooth⟩
  let w : harmonicFiniteSmooth ν k := ⟨U (B x),harmonic_multiplier_smooth ν k Ξ U hc sq tr z⟩
  have rep : ⇑w.val =ᵐ[Ω] fun y => f y * Ψ y x := by
    filter_upwards [hm (B x),ae x] with y h e
    exact h.trans (congrArg (f y * ·) e)
  have eq : ⇑(harmonicRealization ν k w) = fun y => Φ y u₀ :=
    Measure.eq_of_ae_eq ((harmonic_realization_ae ν k w).symm.trans rep)
      (harmonicRealization ν k w).continuous (hf.mul (cont x))
  have fix : w.val ∈ KLFixed ν (harmonicArchSpace ν k) N := by
    apply (harmonic_realization_level ν k N w).mpr
    rw [eq]
    exact harmonic_tensor_level_fixed M J σ E σ₀ Ψ V Ξ f lift det act off outside N lev
  let v : KLFixed ν (harmonicArchSpace ν k) N := ⟨w.val,fix⟩
  have hv : v ≠ 0 := fun h => (map_ne_zero_iff U U.injective).mpr nz (congrArg Subtype.val h)
  exact harmonic_tensor_pattern ν M J σ E Nlev D hN hD η σ₀ Ψ V Ξ f lift det act off outside
    model orig U inv tr hm hf ins n unram N (wwLevelIdeal_ne E r) v rep A hA u hu cont repr₀ hv l
    base level L K bound coverage T red irr (fun y => ⟨B y,image y,ae y⟩) sub away ε he neg

end QuadraticTwists.Hilbert.Hecke
