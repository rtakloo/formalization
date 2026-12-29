import HilbertHarmonicImagePattern
import HilbertHarmonicTwistScalar

/-! §30, lines 7036–7039. Construct the twisted multilinear realization
on the same slots and transport the original tempered eigenvalues. -/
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

def harmonicTwistTensor (y : Q) : MultilinearMap ℂ (fun i : E => (M i).D.X (σ i)) ℂ :=
  f y • (Ψ y).compLinearMap (fun i => (V i).symm.toLinearEquiv.toLinearMap)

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

include lift det act off outside in
theorem harmonic_twist_tensor_action :
    (∀ g : G, ∀ y ∈ omittedUnits E, ∀ z, Φ (q (g*(y,1))) z = Φ (q g) z) ∧
    ∀ (g : G) (w : E) (m : InvertibleAt w.val) (z : ∀ i : E, (M i).D.X (σ i)),
      Φ (q (g * harmonicInsert w.val m)) z =
      Φ (q g) (Function.update z w ((M w).D.ρ (σ w) ((M w).H.e (projAt w.val m)) (z w))) := by
  have ev (g : G) (z : ∀ i : E, (M i).D.X (σ i)) : Φ (q g) z = Ξ g * Ψ (q g) (fun i : E => (V i).symm (z i)) := by
    rw [← lift]
    rfl
  constructor
  · intro g y hy z
    rw [ev,ev,map_mul,off y hy,mul_one,outside g y hy]
  intro g w m z
  have upd (b : (M w).D.X (σ w)) : (fun i : E => (V i).symm (Function.update z w b i)) =
      Function.update (fun i : E => (V i).symm (z i)) w ((V w).symm b) := by
    funext i
    exact Function.apply_update (fun j => (V j).symm) z w b i
  have eq : (V w).symm ((M w).D.ρ (σ w) ((M w).H.e (projAt w.val m)) (z w)) =
      Ξ (harmonicInsert w.val m) •
        (M w).D.ρ (σ₀ w) ((M w).H.e (projAt w.val m)) ((V w).symm (z w)) := by
    apply (V w).injective
    rw [LinearIsometryEquiv.apply_symm_apply,map_smul,← det,
      LinearIsometryEquiv.apply_symm_apply]
  rw [ev,ev,map_mul,act,upd,eq,MultilinearMap.map_update_smul,smul_eq_mul,mul_assoc]

include hN lift det act off outside in
theorem harmonic_tensor_pattern [NeZero D.natAbs]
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
    (N : Ideal (𝓞 ℚ)) (hn : N ≠ 0)
    (v : KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) N)
    (rep : ⇑v.val =ᵐ[traceVolume (finitePGLHaar ℚ) ν] fun y => f y * Ψ y (fun i : E => (V i).symm (u₀ i)))
    (A : Ideal (𝓞 ℚ)) (hA : A ≠ 0)
    (u : KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) A) (hu : u ≠ 0)
    (cont : ∀ x, Continuous (fun y => Ψ y x))
    (repr₀ : ⇑u.val =ᵐ[traceVolume (finitePGLHaar ℚ) ν] (fun y => Ψ y u₁))
    (hv : v ≠ 0) (l : ℕ → ℂ)
    (base : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev → localExponent A (W p) = 0 ∧
      harmonicDegreeOne (W p) ν u.val = ((Real.sqrt p:ℂ)*l p) • u.val)
    (level : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev → ¬ p ∣ D.natAbs → localExponent N (W p) = 0)
    (L : ∀ w : P, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 ℚ)) w))
    (K : ∀ w, MixedFamily w (L w))
    (bound : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev → ¬ p ∣ D.natAbs → ‖l p‖ ≤ 2)
    (coverage : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev → ¬ p ∣ D.natAbs →
      harmonicCircleCoverage (W p) (L (W p)) (K (W p)))
    (T : Submodule ℂ H) (red : harmonicReducing ν T)
    (irr : ∀ Y, Y ≤ T → Y ≠ ⊥ → harmonicReducing ν Y → Y = T)
    (image : ∀ x, ∃ t ∈ T, ⇑t =ᵐ[traceVolume (finitePGLHaar ℚ) ν] fun y => Ψ y x)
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
  obtain ⟨oo,aa⟩ := harmonic_twist_tensor_action M σ E σ₀ Ψ V Ξ f lift det act off outside
  obtain ⟨rz,iz,_⟩ := harmonic_twist_summand ν Ξ U inv tr T red irr
  obtain ⟨a,ha,ea⟩ := image u₁
  have au : u.val = a := Lp.ext (repr₀.trans ea.symm)
  obtain ⟨b,hb,eb⟩ := image (fun i : E => (V i).symm (u₀ i))
  have bv : U b = v.val := by
    apply Lp.ext
    filter_upwards [hm b,eb,rep] with y h e r
    exact (h.trans (congrArg (f y * ·) e)).trans r.symm
  have resid (p) (hp : p ∈ S) : W p ∈ E :=
    (orig p (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
      (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1)).1
  refine harmonic_local_pattern ν M J σ E Φ Nlev D hN hD η σ₀ E Ψ model orig ?_
    (fun g w m => act g w m u₁) (fun g y hy => oo g y hy u₀) (fun g w m => aa g w m u₀)
    n unram N hn v (hf.mul (cont (fun i : E => (V i).symm (u₀ i)))) rep A hA u hu (cont _) repr₀ hv l ?_
    resid sub away ε he neg
  · intro p hp
    have hq := (harmonic_rat_place p (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)).2
    have hd : ¬ (harmonicRatNorm (W p):ℤ) ∣ D := by rw [hq]; exact (mem_filter.mp hp).2
    refine ⟨(harmonic_rat_unit D hD (W p) hd).unit,by rw [IsUnit.unit_spec,hq],
      V ⟨W p,resid p hp⟩,?_⟩
    intro m y
    rw [← ins _ hd]
    exact det ⟨W p,resid p hp⟩ m y
  refine harmonic_twist_good ν hD U ?_ Nlev n A u hu l base bound N level _ rz iz
    ⟨a,ha,congrArg U au.symm⟩ v ⟨b,hb,bv⟩ L K coverage
  intro w hd m z
  rw [tr,ins w hd]

end QuadraticTwists.Hilbert.Hecke
