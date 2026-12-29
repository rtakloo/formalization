import HilbertHarmonicUnramifiedLine
import HilbertHarmonicRationalClasses
import HilbertHarmonicBlockIdentification
import HilbertHarmonicFixedConductor

/-! §24, lines 5514–5515. Admission by the occurrence of a nonzero
holomorphic vector, preserved by quadratic determinant twisting. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable trace_product_right
  trace_product_haar adelicMeas adelicBorel localMeas localBorel localProper hHaar mixedUnitBorel
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000
section
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
  (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "R" => traceRight (finitePGLHaar F) ν

def harmonicArchAdmission (Q : Submodule ℂ H) (k : InfinitePlace F → ℕ) : Prop :=
  ∃ y ∈ Q, y ∈ harmonicArchSpace ν (fun j => 2*k j-1) ∧ y ≠ 0

theorem harmonic_arch_level_admission (Q : Submodule ℂ H) (k : InfinitePlace F → ℕ)
    (N : Ideal (𝓞 F))
    (hit : ∃ y ∈ KLFixed ν (harmonicArchSpace ν (fun j => 2*k j-1)) N, y ∈ Q ∧ y ≠ 0) :
    harmonicArchAdmission ν Q k := by
  obtain ⟨y,hy,hq,hn⟩ := hit
  exact ⟨y,hq,hy.1,hn⟩

omit [IsTotallyReal F] [Countable F] in
theorem harmonic_arch_quadratic (χ : TraceGroup F →* ℂ) (hs : ∀ x, χ x ^ 2 = 1)
    (j : InfinitePlace F) (a : RealMatˣ) (ha : 0 < a.val.det) :
    χ (harmonicArch j (realClass a)) = 1 ∧ χ (harmonicArch j (realClass a)⁻¹) = 1 := by
  obtain ⟨b,hb⟩ := harmonic_real_root a ha
  rw [← hb,mul_inv_rev]
  constructor <;> rw [map_mul,map_mul,← sq,hs]

theorem harmonic_arch_twist (χ : TraceGroup F →* ℂ) (hs : ∀ x, χ x ^ 2 = 1)
    (U : H ≃ₗᵢ[ℂ] H) (tr : ∀ g z, R g (U z) = χ g • U (R g z))
    (n : InfinitePlace F → ℕ) (z : H) (hz : z ∈ harmonicArchSpace ν n) :
    U z ∈ harmonicArchSpace ν n := by
  intro j
  constructor
  · intro θ
    have hc : χ (1,Pi.mulSingle j (realClass (klRotation θ))) = 1 :=
      (harmonic_arch_quadratic χ hs j (klRotation θ) (by change 0 < (klRotationMat θ).det; rw [klRotation_det]; norm_num)).1
    rw [tr,hc,one_smul,(hz j).1 θ,map_smul]
  let r := fun g : RealPGL => R (1,Pi.mulSingle j g)
  let D := U.toContinuousLinearEquiv.toContinuousLinearMap
  have he : harmonicHolOrbit (n j) r (U z) = D ∘ harmonicHolOrbit (n j) r z := by
    funext s
    have hc : χ (1,Pi.mulSingle j (harmonicAffine s)⁻¹) = 1 := by
      unfold harmonicAffine
      split
      next h =>
        apply (harmonic_arch_quadratic χ hs j _ _).2
        change 0 < (harmonicAffineMat s).det
        rwa [harmonic_affine_det]
      next => simp
    simp only [harmonicHolOrbit,Function.comp_apply,r,tr,hc,one_smul,map_smul]
    rfl
  change DifferentiableOn ℂ (harmonicHolOrbit (n j) r (U z)) harmonicUpper
  rw [he]
  exact D.differentiable.comp_differentiableOn (hz j).2

theorem harmonic_admission_transfer (χ : TraceGroup F →* ℂ) (hs : ∀ x, χ x ^ 2 = 1)
    (U : H ≃ₗᵢ[ℂ] H) (tr : ∀ g z, R g (U z) = χ g • U (R g z))
    (Q Q' : Submodule ℂ H) (mem : ∀ z ∈ Q, U z ∈ Q') (k : InfinitePlace F → ℕ) :
    harmonicArchAdmission ν Q k → harmonicArchAdmission ν Q' k := by
  rintro ⟨z,hz,ha,hn⟩
  exact ⟨U z,mem z hz,harmonic_arch_twist ν χ hs U tr _ z ha,
    fun h => hn (U.injective (h.trans (map_zero U).symm))⟩
end

local notation "P" => FinitePlace ℚ
local notation "W" => harmonicRatPlace
local notation "R" => InfinitePlace ℚ
local notation "Y" => AdeleRing (𝓞 ℚ) ℚ
local notation "μ" => finitePGLHaar ℚ
variable (D : ℤ) (hD : rationalFundamental D) (ν : R → Measure RealPGL)
  [∀ v, (ν v).IsHaarMeasure]
local notation "B" => D.natAbs.primeFactors
local notation "H" => Lp ℂ 2 (traceVolume μ ν)

include hD in
theorem harmonic_arch_classes {ι : Type} (j : R)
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

    (x : ∀ v, ι → (M v).D.Ω) (k : ℕ → R → ℕ)
    (slices : ∀ v i n, harmonicArchAdmission ν (Q i) (k n) →
      harmonicHasSlice v (M v) μ ν (Q i) (x v i))
    (sep : ∀ v i b, ∀ T : (M v).D.X i ≃ₗᵢ[ℂ] (M v).D.X b,
      (∀ g z, (M v).D.ρ b g (T z) = T ((M v).D.ρ i g z)) → i = b) :
    let adm := fun n i => harmonicArchAdmission ν (Q i) (k n)
    let L := fun v i => (A v).label (x v i)
    let T := fun v i => (A v).label (t v (x v i))
    ∃ (tw : ι → ι) (f : TraceQuotient ℚ → ℂ) (U : H ≃ₗᵢ[ℂ] H)
      (ψ : ∀ v : P, fieldAt v →*₀ ℂ),
      Function.Involutive tw ∧ Function.Involutive U ∧
      (∀ i z, U z ∈ Q (tw i) ↔ z ∈ Q i) ∧
      (∀ z, ∀ᵐ y ∂traceVolume μ ν, U z y = f y * z y) ∧
      (∀ y : Yˣ, f (leftProjection (diagonalPGL ℚ).range (mellinRepresentative y)) =
        (harmonicIdeleClass hD j (y:mellinClass ℚ)).val) ∧
      (∀ v (hd : ¬ (harmonicRatNorm v:ℤ) ∣ D),
        ψ v = harmonicRatUnram v (harmonic_rat_unit D hD v hd).unit) ∧
      (∀ r : D.natAbs.primeFactors,
        letI : Fact r.val.Prime := ⟨Nat.prime_of_mem_primeFactors r.property⟩
        ∀ z, ψ (W r.val) z = harmonicPadicChar hD r.property
          ((harmonic_completion (p:=r.val)).choose z)) ∧
      (∀ v m z, traceRight μ ν (harmonicInsert v m) (U z) =
        ψ v m.val.det • U (traceRight μ ν (harmonicInsert v m) z)) ∧
      (∀ v, (∀ z ≠ 0, ψ v z ^ 2 = 1) ∧
        ∀ i m z, (M v).D.ρ (t v i) ((M v).H.e (projAt v m)) (V v i z) =
          ψ v m.val.det • V v i ((M v).D.ρ i ((M v).H.e (projAt v m)) z)) ∧
      (∀ r i, adm r i → ∀ v, x v (tw i) = t v (x v i)) ∧
      (∀ n i, adm n i ↔ adm n (tw i)) ∧
      (∀ n i, adm n i → ∀ v, L v (tw i) = T v i) ∧
      (∀ n i, adm n i → ∀ v, ¬ (harmonicRatNorm v:ℤ) ∣ D → (L v (tw i)).1 = (L v i).1) := by
  intro adm L T
  obtain ⟨Ξ,ψ,hc,sq,hΓ,hdiag,_,hdet,hu,hr,_⟩ := harmonic_rational_components hD j
  obtain ⟨f,U,hf,hl,iu,mul,tr,_⟩ := harmonic_automorphic_twist (diagonalPGL ℚ).range
    ((μ).prod (Measure.pi ν)) Ξ hc sq hΓ
  obtain ⟨tw,inv,mem,_⟩ := harmonic_summand_involution μ ν ξ C Q spec Ξ sq f hf hl U iu mul tr
  have forward (n i) : adm n i → adm n (tw i) :=
    harmonic_admission_transfer ν Ξ sq U tr (Q i) (Q (tw i)) (fun z => (mem i z).mpr) (k n)
  have hw (n i) : adm n i ↔ adm n (tw i) :=
    ⟨forward n i,fun h => by simpa only [inv i] using forward n (tw i) h⟩
  have act (v) (m : InvertibleAt v) (z) :
      traceRight μ ν (harmonicInsert v m) (U z) =
        ψ v m.val.det • U (traceRight μ ν (harmonicInsert v m) z) := by
    rw [← hdet]
    exact tr _ _
  have localact := harmonic_class_components D hD M t V un ram ψ hu hr
  have classes (r i) (hi : adm r i) (v) :
      x v (tw i) = t v (x v i) := by
    obtain ⟨Z,hZ⟩ := harmonic_action_project v (M v) (A v) μ ν _ Q spec i (tw i)
      (x v i) (x v (tw i)) (irr v _) (irr v _) (slices v i r hi)
      (slices v _ r ((hw r i).mp hi)) U (fun z => (mem i z).mpr)
      (fun m => ψ v m.val.det) (fun m => (localact v).1 _ m.prop) (act v)
    apply sep v _ _ (Z.symm.trans (V v (x v i)))
    intro g z
    obtain ⟨m,rfl⟩ := harmonic_action_surj v (M v) g
    obtain ⟨y,rfl⟩ := Z.surjective z
    rw [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.symm_apply_apply,
      (localact v).2,hZ,map_smul,LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_apply_apply]
  refine ⟨tw,f,U,ψ,inv,iu,mem,mul,fun y => (hl _).trans (hdiag y),hu,hr,act,localact,
    classes,hw,fun n i hi v => congrArg (A v).label (classes n i hi v),?_⟩
  intro n i hi v hd
  unfold L
  rw [classes n i hi v]
  exact (harmonic_unramified_kronecker D hD v hd (M v) (A v) (x v i) _
    (V v (x v i)) (un v hd (x v i))).1

end QuadraticTwists.Hilbert.Hecke
