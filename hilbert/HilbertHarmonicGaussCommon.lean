import HilbertHarmonicGaussGlobal
import HilbertHarmonicIwahoriGauss
import HilbertHarmonicUnramifiedLine

/-! §22, line 5097. Restrict one Hilbert tensor realization to complementary slots. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter
open scoped Classical
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000
section
variable {I K : Type*} {V : I → Type*}
    {Z : Type*} [AddCommMonoid Z] [Module ℂ Z] (i : K ↪ I)
    (v : ∀ j, V j)

def harmonicFill (x : ∀ k, V (i k)) (j : I) : V j :=
  if h : j ∈ Set.range i then h.choose_spec ▸ x h.choose else v j

theorem harmonic_fill_at (x : ∀ k, V (i k)) (k : K) :
    harmonicFill i v x (i k) = x k := by
  have h : i k ∈ Set.range i := ⟨k,rfl⟩
  unfold harmonicFill
  rw [dif_pos h]
  have aux (l : K) (e : i l = i k) : (e ▸ x l : V (i k)) = x k := by
    have he := i.injective e
    subst l
    rfl
  exact aux _ h.choose_spec

theorem harmonic_fill_update [DecidableEq K] [DecidableEq I] (x : ∀ k, V (i k)) (k : K)
    (b : V (i k)) :
    harmonicFill i v (Function.update x k b) = Function.update (harmonicFill i v x) (i k) b := by
  funext j
  by_cases h : j = i k
  · subst j
    rw [harmonic_fill_at,Function.update_self,Function.update_self]
  rw [Function.update_of_ne h]
  by_cases hj : j ∈ Set.range i
  · obtain ⟨l,rfl⟩ := hj
    rw [harmonic_fill_at,harmonic_fill_at,Function.update_of_ne (fun e => h (congrArg i e))]
  simp [harmonicFill,hj]

theorem harmonic_fill_self : harmonicFill i v (fun k => v (i k)) = v := by
  funext j
  by_cases hj : j ∈ Set.range i
  · obtain ⟨l,rfl⟩ := hj
    exact harmonic_fill_at i v _ l
  simp [harmonicFill,hj]

variable [∀ i, AddCommMonoid (V i)] [∀ i, Module ℂ (V i)]
def harmonicPartial (Φ : MultilinearMap ℂ V Z) :
    MultilinearMap ℂ (fun k => V (i k)) Z where
  toFun x := Φ (harmonicFill i v x)
  map_update_add' := by
    intro _ x k b c
    simp only [harmonic_fill_update,MultilinearMap.map_update_add]
  map_update_smul' := by
    intro _ x k b c
    simp only [harmonic_fill_update,MultilinearMap.map_update_smul]
end

theorem harmonic_fill_complement {I K L : Type*} {V : I → Type*}
    (i : K ↪ I) (j : L ↪ I) (h : ∀ t, t ∈ Set.range j ↔ t ∉ Set.range i)
    (v y : ∀ t, V t) :
    harmonicFill i v (fun k => y (i k)) = harmonicFill j y (fun l => v (j l)) := by
  funext t
  by_cases ht : t ∈ Set.range i
  · have hj : t ∉ Set.range j := fun e => (h t).mp e ht
    obtain ⟨k,rfl⟩ := ht
    rw [harmonic_fill_at]
    simp [harmonicFill,hj]
  obtain ⟨l,rfl⟩ := (h t).mpr ht
  rw [harmonic_fill_at]
  simp [harmonicFill,ht]

variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "m" => finitePGLHaar ℚ
local notation "Ω" => traceVolume (finitePGLHaar ℚ) ν
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) ν)
local notation "R" => traceRight (finitePGLHaar ℚ) ν
local notation "Q" => TraceQuotient ℚ
local notation "Λ" => MonoidHom.range (diagonalPGL ℚ)
local notation "G" => TraceGroup ℚ
open Finset IsDedekindDomain.HeightOneSpectrum
variable {D : ℤ}
local notation "P" => FinitePlace ℚ
local notation "W" => harmonicRatPlace
variable (M : ∀ v : FinitePlace ℚ, TracePlace v (mixedTraceChar v)
    (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (J : ∀ v, MixedFamily v (M v)) (a σ : ∀ v, (M v).D.Ω)
set_option quotPrecheck false
local notation "X" => (fun v : P => (M v).D.X (a v))
local notation "Y" => (fun v : P => (M v).D.X (σ v))
local notation "u" => harmonicAxisNew M J a
local notation "z" => harmonicAxisNew M J σ
local notation "B" => D.natAbs.primeFactors
local notation "Q₀" => rationalModulus D
variable (hD : rationalFundamental D)
variable [NeZero D.natAbs] [∀ p : ↥D.natAbs.primeFactors, NeZero (rationalModulus D p)]
    [∀ p : ↥D.natAbs.primeFactors, Fact (Nat.Prime p.val)]
variable (E : Finset P) (sub : ∀ p ∈ D.natAbs.primeFactors, harmonicRatPlace p ∈ E)
local notation "L" => E \ (B).image W
local notation "i₀" => (fun p : ↥B => (⟨W p, sub p p.property⟩ : ↥E))
local notation "j₀" => (fun l : ↥L => (⟨l.val,(mem_sdiff.mp l.property).1⟩ : ↥E))

omit [∀ p : ↥D.natAbs.primeFactors, NeZero (rationalModulus D p)]
  [∀ p : ↥D.natAbs.primeFactors, Fact (Nat.Prime p.val)] in
theorem harmonic_gauss_common_smooth {n : InfinitePlace ℚ → ℕ}
    (χ : DirichletCharacter ℂ D.natAbs)
    (Ξ : G →* ℂ) (A : H ≃ₗᵢ[ℂ] H) (hc : Continuous Ξ) (sq : ∀ x, Ξ x ^ 2 = 1)
    (tr : ∀ g v, R g (A v) = Ξ g • A (R g v)) (inv : Function.Involutive A)
    (x y : H) (hx : x ∈ harmonicFiniteSmooth ν n)
    (c : ℂ) (hn : c ≠ 0) (he : harmonicGaussLpVector ν χ x = c • y) :
    A (harmonicGaussLpVector ν χ x) = c • A y ∧
    y ∈ harmonicFiniteSmooth ν n ∧ A y ∈ harmonicFiniteSmooth ν n ∧
    (harmonicGaussLpVector ν χ x ≠ 0 → A y ≠ 0) := by
  have ht : A (harmonicGaussLpVector ν χ x) = c • A y := by rw [he,map_smul]
  have hs : A (harmonicGaussLpVector ν χ x) ∈ harmonicFiniteSmooth ν n :=
    harmonic_gauss_smooth ν n χ Ξ A hc sq tr ⟨x,hx⟩
  have hy := (harmonicFiniteSmooth ν n).smul_mem c⁻¹ hs
  rw [ht,inv_smul_smul₀ hn] at hy
  have h : A (A y) ∈ harmonicFiniteSmooth ν n :=
    harmonic_multiplier_smooth ν n Ξ A hc sq tr ⟨_,hy⟩
  rw [inv y] at h
  refine ⟨ht,h,hy,fun hne hy' => hne (A.injective ?_)⟩
  rw [ht,hy',smul_zero,map_zero]

theorem harmonic_gauss_common (U : ∀ v : ↥E, X v ≃ₗᵢ[ℂ] Y v)
    (Φ : MultilinearMap ℂ (fun v : ↥E => X v) H)
    (act : ∀ (v : ↥E) (g : LocalPGL (fieldAt v.val)) (x : ∀ t : ↥E, X t),
      R (ttFiniteInsert v.val g,1) (Φ x) = Φ (Function.update x v
        ((M v).D.ρ (a v) (originalEquiv v.val (M v) g) (x v))))
    (N : Ideal (𝓞 ℚ))
    (lev : ∀ b ∈ KLLevelSet N, R (b,1) (Φ (fun v => u v)) = Φ (fun v => u v))
    (tw : ∀ (p : ↥B) (b : InvertibleAt (W p)) x,
      (M (W p)).D.ρ (σ (W p)) ((M (W p)).H.e (projAt (W p) b)) (U (i₀ p) x) =
        harmonicPadicChar hD p.property
          (((harmonic_completion (p:=p.val)).choose).mapMatrix b.val).det •
          U (i₀ p) ((M (W p)).D.ρ (a (W p)) ((M (W p)).H.e (projAt (W p) b)) x))
    (irr : ∀ p : ↥B, ∀ t, harmonicHilbertIrred (M (W p)).D t)
    (ha : ∀ p : ↥B, ((J (W p)).label (a (W p))).1 ≤ 1)
    (e : ↥L → ℤˣ)
    (un : ∀ (v : ↥L) (b : InvertibleAt v.val) x,
      (M v).D.ρ (σ v) ((M v).H.e (projAt v.val b)) (U (j₀ v) x) =
        harmonicRatUnram v.val (e v) b.val.det •
          U (j₀ v) ((M v).D.ρ (a v) ((M v).H.e (projAt v.val b)) x)) :
    ∃ (χ : DirichletCharacter ℂ D.natAbs) (c : ℂ), χ.IsPrimitive ∧ χ.IsQuadratic ∧
      (∀ j : ℕ, 0 < j → χ j = (rationalKronecker D j : ℂ)) ∧ c ≠ 0 ∧
      harmonicGaussLpVector ν χ (Φ (fun v => u v)) =
        c • Φ (fun v => (U v).symm (z v)) ∧
      ∀ (n : InfinitePlace ℚ → ℕ) (Ξ : G →* ℂ) (A : H ≃ₗᵢ[ℂ] H),
        Continuous Ξ → (∀ t, Ξ t ^ 2 = 1) →
        (∀ g t, R g (A t) = Ξ g • A (R g t)) → Function.Involutive A →
        Φ (fun v => u v) ∈ harmonicFiniteSmooth ν n →
        let g := harmonicGaussLpVector ν χ (Φ (fun v => u v))
        let y := Φ (fun v => (U v).symm (z v))
        A g = c • A y ∧ y ∈ harmonicFiniteSmooth ν n ∧ A y ∈ harmonicFiniteSmooth ν n ∧
          (g ≠ 0 → A y ≠ 0) := by
  let i : ↥B ↪ ↥E := ⟨i₀, by
    intro p q h
    have hw : W p = W q := congrArg Subtype.val h
    apply Subtype.ext
    rw [← (harmonic_rat_place p (Nat.prime_of_mem_primeFactors p.property)).2,
      hw,(harmonic_rat_place q (Nat.prime_of_mem_primeFactors q.property)).2]⟩
  let j : ↥L ↪ ↥E := ⟨j₀,fun _ _ h => Subtype.ext (congrArg (fun t : ↥E => t.val) h)⟩
  have comp (t : ↥E) : t ∈ Set.range j ↔ t ∉ Set.range i := by
    constructor
    · rintro ⟨v,rfl⟩ ⟨p,hp⟩
      exact (mem_sdiff.mp v.property).2 (mem_image.mpr ⟨_,p.property,congrArg Subtype.val hp⟩)
    intro ht
    have h : t.val ∉ (B).image W := by
      rintro h
      obtain ⟨p,hp,hp'⟩ := mem_image.mp h
      exact ht ⟨⟨p,hp⟩,Subtype.ext hp'⟩
    exact ⟨⟨t.val,mem_sdiff.mpr ⟨t.property,h⟩⟩,rfl⟩
  let x : ∀ t : ↥E, X t := fun t => u t
  let y : ∀ t : ↥E, X t := fun t => (U t).symm (z t)
  let F := harmonicPartial i x Φ
  let G₀ := harmonicPartial j y Φ
  have fx : F (fun p => u (W p)) = Φ x := congrArg Φ (harmonic_fill_self i x)
  have gy : G₀ (fun v => (U (j v)).symm (z v)) = Φ y := congrArg Φ (harmonic_fill_self j y)
  have mid : F (fun p => (U (i p)).symm (z (W p))) = G₀ (fun v => u v) :=
    congrArg Φ (harmonic_fill_complement i j comp x y)
  have actual := fun p : ↥B => harmonic_gauss_actual (M (W p)) (J (W p))
    (a (W p)) (σ (W p)) hD p.property (U (i p)) (tw p) (irr p) (ha p)
  choose ℓ hℓ using fun p => (actual p).2
  obtain ⟨χ,b,hp,hq,hk,_,hc,he,_⟩ := harmonic_gauss_global ν M J a σ hD
    (fun p => U (i p)) F (by
      intro p g v
      have h := act (i p) g (harmonicFill i x v)
      rw [harmonic_fill_at,← harmonic_fill_update] at h
      exact h) N (by erw [fx]; exact lev) tw (fun p => irr p _) (fun p => (actual p).1) ℓ hℓ
  obtain ⟨c,hn,hc'⟩ := harmonic_gauss_remaining M J a σ L G₀ (fun v => U (j v)) e
    (fun v => (harmonic_unramified_minimal v.val (M v) (J v) (a v) (σ v)
      (harmonicRatUnram v.val (e v)) (harmonic_rat_unram _ _).2.1 (U (j v)) (un v)).1.symm) un
  refine ⟨χ,_,hp,hq,hk,mul_ne_zero hc hn,?_⟩
  erw [fx,mid,hc',gy,smul_smul] at he
  refine ⟨he,?_⟩
  intro n Ξ A hΞ sq tr inv hx
  exact harmonic_gauss_common_smooth ν χ Ξ A hΞ sq tr inv (Φ x) (Φ y) hx _
    (mul_ne_zero hc hn) he

end QuadraticTwists.Hilbert.Hecke
