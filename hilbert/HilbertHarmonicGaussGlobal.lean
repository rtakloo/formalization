import HilbertHarmonicGaussNew

/-! §22, line 5097. The global scalar from the local shear sums. -/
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
variable {τ : ∀ v : FinitePlace ℚ, fieldAt v → ℂ} {d : FinitePlace ℚ → ℕ}
    (M : ∀ v, TracePlace v (τ v) (d v)) (J : ∀ v, MixedFamily v (M v))
    (a σ : ∀ v, (M v).D.Ω)
set_option quotPrecheck false
local notation "X" => (fun v : P => (M v).D.X (a v))
local notation "Y" => (fun v : P => (M v).D.X (σ v))
local notation "u" => harmonicAxisNew M J a
local notation "z" => harmonicAxisNew M J σ

theorem harmonic_gauss_residual (v : P) (U : X v ≃ₗᵢ[ℂ] Y v) (e : ℤˣ)
    (hc : ((J v).label (a v)).1 = ((J v).label (σ v)).1)
    (tw : ∀ b : InvertibleAt v, ∀ x,
      (M v).D.ρ (σ v) ((M v).H.e (projAt v b)) (U x) =
        harmonicRatUnram v e b.val.det • U ((M v).D.ρ (a v) ((M v).H.e (projAt v b)) x)) :
    ∃ c : ℂ, c ≠ 0 ∧ u v = c • U.symm (z v) := by
  obtain ⟨hn,hf,_⟩ := harmonic_new_line v (M v) (J v) (a v) _ hc
  rw [kOne_fixed_iff,kOneImage_eq] at hf
  obtain ⟨c,he⟩ := (harmonic_new_line v (M v) (J v) (σ v) _ rfl).2.2 (U (u v)) (by
    rw [kOne_fixed_iff,kOneImage_eq]
    rintro _ ⟨b,hb,rfl⟩
    have h : (M v).D.ρ (a v) ((M v).H.e (projAt v b)) (u v) = u v :=
      hf _ ⟨b,hb,rfl⟩
    change (M v).D.ρ (σ v) ((M v).H.e (projAt v b)) (U (u v)) = _
    rw [tw,h,(harmonic_rat_unram v e).2.1 _ hb.1,one_smul])
  refine ⟨c,?_,U.injective ?_⟩
  · intro h
    rw [h,zero_smul] at he
    exact hn (U.injective (he.symm.trans (map_zero U).symm))
  rw [map_smul,U.apply_symm_apply]
  exact he.symm

local notation "B" => D.natAbs.primeFactors
local notation "Q₀" => rationalModulus D
local notation "C₀" => (fun p => ∏ q ∈ erase B p, Q₀ q)
variable (hD : rationalFundamental D)

def harmonicGaussRestriction (hD : rationalFundamental D) (p : ℕ) : DirichletCharacter ℂ (Q₀ p) :=
  if h : p ∈ B then (rational_restriction_primitive hD h).choose else 1

local notation "f" => harmonicGaussRestriction hD
variable [NeZero D.natAbs] [∀ p : ↥D.natAbs.primeFactors, NeZero (rationalModulus D p)]

include ν in
theorem harmonic_gauss_chosen :
    ∃ χ : DirichletCharacter ℂ D.natAbs, χ.IsPrimitive ∧ χ.IsQuadratic ∧
      (∀ j : ℕ, χ j = ∏ p ∈ B, f p j) ∧ IsUnit (∏ p ∈ B, f p (C₀ p)) ∧
      ∀ j : ℕ, 0 < j → χ j = (rationalKronecker D j : ℂ) := by
  have hf (p : ℕ) (hp : p ∈ B) : f p = (rational_restriction_primitive hD hp).choose := dif_pos hp
  obtain ⟨χ,hp,hq,hv,hu,_⟩ := harmonic_gauss_crt_primitive ν hD f
    (fun p h => by rw [hf p h]; exact (rational_restriction_primitive hD h).choose_spec.1)
    (fun p h => by rw [hf p h]; exact (rational_restriction_primitive hD h).choose_spec.2.1)
  refine ⟨χ,hp,hq,hv,hu,?_⟩
  intro j hj
  rw [hv,rational_kronecker_product hD hj,Int.cast_prod]
  refine prod_congr rfl fun p h => ?_
  rw [hf p h,(rational_restriction_primitive hD h).choose_spec.2.2.2,rational_restriction_eq hD h]

variable [∀ p : ↥D.natAbs.primeFactors, Fact (Nat.Prime p.val)]
local notation "T" => (fun p : ↥B => harmonicRamifiedAction (M (W p)) (σ (W p)) hD p.property)
local notation "S" => (fun (p : ↥B) g => (M (W p)).D.ρ (a (W p)) (originalEquiv (W p) (M (W p)) g))

theorem harmonic_gauss_global
    (U : ∀ p : ↥B, X (W p) ≃ₗᵢ[ℂ] Y (W p))
    (Φ : MultilinearMap ℂ (fun p : ↥B => X (W p)) H)
    (act : ∀ (p : ↥B) (g : LocalPGL (fieldAt (W p))) (v : ∀ q : ↥B, X (W q)),
      R (ttFiniteInsert (W p) g,1) (Φ v) = Φ (Function.update v p (S p g (v p))))
    (N : Ideal (𝓞 ℚ))
    (lev : ∀ b ∈ KLLevelSet N, R (b,1) (Φ (fun p => u (W p))) = Φ (fun p => u (W p)))
    (tw : ∀ (p : ↥B) (b : InvertibleAt (W p)) v,
      (M (W p)).D.ρ (σ (W p)) ((M (W p)).H.e (projAt (W p) b)) (U p v) =
        harmonicPadicChar hD p.property
          (((harmonic_completion (p:=p.val)).choose).mapMatrix b.val).det •
          U p ((M (W p)).D.ρ (a (W p)) ((M (W p)).H.e (projAt (W p) b)) v))
    (irr : ∀ p : ↥B, harmonicHilbertIrred (M (W p)).D (σ (W p)))
    (hf : ∀ p : ↥B, harmonicIwahoriFixed (p:=p.val) (T p) (U p (u (W p))))
    (ℓ : ∀ p : ↥B, Y (W p) →ₗ[ℂ] ℂ)
    (hℓ : ∀ (p : ↥B) (x : ℤ_[p.val]),
      ℓ p (T p (harmonicShear D p x) (U p (u (W p)))) = ZMod.stdAddChar (rationalReduction D p x)) :
    ∃ (χ : DirichletCharacter ℂ D.natAbs) (b : ↥B → ℂ),
      χ.IsPrimitive ∧ χ.IsQuadratic ∧ (∀ j : ℕ, 0 < j → χ j = (rationalKronecker D j : ℂ)) ∧
      (∀ p : ↥B, harmonicGaussVector (T p) (U p (u (W p))) hD p.property = b p • z (W p)) ∧
      let c := (∏ p ∈ B, f p (C₀ p)) * ∏ p : ↥B, (f p (-1) * b p)
      let g := harmonicGaussLpVector ν χ (Φ (fun p => u (W p)))
      let y := Φ (fun p => (U p).symm (z (W p)))
      c ≠ 0 ∧ g = c • y ∧ (g ≠ 0 → y ≠ 0) := by
  obtain ⟨χ,h₁,h₂,hv,hu,hk⟩ := harmonic_gauss_chosen ν hD
  choose b hb hnew he using fun p : ↥B =>
    harmonic_gauss_shear_new hD p.property M J σ (a (W p)) (U p) (tw p)
      (u (W p)) (irr p) (hf p) (ℓ p) (hℓ p)
  refine ⟨χ,b,h₁,h₂,hk,hnew,?_⟩
  intro c g y
  have hχ (p : ↥B) : f p = (rational_restriction_primitive hD p.property).choose :=
    dif_pos p.property
  have eq : g = c • y := by
    unfold g c y
    rw [harmonic_gauss_tensor ν Φ (fun p g x => S p g x) hD f χ hv act N _ lev,mul_smul,
      ← Φ.map_smul_univ]
    apply congrArg (_ • ·)
    apply congrArg Φ
    funext p
    apply (U p).injective
    rw [map_smul,(U p).apply_symm_apply,hχ]
    exact he p
  refine ⟨mul_ne_zero hu.ne_zero (prod_ne_zero_iff.mpr fun p _ => ?_),eq,?_⟩
  · rw [hχ]
    exact hb p
  intro hn hy
  exact hn (by rw [eq,hy,smul_zero])


theorem harmonic_gauss_remaining {Z : Type*} [AddCommMonoid Z] [Module ℂ Z]
    (L : Finset P) (Ψ : MultilinearMap ℂ (fun v : ↥L => X v) Z)
    (U : ∀ v : ↥L, X v ≃ₗᵢ[ℂ] Y v) (e : ↥L → ℤˣ)
    (hc : ∀ v : ↥L, ((J v).label (a v)).1 = ((J v).label (σ v)).1)
    (tw : ∀ (v : ↥L) (b : InvertibleAt v.val) x,
      (M v).D.ρ (σ v) ((M v).H.e (projAt v.val b)) (U v x) =
        harmonicRatUnram v.val (e v) b.val.det •
          U v ((M v).D.ρ (a v) ((M v).H.e (projAt v.val b)) x)) :
    ∃ c : ↥L → ℂ, (∏ v, c v) ≠ 0 ∧
      Ψ (fun v => u v) = (∏ v, c v) • Ψ (fun v => (U v).symm (z v)) := by
  choose c hn he using fun v : ↥L =>
    harmonic_gauss_residual M J a σ v (U v) (e v) (hc v) (tw v)
  refine ⟨c,prod_ne_zero_iff.mpr (fun v _ => hn v),?_⟩
  rw [← Ψ.map_smul_univ]
  exact congrArg Ψ (funext he)

theorem harmonic_gauss_transport {Z : Type*} [AddCommMonoid Z] [Module ℂ Z]
    (L : Finset P) (Ψ : MultilinearMap ℂ (fun v : ↥L => X v) Z)
    (U : ∀ v : ↥L, X v ≃ₗᵢ[ℂ] Y v) (e : ↥L → ℤˣ)
    (hc : ∀ v : ↥L, ((J v).label (a v)).1 = ((J v).label (σ v)).1)
    (tw : ∀ (v : ↥L) (b : InvertibleAt v.val) x,
      (M v).D.ρ (σ v) ((M v).H.e (projAt v.val b)) (U v x) =
        harmonicRatUnram v.val (e v) b.val.det •
          U v ((M v).D.ρ (a v) ((M v).H.e (projAt v.val b)) x))
    (A : Z ≃ₗ[ℂ] Z) (g : Z) (k : ℂ) (hk : k ≠ 0)
    (hg : g = k • Ψ (fun v => u v)) :
    ∃ c : ↥L → ℂ, k * (∏ v, c v) ≠ 0 ∧
      A g = (k * ∏ v, c v) • A (Ψ (fun v => (U v).symm (z v))) ∧
      (g ≠ 0 → A (Ψ (fun v => (U v).symm (z v))) ≠ 0) := by
  obtain ⟨c,hn,he⟩ := harmonic_gauss_remaining M J a σ L Ψ U e hc tw
  have h : A g = (k * ∏ v, c v) • A (Ψ (fun v => (U v).symm (z v))) := by
    rw [hg,he,smul_smul,map_smul]
  refine ⟨c,mul_ne_zero hk hn,h,fun hne hz => hne (A.injective ?_)⟩
  rw [h,hz,smul_zero,map_zero]

end QuadraticTwists.Hilbert.Hecke
