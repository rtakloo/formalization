import HilbertMixedUnitTransport
import HilbertHarmonicTwistPhase
import HilbertWhittakerFiniteAxis

noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
attribute [local instance] localMeas localBorel localProper hHaar

variable {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d) (A : MixedFamily w L)
  (χ : (fieldAt w)ˣ →* ℂ) (sq : ∀ x, χ x ^ 2 = 1)
  (twist : L.D.Ω → L.D.Ω) (V : ∀ σ, L.D.X σ ≃ₗᵢ[ℂ] L.D.X (twist σ))

/-- The smooth representation is an algebraic domain for Whittaker forms. -/
def harmonicSmoothDomain (D : TestDual) (σ : D.Ω) : Submodule ℂ (D.X σ) where
  carrier := {v | IsLocallyConstant (fun g => D.ρ σ g v)}
  add_mem' := by
    intro v u hv hu
    change IsLocallyConstant (fun g => D.ρ σ g v) at hv
    change IsLocallyConstant (fun g => D.ρ σ g u) at hu
    change IsLocallyConstant (fun g => D.ρ σ g (v+u))
    simp only [map_add]
    exact hv.add hu
  zero_mem' := by
    change IsLocallyConstant (fun g => D.ρ σ g 0)
    simp only [map_zero]
    exact IsLocallyConstant.const 0
  smul_mem' := by
    intro a v hv
    change IsLocallyConstant (fun g => D.ρ σ g v) at hv
    change IsLocallyConstant (fun g => D.ρ σ g (a • v))
    simp only [map_smul]
    exact hv.comp (fun z => a • z)

def harmonicSmoothTranslate (D : TestDual) (σ : D.Ω) (g : D.G)
    (v : harmonicSmoothDomain D σ) : harmonicSmoothDomain D σ :=
  ⟨D.ρ σ g v, by
    have h : IsLocallyConstant (fun a => D.ρ σ a v) := v.prop
    change IsLocallyConstant (fun a => D.ρ σ a (D.ρ σ g v))
    simp only [← D.rep]
    exact h.comp_continuous (continuous_id.mul continuous_const)⟩

variable (hv : ∀ σ g v, L.D.ρ (twist σ) (originalEquiv w L g) (V σ v) =
      harmonicLocalDet χ sq g • V σ (L.D.ρ σ (originalEquiv w L g) v))
    (hc : Continuous χ)

include hv hc in
theorem harmonic_smooth_intertwiner (σ : L.D.Ω) :
    ∃ U : harmonicSmoothDomain L.D σ →ₗ[ℂ] harmonicSmoothDomain L.D (twist σ),
      ∀ v, (U v).val = V σ v := by
  let f := (V σ).toLinearEquiv.toLinearMap.comp (harmonicSmoothDomain L.D σ).subtype
  have hf (v) : f v ∈ harmonicSmoothDomain L.D (twist σ) := by
    have hl : IsLocallyConstant (fun g => L.D.ρ σ g v) := v.prop
    have hd := (harmonic_sign_lc _ (harmonic_local_cont_det χ sq hc)
      (harmonic_local_square χ sq)).comp_continuous (originalEquiv w L).symm.continuous
    have he : (fun g => L.D.ρ (twist σ) g (f v)) =
        fun g => harmonicLocalDet χ sq ((originalEquiv w L).symm g) • V σ (L.D.ρ σ g v) := by
      funext g
      simpa [f] using hv σ ((originalEquiv w L).symm g) v
    change IsLocallyConstant (fun g => L.D.ρ (twist σ) g (f v))
    rw [he]
    exact hd.comp₂ hl (fun a b => a • V σ b)
  exact ⟨f.codRestrict _ hf,fun _ => rfl⟩

theorem harmonic_unipotent_det (x : K) :
    harmonicLocalDet χ sq (localClass (axisUnit x)) = 1 := by
  change χ (harmonicUnitDet (axisUnit x)) = 1
  have he : harmonicUnitDet (axisUnit x) = 1 := by
    apply Units.ext
    change (!![1,x;0,1] : LocalMat K).det = 1
    simp [Matrix.det_fin_two]
  rw [he,map_one]

theorem harmonic_all_exact_cutoffs (hτ : BallConductor w τ d) (R : ℕ) (hR : 2 ≤ R) :
    ∃ C : SpectralTest L.D L.h, ∀ σ, C.A σ = if (A.label σ).1 ≤ R then 1 else 0 := by
  simpa [max_eq_right hR] using harmonic_packet_cutoff w L A hτ 0 R

variable (μ : Measure (fieldAt w)ˣ) (hμ : L.P.ν = μ.map Units.val)
    (Λ : ∀ σ, harmonicSmoothDomain L.D σ →ₗ[ℂ] ℂ)
    (wh : ∀ σ x v, Λ σ (harmonicSmoothTranslate L.D σ (L.P.N x) v) = L.ψ x * Λ σ v)
    (uniq : ∀ σ, ∀ ℓ : harmonicSmoothDomain L.D σ →ₗ[ℂ] ℂ,
      (∀ x v, ℓ (harmonicSmoothTranslate L.D σ (L.P.N x) v) = L.ψ x * ℓ v) →
      ∃ z : ℂ, ∀ v, ℓ v = z * Λ σ v)
    (diag : ∀ σ (v : harmonicSmoothDomain L.D σ), ∀ᵐ y ∂μ, L.P.W σ v y.val =
      Λ σ (harmonicSmoothTranslate L.D σ
        (originalEquiv w L (localClass (mellinUnit y))) v))

include hμ in
theorem harmonic_torus_nonzero : ∀ᵐ y ∂L.P.ν, y ≠ 0 := by
  rw [hμ, (mixed_unit_embedding K).ae_map_iff]
  exact Eventually.of_forall fun u => u.ne_zero

include hv hc wh uniq diag hμ in
theorem harmonic_whittaker_proportional (σ : L.D.Ω) :
    ∃ z : ℂ, ∀ v, IsLocallyConstant (fun g => L.D.ρ σ g v) →
      ∀ᵐ y ∂L.P.ν, L.P.W (twist σ) (V σ v) y = z * (harmonicExtend χ y * L.P.W σ v y) := by
  obtain ⟨U,hU⟩ := harmonic_smooth_intertwiner w L χ sq twist V hv hc σ
  have hN (x : K) (v : harmonicSmoothDomain L.D σ) :
      U (harmonicSmoothTranslate L.D σ (L.P.N x) v) =
        harmonicSmoothTranslate L.D (twist σ) (L.P.N x) (U v) := by
    apply Subtype.ext
    rw [hU]
    change V σ (L.D.ρ σ (L.P.N x) v) = L.D.ρ (twist σ) (L.P.N x) (U v).val
    rw [hU,← originalEquiv_unipotent w L x,hv,harmonic_unipotent_det,one_smul]
  obtain ⟨z,hz⟩ := uniq σ ((Λ (twist σ)).comp U) (by
    intro x v
    rw [LinearMap.comp_apply, hN, wh, LinearMap.comp_apply])
  refine ⟨z,fun v h => ?_⟩
  let a : harmonicSmoothDomain L.D σ := ⟨v,h⟩
  rw [hμ,(mixed_unit_embedding K).ae_map_iff]
  filter_upwards [diag σ a,diag (twist σ) (U a)] with y hy hy'
  let g := originalEquiv w L (localClass (mellinUnit y))
  have hg : harmonicSmoothTranslate L.D (twist σ) g (U a) =
      χ y • U (harmonicSmoothTranslate L.D σ g a) := by
    apply Subtype.ext
    change L.D.ρ (twist σ) g (U a).val = χ y • (U _).val
    rw [hU,hU]
    exact (hv σ _ a).trans (by rw [harmonic_local_torus]; rfl)
  change L.P.W (twist σ) (V σ a.val) y.val =
    z * (harmonicExtend χ y.val * L.P.W σ a.val y.val)
  rw [← hU,hy',hy,harmonic_extend_eval,hg,map_smul,smul_eq_mul]
  have he := hz (harmonicSmoothTranslate L.D σ g a)
  rw [LinearMap.comp_apply] at he
  rw [he,mul_left_comm]

/- §23, v1 lines 5274–5286. The relative model uses Schmidt Theorem 1.2.1(ii),
§2.4 and Theorem 3.2.2 and Michel–Venkatesh (3.8). The conductor bound
is Booker–Lee–Strömbergsson Lemma 1.4 (1.1). -/
include hv hc wh uniq diag hμ in
theorem harmonic_functional_tests
    (hτ : BallConductor w τ d)
    (unused : ∀ σ, (A.label σ).1 ≠ 0 → A.x σ = 0)
    (irr : ∀ σ, harmonicHilbertIrred L.D σ)
    (sep : ∀ σ π, ∀ U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π,
      (∀ g v, L.D.ρ π g (U v) = U (L.D.ρ σ g v)) → σ = π)
    {r : ℕ} (bls : ∀ σ, (A.label (twist σ)).1 ≤ max (A.label σ).1 (2*r))
    (c : ℕ) (J : JointLabel → Prop) (fixed : ∀ p, J p → p.1.1 = c ∨ p.2.1 = c)
    {δ : ℝ} (hδ : 0 < δ) : localTestConclusion L.D A.label L.h twist r c J δ := by
  have prop := harmonic_whittaker_proportional w L χ sq twist V hv hc μ hμ Λ wh uniq diag
  obtain ⟨_,_,ht⟩ := harmonic_phase_tests w L A χ sq twist V hv hτ unused hc irr sep prop bls c
  exact ht J fixed δ hδ

end QuadraticTwists.Hilbert.Hecke
