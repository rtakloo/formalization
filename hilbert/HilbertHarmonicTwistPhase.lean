import HilbertHarmonicConcreteTest
import HilbertHarmonicPacketTests
import HilbertFamilyLevel

/-! §23, lines 5274–5286. Remove the Whittaker normalization ambiguity on
the smooth unit-shell vector. Its support avoids zero pointwise. -/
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


include sq in
theorem harmonic_shell_phase (y : K) :
    conj (harmonicExtend χ y * unitIndicator w y) * (harmonicExtend χ y * unitIndicator w y) =
      conj (unitIndicator w y) * unitIndicator w y := by
  by_cases h : y = 0
  · simp [h, unitIndicator, unitShell]
  have he := harmonic_extend_eval χ (Units.mk0 y h)
  change harmonicExtend χ y = _ at he
  rw [he]
  rcases sq_eq_one_iff.mp (sq (Units.mk0 y h)) with e|e <;> simp [e]

include A sq in
theorem harmonic_whittaker_phase (σ : L.D.Ω) (z : ℂ)
    (hs : ∀ v, IsLocallyConstant (fun g => L.D.ρ σ g v) →
      ∀ᵐ y ∂L.P.ν, L.P.W (twist σ) (V σ v) y = z * (harmonicExtend χ y * L.P.W σ v y)) :
    ‖z‖ = 1 := by
  let R := max 2 (A.label σ).1
  have hfix := family_shell_fixed w L.D L.ψ L.P L.h L.H A.label A.x A.family R
    (le_max_left _ _) σ (le_max_right _ _)
  have hl := harmonic_open_translate L.D σ _ (A.family.opn R) hfix 1
  have hone : L.D.ρ σ 1 (L.h σ) = L.h σ := by
    apply (L.D.ρ σ 1).injective
    rw [← L.D.rep, one_mul]
  rw [hone] at hl
  have he : inner (𝕜 := ℂ) (V σ (L.h σ)) (V σ (L.h σ)) =
      (z * conj z) * inner (𝕜 := ℂ) (L.h σ) (L.h σ) := by
    rw [L.P.iso, L.P.iso, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hs (L.h σ) hl] with y hy
    rw [hy,L.H.vector, map_mul, ← harmonic_shell_phase w χ sq y]
    ring
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    (V σ).norm_map, L.H.unit, Complex.mul_conj, Complex.normSq_eq_norm_sq] at he
  have hz : (1 : ℝ) = ‖z‖ ^ 2 := by simpa [pow_two] using congrArg Complex.re he
  nlinarith [norm_nonneg z]

variable (hv : ∀ σ g v, L.D.ρ (twist σ) (originalEquiv w L g) (V σ v) =
      harmonicLocalDet χ sq g • V σ (L.D.ρ σ (originalEquiv w L g) v))

include hv in
theorem harmonic_dual_involutive
    (sep : ∀ σ π, ∀ U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π,
      (∀ g v, L.D.ρ π g (U v) = U (L.D.ρ σ g v)) → σ = π) :
    Function.Involutive twist := by
  intro σ
  symm
  apply sep σ _ ((V σ).trans (V (twist σ)))
  intro g v
  obtain ⟨g,rfl⟩ := (originalEquiv w L).surjective g
  rw [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,
    hv, hv, map_smul, smul_smul, ← pow_two, harmonic_local_square, one_smul]

include A hv in
theorem harmonic_normalize_intertwiner
    (uniq : ∀ σ, ∃ z : ℂ, ∀ v, IsLocallyConstant (fun g => L.D.ρ σ g v) →
      ∀ᵐ y ∂L.P.ν, L.P.W (twist σ) (V σ v) y = z * (harmonicExtend χ y * L.P.W σ v y)) :
    ∃ U : ∀ σ, L.D.X σ ≃ₗᵢ[ℂ] L.D.X (twist σ),
      (∀ σ g v, L.D.ρ (twist σ) (originalEquiv w L g) (U σ v) =
        harmonicLocalDet χ sq g • U σ (L.D.ρ σ (originalEquiv w L g) v)) ∧
      ∀ σ v, IsLocallyConstant (fun g => L.D.ρ σ g v) →
        ∀ᵐ y ∂L.P.ν, L.P.W (twist σ) (U σ v) y = harmonicExtend χ y * L.P.W σ v y := by
  choose z hz using uniq
  have hn (σ) := harmonic_whittaker_phase w L A χ sq twist V σ (z σ) (hz σ)
  have hne (σ) := norm_ne_zero_iff.mp ((hn σ).trans_ne one_ne_zero)
  let U (σ) : L.D.X σ ≃ₗᵢ[ℂ] L.D.X (twist σ) := {
    toLinearEquiv := (V σ).toLinearEquiv.trans
      (LinearEquiv.smulOfUnit (Units.mk0 (z σ)⁻¹ (inv_ne_zero (hne σ))))
    norm_map' := by
      intro v
      change ‖(z σ)⁻¹ • V σ v‖ = ‖v‖
      rw [norm_smul,norm_inv,hn,inv_one,one_mul,(V σ).norm_map] }
  have hu (σ v) : U σ v = (z σ)⁻¹ • V σ v := rfl
  refine ⟨U,?_,?_⟩
  · intro σ g v
    rw [hu,hu,map_smul,hv,smul_comm]
  intro σ v h
  rw [hu]
  filter_upwards [kirillov_smul w L.D L.ψ L.P (twist σ) (V σ v) (z σ)⁻¹,
    hz σ v h] with y hy hy'
  rw [hy, hy', inv_mul_cancel_left₀ (hne σ)]

/- Relative newform and Kirillov data are those of Schmidt Theorem 1.2.1(ii),
§2.4 and Theorem 3.2.2, and Michel–Venkatesh (3.8). The conductor inequality
is Booker–Lee–Strömbergsson Lemma 1.4 (1.1). -/
include hv in
theorem harmonic_phase_tests
    (hτ : BallConductor w τ d)
    (unused : ∀ σ, (A.label σ).1 ≠ 0 → A.x σ = 0)
    (hc : Continuous χ)
    (irr : ∀ σ, harmonicHilbertIrred L.D σ)
    (sep : ∀ σ π, ∀ U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π,
      (∀ g v, L.D.ρ π g (U v) = U (L.D.ρ σ g v)) → σ = π)
    (uniq : ∀ σ, ∃ z : ℂ, ∀ v, IsLocallyConstant (fun g => L.D.ρ σ g v) →
      ∀ᵐ y ∂L.P.ν, L.P.W (twist σ) (V σ v) y = z * (harmonicExtend χ y * L.P.W σ v y))
    {r : ℕ} (bls : ∀ σ, (A.label (twist σ)).1 ≤ max (A.label σ).1 (2*r))
    (c : ℕ) :
    ∃ C : SpectralTest L.D L.h,
      (∀ σ, C.A σ = if (A.label σ).1 ≤ max 2 (c + 2*r) then 1 else 0) ∧
      ∀ J : JointLabel → Prop, (∀ p, J p → p.1.1 = c ∨ p.2.1 = c) →
      ∀ δ : ℝ, 0 < δ → localTestConclusion L.D A.label L.h twist r c J δ := by
  obtain ⟨C,hC⟩ := harmonic_packet_cutoff w L A hτ r c
  obtain ⟨U,hu,hs⟩ := harmonic_normalize_intertwiner w L A χ sq twist V hv uniq
  have inv := harmonic_dual_involutive w L χ sq twist V hv sep
  exact ⟨C,hC,fun J fixed δ hδ => harmonic_concrete_test w L χ sq twist U A hτ
    unused hc irr hs hu inv bls c J fixed hδ⟩

end QuadraticTwists.Hilbert.Hecke
