import HilbertHarmonicCanonicalFunctional
import HilbertTTOrbitDilation

/-! §23, lines 5199–5206. Recover the common phase of the Kirillov
functions from Fourier uniqueness for the paired matrix coefficients. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel
set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 20000
variable (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (A : MixedFamily w L)
    (χ : (fieldAt w)ˣ →* ℂ) (sq : ∀ x, χ x ^ 2 = 1)
    (twist : L.D.Ω → L.D.Ω) (V : ∀ σ, L.D.X σ ≃ₗᵢ[ℂ] L.D.X (twist σ))
    (hv : ∀ σ g v, L.D.ρ (twist σ) (originalEquiv w L g) (V σ v) =
      harmonicLocalDet χ sq g • V σ (L.D.ρ σ (originalEquiv w L g) v))
    (hc : Continuous χ)

theorem harmonic_pair_integral (y : K) (i : L.D.Ω) (a b : L.D.X i) :
      (∫ x, L.ψ (x*y) * (conj (L.P.W i a x) * L.P.W i b x) ∂L.P.ν) =
        inner (𝕜 := ℂ) a (L.D.ρ i (L.P.N y) b) := by
    rw [L.P.iso]
    apply integral_congr_ae
    filter_upwards [L.P.action i y b] with x hx
    rw [hx,mul_left_comm]

include hv in
theorem harmonic_whittaker_pair (σ : L.D.Ω) (u v : L.D.X σ) :
    ∀ᵐ x ∂L.P.ν, conj (L.P.W (twist σ) (V σ u) x) * L.P.W (twist σ) (V σ v) x =
      conj (L.P.W σ u x) * L.P.W σ v x := by
  refine tt_local_fourier_unique w L
    (fun x => conj (L.P.W (twist σ) (V σ u) x) * L.P.W (twist σ) (V σ v) x)
    (fun x => conj (L.P.W σ u x) * L.P.W σ v x)
    (L.P.product (twist σ) (V σ u) (V σ v)) (L.P.product σ u v) ?_
  intro y
  refine (harmonic_pair_integral w L y (twist σ) (V σ u) (V σ v)).trans
    (Eq.trans ?_ (harmonic_pair_integral w L y σ u v).symm)
  rw [← originalEquiv_unipotent w L y,hv,harmonic_unipotent_det,
    one_smul,(V σ).inner_map_map]

variable (dil : ∀ σ (v : harmonicSmoothDomain L.D σ) (u : (fieldAt w)ˣ),
    ∀ᵐ x ∂L.P.ν, L.P.W σ (L.D.ρ σ (originalEquiv w L (localClass (mellinUnit u))) v) x =
      L.P.W σ v (u.val*x))
    (atZero : ∀ σ (v : L.D.X σ), L.P.ν {0} ≠ 0 → L.P.W σ v 0 = 0)

local notation "C" => ttCanonical w L
include hv dil in
theorem harmonic_pair_germ (σ : L.D.Ω)
    (U : harmonicSmoothDomain L.D σ →ₗ[ℂ] harmonicSmoothDomain L.D (twist σ))
    (hU : ∀ v, (U v).val = V σ v) (u v : harmonicSmoothDomain L.D σ) :
    conj (C (L.P.W (twist σ) (U u)) 1) * C (L.P.W (twist σ) (U v)) 1 =
      conj (C (L.P.W σ u) 1) * C (L.P.W σ v) 1 := by
  have germ := harmonic_smooth_germ w L dil
  obtain ⟨hn,B,hB,b,hb⟩ := germ σ u
  obtain ⟨_,D,hD,d,hd⟩ := germ σ v
  obtain ⟨_,E,hE,e,he⟩ := germ (twist σ) (U u)
  obtain ⟨_,G,hG,g,hg⟩ := germ (twist σ) (U v)
  have hp := harmonic_whittaker_pair w L χ sq twist V hv σ u v
  rw [← hU,← hU] at hp
  obtain ⟨x,⟨⟨bx,dx⟩,ex,gx⟩,pb,pd,pe,pg,px⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae
      (tt_torus_positive w L 1 hn _ ((hB.inter hD).inter (hE.inter hG)) ⟨⟨b,d⟩,e,g⟩)
      (ae_restrict_of_ae (hb.and (hd.and (he.and (hg.and hp)))))
  exact (congrArg₂ (· * ·) (congrArg (starRingEnd ℂ) (pe ex)) (pg gx)).symm.trans
    (px.trans (congrArg₂ (· * ·) (congrArg (starRingEnd ℂ) (pb bx)) (pd dx)))


include hv hc dil atZero A in
theorem harmonic_pair_phase (σ : L.D.Ω) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ v, IsLocallyConstant (fun g => L.D.ρ σ g v) →
      ∀ᵐ y ∂L.P.ν, L.P.W (twist σ) (V σ v) y = z * (harmonicExtend χ y * L.P.W σ v y) := by
  obtain ⟨U,hU⟩ := harmonic_smooth_intertwiner w L χ sq twist V hv hc σ
  choose Λ hΛ using harmonic_canonical_linear w L dil
  let R := max 2 (A.label σ).1
  have hfix := family_shell_fixed w L.D L.ψ L.P L.h L.H A.label A.x A.family R
    (le_max_left _ _) σ (le_max_right _ _)
  have hl := harmonic_open_translate L.D σ _ (A.family.opn R) hfix 1
  have hone : L.D.ρ σ 1 (L.h σ) = L.h σ := by
    apply (L.D.ρ σ 1).injective
    rw [← L.D.rep,one_mul]
  rw [hone] at hl
  let h : harmonicSmoothDomain L.D σ := ⟨L.h σ,hl⟩
  have hh : Λ σ h = 1 := by
    rw [hΛ]
    change C (L.P.W σ (L.h σ)) 1 = _
    rw [L.H.vector,tt_canonical_fixed w L _ (tt_unit_indicator_lc w)]
    exact Set.indicator_of_mem (show (1 : K) ∈ unitShell w from norm_one) _
  let z := Λ (twist σ) (U h)
  have pair (v : harmonicSmoothDomain L.D σ) : conj z * Λ (twist σ) (U v) = Λ σ v := by
    have e := harmonic_pair_germ w L χ sq twist V hv dil σ U hU h v
    rw [← hΛ,← hΛ,← hΛ,← hΛ,hh,map_one,one_mul] at e
    exact e
  have hz : z * conj z = 1 := (mul_comm _ _).trans ((pair h).trans hh)
  have he (v) : Λ (twist σ) (U v) = z * Λ σ v := by
    rw [← pair v,← mul_assoc,hz,one_mul]
  have hn : ‖z‖ = 1 := by
    have ht := congrArg norm hz
    rw [norm_mul,RCLike.norm_conj,norm_one] at ht
    nlinarith [norm_nonneg z]
  refine ⟨z,hn,fun v h' => ?_⟩
  let a : harmonicSmoothDomain L.D σ := ⟨v,h'⟩
  have diag (i : L.D.Ω) (b : harmonicSmoothDomain L.D i) (y : Kˣ) :
      C (L.P.W i b) y.val = Λ i (harmonicSmoothTranslate L.D i
        (originalEquiv w L (localClass (mellinUnit y))) b) := by
    rw [hΛ]
    exact tt_germ_value w L _ _ _ (harmonic_diagonal_germ w L dil i b y)
  have atom : ∀ᵐ x ∂L.P.ν, x = 0 → L.P.ν {0} ≠ 0 := by
    by_cases ht : L.P.ν {0} = 0
    · have hnz : ∀ᵐ x ∂L.P.ν, x ≠ 0 := by
        apply ae_iff.mpr
        rw [show {x : K | ¬ x ≠ 0} = {0} by ext x; exact not_not]
        exact ht
      exact hnz.mono fun _ h₁ h₂ => False.elim (h₁ h₂)
    exact Eventually.of_forall fun _ _ => ht
  filter_upwards [atom,tt_canonical_ae w L (L.P.W σ a),
    tt_canonical_ae w L (L.P.W (twist σ) (U a))] with x hx h₁ h₂
  by_cases hzero : x = 0
  · rw [hzero,atZero _ _ (hx hzero),
      atZero _ _ (hx hzero),mul_zero,mul_zero]
  let y := Units.mk0 x hzero
  let g := originalEquiv w L (localClass (mellinUnit y))
  have hg : harmonicSmoothTranslate L.D (twist σ) g (U a) =
      χ y • U (harmonicSmoothTranslate L.D σ g a) := by
    apply Subtype.ext
    change L.D.ρ (twist σ) g (U a).val = χ y • (U _).val
    rw [hU,hU]
    exact (hv σ _ a).trans (by rw [harmonic_local_torus]; rfl)
  change L.P.W (twist σ) (V σ a.val) x = z * (harmonicExtend χ x * L.P.W σ a.val x)
  rw [← hU,← h₁,← h₂]
  change C (L.P.W (twist σ) (U a)) y.val = z * (harmonicExtend χ y.val * C (L.P.W σ a) y.val)
  rw [diag,diag,harmonic_extend_eval,hg,map_smul,smul_eq_mul,he,mul_left_comm]

/- Joint tests and an exact cutoff for the mixed trace character.
The bound on the twist conductor is the input of Booker–Lee–Strömbergsson,
Lemma 1.4 (1.1). No uniqueness assumption on Whittaker functionals is used. -/
include hv hc dil atZero in
theorem harmonic_pair_tests
    (unused : ∀ σ, (A.label σ).1 ≠ 0 → A.x σ = 0)
    (irr : ∀ σ, harmonicHilbertIrred L.D σ)
    (sep : ∀ σ π, ∀ U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π,
      (∀ g v, L.D.ρ π g (U v) = U (L.D.ρ σ g v)) → σ = π)
    {r : ℕ} (bls : ∀ σ, (A.label (twist σ)).1 ≤ max (A.label σ).1 (2*r))
    (c : ℕ) :
    ∃ B : SpectralTest L.D L.h,
      (∀ σ, B.A σ = if (A.label σ).1 ≤ max 2 (c + 2*r) then 1 else 0) ∧
      ∀ J : JointLabel → Prop, (∀ p, J p → p.1.1 = c ∨ p.2.1 = c) →
      ∀ δ : ℝ, 0 < δ → localTestConclusion L.D A.label L.h twist r c J δ := by
  refine harmonic_phase_tests w L A χ sq twist V hv (mixed_trace_exact w) unused hc irr sep ?_ bls c
  intro σ
  obtain ⟨z,_,hz⟩ := harmonic_pair_phase w L A χ sq twist V hv hc dil atZero σ
  exact ⟨z,hz⟩

end QuadraticTwists.Hilbert.Hecke
