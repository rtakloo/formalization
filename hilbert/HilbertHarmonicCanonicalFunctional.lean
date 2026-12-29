import HilbertMixedMellinBands
import HilbertHarmonicWhittakerFunctional

/-! §23, lines 5274–5286. Canonical evaluation on the smooth submodule,
using the dilation and germ construction of WW-F588. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
attribute [local instance] localMeas localBorel localProper hHaar mixedUnitBorel
variable (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))

theorem harmonic_kirillov_add (σ : L.D.Ω) (a b : L.D.X σ) :
    ∀ᵐ y ∂L.P.ν, L.P.W σ (a+b) y = L.P.W σ a y + L.P.W σ b y := by
  let W := L.P.W σ
  let f (x : K) := W (a+b) x - (W a x + W b x)
  let g (v : L.D.X σ) (x : K) := conj (f x) * W v x
  have h (v) : Integrable (g v) L.P.ν ∧ (∫ x, g v x ∂L.P.ν) = 0 := by
    have he : g v = (fun x => conj (W (a+b) x) * W v x) -
        ((fun x => conj (W a x) * W v x) + (fun x => conj (W b x) * W v x)) := by
      funext x
      simp only [g,f,map_add,map_sub,sub_mul,add_mul,Pi.sub_apply,Pi.add_apply]
    rw [he]
    have hi := L.P.product σ
    refine ⟨(hi _ v).sub ((hi _ v).add (hi _ v)),?_⟩
    unfold W
    rw [integral_sub' (hi _ _) ((hi _ _).add (hi _ _)),integral_add' (hi _ _) (hi _ _),
      ← L.P.iso,← L.P.iso,← L.P.iso,inner_add_left,sub_self]
  have hi := (h (a+b)).1.sub ((h a).1.add (h b).1)
  have he : (∫ x, (g (a+b) - (g a + g b)) x ∂L.P.ν) = 0 := by
    rw [integral_sub' (h _).1 ((h _).1.add (h _).1),integral_add' (h _).1 (h _).1,
      (h _).2,(h _).2,(h _).2,add_zero,sub_zero]
  have eq : (fun x => RCLike.re ((g (a+b) - (g a + g b)) x)) = fun x => ‖f x‖^2 := by
    funext x
    simp only [g,Pi.sub_apply,Pi.add_apply,← mul_add,← mul_sub]
    change RCLike.re (conj (f x) * f x) = _
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    simp [pow_two]
  have h0 := integral_re hi
  rw [eq, he, map_zero] at h0
  have hf := hi.re
  change Integrable (fun x => RCLike.re ((g (a+b) - (g a + g b)) x)) L.P.ν at hf
  rw [eq] at hf
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (‖f x‖)) hf).mp h0]
    with x hx
  have hfx : f x = 0 := by simpa using hx
  exact sub_eq_zero.mp hfx

variable (dil : ∀ σ (v : harmonicSmoothDomain L.D σ) (u : (fieldAt w)ˣ),
    ∀ᵐ x ∂L.P.ν, L.P.W σ (L.D.ρ σ (originalEquiv w L (localClass (mellinUnit u))) v) x =
      L.P.W σ v (u.val * x))

include dil in
theorem harmonic_smooth_germ (σ : L.D.Ω) (v : harmonicSmoothDomain L.D σ) :
    ttGerm w L (L.P.W σ v) 1 (ttCanonical w L (L.P.W σ v) 1) := by
  have h : IsLocallyConstant (fun g => L.D.ρ σ g v) := v.prop
  have hl := h.comp_continuous ((originalEquiv w L).continuous.comp
    mixed_diagonal_continuous)
  have hm : mellinUnit (1 : Kˣ) = 1 := mixed_mellin_one
  have hinv : ∀ᶠ a : K in 𝓝 1, ∀ᵐ x ∂L.P.ν, L.P.W σ v (a*x) = L.P.W σ v x := by
    rw [← show map Units.val (𝓝 (1 : Kˣ)) = 𝓝 (1 : K) from
      IsOpenUnits.isOpenEmbedding_unitsVal.map_nhds_eq 1, eventually_map]
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hl 1] with u hu
    change L.D.ρ σ (originalEquiv w L (localClass (mellinUnit u))) v =
      L.D.ρ σ (originalEquiv w L (localClass (mellinUnit 1))) v at hu
    rw [hm,map_one,map_one] at hu
    have he : L.D.ρ σ 1 v = v := by
      apply (L.D.ρ σ 1).injective
      rw [← L.D.rep,one_mul]
    filter_upwards [dil σ v u] with x hx
    rw [← hx,hu,he]
  obtain ⟨z,hz⟩ := tt_germ_of_dilation w L (L.P.W σ v) 1 one_ne_zero _
    (L.P.product σ (L.h σ) v).aestronglyMeasurable.aemeasurable (by
      filter_upwards [(tt_unit_open w).mem_nhds (show (1 : K) ∈ unitShell w from norm_one)]
        with x hx
      simp [L.H.vector,unitIndicator,hx]) hinv
  rw [tt_germ_value w L _ _ _ hz]
  exact hz

include dil in
theorem harmonic_diagonal_germ (σ : L.D.Ω) (v : harmonicSmoothDomain L.D σ)
    (u : Kˣ) :
    ttGerm w L (L.P.W σ v) u.val
      (ttCanonical w L (L.P.W σ (L.D.ρ σ (originalEquiv w L
        (localClass (mellinUnit u))) v)) 1) := by
  obtain ⟨_,U,ho,hu,he⟩ := harmonic_smooth_germ w L dil σ
    (harmonicSmoothTranslate L.D σ (originalEquiv w L (localClass (mellinUnit u))) v)
  refine ⟨u.ne_zero, (fun x => u.val⁻¹ * x) ⁻¹' U,
    ho.preimage (continuous_const.mul continuous_id), ?_, ?_⟩
  · exact show u.val⁻¹ * u.val ∈ U by rwa [inv_mul_cancel₀ u.ne_zero]
  · have h := (L.H.inv u.val⁻¹ (inv_ne_zero u.ne_zero)).quasiMeasurePreserving
    filter_upwards [h.ae he,h.ae (dil σ v u)] with y hy hd
    intro hU
    rw [mul_inv_cancel_left₀ u.ne_zero] at hd
    exact hd.symm.trans (hy hU)

include dil in
theorem harmonic_canonical_lc (σ : L.D.Ω) (v : harmonicSmoothDomain L.D σ) :
    IsLocallyConstant (fun u : Kˣ => ttCanonical w L (L.P.W σ v) u.val) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro u
  have hg := harmonic_diagonal_germ w L dil σ v u
  filter_upwards [Units.continuous_val.continuousAt.eventually (tt_germ_constant w L _ _ _ hg)]
    with y hy
  exact hy.trans (tt_germ_value w L _ _ _ hg).symm

include dil in
theorem harmonic_canonical_linear (σ : L.D.Ω) :
    ∃ Λ : harmonicSmoothDomain L.D σ →ₗ[ℂ] ℂ,
      ∀ v, Λ v = ttCanonical w L (L.P.W σ v) 1 := by
  let f (v : harmonicSmoothDomain L.D σ) := ttCanonical w L (L.P.W σ v) 1
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_ },fun _ => rfl⟩
  · intro a b
    obtain ⟨hn,U,ho,hu,he⟩ := harmonic_smooth_germ w L dil σ a
    obtain ⟨_,V,hp,hv,hf⟩ := harmonic_smooth_germ w L dil σ b
    refine tt_germ_value w L _ _ _ ⟨hn,U ∩ V,ho.inter hp,⟨hu,hv⟩,?_⟩
    filter_upwards [he,hf,harmonic_kirillov_add w L σ a b] with y ha hb hy
    intro h
    exact hy.trans (congrArg₂ (· + ·) (ha h.1) (hb h.2))
  · intro c a
    obtain ⟨hn,U,ho,hu,he⟩ := harmonic_smooth_germ w L dil σ a
    refine tt_germ_value w L _ _ _ ⟨hn,U,ho,hu,?_⟩
    filter_upwards [he,kirillov_smul w L.D L.ψ L.P σ a c] with y ha hy
    exact fun h => hy.trans (congrArg (c * ·) (ha h))

variable (μ : Measure (fieldAt w)ˣ) (hμ : L.P.ν = μ.map Units.val)
include dil hμ in
theorem harmonic_canonical_forms (A : MixedFamily w L) :
    ∃ Λ : ∀ σ, harmonicSmoothDomain L.D σ →ₗ[ℂ] ℂ,
      (∀ σ, ∃ v, (v : harmonicSmoothDomain L.D σ).val = L.h σ ∧ Λ σ v = 1) ∧
      (∀ σ x v, Λ σ (harmonicSmoothTranslate L.D σ (L.P.N x) v) = L.ψ x * Λ σ v) ∧
      ∀ σ (v : harmonicSmoothDomain L.D σ), ∀ᵐ y ∂μ, L.P.W σ v y.val =
        Λ σ (harmonicSmoothTranslate L.D σ
          (originalEquiv w L (localClass (mellinUnit y))) v) := by
  choose Λ hΛ using harmonic_canonical_linear w L dil
  refine ⟨Λ,?_,?_,?_⟩
  · intro σ
    let R := max 2 (A.label σ).1
    have hfix := family_shell_fixed w L.D L.ψ L.P L.h L.H A.label A.x A.family R
      (le_max_left _ _) σ (le_max_right _ _)
    have hl := harmonic_open_translate L.D σ _ (A.family.opn R) hfix 1
    have hone : L.D.ρ σ 1 (L.h σ) = L.h σ := by
      apply (L.D.ρ σ 1).injective
      rw [← L.D.rep,one_mul]
    rw [hone] at hl
    refine ⟨⟨L.h σ,hl⟩,rfl,?_⟩
    rw [hΛ]
    change ttCanonical w L (L.P.W σ (L.h σ)) 1 = _
    rw [L.H.vector,tt_canonical_fixed w L _ (tt_unit_indicator_lc w)]
    exact Set.indicator_of_mem (show (1 : K) ∈ unitShell w from norm_one) _
  · intro σ x v
    rw [hΛ,hΛ]
    obtain ⟨hn,U,ho,hu,he⟩ := harmonic_smooth_germ w L dil σ v
    have hl := (tt_character_lc w L).comp_continuous
      (show Continuous (fun y : K => x*y) from continuous_const.mul continuous_id)
    refine tt_germ_value w L _ _ _ ⟨hn,U ∩ {y | L.ψ (x*y) = L.ψ x},
      ho.inter (hl.isOpen_fiber _),⟨hu,by simp⟩,?_⟩
    filter_upwards [he,L.P.action σ x v] with y ha hy
    rw [mul_comm y x] at hy
    exact fun h => hy.trans (congrArg₂ (· * ·) h.2 (ha h.1))
  intro σ v
  have he := tt_canonical_ae w L (L.P.W σ v)
  rw [hμ] at he
  filter_upwards [(mixed_unit_embedding K).ae_map_iff.mp he] with y hy
  rw [hΛ]
  exact hy.symm.trans (tt_germ_value w L _ _ _ (harmonic_diagonal_germ w L dil σ v y))

/- Functional uniqueness is required only in the usual multiplicity-one form.
The chosen normalization comes from the actual unit-shell vector. -/
include dil hμ in
theorem harmonic_canonical_tests (A : MixedFamily w L)
    (χ : Kˣ →* ℂ) (sq : ∀ x, χ x ^ 2 = 1)
    (twist : L.D.Ω → L.D.Ω) (V : ∀ σ, L.D.X σ ≃ₗᵢ[ℂ] L.D.X (twist σ))
    (hv : ∀ σ g v, L.D.ρ (twist σ) (originalEquiv w L g) (V σ v) =
      harmonicLocalDet χ sq g • V σ (L.D.ρ σ (originalEquiv w L g) v))
    (hc : Continuous χ)
    (uniq : ∀ σ, ∀ f g : harmonicSmoothDomain L.D σ →ₗ[ℂ] ℂ, f ≠ 0 →
      (∀ x v, f (harmonicSmoothTranslate L.D σ (L.P.N x) v) = L.ψ x * f v) →
      (∀ x v, g (harmonicSmoothTranslate L.D σ (L.P.N x) v) = L.ψ x * g v) →
      ∃ z : ℂ, g = z • f)
    (unused : ∀ σ, (A.label σ).1 ≠ 0 → A.x σ = 0)
    (irr : ∀ σ, harmonicHilbertIrred L.D σ)
    (sep : ∀ σ π, ∀ U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π,
      (∀ g v, L.D.ρ π g (U v) = U (L.D.ρ σ g v)) → σ = π)
    {r : ℕ} (bls : ∀ σ, (A.label (twist σ)).1 ≤ max (A.label σ).1 (2*r))
    (c : ℕ) (J : JointLabel → Prop) (fixed : ∀ p, J p → p.1.1 = c ∨ p.2.1 = c)
    {δ : ℝ} (hδ : 0 < δ) : localTestConclusion L.D A.label L.h twist r c J δ := by
  obtain ⟨Λ,hn,hw,hd⟩ := harmonic_canonical_forms w L dil μ hμ A
  refine harmonic_functional_tests w L A χ sq twist V hv hc μ hμ Λ hw ?_ hd
    (mixed_trace_exact w) unused irr sep bls c J fixed hδ
  intro σ g hg
  obtain ⟨v,_,he⟩ := hn σ
  have hne : Λ σ ≠ 0 := by
    intro h
    rw [h,LinearMap.zero_apply] at he
    exact zero_ne_one he
  obtain ⟨z,rfl⟩ := uniq σ _ g hne (hw σ) hg
  exact ⟨z,fun _ => rfl⟩

end QuadraticTwists.Hilbert.Hecke
