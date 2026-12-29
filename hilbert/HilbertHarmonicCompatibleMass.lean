import HilbertHarmonicPacketTests
import HilbertCompactAverages
import HilbertSpectralInversion

/-!
# §§22–23, v1 lines 5044–5054 and 5317–5332. Compatibility and positive mass

Use temperedness in the positive cone formulation of weak containment
in the regular representation. Inversion turns a multiplier nonnegative
almost everywhere into a positive convolution kernel. Separating a
compatible point from the other labels then forces positive mass, even
in conductor one where the test need only approximate the indicator.
-/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset
open scoped Classical ComplexConjugate
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
section Kernel
variable (D : TestDual)

/-- Order preservation on the real part of compact Hecke operators.
The regular vector in the integral kernel convention is the conjugate
of g. This object condition does not refer to a spectral measure. -/
def harmonicWeakRegular (σ : D.Ω) : Prop :=
  ∀ f : D.G → ℂ, SmoothTest D f →
    (∀ g : D.G → ℂ, SmoothTest D g →
      0 ≤ (∫ x, g x * (∫ y, conj (g y) * f (x*y⁻¹) ∂D.μ) ∂D.μ).re) →
    ∀ v : D.X σ, 0 ≤ (inner (𝕜:=ℂ) v (∫ x, f x • D.ρ σ x v ∂D.μ)).re

/-- Simultaneous quadrature of all translates of a single test on a
compact support. The representatives serve for both variables. -/
theorem harmonic_kernel_sample {f g : D.G → ℂ} (hf : SmoothTest D f) (hg : SmoothTest D g) :
    ∃ (s : Finset D.G) (c : D.G → ℂ),
      (∀ x, (∫ y, conj (g y) * f (x*y⁻¹) ∂D.μ) = ∑ y ∈ s, conj (c y) * f (x*y⁻¹)) ∧
      (∀ y, (∫ x, g x * f (x*y⁻¹) ∂D.μ) = ∑ x ∈ s, c x * f (x*y⁻¹)) ∧
      ∀ y, Integrable (fun x => g x * f (x*y⁻¹)) D.μ := by
  let R := fun x : D.G => fun z : D.G => (f (x*z),f (z*x⁻¹))
  have hr : IsLocallyConstant R := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have hl : Tendsto (fun u : D.G => u*x⁻¹) (𝓝 x) (𝓝 1) := by
      simpa using (continuous_id.mul (continuous_const (y:=x⁻¹))).tendsto x
    have hr : Tendsto (fun u : D.G => x*u⁻¹) (𝓝 x) (𝓝 1) := by
      simpa using ((continuous_const (y:=x)).mul continuous_inv).tendsto x
    have h := translation_neighborhood D hf
    filter_upwards [hl.eventually h,hr.eventually h] with u hu hv
    funext z
    exact Prod.ext (by simpa [mul_assoc] using (hu (x*z)).1)
      (by simpa [← mul_assoc] using (hv (z*x⁻¹)).2)
  let V := fun y => {x | R x = R y}
  obtain ⟨t,ht⟩ := hg.2.isCompact.elim_finite_subcover V
    (fun y => hr.isOpen_fiber _) (fun x _ => Set.mem_iUnion.mpr ⟨x,rfl⟩)
  let p := Function.invFun R
  let s := t.image (p ∘ R)
  have hs (x) (hx : g x ≠ 0) : p (R x) ∈ s := by
    obtain ⟨y,hy,e⟩ := Set.mem_iUnion₂.mp (ht (subset_tsupport g hx))
    exact mem_image.mpr ⟨y,hy,congrArg p (show R x = R y from e).symm⟩
  have hi (y) : Integrable ((V y).indicator g) D.μ :=
    (hg.1.continuous.integrable_of_hasCompactSupport hg.2).indicator (hr.isOpen_fiber _).measurableSet
  let c := fun y => ∫ x, (V y).indicator g x ∂D.μ
  have quad (k : D.G → ℂ) (hk : ∀ x y, R x = R y → k x = k y) :
      Integrable (fun x => g x * k x) D.μ ∧
      (∫ x, g x * k x ∂D.μ) = ∑ y ∈ s, c y * k y := by
    have eq : (fun x => g x * k x) = fun x => ∑ y ∈ s, (V y).indicator g x * k y := by
      funext x
      by_cases hx : g x = 0
      · simp [Set.indicator,hx]
      have he : R (p (R x)) = R x := Function.invFun_eq ⟨x,rfl⟩
      rw [sum_eq_single_of_mem (p (R x)) (hs x hx)]
      · rw [Set.indicator_of_mem (show x ∈ V (p (R x)) from he.symm),hk _ _ he]
      intro y hy hy'
      have hn : x ∉ V y := by
        intro h
        obtain ⟨z,_,rfl⟩ := mem_image.mp hy
        apply hy'
        exact congrArg p ((show R x = R (p (R z)) from h).trans
          (Function.invFun_eq ⟨z,rfl⟩)).symm
      rw [Set.indicator_of_not_mem hn,zero_mul]
    rw [eq]
    refine ⟨integrable_finset_sum _ (fun y _ => (hi y).mul_const _),?_⟩
    rw [integral_finset_sum _ (fun y _ => (hi y).mul_const _)]
    simp only [integral_mul_const,c]
  have q y := quad (fun x => f (x*y⁻¹)) (fun x z e => congrArg Prod.fst (congrFun e y⁻¹))
  refine ⟨s,c,?_,fun y => (q y).2,fun y => (q y).1⟩
  intro x
  have e := (quad (fun y => conj (f (x*y⁻¹))) (fun y z h =>
    congrArg conj (congrArg Prod.snd (congrFun h x)))).2
  have a := congrArg conj e
  simpa only [← integral_conj,map_sum,map_mul,starRingEnd_self_apply] using a


theorem harmonic_kernel_regular {f : D.G → ℂ} (hf : SmoothTest D f)
    (pos : ∀ (s : Finset D.G) (c : D.G → ℂ),
      0 ≤ (∑ y ∈ s, ∑ x ∈ s, (conj (c y) * c x) * f (x*y⁻¹)).re)
    (g : D.G → ℂ) (hg : SmoothTest D g) :
    0 ≤ (∫ x, g x * (∫ y, conj (g y) * f (x*y⁻¹) ∂D.μ) ∂D.μ).re := by
  obtain ⟨s,c,h1,h2,hi⟩ := harmonic_kernel_sample D hf hg
  have eq (x) : g x * (∫ y, conj (g y) * f (x*y⁻¹) ∂D.μ) =
      ∑ y ∈ s, conj (c y) * (g x * f (x*y⁻¹)) := by
    rw [h1,mul_sum]
    exact sum_congr rfl fun y _ => mul_left_comm _ _ _
  simp_rw [eq]
  rw [integral_finset_sum _ (fun y _ => (hi y).const_mul _)]
  simp_rw [integral_const_mul,h2,mul_sum,← mul_assoc]
  exact pos s c

variable (h : ∀ σ, D.X σ) [MeasurableSpace D.Ω] (pl : Measure D.Ω)
    (hu : ∀ σ, ‖h σ‖ = 1) (hp : PlancherelLaw D pl)

include hu hp in
theorem harmonic_kernel_positive (B : SpectralTest D h) (ha : ∀ᵐ σ ∂pl, 0 ≤ B.A σ)
    (s : Finset D.G) (c : D.G → ℂ) :
    0 ≤ (∑ y ∈ s, ∑ x ∈ s, (conj (c y) * c x) * B.f (x*y⁻¹)).re := by
  let K := fun y x σ => (B.A σ:ℂ) * inner (𝕜:=ℂ) (h σ) (D.ρ σ (x*y⁻¹)⁻¹ (h σ))
  have inv (y x) : Integrable (K y x) pl ∧ B.f (x*y⁻¹) = ∫ σ, K y x σ ∂pl :=
    spectral_inversion D h pl hu hp B _
  let J := fun y x σ => (conj (c y) * c x) * K y x σ
  have hi (y x) : Integrable (J y x) pl := (inv y x).1.const_mul _
  have hj y := integrable_finset_sum s (fun x _ => hi y x)
  have eq : (∑ y ∈ s, ∑ x ∈ s, (conj (c y) * c x) * B.f (x*y⁻¹)) =
      ∫ σ, ∑ y ∈ s, ∑ x ∈ s, J y x σ ∂pl := by
    rw [integral_finset_sum s (fun y _ => hj y)]
    refine sum_congr rfl fun y _ => ?_
    rw [integral_finset_sum s (fun x _ => hi y x)]
    exact sum_congr rfl fun x _ => by rw [(inv y x).2,← integral_const_mul]
  rw [eq]
  change 0 ≤ RCLike.re (∫ σ, ∑ y ∈ s, ∑ x ∈ s, J y x σ ∂pl)
  rw [← integral_re (integrable_finset_sum s (fun y _ => hj y))]
  apply integral_nonneg_of_ae
  filter_upwards [ha] with σ hσ
  let v := fun x : D.G => c x • D.ρ σ x⁻¹ (h σ)
  have he (y x : D.G) : J y x σ = (B.A σ:ℂ) * inner (𝕜:=ℂ) (v y) (v x) := by
    have e := (LinearMap.norm_map_iff_inner_map_map (𝕜:=ℂ) (D.ρ σ y⁻¹)).mp
      (D.norm σ y⁻¹) (h σ) (D.ρ σ (x*y⁻¹)⁻¹ (h σ))
    rw [← D.rep,mul_inv_rev,inv_inv,inv_mul_cancel_left] at e
    simp only [J,K,v,inner_smul_left,inner_smul_right,e,mul_inv_rev,inv_inv]
    ring
  simp_rw [he,← mul_sum,← inner_sum,← sum_inner]
  rw [inner_self_eq_norm_sq_to_K]
  simp
  rw [← Complex.ofReal_pow, Complex.ofReal_re]
  exact mul_nonneg hσ (sq_nonneg _)

include hu hp in
theorem harmonic_multiplier_positive (B : SpectralTest D h) (ha : ∀ᵐ σ ∂pl, 0 ≤ B.A σ)
    (σ : D.Ω) (hσ : harmonicWeakRegular D σ) : 0 ≤ B.A σ := by
  have e := hσ B.f B.smooth
    (harmonic_kernel_regular D B.smooth (harmonic_kernel_positive D h pl hu hp B ha)) (h σ)
  rw [B.action,inner_smul_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hu] at e
  simpa using e

omit [MeasurableSpace D.Ω] in
theorem harmonic_separator (C B : SpectralTest D h) :
    ∃ U : SpectralTest D h, ∀ σ, U.A σ = C.A σ - 2 * B.A σ := by
  refine ⟨⟨fun x => C.f x - (2:ℂ)*B.f x,
    ⟨C.smooth.1.sub (B.smooth.1.comp ((2:ℂ)*·)),
     C.smooth.2.add (B.smooth.2.comp_left (g:=fun x => -((2:ℂ)*x)) (by simp))⟩,
    fun σ => C.A σ - 2 * B.A σ,?_⟩,fun _ => rfl⟩
  intro σ v
  simp_rw [sub_smul,mul_smul]
  have hi : Integrable (fun g => (2:ℂ) • B.f g • D.ρ σ g v) D.μ :=
    (smooth_integrable D B.smooth σ v).smul (2:ℂ)
  rw [integral_sub (smooth_integrable D C.smooth σ v) hi,integral_smul,C.action,B.action]
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat,sub_smul,mul_smul]

include hu hp in
theorem harmonic_separated_mass (S : Set D.Ω) (hf : pl S < ⊤)
    (C B : SpectralTest D h) (off : ∀ σ ∉ S, 2 * B.A σ ≤ C.A σ)
    (σ : D.Ω) (hσ : harmonicWeakRegular D σ) (sep : C.A σ < 2 * B.A σ) :
    0 < pl.real S := by
  apply ENNReal.toReal_pos _ hf.ne
  intro hz
  obtain ⟨U,hU⟩ := harmonic_separator D h C B
  have ha : ∀ᵐ x ∂pl, 0 ≤ U.A x := by
    filter_upwards [show ∀ᵐ x ∂pl, x ∉ S from ae_iff.mpr (by simpa using hz)] with x hx
    rw [hU]
    exact sub_nonneg.mpr (off x hx)
  have hh := harmonic_multiplier_positive D h pl hu hp U ha σ hσ
  rw [hU] at hh
  exact not_le.mpr sep (sub_nonneg.mp hh)

end Kernel

variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
attribute [local instance] localMeas localBorel localProper hHaar
variable {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)
    (D : MixedFamily w L)

theorem harmonic_compatible_mass (hc : BallConductor (F:=F) w τ d)
    (twist : L.D.Ω → L.D.Ω) (r c : ℕ) (Q : JointLabel → Prop)
    {δ : ℝ} (hδ : δ ≤ 1/2) (test : localTestConclusion L.D D.label L.h twist r c Q δ)
    (compat : ∃ σ, harmonicWeakRegular L.D σ ∧ Q (twistPair D.label twist σ)) :
    0 < L.pl.real {x | Q (twistPair D.label twist x)} := by
  obtain ⟨σ,hσ,hq⟩ := compat
  obtain ⟨C,hC⟩ := harmonic_packet_cutoff w L D hc r c
  obtain ⟨B,hB⟩ := extract_spectral_test L.D D.label L.h twist test
  have hr (x) (hx : B.A x ≠ 0) : (D.label x).1 ≤ max 2 (c+2*r) :=
    mem_labels.mp (mem_product.mp ((hB x).2.2.2 hx)).1
  have hs (x) (hx : Q (twistPair D.label twist x)) : 1 < 2 * B.A x := by
    have e := (hB x).2.2.1
    rw [if_pos hx] at e
    linarith [(abs_lt.mp e).1]
  have fin := conductor_measure L.D D.label L.h L.pl L.hp w L.ψ L.P L.H
    D.x D.family (place_normalized_character w L hc) (max 2 (c+2*r))
  refine harmonic_separated_mass L.D L.h L.pl L.H.unit L.hp _ ?_ C B ?_ σ hσ ?_
  · apply lt_of_le_of_lt _ fin
    exact measure_mono (fun x hx => hr x (by linarith [hs x hx]))
  · intro x hx
    change ¬ Q (twistPair D.label twist x) at hx
    have e := (hB x).2.2.1
    rw [if_neg hx,sub_zero] at e
    rw [hC]
    split
    · linarith [(abs_lt.mp e).2]
    · rename_i ho
      rw [not_ne_iff.mp (mt (hr x) ho),mul_zero]
  · rw [hC,if_pos (hr σ (by linarith [hs σ hq]))]
    exact hs σ hq

theorem harmonic_compatible_family {τ : ∀ v : FinitePlace F, fieldAt v → ℂ}
    {d : FinitePlace F → ℕ} (N : ∀ v, TracePlace v (τ v) (d v))
    (A : ∀ v, MixedFamily v (N v)) (E : Finset (FinitePlace F))
    (t : ∀ v, (N v).D.Ω → (N v).D.Ω)
    (Q : FinitePlace F → JointLabel → Prop) (r c : FinitePlace F → ℕ)
    (η : ℕ → ℝ) (hc : ∀ v, BallConductor (F:=F) v (τ v) (d v))
    (ht : Tendsto η atTop (𝓝 0))
    (tests : ∀ v n, localTestConclusion (N v).D (A v).label (N v).h
      (t v) (r v) (c v) (Q v) (η n))
    (compat : ∀ v ∈ E, ∃ σ, harmonicWeakRegular (N v).D σ ∧
      Q v (twistPair (A v).label (t v) σ)) :
    ∀ v ∈ E, 0 < (N v).pl.real {x | Q v (twistPair (A v).label (t v) x)} := by
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)).exists
  intro v hv
  exact harmonic_compatible_mass v (N v) (A v) (hc v) (t v) (r v) (c v) (Q v)
    hn.le (tests v n) (compat v hv)

end QuadraticTwists.Hilbert.Hecke
