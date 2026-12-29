import HilbertHarmonicPrincipalMean
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsLocalRing MeasureTheory Finset
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical Multiplicative
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
attribute [local instance] localMeas localBorel localProper projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "G" => LocalPGL K
local notation "U" => unitAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
open Filter Topology
open scoped InnerProductSpace
local notation "μ₀" => localPGLHaar w
variable (α : ℂˣ)
local notation "V" => ttPrincipalSpace w α
local notation "R" => ttPrincipalAction w α
local notation "u" => ttPrincipalVector w α

/- §23, lines 5317–5326. Compact model on the smooth induction.
As in the mean calculation, use inverse units with left Haar measure. -/

theorem harmonic_section_continuous (f : V) :
    Continuous (fun k : G => f.val k⁻¹) := by
  have hc : IsLocallyConstant f.val := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have ht : Tendsto (fun y : G => x⁻¹*y) (𝓝 x) (𝓝 1) := by
      simpa using (continuous_const.mul continuous_id : Continuous (fun y : G => x⁻¹*y)).tendsto x
    filter_upwards [ht.eventually f.property.1] with y hy
    simpa using hy x
  exact hc.continuous.comp continuous_inv

theorem harmonic_section_restrict (f : V)
    (h : ∀ k ∈ U, f.val k⁻¹ = 0) : f = 0 := by
  apply Subtype.ext
  funext g
  obtain ⟨n,k,hk,t,y,he,hy⟩ := tt_principal_cell w g
  have e := f.property.2 t y n hy k⁻¹
  rw [← he,mul_inv_cancel_right,h k hk,mul_zero] at e
  exact e

def harmonicSectionPair (f h : V) : ℂ :=
  ∫ k in U, ⟪f.val k⁻¹,h.val k⁻¹⟫_ℂ ∂μ₀

theorem harmonic_section_pair_int (f h : V) :
    IntegrableOn (fun k : G => ⟪f.val k⁻¹,h.val k⁻¹⟫_ℂ) U μ₀ :=
  ((harmonic_section_continuous w α f).inner
    (harmonic_section_continuous w α h)).continuousOn.integrableOn_compact (integralPGL_compact w)

theorem harmonic_section_square (f : V) :
    harmonicSectionPair w α f f = ((∫ k in U, ‖f.val k⁻¹‖ ^ 2 ∂μ₀ : ℝ) : ℂ) := by
  simp only [harmonicSectionPair,inner_self_eq_norm_sq_to_K,Complex.coe_algebraMap,
    ← Complex.ofReal_pow,integral_complex_ofReal]

theorem harmonic_section_definite (f : V)
    (h : harmonicSectionPair w α f f = 0) : f = 0 := by
  rw [harmonic_section_square,Complex.ofReal_eq_zero] at h
  have hc : Continuous (fun k : G => ‖f.val k⁻¹‖ ^ 2) :=
    (harmonic_section_continuous w α f).norm.pow 2
  have hi := hc.continuousOn.integrableOn_compact (integralPGL_compact w) (μ:=μ₀)
  have ha := (setIntegral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun k => sq_nonneg ‖f.val k⁻¹‖) hi).mp h
  have eq := Measure.eqOn_open_of_ae_eq ha (integralPGL_open w)
    hc.continuousOn continuousOn_const
  apply harmonic_section_restrict w α f
  intro k hk
  have hz : ‖f.val k⁻¹‖ ^ 2 = 0 := eq hk
  simpa using hz

def harmonicSectionCore : InnerProductSpace.Core ℂ V where
  inner := harmonicSectionPair w α
  conj_inner_symm f h := by
    unfold harmonicSectionPair
    rw [← integral_conj]
    simp only [inner_conj_symm]
  re_inner_nonneg f := by
    rw [harmonic_section_square]
    change 0 ≤ (∫ k in U, ‖f.val k⁻¹‖ ^ 2 ∂μ₀ : ℝ)
    exact integral_nonneg fun k => sq_nonneg _
  add_left f h z := by
    unfold harmonicSectionPair
    simp only [Submodule.coe_add,Pi.add_apply,inner_add_left]
    exact integral_add (harmonic_section_pair_int w α f z) (harmonic_section_pair_int w α h z)
  smul_left f z c := by
    unfold harmonicSectionPair
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,inner_smul_left,integral_const_mul]
  definite := harmonic_section_definite w α

theorem harmonic_section_compact (f h : V) (a : G) (ha : a ∈ U) :
    harmonicSectionPair w α (R a f) (R a h) = harmonicSectionPair w α f h := by
  change (∫ k in U, ⟪f.val (k⁻¹*a),h.val (k⁻¹*a)⟫_ℂ ∂μ₀) = _
  unfold harmonicSectionPair
  have hm := (integralPGL_open w).measurableSet
  rw [← integral_indicator hm, ← integral_indicator hm,
      ← integral_mul_left_eq_self (Set.indicator (U : Set G)
        (fun k : G => ⟪f.val (k⁻¹*a),h.val (k⁻¹*a)⟫_ℂ)) a]
  apply integral_congr_ae
  filter_upwards with k
  have hk : a*k ∈ U ↔ k ∈ U := (integralPGL K).mul_mem_cancel_left ha
  simp only [Set.indicator,hk,mul_inv_rev,inv_mul_cancel_right]

local notation "D" => (fun y : Kˣ => localClass (mellinUnit y))
local notation "v₀" => (Valued.v : Valuation K ℤₘ₀)
local notation "B" => harmonicSectionPair w α

/-- The remaining isometry check is a single translation. -/
theorem harmonic_section_cartan (p : Kˣ) (hp : p ∈ ttLayer v₀ 1)
    (step : ∀ f h : V, B (R (D p) f) (R (D p) h) = B f h) :
    ∀ g : G, ∀ f h : V, B (R g f) (R g h) = B f h := by
  let P := fun g : G => ∀ f h : V, B (R g f) (R g h) = B f h
  have mul (a b : G) (ha : P a) (hb : P b) : P (a*b) := by
    intro f h
    rw [← tt_principal_rep,← tt_principal_rep,ha,hb]
  have compact (k : G) (hk : k ∈ U) : P k := fun f h => harmonic_section_compact w α f h k hk
  let W := fun g : G => if P g then (1:ℂ) else 0
  have left (g k : G) (hk : k ∈ U) : W (k*g) = W g := by
    have e : P (k*g) ↔ P g := by
      refine ⟨fun h => ?_,mul _ _ (compact k hk)⟩
      simpa only [inv_mul_cancel_left] using
        mul _ _ (compact k⁻¹ ((integralPGL K).inv_mem hk)) h
    simp only [W,e]
  have right (g k : G) (hk : k ∈ U) : W (g*k) = W g := by
    have e : P (g*k) ↔ P g := by
      refine ⟨fun h => ?_,fun h => mul _ _ h (compact k hk)⟩
      simpa only [mul_inv_cancel_right] using
        mul _ _ h (compact k⁻¹ ((integralPGL K).inv_mem hk))
    simp only [W,e]
  have pos (n : ℕ) : P (D (p^n)) := by
    induction n with
    | zero =>
      simp only [pow_zero,mixed_mellin_one,map_one]
      exact compact 1 (integralPGL K).one_mem
    | succ n ih =>
      rw [pow_succ,← tt_spherical_mul]
      exact mul _ _ ih step
  intro g
  suffices h : W g = 1 by
    by_contra hn
    simp only [W,if_neg (show ¬ P g from hn),zero_ne_one] at h
  obtain ⟨l,hl,r,hr,z,hz⟩ := harmonic_cartan w g
  obtain ⟨i,hi⟩ := tt_layer_cover v₀ z
  have e : W (D z) = W (D (p^i)) :=
    mixed_shift_same w W right i z _ hi (tt_spherical_power w p hp i)
  rw [← left g _ hl,← right _ _ hr,hz,e]
  cases i with
  | ofNat n => simpa only [zpow_natCast] using (show W (D (p^n)) = 1 from if_pos (pos n))
  | negSucc n =>
    rw [Int.negSucc_eq,zpow_neg,harmonic_cartan_even w W left right,← Nat.cast_succ,zpow_natCast]
    exact if_pos (pos (n+1))

end QuadraticTwists.Hilbert.Hecke
