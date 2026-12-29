import HilbertHarmonicPrincipalGram
import HilbertHarmonicCartanOccurrence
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
local notation "v₀" => (Valued.v : Valuation K ℤₘ₀)
local notation "D" => (fun y : Kˣ => localClass (mellinUnit y))
local notation "N" => (fun x : K => localClass (axisUnit x))
local notation "O" => w.maximalIdeal.adicCompletionIntegers F
local notation "κ" => (O ⧸ maximalIdeal O)
local notation "π₀" => Ideal.Quotient.mk (maximalIdeal O)
open Filter Topology
open scoped InnerProductSpace
local notation "μ₀" => localPGLHaar w
variable (α : ℂˣ)
local notation "V" => ttPrincipalSpace w α
local notation "R" => ttPrincipalAction w α
local notation "u" => ttPrincipalVector w α

/- §24, lines 5439–5440. Average the smooth section over the units,
using inversion to work throughout with left Haar measure. -/
theorem harmonic_section_integrable (f : V) :
    IntegrableOn (fun k : G => f.val k⁻¹) U μ₀ := by
  have hc : IsLocallyConstant f.val := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    have ht : Tendsto (fun y : G => x⁻¹*y) (𝓝 x) (𝓝 1) := by
      simpa using (continuous_const.mul continuous_id : Continuous (fun y : G => x⁻¹*y)).tendsto x
    filter_upwards [ht.eventually f.property.1] with y hy
    simpa using hy x
  exact (hc.continuous.comp continuous_inv).continuousOn.integrableOn_compact (integralPGL_compact w)

def harmonicSectionMean : V →ₗ[ℂ] ℂ where
  toFun f := ∫ k in U, f.val k⁻¹ ∂μ₀
  map_add' f h := integral_add (harmonic_section_integrable w α f)
    (harmonic_section_integrable w α h)
  map_smul' c f := integral_smul c (fun k : G => f.val k⁻¹)

theorem harmonic_mean_left (f : V) (a : G) (ha : a ∈ U) :
    harmonicSectionMean w α (R a f) = harmonicSectionMean w α f := by
  change (∫ k in U, f.val (k⁻¹*a) ∂μ₀) = ∫ k in U, f.val k⁻¹ ∂μ₀
  have hm := (integralPGL_open w).measurableSet
  rw [← integral_indicator hm, ← integral_indicator hm,
      ← integral_mul_left_eq_self (Set.indicator (U : Set G) (fun k : G => f.val (k⁻¹*a))) a]
  apply integral_congr_ae
  filter_upwards with k
  have hk : a*k ∈ U ↔ k ∈ U := (integralPGL K).mul_mem_cancel_left ha
  simp only [Set.indicator,hk,mul_inv_rev,inv_mul_cancel_right]

theorem harmonic_mean_initial : harmonicSectionMean w α u = ttPrincipal w α 1 := by
  change (∫ k in U, ttPrincipal w α k⁻¹ ∂μ₀) = _
  rw [setIntegral_congr_fun (integralPGL_open w).measurableSet
    (g:=fun _ => ttPrincipal w α 1) (by
      intro k hk
      simpa using tt_principal_right w α 1 k⁻¹ ((integralPGL K).inv_mem hk)),
    setIntegral_const,Measure.real,localPGLHaar_unit,ENNReal.toReal_one,one_smul]

local notation "c₀" => ((Real.sqrt q:ℂ) * ((2*(Complex.re (α:ℂ)):ℝ):ℂ))

theorem harmonic_mean_comparison (ha : ‖(α:ℂ)‖ = 1)
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (ρ : G → X ≃ₗᵢ[ℂ] X) (rep : ∀ a b x, ρ (a*b) x = ρ a (ρ b x))
    (v : X) (fix : ∀ k ∈ U, ρ k v = v)
    (eigen : (∫ y in sphericalSet w 1, ρ (pglAtHomeo w y) v ∂sphericalHaar w) = c₀ • v) :
    ∀ g : G, ⟪v,ρ g v⟫_ℂ =
      ((‖v‖:ℂ)^2 / ttPrincipal w α 1) * harmonicSectionMean w α (R g u) := by
  haveI : Finite κ := Nat.finite_of_card_ne_zero (by
    rw [completion_card]
    exact (zero_lt_one.trans (one_lt_absNorm w.maximalIdeal)).ne')
  letI := Fintype.ofFinite κ
  choose lift hl using (show Function.Surjective π₀ from Ideal.Quotient.mk_surjective)
  obtain ⟨a,ha'⟩ := completion_generator w.maximalIdeal
  let p := Units.mk0 (a:K) ((Valuation.ne_zero_iff _).mp (ha'.trans_ne WithZero.coe_ne_zero))
  have hp : p ∈ ttLayer v₀ 1 := ha'
  obtain ⟨l,r,e,s⟩ := harmonic_cartan_step w ρ rep v fix c₀ eigen p hp lift hl
  let b := ttPrincipalVector w α
  let t := fun y : κ => N (lift y : K) * D p
  have hv : R (D p⁻¹) b + (∑ y : κ, R (t y) b) = c₀ • b := by
    apply Subtype.ext
    funext g
    let ev : V →ₗ[ℂ] ℂ := (LinearMap.proj g).comp (V).subtype
    change ev (R (D p⁻¹) b + (∑ y : κ, R (t y) b)) = ev (c₀ • b)
    rw [map_add,map_sum,map_smul,smul_eq_mul]
    have h := tt_principal_eigen w α ha g
    rw [tt_principal_sum w p hp lift hl _ (by
      intro x k hk
      rw [← mul_assoc,tt_principal_right w α _ k hk])] at h
    exact h
  let m := ((‖v‖:ℂ)^2 / ttPrincipal w α 1) • harmonicSectionMean w α
  let B := fun g : G => m (R g b)
  have left (g k : G) (hk : k ∈ U) : B (k*g) = B g := by
    simp only [B,m,← tt_principal_rep,LinearMap.smul_apply,harmonic_mean_left w α _ k hk]
  have right (g k : G) (hk : k ∈ U) : B (g*k) = B g := by
    have hf : R k b = b := Subtype.ext (funext fun z => tt_principal_right w α z k hk)
    simp only [B,← tt_principal_rep,hf]
  have one : B 1 = (‖v‖:ℂ)^2 := by
    have ho : R 1 b = b := Subtype.ext (funext fun z => congrArg b.val (mul_one z))
    have hq : 0 < q := by exact_mod_cast zero_lt_one.trans (one_lt_absNorm w.maximalIdeal)
    have hn : ttPrincipal w α 1 ≠ 0 :=
      zpow_ne_zero _ (div_ne_zero α.ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'))
    unfold B m
    rw [ho,LinearMap.smul_apply,harmonic_mean_initial,smul_eq_mul,div_mul_cancel₀ _ hn]
  have step (g : G) : B (g * D p⁻¹) + ∑ y : κ, B (g * t y) = c₀ * B g := by
    simpa only [B,map_add,map_sum,map_smul,smul_eq_mul,tt_principal_rep] using
      congrArg (fun z => m (R g z)) hv
  let f := fun g => ⟪v,ρ g v⟫_ℂ - B g
  intro g
  apply sub_eq_zero.mp
  refine harmonic_cartan_unique w p hp lift f (fun a k h => congrArg₂ (· - ·) (l a k h) (left a k h))
    (fun a k h => congrArg₂ (· - ·) (r a k h) (right a k h)) ?_ c₀ ?_ g
  · simp only [f,e,one,sub_self]
  intro z
  change (⟪v,ρ (z * D p⁻¹) v⟫_ℂ - B (z * D p⁻¹)) +
    ∑ y : κ, (⟪v,ρ (z * t y) v⟫_ℂ - B (z * t y)) = c₀ * (⟪v,ρ z v⟫_ℂ - B z)
  rw [sum_sub_distrib,mul_sub,← step z,← s z]
  unfold t
  ring

theorem harmonic_principal_occurs
    (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (j : L.D.Ω) (x : L.D.X j) (hx : x ≠ 0) (ha : ‖(α:ℂ)‖ = 1)
    (irr : ∀ M : Submodule ℂ V, M ≠ ⊥ →
      (∀ g : G, ∀ f ∈ M, R g f ∈ M) → M = ⊤)
    (fix : ∀ k ∈ U, L.D.ρ j (originalEquiv w L k) x = x)
    (eigen : (∫ y in sphericalSet w 1, L.D.ρ j (L.H.e y) x ∂sphericalHaar w) = c₀ • x) :
    ∃ T : V →ₗ[ℂ] L.D.X j, T ≠ 0 ∧
      ∀ (g : G) f, T (R g f) = L.D.ρ j (originalEquiv w L g) (T f) := by
  let S : G → L.D.X j ≃ₗᵢ[ℂ] L.D.X j := fun g =>
    { toLinearEquiv := (L.D.ρ j (originalEquiv w L g)).toLinearEquiv
      norm_map' := L.D.norm j (originalEquiv w L g) }
  have rep (g h : G) (z : L.D.X j) : S (g*h) z = S g (S h z) := by
    change L.D.ρ j (originalEquiv w L (g*h)) z = _
    rw [map_mul,L.D.rep]
    rfl
  have ev (y : ProjectiveAt w) : S (pglAtHomeo w y) x = L.D.ρ j (L.H.e y) x := by
    change L.D.ρ j (L.H.e ((pglAtHomeo w).symm (pglAtHomeo w y))) x = _
    rw [Homeomorph.symm_apply_apply]
  have coef := harmonic_mean_comparison w α ha S rep x fix (by simp_rw [ev]; exact eigen)
  have cyc := harmonic_principal_cyclic w α irr
  obtain ⟨T,hn,h⟩ := harmonic_principal_gram w L α j x hx
    (((‖x‖:ℂ)^2 / ttPrincipal w α 1) • harmonicSectionMean w α) coef cyc
  exact ⟨T,hn,harmonic_principal_inter w L α j T cyc h⟩

end QuadraticTwists.Hilbert.Hecke
