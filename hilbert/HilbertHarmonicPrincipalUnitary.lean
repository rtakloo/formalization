import HilbertTraceUnimodular
import HilbertHarmonicPrincipalMetric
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
local notation "χ" => Set.indicator (U : Set G) (fun _ => (1:ℂ))

/- §23, lines 5317–5326. Matched changes of variables in the two
orientations of the degree-one cells. -/
theorem harmonic_cell_exchange (d b : G) (F₀ : G → ℂ) (r : ℂ)
    (cov : ∀ t, F₀ (t*b⁻¹) = r * F₀ t) :
    (∫ k in U, χ (d⁻¹*k*b) * F₀ (d⁻¹*k) ∂μ₀) =
    r * ∫ k in U, χ (d*k*b⁻¹) * F₀ k ∂μ₀ := by
  letI : (μ₀).IsMulRightInvariant := reversing_unimodular μ₀ local_involutions
  have hm := (integralPGL_open w).measurableSet
  let A := Set.indicator (U : Set G) (fun k => χ (d⁻¹*k*b) * F₀ (d⁻¹*k))
  rw [← integral_indicator hm,← integral_indicator hm,← integral_const_mul]
  change (∫ k, A k ∂μ₀) = _
  rw [← integral_mul_left_eq_self A d, ← integral_mul_right_eq_self (fun k => A (d*k)) b⁻¹]
  apply integral_congr_ae
  filter_upwards with k
  simp only [A,Set.indicator,unitAt,SetLike.mem_coe,inv_mul_cancel_left,inv_mul_cancel_right,cov]
  simp only [← mul_assoc d k,Set.indicator,unitAt,SetLike.mem_coe]
  split_ifs <;> simp [mul_comm]

theorem harmonic_cell_integrable (d b : G) (F₀ : G → ℂ) (hc : Continuous F₀) :
    IntegrableOn (fun k => χ (d*k*b) * F₀ k) U μ₀ := by
  have hm : MeasurableSet {k : G | d*k*b ∈ U} :=
    (continuous_const.mul continuous_id |>.mul continuous_const).measurable
      (integralPGL_open w).measurableSet
  have e : (fun k => χ (d*k*b) * F₀ k) =
      Set.indicator {k : G | d*k*b ∈ U} F₀ := by
    funext k
    by_cases h : d*k*b ∈ integralPGL K <;> simp [Set.indicator,unitAt,h]
  rw [e]
  exact (hc.continuousOn.integrableOn_compact (integralPGL_compact w)).indicator hm

theorem harmonic_cell_partition [Fintype κ] (p : Kˣ) (hp : p ∈ ttLayer v₀ 1)
    (lift : κ → O) (hl : ∀ y, π₀ (lift y) = y)
    (d : G) (hd : d = D p ∨ d = D p⁻¹) (k : G) (hk : k ∈ U) :
    let b := fun y : κ => N (lift y : K)*D p
    ∑ y : κ, (χ (d*k*b y) + (q:ℂ)⁻¹ * χ (d*k*(b y)⁻¹)) = 1 := by
  intro b
  let C := (pglAtHomeo w).symm ⁻¹' sphericalSet w 1
  have shell (g : G) (h : g ∈ C) (z : G) (hz : z ∈ U) : z*g ∈ C := by
    have he := pglShell_invariant w 1 z hz 1 (Subgroup.one_mem _) g
    rw [mul_one] at he
    have hn : (shellWeight w 1:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (shell_positive w 1).ne'
    have e (a : G) : a ∈ C ↔ pglShell w 1 a ≠ 0 := by
      change (pglAtHomeo w).symm a ∈ sphericalSet w 1 ↔ _
      simp only [pglShell,Function.comp_apply,sphericalTest]
      by_cases h : (pglAtHomeo w).symm a ∈ sphericalSet w 1 <;> simp [h,hn]
    rw [e,he,← e]
    exact h
  have inv (y : Kˣ) : (D y)⁻¹ = D y⁻¹ := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [tt_spherical_mul w,inv_mul_cancel]
    simp only [mixed_mellin_one,map_one]
  have mem : D p⁻¹ ∈ C := by
    by_contra h
    have e := tt_spherical_cosets w p hp lift hl (D p⁻¹)
    rw [Set.indicator_of_not_mem h,inv_mul_cancel,Set.indicator_of_mem (integralPGL K).one_mem] at e
    have hpos (z : G) : 0 ≤ (χ z).re := by simp only [Set.indicator]; split <;> simp
    have t := congrArg Complex.re e
    simp only [Complex.zero_re,Complex.add_re,Complex.one_re,Complex.re_sum] at t
    linarith [sum_nonneg (s:=Finset.univ) (fun y _ => hpos ((b y)⁻¹*D p⁻¹))]
  have mem' : D p ∈ C := by
    have e (g k : G) (h : k ∈ U) : pglShell w 1 (k*g) = pglShell w 1 g := by
      simpa using pglShell_invariant w 1 k h 1 (Subgroup.one_mem _) g
    have t (g k : G) (h : k ∈ U) : pglShell w 1 (g*k) = pglShell w 1 g := by
      simpa using pglShell_invariant w 1 1 (Subgroup.one_mem _) k h g
    have he := harmonic_cartan_even w (pglShell w 1) e t p
    by_contra nh
    simp only [C,Set.mem_preimage] at mem nh
    simp [pglShell,sphericalTest,mem,nh,(shell_positive w 1).ne'] at he
  have hc : (d*k)⁻¹ ∈ C := by
    rw [mul_inv_rev]
    apply shell _ _ _ ((integralPGL K).inv_mem hk)
    rcases hd with rfl|rfl
    · rw [inv]; exact mem
    rw [inv,inv_inv]; exact mem'
  have eq := tt_spherical_cosets w p hp lift hl ((d*k)⁻¹)
  rw [Set.indicator_of_mem hc] at eq
  have flip (x : G) : χ (x⁻¹*(d*k)⁻¹) = χ (d*k*x) := by
    rw [← mul_inv_rev]
    simp only [Set.indicator,unitAt,SetLike.mem_coe,Subgroup.inv_mem_iff]
  simp_rw [flip] at eq
  have hval (y : κ) : χ (d*k*(b y)⁻¹) = χ (d*k*D p⁻¹) := by
    have hu := tt_spherical_unip w (lift y : K) ((completion_le w.maximalIdeal _).mpr (lift y).property)
    unfold b
    rw [mul_inv_rev,inv,← mul_assoc]
    simp only [Set.indicator,unitAt,SetLike.mem_coe,(integralPGL K).mul_mem_cancel_right ((integralPGL K).inv_mem hu)]
  have hcard : Fintype.card κ = Ideal.absNorm w.maximalIdeal.asIdeal :=
    Nat.card_eq_fintype_card.symm.trans (completion_card w.maximalIdeal)
  have hq : 0 < q := by exact_mod_cast zero_lt_one.trans (one_lt_absNorm w.maximalIdeal)
  simp_rw [hval]
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,hcard,← Complex.ofReal_natCast,
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hq.ne'),add_comm]
  exact eq.symm

theorem harmonic_partition_integral [Fintype κ] (p : Kˣ) (hp : p ∈ ttLayer v₀ 1)
    (lift : κ → O) (hl : ∀ y, π₀ (lift y) = y)
    (d : G) (hd : d = D p ∨ d = D p⁻¹) (A : G → ℂ) (hA : Continuous A) :
    let b := fun y : κ => N (lift y : K)*D p
    (∫ k in U, A k ∂μ₀) = ∑ y : κ, ((∫ k in U, χ (d*k*b y) * A k ∂μ₀) +
       (q:ℂ)⁻¹ * ∫ k in U, χ (d*k*(b y)⁻¹) * A k ∂μ₀) := by
  intro b
  let a := fun y k => χ (d*k*b y) * A k
  let c := fun y k => χ (d*k*(b y)⁻¹) * A k
  have ha (y : κ) : IntegrableOn (a y) U μ₀ := harmonic_cell_integrable w d _ _ hA
  have hc (y : κ) : IntegrableOn (c y) U μ₀ := harmonic_cell_integrable w d _ _ hA
  have hi (y : κ) : IntegrableOn (fun k => a y k + (q:ℂ)⁻¹ * c y k) U μ₀ :=
    (ha y).add ((hc y).const_mul _)
  calc
    _ = ∫ k in U, ∑ y : κ, (a y k + (q:ℂ)⁻¹ * c y k) ∂μ₀ := by
      apply setIntegral_congr_fun (integralPGL_open w).measurableSet
      intro k hk
      have e := harmonic_cell_partition w p hp lift hl d hd k hk
      simpa only [a,b,c,sum_mul,add_mul,mul_assoc,one_mul] using
        (congrArg (fun z => z * A k) e).symm
    _ = _ := by
      rw [integral_finset_sum _ (fun y _ => hi y)]
      apply sum_congr rfl
      intro y _
      rw [integral_add (ha y) ((hc y).const_mul _),integral_const_mul]

theorem harmonic_balanced_integral (p : Kˣ) (hp : p ∈ ttLayer v₀ 1) (A : G → ℂ)
    (hA : Continuous A) (cov : ∀ (a : O) (k : G),
      A (k*(N (a:K)*D p)⁻¹) = (q:ℂ)⁻¹ * A k) :
    (∫ k in U, A ((D p)⁻¹*k) ∂μ₀) = ∫ k in U, A k ∂μ₀ := by
  haveI : Finite κ := Nat.finite_of_card_ne_zero (by
    rw [completion_card]
    exact (zero_lt_one.trans (one_lt_absNorm w.maximalIdeal)).ne')
  letI := Fintype.ofFinite κ
  choose lift hl using (show Function.Surjective π₀ from Ideal.Quotient.mk_surjective)
  have inv : (D p)⁻¹ = D p⁻¹ := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [tt_spherical_mul w,inv_mul_cancel]
    simp only [mixed_mellin_one,map_one]
  have hq : 0 < q := by exact_mod_cast zero_lt_one.trans (one_lt_absNorm w.maximalIdeal)
  have hn := Complex.ofReal_ne_zero.mpr hq.ne'
  rw [harmonic_partition_integral w p hp lift hl _ (Or.inr inv) (fun k => A ((D p)⁻¹*k))
      (hA.comp (continuous_const.mul continuous_id)),
      harmonic_partition_integral w p hp lift hl (D p) (Or.inl rfl) _ hA]
  apply sum_congr rfl
  intro y _
  let b := N (lift y:K)*D p
  have rev (k : G) : A (k*(b⁻¹)⁻¹) = (q:ℂ) * A k := by
    have e : A (k*b*b⁻¹) = (q:ℂ)⁻¹ * A (k*b) := cov (lift y) _
    rw [mul_inv_cancel_right] at e
    rw [inv_inv,e,mul_inv_cancel_left₀ hn]
  rw [harmonic_cell_exchange w (D p) b A _ (cov (lift y)),
      harmonic_cell_exchange w (D p) b⁻¹ A _ rev,inv_inv,inv_mul_cancel_left₀ hn,add_comm]

theorem harmonic_principal_unitary (ha : ‖(α:ℂ)‖ = 1) (g : G) (f h : V) :
    harmonicSectionPair w α (R g f) (R g h) = harmonicSectionPair w α f h := by
  obtain ⟨a,ha'⟩ := completion_generator w.maximalIdeal
  let p := Units.mk0 (a:K) ((Valuation.ne_zero_iff _).mp (ha'.trans_ne WithZero.coe_ne_zero))
  have hp : p ∈ ttLayer v₀ 1 := ha'
  refine harmonic_section_cartan w α p hp ?_ g f h
  intro x y
  let A := fun k : G => ⟪x.val k⁻¹,y.val k⁻¹⟫_ℂ
  have hc : Continuous A := (harmonic_section_continuous w α x).inner
    (harmonic_section_continuous w α y)
  have cov (t : O) (k : G) : A (k*(N (t:K)*D p)⁻¹) = (q:ℂ)⁻¹ * A k := by
    let z := (α:ℂ) / (Real.sqrt q:ℂ)
    have hq : 0 < q := by exact_mod_cast zero_lt_one.trans (one_lt_absNorm w.maximalIdeal)
    have hn : (‖z‖:ℂ)^2 = (q:ℂ)⁻¹ := by
      unfold z
      rw [norm_div,ha,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
        one_div,Complex.ofReal_inv,inv_pow,← Complex.ofReal_pow,Real.sq_sqrt hq.le]
    unfold A
    rw [mul_inv_rev,inv_inv,x.property.2 _ _ 1 hp,y.property.2 _ _ 1 hp,zpow_one]
    change ⟪z • x.val k⁻¹,z • y.val k⁻¹⟫_ℂ = _
    rw [inner_smul_left,inner_smul_right,← mul_assoc,← hn]
    have eq := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) z
    rw [RCLike.inner_apply,mul_comm] at eq
    rw [eq]
    rfl
  have e := harmonic_balanced_integral w p hp A hc cov
  simp only [A,mul_inv_rev,inv_inv] at e
  exact e

end QuadraticTwists.Hilbert.Hecke
