import HilbertTTGoodRealization
import HilbertShellInvariant

/-! §24, lines 5439–5440. The actual degree-one spherical operator
on an unramified principal series slice outside the finite packet.
Compute the normalized induced section on the projective quotient,
then move the finite sum across an algebraic orbit map. -/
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
local notation "C" => (Homeomorph.symm (pglAtHomeo w) ⁻¹' sphericalSet w 1)
local notation "μ₀" => localPGLHaar w

theorem tt_principal_unit (x : K) (y : Kˣ) (h : N x * D y ∈ U) : v₀ y.val = 1 := by
  obtain ⟨m,hm,he⟩ := h
  have eh : localClass (axisUnit x * mellinUnit y) = localClass m :=
    (map_mul localClass _ _).trans he.symm
  obtain ⟨a,ha⟩ := (local_class_iff _ _).mp eh
  have em : m.val = (!![a.val*y.val,a.val*x;0,a.val] : LocalMat K) := by
    rw [← ha,Units.val_mul]
    change a.val • ((!![1,x;0,1] : LocalMat K) * !![y.val,0;0,1]) = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  have h₁ := hm.1 0 0
  have h₂ := hm.1 1 1
  have hd := hm.2
  rw [em] at h₁ h₂ hd
  change ‖a.val*y.val‖ ≤ 1 at h₁
  change ‖a.val‖ ≤ 1 at h₂
  simp [Matrix.det_fin_two,-norm_mul] at hd
  rw [norm_mul] at hd
  have e₁ : ‖a.val*y.val‖ = 1 := le_antisymm h₁ (hd.symm.le.trans (mul_le_of_le_one_right (norm_nonneg _) h₂))
  rw [e₁,one_mul] at hd
  rw [norm_mul,hd,one_mul] at e₁
  simpa [ttVal] using (tt_norm_val w y.val 0).mp (by simpa using e₁)

theorem tt_principal_mul (x t : K) (y z : Kˣ) :
    N x * D y * (N t * D z) = N (x+y.val*t) * D (y*z) := by
  rw [mul_assoc,← mul_assoc (D y),← tt_fourier_local,mul_assoc,tt_spherical_mul,
    ← mul_assoc,← map_mul localClass,← axisUnit_add]

def ttPrincipalCell (g : G) (n : ℤ) : Prop :=
  ∃ k ∈ U, ∃ t : K, ∃ y : Kˣ, g*k = N t * D y ∧ v₀ y.val = ttVal n

theorem tt_principal_cell (g : G) : ∃ n, ttPrincipalCell w g n := by
  obtain ⟨k,hk,t,y,h⟩ := tt_spherical_reduce w g
  obtain ⟨n,hn⟩ := tt_layer_cover v₀ y
  exact ⟨n,k,hk,t,y,h,hn⟩

theorem tt_principal_unique (g : G) (m n : ℤ)
    (hm : ttPrincipalCell w g m) (hn : ttPrincipalCell w g n) : m = n := by
  obtain ⟨k,hk,t,y,h,hy⟩ := hm
  obtain ⟨l,hl,s,z,h',hz⟩ := hn
  let b := (s-t)/y.val
  have he : k⁻¹*l = N b * D (y⁻¹*z) := by
    apply mul_left_cancel (a:=g*k)
    rw [mul_assoc,mul_inv_cancel_left,h',h,tt_principal_mul,mul_inv_cancel_left,
      show y.val*b = s-t from mul_div_cancel₀ _ y.ne_zero,add_sub_cancel]
  have hh := tt_principal_unit w b (y⁻¹*z) (he ▸ (integralPGL K).mul_mem ((integralPGL K).inv_mem hk) hl)
  rw [Units.val_mul,Units.val_inv_eq_inv_val,map_mul,map_inv₀,hy,hz] at hh
  exact (ttVal_eq m n).mp ((inv_mul_eq_one₀ (show ttVal m ≠ 0 from WithZero.coe_ne_zero)).mp hh)

def ttPrincipal (α : ℂˣ) (g : G) : ℂ :=
  ((α:ℂ) / (Real.sqrt q:ℂ)) ^ (tt_principal_cell w g).choose

theorem tt_principal_cell_value (α : ℂˣ) (g : G) (n : ℤ) (h : ttPrincipalCell w g n) :
    ttPrincipal w α g = ((α:ℂ) / (Real.sqrt q:ℂ)) ^ n := by
  rw [ttPrincipal,tt_principal_unique w g _ n (tt_principal_cell w g).choose_spec h]

theorem tt_principal_right (α : ℂˣ) (g k : G) (hk : k ∈ U) :
    ttPrincipal w α (g*k) = ttPrincipal w α g := by
  obtain ⟨n,h⟩ := tt_principal_cell w g
  rw [tt_principal_cell_value w α g n h]
  obtain ⟨l,hl,t,y,he,hy⟩ := h
  exact tt_principal_cell_value w α _ _ ⟨k⁻¹*l,(integralPGL K).mul_mem ((integralPGL K).inv_mem hk) hl,t,y,
    by rw [mul_assoc,mul_inv_cancel_left,he],hy⟩

theorem tt_principal_left (α : ℂˣ) (t : K) (y : Kˣ) (n : ℤ) (hy : v₀ y.val = ttVal n)
    (g : G) : ttPrincipal w α (N t * D y * g) =
      ((α:ℂ) / (Real.sqrt q:ℂ)) ^ n * ttPrincipal w α g := by
  obtain ⟨m,h⟩ := tt_principal_cell w g
  have hq : 0 < q := by exact_mod_cast (zero_lt_one.trans (one_lt_absNorm w.maximalIdeal))
  have hne : (α:ℂ) / (Real.sqrt q:ℂ) ≠ 0 :=
    div_ne_zero α.ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne')
  rw [tt_principal_cell_value w α g m h,← zpow_add₀ hne]
  obtain ⟨k,hk,b,z,he,hz⟩ := h
  exact tt_principal_cell_value w α _ _ ⟨k,hk,t+y.val*b,y*z,by rw [mul_assoc,he,tt_principal_mul],
    by rw [Units.val_mul,map_mul,hy,hz,ttVal_mul]⟩


local notation "O" => w.maximalIdeal.adicCompletionIntegers F
local notation "κ" => (O ⧸ maximalIdeal O)
local notation "π₀" => Ideal.Quotient.mk (maximalIdeal O)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/- No eigenvalue input and no continuity of the map to be applied
to the resulting sum are needed. -/
theorem tt_principal_coset (f : G → X) (fix : ∀ g k, k ∈ U → f (g*k) = f g) (t : G) :
    let b := fun g : G => Set.indicator (U : Set G) (fun _ => (1:ℂ)) (t⁻¹*g) • f g
    Integrable b μ₀ ∧ (∫ g, b g ∂μ₀) = f t := by
  intro b
  let c := fun _ : G => f t
  have hm : MeasurableSet (U : Set G) := (integralPGL_open w).measurableSet
  have hi : Integrable (Set.indicator (U : Set G) c) μ₀ :=
    (integrable_indicator_iff hm).mpr (integrableOn_const.mpr
      (Or.inr ((localPGLHaar_unit w).trans_lt ENNReal.one_lt_top)))
  have eq : b = (Set.indicator (U : Set G) c) ∘ (fun g => t⁻¹*g) := by
    funext g
    by_cases h : t⁻¹*g ∈ U
    · have h' := fix t _ h
      rw [mul_inv_cancel_left] at h'
      simp only [b,Function.comp_apply,Set.indicator_of_mem h,one_smul,h',c]
    simp only [b,Function.comp_apply,Set.indicator_of_not_mem h,zero_smul]
  rw [eq]
  refine ⟨((measurePreserving_mul_left μ₀ t⁻¹).integrable_comp hi.aestronglyMeasurable).mpr hi,?_⟩
  simp only [Function.comp_apply]
  rw [integral_mul_left_eq_self,integral_indicator hm,setIntegral_const,Measure.real,
    localPGLHaar_unit,ENNReal.toReal_one,one_smul]

theorem tt_principal_sum [Fintype κ] (p : Kˣ) (hp : p ∈ ttLayer v₀ 1)
    (lift : κ → O) (hl : ∀ y, π₀ (lift y) = y)
    (f : G → X) (fix : ∀ g k, k ∈ U → f (g*k) = f g) :
    (∫ g in C, f g ∂μ₀) =
      f (D p⁻¹) + ∑ y : κ, f (N (lift y : K)*D p) := by
  have hm : MeasurableSet C := (pglAtHomeo w).symm.continuous.measurable
    (spherical_set_open w 1).measurableSet
  let b := fun t g : G => Set.indicator (U : Set G) (fun _ => (1:ℂ)) (t⁻¹*g) • f g
  let s := fun y : κ => N (lift y : K)*D p
  have eq : Set.indicator C f = fun g => b (D p⁻¹) g + ∑ y : κ, b (s y) g := by
    funext g
    have hc : Set.indicator C f g = Set.indicator C (fun _ => (1:ℂ)) g • f g := by
      by_cases h : g ∈ C <;> simp [h]
    rw [hc,tt_spherical_cosets w p hp lift hl,add_smul,sum_smul]
  have hi (t : G) : Integrable (b t) μ₀ := (tt_principal_coset w f fix t).1
  have hv (t : G) : (∫ g, b t g ∂μ₀) = f t := (tt_principal_coset w f fix t).2
  rw [← integral_indicator hm,eq,integral_add (hi _)
    (integrable_finset_sum _ (fun y _ => hi (s y))),integral_finset_sum _ (fun y _ => hi (s y)),hv]
  exact congrArg (_ + ·) (sum_congr rfl fun y _ => hv (s y))

omit [CompleteSpace X] in
theorem tt_principal_integral_right (f : G → X) (k : G) (hk : k ∈ U) :
    (∫ g in C, f (k*g) ∂μ₀) = ∫ g in C, f g ∂μ₀ := by
  have hm : MeasurableSet C := (pglAtHomeo w).symm.continuous.measurable
    (spherical_set_open w 1).measurableSet
  have hc (g : G) : k*g ∈ C ↔ g ∈ C := by
    have he := pglShell_invariant w 1 k hk 1 (Subgroup.one_mem _) g
    rw [mul_one] at he
    have hn : (shellWeight w 1:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (shell_positive w 1).ne'
    have e (a : G) : a ∈ C ↔ pglShell w 1 a ≠ 0 := by
      change (pglAtHomeo w).symm a ∈ sphericalSet w 1 ↔ _
      simp only [pglShell,Function.comp_apply,sphericalTest]
      by_cases h : (pglAtHomeo w).symm a ∈ sphericalSet w 1 <;> simp [h,hn]
    rw [e,e,he]
  rw [← integral_indicator hm,← integral_indicator hm,
    ← integral_mul_left_eq_self (Set.indicator C f) k]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Set.indicator,hc]

theorem tt_principal_eigen (α : ℂˣ) (ha : ‖(α:ℂ)‖ = 1) (g : G) :
    (∫ x in C, ttPrincipal w α (g*x) ∂μ₀) =
      ((Real.sqrt q:ℂ) * ((2*(α:ℂ).re:ℝ):ℂ)) * ttPrincipal w α g := by
  have hq : 1 < Ideal.absNorm w.maximalIdeal.asIdeal := one_lt_absNorm w.maximalIdeal
  haveI : Finite κ := Nat.finite_of_card_ne_zero (by
    rw [completion_card]
    exact (zero_lt_one.trans hq).ne')
  letI := Fintype.ofFinite κ
  have hk : Fintype.card κ = Ideal.absNorm w.maximalIdeal.asIdeal :=
    Nat.card_eq_fintype_card.symm.trans (completion_card w.maximalIdeal)
  choose lift hl using (show Function.Surjective π₀ from Ideal.Quotient.mk_surjective)
  obtain ⟨c,hc⟩ := completion_generator w.maximalIdeal
  have hne : (c:K) ≠ 0 := (Valuation.ne_zero_iff _).mp (hc.trans_ne WithZero.coe_ne_zero)
  let p := Units.mk0 (c:K) hne
  have hp : p ∈ ttLayer v₀ 1 := hc
  let a := ((α:ℂ) / (Real.sqrt q:ℂ))
  have val (t : K) (y : Kˣ) (j : ℤ) (hy : v₀ y.val = ttVal j) :
      ttPrincipal w α (N t * D y) = a^j :=
    tt_principal_cell_value w α _ j ⟨1,(integralPGL K).one_mem,t,y,mul_one _,hy⟩
  have h0 : ttPrincipal w α (D p⁻¹) = a⁻¹ := by
    have hv := tt_spherical_power w p hp (-1)
    rw [zpow_neg_one] at hv
    simpa [show (axisUnit (0:K)) = 1 by
      apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [axisUnit,Matrix.one_apply]]
      using val 0 p⁻¹ (-1) hv
  have h2 (y : κ) : ttPrincipal w α (N (lift y : K) * D p) = a := by
    simpa using val (lift y : K) p 1 hp
  have mass : (∫ x in C, ttPrincipal w α x ∂μ₀) =
      (Real.sqrt q:ℂ) * ((2*(α:ℂ).re:ℝ):ℂ) := by
    rw [tt_principal_sum w p hp lift hl _ (tt_principal_right w α),h0]
    simp_rw [h2]
    rw [sum_const,card_univ,hk,nsmul_eq_mul,← ww_unitary_trace α ha]
    have hq' : 0 < q := by exact_mod_cast (zero_lt_one.trans hq)
    have hq2 : (Real.sqrt q:ℂ)^2 = (Ideal.absNorm w.maximalIdeal.asIdeal:ℂ) := by
      rw [← Complex.ofReal_pow,Real.sq_sqrt hq'.le,Complex.ofReal_natCast]
    rw [← hq2]
    have hs : (Real.sqrt q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq').ne'
    have hα := α.ne_zero
    unfold a
    field_simp
    ring
  obtain ⟨k,hk',t,y,he⟩ := tt_spherical_reduce w g
  obtain ⟨n,hn⟩ := tt_layer_cover v₀ y
  rw [← tt_principal_integral_right w (fun x => ttPrincipal w α (g*x)) k hk',
    ← tt_principal_right w α g k hk',he,val t y n hn]
  simp_rw [← mul_assoc g k,he,tt_principal_left w α t y n hn]
  rw [integral_const_mul,mass,mul_comm]


open Filter Topology

/-- Smooth normalized induction, with the central character trivial. -/
def ttPrincipalSpace (α : ℂˣ) : Submodule ℂ (G → ℂ) where
  carrier := {f | (∀ᶠ k in 𝓝 (1:G), ∀ g, f (g*k) = f g) ∧
    ∀ t : K, ∀ y : Kˣ, ∀ n : ℤ, v₀ y.val = ttVal n → ∀ g,
      f (N t * D y * g) = ((α:ℂ)/(Real.sqrt q:ℂ))^n * f g}
  zero_mem' := ⟨Eventually.of_forall (by simp),by simp⟩
  add_mem' := by
    intro f g hf hg
    constructor
    · filter_upwards [hf.1,hg.1] with k hk hl
      intro x
      simp only [Pi.add_apply,hk,hl]
    intro t y n hy x
    simp only [Pi.add_apply,hf.2 t y n hy,hg.2 t y n hy,mul_add]
  smul_mem' := by
    intro c f hf
    constructor
    · filter_upwards [hf.1] with k hk
      intro x
      simp only [Pi.smul_apply,hk]
    intro t y n hy x
    simp only [Pi.smul_apply,smul_eq_mul,hf.2 t y n hy,mul_left_comm c]

variable (α : ℂˣ)
local notation "V" => ttPrincipalSpace w α

def ttPrincipalAction (a : G) : Module.End ℂ V where
  toFun := fun f => ⟨fun g => f.val (g*a),by
    constructor
    · have ht : Tendsto (fun k => a⁻¹*k*a) (𝓝 1) (𝓝 1) := by
        simpa using ((continuous_const.mul continuous_id).mul continuous_const :
          Continuous (fun k => a⁻¹*k*a)).tendsto 1
      filter_upwards [ht.eventually f.property.1] with k hk
      intro x
      simpa only [← mul_assoc,mul_inv_cancel_right] using hk (x*a)
    intro t y n hy g
    dsimp only
    rw [mul_assoc _ g a,f.property.2 t y n hy]⟩
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

local notation "R" => ttPrincipalAction w α

theorem tt_principal_rep (a b : G) (f : V) : R a (R b f) = R (a*b) f := by
  apply Subtype.ext
  funext g
  exact congrArg f.val (mul_assoc g a b)

def ttPrincipalVector : V := ⟨ttPrincipal w α,by
  refine ⟨?_,tt_principal_left w α⟩
  filter_upwards [(integralPGL_open w).mem_nhds (integralPGL K).one_mem] with k hk
  exact fun g => tt_principal_right w α g k hk⟩

theorem tt_principal_line (f : V) (fix : ∀ k ∈ U, R k f = f) :
    f = f.val 1 • ttPrincipalVector w α := by
  apply Subtype.ext
  funext g
  change f.val g = f.val 1 * ttPrincipal w α g
  obtain ⟨n,h⟩ := tt_principal_cell w g
  rw [tt_principal_cell_value w α g n h]
  obtain ⟨k,hk,t,y,he,hy⟩ := h
  have h' : f.val (g*k) = f.val g := congrFun (congrArg Subtype.val (fix k hk)) g
  rw [← h',he,← mul_one (N t * D y),f.property.2 t y n hy,mul_comm]

/- Average a preimage over its finite compact-subgroup orbit. This
works for an arbitrary smooth quotient, even without injectivity. -/
omit [CompleteSpace X] in
theorem tt_principal_image (T : V →ₗ[ℂ] X) (f : V)
    (fix : ∀ k ∈ U, T (R k f) = T f)
    (stable : ∀ g z, T z = 0 → T (R g z) = 0) :
    ∃ c : ℂ, ∀ g, T (R g f) = c • T (R g (ttPrincipalVector w α)) := by
  let H := integralPGL K
  letI : CompactSpace H := isCompact_iff_compactSpace.mp (integralPGL_compact w)
  let b := fun k : H => R k.val f
  have hb : IsLocallyConstant b := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro k
    have ht : Tendsto (fun y : H => k.val⁻¹*y.val) (𝓝 k) (𝓝 1) := by
      simpa using ((continuous_const.mul continuous_subtype_val) :
        Continuous (fun y : H => k.val⁻¹*y.val)).tendsto k
    filter_upwards [ht.eventually f.property.1] with y hy
    apply Subtype.ext
    funext g
    simpa only [← mul_assoc,mul_inv_cancel_right] using hy (g*k.val)
  let S := Set.range b
  letI : Fintype S := hb.range_finite.fintype
  letI : Nonempty S := ⟨⟨b 1,Set.mem_range_self _⟩⟩
  let z := ∑ y : S, y.val
  have hz : ∀ k ∈ U, R k z = z := by
    intro k hk
    have hs (a : H) (y : S) : R a.val y.val ∈ S := by
      obtain ⟨t,ht⟩ := y.property
      rw [← ht]
      exact ⟨a*t,(tt_principal_rep w α _ _ f).symm⟩
    let e : S → S := fun y => ⟨R k y.val,hs ⟨k,hk⟩ y⟩
    have he : Function.Surjective e := by
      intro y
      refine ⟨⟨_,hs (⟨k,hk⟩ : H)⁻¹ y⟩,Subtype.ext ?_⟩
      change R k (R k⁻¹ y.val) = y.val
      rw [tt_principal_rep,mul_inv_cancel]
      exact Subtype.ext (funext fun g => congrArg y.val.val (mul_one g))
    unfold z
    rw [map_sum]
    exact (Equiv.ofBijective e (Finite.surjective_iff_bijective.mp he)).sum_comp
      (fun y : S => y.val)
  have hT : T z = (Fintype.card S : ℂ) • T f := by
    have ht (y : S) : T y.val = T f := by
      obtain ⟨t,hy⟩ := y.property
      rw [← hy]
      exact fix _ t.property
    simp [z,map_sum,ht,Nat.cast_smul_eq_nsmul]
  have hn : (Fintype.card S : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨(Fintype.card S : ℂ)⁻¹ * z.val 1,fun g => ?_⟩
  have h := stable g (z - (Fintype.card S : ℂ) • f) (by rw [map_sub,map_smul,hT,sub_self])
  rw [map_sub,map_smul,map_sub,map_smul,sub_eq_zero,tt_principal_line w α z hz,
    map_smul,map_smul] at h
  rw [mul_smul,h,inv_smul_smul₀ hn]


theorem tt_principal_transfer (ha : ‖(α:ℂ)‖ = 1) (T : V →ₗ[ℂ] X) (f : V)
    (fix : ∀ k ∈ U, T (R k f) = T f)
    (stable : ∀ g z, T z = 0 → T (R g z) = 0) :
    (∫ x in sphericalSet w 1, T (R (pglAtHomeo w x) f) ∂sphericalHaar w) =
      ((Real.sqrt q:ℂ) * ((2*(α:ℂ).re:ℝ):ℂ)) • T f := by
  have hq : 1 < Ideal.absNorm w.maximalIdeal.asIdeal := one_lt_absNorm w.maximalIdeal
  haveI : Finite κ := Nat.finite_of_card_ne_zero (by
    rw [completion_card]
    exact (zero_lt_one.trans hq).ne')
  letI := Fintype.ofFinite κ
  choose lift hl using (show Function.Surjective π₀ from Ideal.Quotient.mk_surjective)
  obtain ⟨a,ha'⟩ := completion_generator w.maximalIdeal
  have hne : (a:K) ≠ 0 := (Valuation.ne_zero_iff _).mp (ha'.trans_ne WithZero.coe_ne_zero)
  let p := Units.mk0 (a:K) hne
  have hp : p ∈ ttLayer v₀ 1 := ha'
  let b := ttPrincipalVector w α
  let s := fun y : κ => N (lift y : K) * D p
  let L := (Real.sqrt q:ℂ) * ((2*(α:ℂ).re:ℝ):ℂ)
  have hv : R (D p⁻¹) b + (∑ y : κ, R (s y) b) = L • b := by
    apply Subtype.ext
    funext g
    let ev : V →ₗ[ℂ] ℂ := (LinearMap.proj g).comp (V).subtype
    change ev (R (D p⁻¹) b + (∑ y : κ, R (s y) b)) = ev (L • b)
    rw [map_add,map_sum,map_smul,smul_eq_mul]
    have h := tt_principal_eigen w α ha g
    rw [tt_principal_sum w p hp lift hl _ (by
      intro x k hk
      rw [← mul_assoc,tt_principal_right w α _ k hk])] at h
    exact h
  obtain ⟨c,hc⟩ := tt_principal_image w α T f fix stable
  have hf (g k : G) (hk : k ∈ U) : T (R (g*k) f) = T (R g f) := by
    have h := stable g (R k f - f) (by rw [map_sub,fix _ hk,sub_self])
    rw [map_sub,map_sub,sub_eq_zero,tt_principal_rep] at h
    exact h
  have h1 : T f = c • T b := by
    have eq (x : V) : R 1 x = x := Subtype.ext (funext fun g => congrArg x.val (mul_one g))
    simpa only [eq] using hc 1
  rw [sphericalHaar,(pglAtHomeo w).symm.measurableEmbedding.setIntegral_map]
  simp only [Homeomorph.apply_symm_apply]
  rw [tt_principal_sum w p hp lift hl _ hf]
  simp_rw [hc]
  rw [← smul_sum,← smul_add,← map_sum,← map_add,hv,map_smul,h1,smul_comm]

section Packet
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
variable [Countable F] [IsTotallyReal F]
local notation "m₀" => finitePGLHaar F
variable (η : InfinitePlace F → Measure RealPGL) [∀ v, (η v).IsHaarMeasure]
local notation "H₀" => Lp ℂ 2 (traceVolume m₀ η)
variable (E : Finset (FinitePlace F))
    (L : ∀ j ∈ E, TracePlace j (mixedTraceChar j) (localExponent (differentIdeal ℤ (𝓞 F)) j))
    (A : WWLevelData E mixedTraceChar L)

set_option maxHeartbeats 3500000 in
theorem tt_principal_tail {ι : Type} {cusp : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))} (p : Finset ι) (B : ℝ)
    (vec : ι → KLFixed η cusp (wwLevelIdeal E A.R))
    (sat : ι → FinitePlace F → ℂˣ)
    (ha : ∀ i ∈ p, ∀ j : FinitePlace F, j ∉ E → ‖(sat i j:ℂ)‖ = 1)
    (model : ∀ i ∈ p, ∀ j : FinitePlace F, j ∉ E → B < (Ideal.absNorm j.maximalIdeal.asIdeal:ℝ) →
      ∃ T : ttPrincipalSpace j (sat i j) →ₗ[ℂ] (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)),
        (∀ g z, T (ttPrincipalAction j (sat i j) g z) =
          traceRight (finitePGLHaar F) η (ttFiniteInsert j g,1) (T z)) ∧ (vec i).val ∈ LinearMap.range T) :
    ∀ i ∈ p, ∀ j : FinitePlace F, j ∉ E → B < (Ideal.absNorm j.maximalIdeal.asIdeal:ℝ) →
      (∫ y in sphericalSet j 1,
        traceRight (finitePGLHaar F) η (ttFiniteInsert j (pglAtHomeo j y),1) (vec i).val ∂sphericalHaar j) =
      ((Real.sqrt (Ideal.absNorm j.maximalIdeal.asIdeal:ℝ):ℂ) *
        ((2*(sat i j:ℂ).re:ℝ):ℂ)) • (vec i).val := by
  intro i hi j hj hB
  obtain ⟨T,ht,z,hz⟩ := model i hi j hj hB
  have hf (k : LocalPGL (fieldAt j)) (hk : k ∈ unitAt j) :
      T (ttPrincipalAction j (sat i j) k z) = T z := by
    rw [ht,hz]
    apply tt_omitted_fixed η E L A (vec i)
    constructor
    · intro a _
      by_cases h : a = j
      · subst a; rwa [tt_finsert_same]
      rw [tt_finsert_other _ _ h]
      exact (integralPGL _).one_mem
    change finiteProjection E (ttFiniteInsert j k) = 1
    funext a
    exact tt_finsert_other j a.val (fun e => hj (e ▸ a.property)) k
  have h := tt_principal_transfer j (sat i j) (ha i hi j hj) T z hf
    (by intro g x hx; rw [ht,hx,map_zero])
  simp_rw [ht,hz] at h
  exact h

end Packet

end QuadraticTwists.Hilbert.Hecke
