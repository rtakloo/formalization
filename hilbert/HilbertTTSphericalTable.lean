import HilbertHarmonicShellRecurrence
import HilbertPacketModel
import HilbertMixedShellProfiles
import HilbertTTWhittakerFourier
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! §24, v1 lines 5439–5440. The spherical Whittaker table from
the unnormalized degree-one Hecke action. Use the unipotent
equivariance only on the smooth model. The oldvector span embeds
in the ambient Hilbert space by triangular evaluation, as in
HilbertOldspace. The unit-shell vector is the conductor-zero
combination from Schmidt §2.4 used in HilbertNewvectorTable. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsLocalRing MeasureTheory Finset Multiplicative
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical QuotientGroup
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000

variable {V X : Type} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X]

theorem tt_old_injective (u : ℕ → V) (k : ℤ → V →ₗ[ℂ] ℂ)
    (a : ℤ → ℂ) (eval : ∀ j n, k n (u j) = a (n-j))
    (neg : ∀ n < 0, a n = 0) (zero : a 0 = 1)
    (f : ℕ →₀ ℂ) (hf : ∀ n, k n (Finsupp.linearCombination ℂ u f) = 0) :
    f = 0 := by
  ext i
  change f i = 0
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have he := hf i
    rw [Finsupp.linearCombination_apply,Finsupp.sum,map_sum] at he
    simp only [map_smul,eval,smul_eq_mul] at he
    by_cases h : i ∈ f.support
    · rw [sum_eq_single_of_mem i h,sub_self,zero,mul_one] at he
      · exact he
      intro j _ hj
      rcases lt_or_gt_of_ne hj with hji|hij
      · rw [ih j hji,zero_mul]
      rw [neg _ (by omega),mul_zero]
    exact Finsupp.not_mem_support_iff.mp h

theorem tt_old_table (ι : V →ₗ[ℂ] X) (inj : Function.Injective ι)
    (u : ℕ → V) (k : ℤ → V →ₗ[ℂ] ℂ)
    (a : ℤ → ℂ) (eval : ∀ j n, k n (u j) = a (n-j))
    (neg : ∀ n < 0, a n = 0) (zero : a 0 = 1)
    (b : ℂ) (Q : ℝ)
    (rec : ∀ n > 0, a n = b * a (n-1) - (Q:ℂ)⁻¹ * a (n-2)) :
    ∃ h : X, ∃ T : NewvectorTable X h 0, T.q = Q ∧ T.b = b ∧ T.a = a ∧
      ∀ j, oldVector T j = ι (u j) := by
  let C := Finsupp.linearCombination ℂ u
  let K : (ℕ →₀ ℂ) →ₗ[ℂ] (ℤ → Unit → ℂ) :=
    LinearMap.pi fun n => LinearMap.pi fun _ => (k n).comp C
  have hi : Function.Injective K := by
    refine (injective_iff_map_eq_zero K).2 (fun f hf => ?_)
    exact tt_old_injective u k a eval neg zero f (fun n => congrFun (congrFun hf n) ())
  have hc : Function.Injective C := by
    intro f g h
    apply hi
    funext n _
    exact congrArg (k n) h
  let W := fun j : ℕ => Finsupp.single j (1:ℂ)
  have hw (j : ℕ) : C (W j) = u j := by simp [C,W]
  have hv (j : ℕ) (n : ℤ) (i : Unit) : K (W j) n i = a (n-j) := by
    change k n (C (W j)) = _
    rw [hw,eval]
  let v := W 0 - b • W 1 + (Q:ℂ)⁻¹ • W 2
  have hs (n : ℤ) (i : Unit) : K v n i = if n = 0 then 1 else 0 := by
    simp only [v,map_add,map_sub,map_smul,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      hv,smul_eq_mul,Nat.cast_zero,sub_zero,Nat.cast_one,Nat.cast_ofNat]
    rcases lt_trichotomy n 0 with hn|hn|hn
    · rw [neg n hn,neg (n-1) (by omega),neg (n-2) (by omega),if_neg hn.ne]
      ring
    · subst n
      rw [zero,neg (0-1) (by decide),neg (0-2) (by decide),if_pos rfl]
      ring
    rw [if_neg hn.ne',rec n hn]
    ring
  let T : NewvectorTable X (ι (C v)) 0 :=
    { S := ℕ →₀ ℂ
      embed := ι.comp C
      embedding := inj.comp hc
      ι := Unit
      kir := K
      inj := hi
      v := v
      hv := rfl
      shell := hs
      W := W
      a := a
      values := hv
      neg := neg
      zero := zero
      b := b
      q := Q
      unram := fun _ => rec
      special := fun h => by contradiction
      deep := fun h => by omega }
  exact ⟨_,T,rfl,rfl,rfl,fun j => congrArg ι (hw j)⟩

variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "O" => w.maximalIdeal.adicCompletionIntegers F
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "v₀" => (Valued.v : Valuation K ℤₘ₀)
local notation "G" => LocalPGL K
local notation "D" => (fun y : Kˣ => localClass (mellinUnit y))
local notation "N" => (fun x : K => localClass (axisUnit x))
attribute [local instance] localMeas localBorel localProper

theorem tt_spherical_power (p : Kˣ) (hp : p ∈ ttLayer v₀ 1) (n : ℤ) :
    p ^ n ∈ ttLayer v₀ n := by
  change v₀ ((p ^ n : Kˣ) : K) = ttVal n
  change v₀ (p:K) = ttVal 1 at hp
  rw [Units.val_zpow_eq_zpow_val,map_zpow₀,hp,ttVal,ttVal,← WithZero.coe_zpow]
  congr 1
  apply Multiplicative.toAdd.injective
  simp

theorem tt_spherical_unip (x : K) (hx : ‖x‖ ≤ 1) : N x ∈ unitAt w := by
  refine ⟨axisUnit x,⟨?_,?_⟩,rfl⟩
  · change ∀ i j, ‖(!![1,x;0,1] : LocalMat K) i j‖ ≤ 1
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hx]
  change ‖(!![1,x;0,1] : LocalMat K).det‖ = 1
  simp [Matrix.det_fin_two]


local notation "κ" => (O ⧸ maximalIdeal O)
local notation "π₀" => Ideal.Quotient.mk (maximalIdeal O)
local notation "C" => (Homeomorph.symm (pglAtHomeo w) ⁻¹' sphericalSet w 1)
local notation "U" => (unitAt w)
attribute [local instance] projMeas projBorel localPGLMeas localPGLBorel placePGLCompact
  placePGLCountable localPGLHausdorff localPGLHaar_isHaar

theorem tt_spherical_cosets [Fintype κ] (p : Kˣ) (hp : p ∈ ttLayer v₀ 1)
    (lift : κ → O) (hl : ∀ x, π₀ (lift x) = x) (g : G) :
    Set.indicator C (fun _ => (1:ℂ)) g =
      Set.indicator U (fun _ => (1:ℂ)) ((D p⁻¹)⁻¹*g) +
      ∑ x : κ, Set.indicator U (fun _ => (1:ℂ)) ((N (lift x : K)*D p)⁻¹*g) := by
  obtain ⟨m,rfl⟩ := pglAt_surj w g
  have h₀ (M : InvertibleAt w) :
      Set.indicator U (fun _ => (1:ℂ)) (pglAtHomeo w (projAt w M)) = harmonicCount w M.val 0 := by
    change (integralPGL K : Set G).indicator _ _ = _
    simp only [← pgl_zero_set,Set.indicator,(pglAtHomeo w).injective.mem_set_image,spherical_set_iff,harmonicCount]
  have h₁ : Set.indicator C (fun _ => (1:ℂ)) (pglAtHomeo w (projAt w m)) =
      harmonicCount w m.val 1 := by
    simp only [Set.indicator,Set.mem_preimage,Homeomorph.symm_apply_apply,spherical_set_iff,harmonicCount]
  let a := (p⁻¹:Kˣ).val
  have ha : ‖a‖ = q := by
    have h := (tt_norm_val w p.val 1).mpr hp
    simp only [Nat.cast_one,Real.rpow_neg_one] at h
    simp [a,norm_inv,h]
  let M := fun b : Option O => (⟨harmonicNeighbor w a b,by
    rw [harmonic_neighbor_det]; exact (p⁻¹).ne_zero⟩ : InvertibleAt w)
  let t : Option O → G := fun b => match b with
    | none => D p⁻¹
    | some c => N (c:K)*D p
  have hi (u : Kˣ) : (mellinUnit u)⁻¹ = mellinUnit u⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    rw [← mellinUnit_mul,mul_inv_cancel,mixed_mellin_one]
  have ht (b : Option O) : (t b)⁻¹ = pglAtHomeo w (projAt w (M b)) := by
    rw [pglAt_lift]
    cases b with
    | none =>
      change (localClass (mellinUnit p⁻¹))⁻¹ = _
      rw [← map_inv,hi,local_class_iff]
      refine ⟨p⁻¹,?_⟩
      change a • (!![(↑((p⁻¹)⁻¹):K),0;0,1] : LocalMat K) = !![1,0;0,a]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [a,p.ne_zero]
    | some c =>
      change (localClass (axisUnit (c:K))*localClass (mellinUnit p))⁻¹ = _
      rw [← map_mul,← map_inv]
      apply congrArg localClass
      apply Units.ext
      rw [mul_inv_rev,hi,Units.val_mul]
      change (!![a,0;0,1] : LocalMat K) * !![1,-(c:K);0,1] = !![a,-a*(c:K);0,1]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  have e (b : Option O) :
      Set.indicator U (fun _ => (1:ℂ)) ((t b)⁻¹ * pglAtHomeo w (projAt w m)) =
        harmonicCount w (harmonicNeighbor w a b*m.val) 0 := by
    rw [ht,← pglAt_mul,h₀]
  have h := harmonic_count_neighbors w a ha lift hl m.val 0
  rw [if_pos rfl,mul_zero,add_zero] at h
  rw [h₁,← h]
  symm
  exact congrArg₂ (· + ·) (e none) (sum_congr rfl fun x _ => e (some (lift x)))


local notation "μ" => localPGLHaar w
variable {x : ℝ} (B : GoodVector w x 1)

theorem tt_spherical_piece (t : G) :
    let f := fun g : G => Set.indicator U (fun _ => (1:ℂ)) (t⁻¹*g) • B.ρ g B.v
    Integrable f μ ∧ (∫ g, f g ∂μ) = B.ρ t B.v := by
  intro f
  let c := fun _ : G => B.ρ t B.v
  have hm : MeasurableSet U := (integralPGL_open w).measurableSet
  have hi : Integrable (Set.indicator U c) μ := (integrable_indicator_iff hm).mpr
    (integrableOn_const.mpr (Or.inr ((localPGLHaar_unit w).trans_lt ENNReal.one_lt_top)))
  have e : f = (Set.indicator U c) ∘ (fun g => t⁻¹*g) := by
    funext g
    by_cases h : t⁻¹*g ∈ U
    · have h' := congrArg (B.ρ t) (B.fixed _ h)
      rw [← B.rep,mul_inv_cancel_left] at h'
      simp only [f,Function.comp_apply,Set.indicator_of_mem h,one_smul,h',c]
    simp only [f,Function.comp_apply,Set.indicator_of_not_mem h,zero_smul]
  rw [e]
  refine ⟨((measurePreserving_mul_left μ t⁻¹).integrable_comp hi.aestronglyMeasurable).mpr hi,?_⟩
  simp only [Function.comp_apply]
  rw [integral_mul_left_eq_self,integral_indicator hm,setIntegral_const,Measure.real,
    localPGLHaar_unit,ENNReal.toReal_one,one_smul]

theorem tt_spherical_hecke [Fintype κ] (p : Kˣ) (hp : p ∈ ttLayer v₀ 1)
    (lift : κ → O) (hl : ∀ y, π₀ (lift y) = y) :
    B.ρ (D p⁻¹) B.v + (∑ y : κ, B.ρ (N (lift y : K)*D p) B.v) =
    ((Real.sqrt q:ℂ)*(x:ℂ)) • B.v := by
  obtain ⟨α,β,_,hx,h⟩ := B.kl one_pos
  have he : satakeSum α β 1 = x := by
    rw [satake_step α β 0]
    simpa [satakeSum,add_comm] using hx
  rw [sphericalHaar,(pglAtHomeo w).symm.measurableEmbedding.setIntegral_map,he,
    Nat.cast_one,← Real.sqrt_eq_rpow] at h
  simp only [Homeomorph.apply_symm_apply] at h
  have hm : MeasurableSet C := (pglAtHomeo w).symm.continuous.measurable
    (spherical_set_open w 1).measurableSet
  let f := fun t g : G => Set.indicator U (fun _ => (1:ℂ)) (t⁻¹*g) • B.ρ g B.v
  let s := fun y : κ => N (lift y : K)*D p
  have eq : Set.indicator C (fun g => B.ρ g B.v) = fun g =>
      f (D p⁻¹) g + ∑ y : κ, f (s y) g := by
    funext g
    have hc : Set.indicator C (fun g => B.ρ g B.v) g =
        Set.indicator C (fun _ => (1:ℂ)) g • B.ρ g B.v := by
      by_cases h : g ∈ C <;> simp [h]
    rw [hc,tt_spherical_cosets w p hp lift hl,add_smul,sum_smul]
  have hi (t : G) : Integrable (f t) μ := (tt_spherical_piece w B t).1
  have hv (t : G) : (∫ g, f t g ∂μ) = B.ρ t B.v := (tt_spherical_piece w B t).2
  rw [← h,← integral_indicator hm,eq,integral_add (hi _)
    (integrable_finset_sum _ (fun y _ => hi (s y))),integral_finset_sum _ (fun y _ => hi (s y)),hv]
  exact congrArg (_ + ·) (sum_congr rfl fun y _ => (hv (s y)).symm)


variable (ℓ : B.X →ₗ[ℂ] ℂ) (τ : fieldAt w → ℂ)
    (cond₀ : BallConductor (F:=F) w τ 0)
    (char₀ : ∀ t g, ℓ (B.ρ (localClass (axisUnit t) * g) B.v) = τ t * ℓ (B.ρ g B.v))
local notation "W" => (fun g => ℓ (B.ρ g B.v))

theorem tt_spherical_right (g : G) (k : G) (hk : k ∈ U) : W (g*k) = W g := by
  simp only [B.rep,B.fixed k hk]

theorem tt_spherical_mul (s t : Kˣ) : D s * D t = D (s*t) := by
  exact (map_mul localClass _ _).symm.trans (congrArg localClass (mellinUnit_mul s t).symm)

include cond₀ char₀ in
theorem tt_spherical_negative (n : ℤ) (hn : n < 0) (y : Kˣ) (hy : y ∈ ttLayer v₀ n) :
    W (D y) = 0 := by
  have h : 1 < ‖(y:K)‖ := by
    rw [← not_le,completion_le w.maximalIdeal,show v₀ (y:K) = ttVal n from hy,ttVal_le]
    omega
  obtain ⟨z,hz,ht⟩ := cond₀.witness
  have hb : ‖z/(y:K)‖ ≤ 1 := by
    rw [norm_div,div_le_one (zero_lt_one.trans h)]
    exact hz.trans (radius_jump w _ 0 (by rwa [pow_zero]))
  have he := tt_fourier_local y (z/(y:K))
  rw [mul_div_cancel₀ _ y.ne_zero] at he
  have e := char₀ z (D y)
  rw [he,B.rep,B.fixed _ (tt_spherical_unip w _ hb)] at e
  by_contra h₀
  exact ht (mul_right_cancel₀ h₀ (e.symm.trans (one_mul _).symm))

include cond₀ char₀ in
theorem tt_spherical_rec (p : Kˣ) (hp : p ∈ ttLayer v₀ 1) (n : ℤ) (hn : 0 < n) :
    let a := fun i : ℤ => W (D (p^i))
    a n = (x:ℂ)*(Real.sqrt q:ℂ)⁻¹ * a (n-1) - (q:ℂ)⁻¹ * a (n-2) := by
  intro a
  have hq : 1 < Ideal.absNorm w.maximalIdeal.asIdeal := one_lt_absNorm w.maximalIdeal
  haveI : Finite κ := Nat.finite_of_card_ne_zero (by
    rw [completion_card]
    exact (zero_lt_one.trans hq).ne')
  letI := Fintype.ofFinite κ
  have hk : Fintype.card κ = Ideal.absNorm w.maximalIdeal.asIdeal :=
    Nat.card_eq_fintype_card.symm.trans (completion_card w.maximalIdeal)
  choose lift hl using (show Function.Surjective π₀ from Ideal.Quotient.mk_surjective)
  let t := p^(n-1)
  have ht : ‖(t:K)‖ ≤ 1 := by
    rw [completion_le w.maximalIdeal,show v₀ (t:K) = ttVal (n-1) from
      tt_spherical_power w p hp _,ttVal_le]
    omega
  have h₁ : t*p = p^n := by rw [show t = p^(n-1) from rfl,← zpow_add_one,sub_add_cancel]
  have h₂ : t*p⁻¹ = p^(n-2) := by
    rw [show n-2 = n-1-1 by omega,zpow_sub,zpow_one]
  have he (y : κ) : W (D t*(N (lift y : K)*D p)) = a n := by
    let c := (lift y : K)
    have hu := (completion_le w.maximalIdeal c).mpr (lift y).property
    have hc := cond₀.trivial ((t:K)*c) (by
      rw [pow_zero,norm_mul]
      exact mul_le_one₀ ht (norm_nonneg _) hu)
    have hmul : D t*(N c*D p) = N ((t:K)*c)*D (p^n) := by
      rw [← mul_assoc,← tt_fourier_local,mul_assoc,← h₁]
      exact congrArg (_ * ·) (tt_spherical_mul w t p)
    rw [hmul]
    exact (char₀ _ _).trans (by rw [hc,one_mul])
  have e := congrArg (fun z => ℓ (B.ρ (D t) z)) (tt_spherical_hecke w B p hp lift hl)
  simp only [map_add,map_sum,map_smul,← B.rep,smul_eq_mul] at e
  have hd := tt_spherical_mul w t p⁻¹
  rw [hd,h₂] at e
  have he' := he
  dsimp only at he'
  simp_rw [he'] at e
  rw [sum_const,card_univ,hk,nsmul_eq_mul] at e
  have eq : a (n-2) + (q:ℂ) * a n = (Real.sqrt q:ℂ)*(x:ℂ) * a (n-1) := by
    simpa only [Complex.ofReal_natCast] using e
  have hsq : 0 < q := by exact_mod_cast zero_lt_one.trans hq
  have hq' : (q:ℂ) = (Real.sqrt q:ℂ)^2 := by rw [← Complex.ofReal_pow,Real.sq_sqrt hsq.le]
  rw [hq'] at eq ⊢
  have hne : (Real.sqrt q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hsq).ne'
  field_simp
  linear_combination (Real.sqrt q : ℂ) * eq


include cond₀ char₀ in
theorem tt_spherical_table (one : ℓ B.v = 1) (α : ℂˣ)
    (hx : x = 2 * (α:ℂ).re) (ha : ‖(α:ℂ)‖ = 1) :
    MixedSphericalTable w W α ∧
    ∀ j : ℕ, ∀ y ∈ ttLayer v₀ j, W (shiftAt w (y:K) y.ne_zero) = sphericalWhittaker w α j := by
  obtain ⟨c,hc⟩ := completion_generator w.maximalIdeal
  have hne : (c:K) ≠ 0 := (Valuation.ne_zero_iff _).mp (hc.trans_ne WithZero.coe_ne_zero)
  let p := Units.mk0 (c:K) hne
  have hp : p ∈ ttLayer v₀ 1 := hc
  let u := fun j : ℕ => B.ρ (D (p^(-(j:ℤ)))) B.v
  let k := fun n : ℤ => ℓ.comp (B.ρ (D (p^n))).toLinearEquiv.toLinearMap
  let a := fun n : ℤ => W (D (p^n))
  have he (j : ℕ) (n : ℤ) : k n (u j) = a (n-j) := by
    change ℓ (B.ρ (D (p^n)) (B.ρ (D (p^(-(j:ℤ)))) B.v)) = _
    rw [← B.rep,tt_spherical_mul,← zpow_add,← sub_eq_add_neg]
  have h₀ : a 0 = 1 := by
    simp only [a,zpow_zero,mixed_mellin_one,map_one,B.fixed 1 (Subgroup.one_mem _),one]
  have hn (n : ℤ) (hn : n < 0) : a n = 0 :=
    tt_spherical_negative w B ℓ τ cond₀ char₀ n hn _ (tt_spherical_power w p hp n)
  obtain ⟨h,T,hq,hb,ht,_⟩ := tt_old_table (LinearMap.id (M:=B.X) (R:=ℂ)) Function.injective_id
    u k a he hn h₀ ((x:ℂ)*(Real.sqrt q:ℂ)⁻¹) q (tt_spherical_rec w B ℓ τ cond₀ char₀ p hp)
  have hright := tt_spherical_right w B ℓ
  constructor
  · refine ⟨hright,B.X,inferInstance,inferInstance,h,T,hq,by rw [hb,hx],fun n =>
      ⟨p^n,tt_spherical_power w p hp n,Classical.choice T.u,?_⟩⟩
    rw [T.values,Nat.cast_zero,sub_zero,ht]
    rfl
  intro j y hy
  dsimp only
  rw [mixed_shift_same w W hright j y _ hy (tt_spherical_power w p hp j),adjoint_spherical_value]
  have hp' : 1 < q := by exact_mod_cast one_lt_absNorm w.maximalIdeal
  have hv := mixed_unram_value T rfl (hq.symm ▸ hp') α (α:ℂ)⁻¹ (mul_inv_cancel₀ α.ne_zero)
    (by rw [ww_unitary_trace α ha,hq,hb,hx]) j
  rw [ht,hq] at hv
  exact hv


include cond₀ char₀ in
theorem tt_spherical_nonzero
    (nz : ∃ y : Kˣ, W (D y) ≠ 0) : ℓ B.v ≠ 0 := by
  intro e
  obtain ⟨y,hy⟩ := nz
  obtain ⟨n,hn⟩ := tt_layer_cover v₀ y
  by_cases h : n < 0
  · exact hy (tt_spherical_negative w B ℓ τ cond₀ char₀ n h y hn)
  obtain ⟨c,hc⟩ := completion_generator w.maximalIdeal
  have hne : (c:K) ≠ 0 := (Valuation.ne_zero_iff _).mp (hc.trans_ne WithZero.coe_ne_zero)
  let p := Units.mk0 (c:K) hne
  have hp : p ∈ ttLayer v₀ 1 := hc
  let a := fun i : ℤ => W (D (p^i))
  have hzero (r : ℕ) : a r = 0 := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      by_cases hr : r = 0
      · simp only [hr,a,Nat.cast_zero,zpow_zero,mixed_mellin_one,map_one,
          B.fixed 1 (Subgroup.one_mem _),e]
      have hlow (i : ℤ) (hi : i < r) : a i = 0 := by
        by_cases ht : i < 0
        · exact tt_spherical_negative w B ℓ τ cond₀ char₀ i ht _ (tt_spherical_power w p hp i)
        simpa only [Int.toNat_of_nonneg (not_lt.mp ht)] using ih i.toNat (by omega)
      have hr' := tt_spherical_rec w B ℓ τ cond₀ char₀ p hp r (by omega)
      refine hr'.trans ?_
      change (x:ℂ)*(Real.sqrt q:ℂ)⁻¹ * a (r-1) - (q:ℂ)⁻¹ * a (r-2) = 0
      rw [hlow (r-1) (by omega),hlow (r-2) (by omega),mul_zero,mul_zero,sub_zero]
  apply hy
  refine (mixed_shift_same w W (tt_spherical_right w B ℓ) n y _ hn
    (tt_spherical_power w p hp n)).trans ?_
  change a n = 0
  simpa only [Int.toNat_of_nonneg (not_lt.mp h)] using hzero n.toNat



/- Reduce a nonzero translate to the diagonal before normalizing the
functional. The bottom row determines a unit column in its kernel. -/
theorem tt_spherical_reduce (g : G) :
    ∃ k ∈ U, ∃ t : K, ∃ y : Kˣ, g*k = N t * D y := by
  obtain ⟨m,rfl⟩ := pglAt_surj w g
  let c := m.val 1 0
  let d := m.val 1 1
  have hn : c ≠ 0 ∨ d ≠ 0 := by
    by_contra! h
    exact m.property (by simp [Matrix.det_fin_two,← show c = m.val 1 0 from rfl,
      ← show d = m.val 1 1 from rfl,h])
  have hk : ∃ k : LocalMat K, (∀ i j, ‖k i j‖ ≤ 1) ∧ ‖k.det‖ = 1 ∧
      c*k 0 0 + d*k 1 0 = 0 := by
    rcases le_total ‖c‖ ‖d‖ with h|h
    · have hd : d ≠ 0 := fun he => hn.elim
        (fun hc => not_le.mpr (norm_pos_iff.mpr hc) (by simpa [he] using h)) (· he)
      have hl : ‖c/d‖ ≤ 1 := by rw [norm_div,div_le_one (norm_pos_iff.mpr hd)]; exact h
      refine ⟨!![1,0;-(c/d),1],?_,by simp [Matrix.det_fin_two],?_⟩
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [hl,-norm_div]
      simp [mul_div_cancel₀ _ hd]
    have hc : c ≠ 0 := fun he => hn.elim (· he)
      (fun hd => not_le.mpr (norm_pos_iff.mpr hd) (by simpa [he] using h))
    have hl : ‖d/c‖ ≤ 1 := by rw [norm_div,div_le_one (norm_pos_iff.mpr hc)]; exact h
    refine ⟨!![-(d/c),1;1,0],?_,by simp [Matrix.det_fin_two],?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [hl,-norm_div]
    simp [mul_div_cancel₀ _ hc]
  obtain ⟨k,hk,hu,hz⟩ := hk
  let u := detUnit (⟨k,norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)⟩ : InvertibleAt w)
  let M := m.val * k
  have hm : M 1 0 = 0 := by
    rw [show M = m.val * k from rfl,Matrix.mul_apply,Fin.sum_univ_two]
    exact hz
  have hd : M 0 0 * M 1 1 ≠ 0 := by
    have h : M.det ≠ 0 := by
      rw [show M = m.val * k from rfl,Matrix.det_mul]
      exact mul_ne_zero m.property (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))
    simpa only [Matrix.det_fin_two,hm,mul_zero,sub_zero] using h
  let y := Units.mk0 (M 0 0/M 1 1) (div_ne_zero (left_ne_zero_of_mul hd) (right_ne_zero_of_mul hd))
  refine ⟨localClass u,⟨u,⟨hk,hu⟩,rfl⟩,M 0 1/M 1 1,y,?_⟩
  rw [pglAt_lift,← map_mul,← map_mul,local_class_iff]
  refine ⟨(Units.mk0 (M 1 1) (right_ne_zero_of_mul hd))⁻¹,?_⟩
  change (M 1 1)⁻¹ • M = (!![1,M 0 1/M 1 1;0,1] : LocalMat K) * !![M 0 0/M 1 1,0;0,1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,hm,div_eq_mul_inv,mul_comm,right_ne_zero_of_mul hd]


/- The extension is used only for algebraic linear combinations of
translates of the selected vector. No continuity of point evaluation
in the Hilbert norm is invoked. -/
include cond₀ in
theorem tt_spherical_smooth (S : Submodule ℂ B.X)
    (hs : ∀ g, B.ρ g B.v ∈ S) (L : S →ₗ[ℂ] ℂ)
    (he : ∀ t g, L ⟨B.ρ (N t*g) B.v,hs _⟩ = τ t * L ⟨B.ρ g B.v,hs g⟩)
    (hn : ∃ g, L ⟨B.ρ g B.v,hs g⟩ ≠ 0)
    (α : ℂˣ) (hx : x = 2 * (α:ℂ).re) (ha : ‖(α:ℂ)‖ = 1) :
    let f := fun g => L ⟨B.ρ g B.v,hs g⟩
    let J := fun g => (f 1)⁻¹ * f g
    f 1 ≠ 0 ∧ MixedSphericalTable w J α ∧
      ∀ j : ℕ, ∀ y ∈ ttLayer v₀ j, J (shiftAt w (y:K) y.ne_zero) = sphericalWhittaker w α j := by
  intro f J
  obtain ⟨l,hl⟩ := L.exists_extend
  have eq (g : G) : l (B.ρ g B.v) = f g := LinearMap.congr_fun hl ⟨_,hs g⟩
  have hchar (t : K) (g : G) : l (B.ρ (N t*g) B.v) = τ t * l (B.ρ g B.v) := by
    rw [eq,eq]
    exact he _ _
  have hy : ∃ y : Kˣ, l (B.ρ (D y) B.v) ≠ 0 := by
    obtain ⟨g,hg⟩ := hn
    obtain ⟨k,hk,t,y,h⟩ := tt_spherical_reduce w g
    refine ⟨y,fun h₀ => hg ?_⟩
    change f g = 0
    rw [← eq]
    have eg : l (B.ρ g B.v) = l (B.ρ (N t*D y) B.v) := by rw [← h,B.rep,B.fixed k hk]
    rw [eg,hchar,h₀,mul_zero]
  have h₁ : l B.v = f 1 := by rw [← eq,B.fixed 1 (Subgroup.one_mem _)]
  have hp : f 1 ≠ 0 := h₁ ▸ tt_spherical_nonzero w B l τ cond₀ hchar hy
  let l' := (f 1)⁻¹ • l
  have hj : (fun g => l' (B.ρ g B.v)) = J := by
    funext g
    simp only [l',LinearMap.smul_apply,smul_eq_mul,eq,J]
  refine ⟨hp,?_⟩
  rw [← hj]
  apply tt_spherical_table w B l' τ cond₀ _ _ α hx ha
  · intro t g
    simp only [l',LinearMap.smul_apply,smul_eq_mul,hchar]
    ring
  · exact (congrArg ((f 1)⁻¹ * ·) h₁).trans (inv_mul_cancel₀ hp)

end QuadraticTwists.Hilbert.Hecke
