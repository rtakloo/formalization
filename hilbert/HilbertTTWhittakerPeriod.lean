import HilbertTTPacketFormula
import HilbertMixedMellinBands
import HilbertTTRealIntegrable

/-! §§24–26, v1 lines 5405–5444, 5531–5539, 5663–5767 and 5843–5847.
Use the nonconstant Whittaker series at the two ends of the split
torus. A bounded finite coefficient can have discontinuities on
the finite adèles. Only compact support enters the lattice argument.
The Fourier expansion and Eulerian property are the classical inputs
of Cogdell, Lectures on Integral Representations of L-functions, §1.1.1,
as in HilbertMellinPeriod. Takloo-Bighash credits Wei, Yang and Zhao
§3.1 for the coefficient calculation at lines 5433–5444. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "U" => (AdeleRing (𝓞 F) F)ˣ
local notation "Y" => mellinClass F
attribute [local instance] adelicMeas adelicBorel addA axisAction axisConst axisMeas axisInv fieldMeas hHaar
local notation "A" => AdeleRing (𝓞 F) F
local notation "Af" => IsDedekindDomain.FiniteAdeleRing (𝓞 F) F
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
local notation "d" => Fintype.card (InfinitePlace F)
local notation "q" => (fun y : U => (y : Y))

def ttWhittakerSeries (h : V → ℕ) (f : Af → ℂ) (y : U) :=
  ∑' b : Fˣ, f (algebraMap F Af (b:F) * y.val.2) *
    ∏ j, lowestWhittaker (h j) (realAxisCoord j (algebraMap F A (b:F) * y.val))

omit [Countable F] in
theorem tt_whittaker_series (h : V → ℕ) (f : Af → ℂ) (y : U) :
    ttWhittakerSeries h f y =
      ttRadialSeries (ttRadialTest true (fun j => h j+1) (fun _ => 1) f) y := by
  unfold ttWhittakerSeries ttRadialSeries
  refine tsum_congr fun b => ?_
  unfold ttRadialTest
  congr 1
  refine prod_congr rfl fun j _ => ?_
  simp [ttRadialAxis,lowestWhittaker]

omit [Countable F] in
theorem tt_whittaker_large (compact : IsCompact {y : Y | mellinClassNorm (F:=F) y = 1})
    (h : V → ℕ) (hh : ∀ j, 2 ≤ h j)
    (f : Af → ℂ) (hs : HasCompactSupport f)
    {B : ℝ} (hb : 0 ≤ B) (hf : ∀ z, ‖f z‖ ≤ B) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : U, 1 ≤ mellinNorm x →
      ‖ttWhittakerSeries h f x‖ * (mellinNorm x)^N ≤ D := by
  obtain ⟨K,hk,hK⟩ := mixed_class_compact_lift compact
  let g := fun p : Af × U => p.1 * (p.2⁻¹).val.2
  have hg : Continuous g := continuous_fst.mul
    (continuous_snd.comp (Units.continuous_val.comp continuous_snd.inv))
  have hc : IsCompact (tsupport f) := hs
  obtain ⟨I,hi,he⟩ := tt_radial_support ((hc.prod hk).image hg)
  obtain ⟨δ,hd,hδ⟩ := tt_radial_scales hk
  let l := fun j => h j+1
  have hl (j) : 2 ≤ l j := by have := hh j; unfold l; omega
  obtain ⟨D,hD,bound⟩ := tt_radial_large I hi
    (C:=B * ∏ j, ((l j - 1).factorial : ℝ)) (by positivity) hd N
  refine ⟨D,hD,?_⟩
  intro x hx
  let r := mellinNorm x
  have hr : 0 < r := mellinNorm_pos x
  let a : U := ttRadialScalar (ttRadialRoot (F:=F) r hr)
  have ha : mellinNorm a = r := tt_radial_scalar_norm r hr
  have hone : mellinNorm (a⁻¹*x) = 1 := by
    apply mul_left_cancel₀ hr.ne'
    rw [show r = mellinNorm a from ha.symm,← mellinNorm_mul,mul_inv_cancel_left,mul_one,ha]
  obtain ⟨y,hy,hy'⟩ := hK (show q (a⁻¹*x) ∈ _ from hone)
  have eq : q x = q (a*y) := by
    change q x = q a * q y
    rw [hy']
    change q x = q a * ((q a)⁻¹ * q x)
    rw [mul_inv_cancel_left]
  let u := fun j => (1:ℝ) * realAxisCoord j y.val
  let c := fun b : Fˣ => f (algebraMap F Af (b:F) * y.val.2)
  let p := ttRadialSample true l (r ^ (1/(d:ℝ))) u c
  have hu (j) : δ ≤ |u j| := by simpa [u] using hδ y hy j
  have hp (b : Fˣ) (hpb : p b ≠ 0) : (b:F) ∈ (1:J)/(I:J) := by
    have hz : algebraMap F Af (b:F) * y.val.2 ∈ tsupport f :=
      subset_tsupport f (show c b ≠ 0 from fun e => hpb (by simp [p,ttRadialSample,e]))
    refine he _ ⟨(_,y),⟨hz,hy⟩,?_⟩
    change algebraMap F Af (b:F) * y.val.2 * (y⁻¹).val.2 = _
    rw [mul_assoc,show y.val.2 * (y⁻¹).val.2 = (1:Af) from congrArg Prod.snd y.val_inv,mul_one]
  have ht := (bound r hx p hp (fun b =>
    (tt_radial_sample_bound (R:=r ^ (1/(d:ℝ))) hd (by positivity) hb l hl u hu c
      (fun b => hf _) b).2)).2
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,Real.rpow_neg hr.le] at ht
  have hsum : ttWhittakerSeries h f x = ∑' b, p b := by
    rw [tt_whittaker_series,tt_radial_series_invariant _ eq]
    exact tt_radial_series_sample true l (fun _ => 1) f _ y
  rw [hsum]
  have h' := (le_div_iff₀ (show 0 < r ^ ((N:ℝ)+1) by positivity)).mp
    (show r * ‖∑' b, p b‖ ≤ D / r ^ ((N:ℝ)+1) by rwa [div_eq_mul_inv])
  rw [Real.rpow_add hr,Real.rpow_natCast,Real.rpow_one] at h'
  exact (mul_le_mul (le_mul_of_one_le_left (norm_nonneg _) hx)
    (le_mul_of_one_le_right (by positivity : 0 ≤ r^N) hx) (by positivity) (by positivity)).trans h'


def TTWhittakerExpansion (h : V → ℕ) (φ : TraceQuotient F → ℂ) : Prop :=
  ∀ side : Bool, ∃ (f : Af → ℂ) (B : ℝ), HasCompactSupport f ∧ 0 ≤ B ∧
    (∀ z, ‖f z‖ ≤ B) ∧
    ∀ y : U, φ (mellinPoint (F:=F) (q (if side then y⁻¹ else y))) =
      ttWhittakerSeries h f y

omit [Countable F] in
theorem tt_whittaker_rapid (compact : IsCompact {y : Y | mellinClassNorm (F:=F) y = 1})
    (h : V → ℕ) (hh : ∀ j, 2 ≤ h j)
    (φ : TraceQuotient F → ℂ) (expansion : TTWhittakerExpansion h φ) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y : Y, let t := mellinClassNorm (F:=F) y
      ‖φ (mellinPoint (F:=F) y)‖ * (max t t⁻¹)^N ≤ D := by
  obtain ⟨f,B,hs,hb,hf,upper⟩ := expansion false
  obtain ⟨g,C,ht,hc,hg,lower⟩ := expansion true
  obtain ⟨D,hD,hd⟩ := tt_whittaker_large compact h hh f hs hb hf N
  obtain ⟨E,hE,he⟩ := tt_whittaker_large compact h hh g ht hc hg N
  refine ⟨max D E,hD.trans (le_max_left _ _),?_⟩
  intro y
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
  change ‖φ (mellinPoint (F:=F) (q x))‖ * (max (mellinNorm x) (mellinNorm x)⁻¹)^N ≤ _
  rcases le_total 1 (mellinNorm x) with hx|hx
  · have hm := (inv_le_one_of_one_le₀ hx).trans hx
    rw [max_eq_left hm,show φ (mellinPoint (F:=F) (q x)) = _ from upper x]
    exact (hd x hx).trans (le_max_left _ _)
  have hn : mellinNorm (x⁻¹) = (mellinNorm x)⁻¹ := by
    apply mul_right_cancel₀ (mellinNorm_pos x).ne'
    rw [inv_mul_cancel₀ (mellinNorm_pos x).ne',← mellinNorm_mul,inv_mul_cancel]
    simpa using mellinNorm_rational (F:=F) 1
  have hi := (one_le_inv₀ (mellinNorm_pos x)).mpr hx
  have hl := lower (x⁻¹)
  simp only [if_true,inv_inv] at hl
  rw [max_eq_right (hx.trans hi),hl,← hn]
  exact (he x⁻¹ (hn.symm ▸ hi)).trans (le_max_right _ _)

section Spherical
open NumberField.RingOfIntegers.HeightOneSpectrum Multiplicative
variable (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "Q₀" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
local notation "v₀" => (Valued.v : Valuation K ℤₘ₀)

/- Absolute Mellin estimate by the Satake pair (1,1), following the shell
decomposition of HilbertGoodMellinShell. -/
omit [Countable F] [IsTotallyReal F] in
theorem tt_whittaker_good (W : LocalPGL K → ℂ) (α : ℂˣ) (ha : ‖(α:ℂ)‖ = 1)
    (ν : Measure Kˣ) [ν.IsHaarMeasure] (mass : ν (Units.val ⁻¹' unitShell w) = 1)
    (table : MixedSphericalTable w W α) (u : ℂ) (hu : 1 < u.re) :
    let f := fun y : Kˣ => W (shiftAt w (y:K) y.ne_zero) * (‖(y:K)‖ : ℂ) ^ (u-1/2)
    Integrable f ν ∧ (∀ y : Kˣ, ‖(y:K)‖ = 1 → W (shiftAt w (y:K) y.ne_zero) = 1) ∧
    (∫ y, ‖f y‖ ∂ν) ≤ 1 + 6 * Q₀^(-u.re) := by
  intro f
  obtain ⟨right,X,ng,ip,h,T,hq,hb,matchVal⟩ := table
  have value (i : ℤ) (x : Kˣ) (hx : x ∈ ttLayer v₀ i) :
      W (shiftAt w (x:K) x.ne_zero) = T.a i := by
    obtain ⟨y,hy,u,hu⟩ := matchVal i
    rw [mixed_shift_same w W right i x y hx hy,hu,T.values,Nat.cast_zero,sub_zero]
  obtain ⟨_,_,k,_⟩ := matchVal 0
  rw [← ww_unitary_trace α ha] at hb
  have pos := (adjoint_spherical_vector w T k α ha hq hb ν mass).1
  have hneg (i : ℤ) (hi : i < 0) (x : Kˣ) (hx : x ∈ ttLayer v₀ i) :=
    (value i x hx).trans (T.neg i hi)
  have hpos (n : ℕ) (x : Kˣ) (hx : x ∈ ttLayer v₀ n) :=
    (value n x hx).trans ((adjoint_newvector_layer w T k n x hx).symm.trans (pos n x hx))
  have hInt := (good_mellin_shell w W α ha ν mass hneg hpos u (zero_lt_one.trans hu)).1
  refine ⟨hInt,?_,?_⟩
  · intro y hy
    have hv : y ∈ ttLayer v₀ (0:ℤ) := (tt_norm_val w _ 0).mp (by simpa using hy)
    rw [value _ y hv,T.zero]
  letI : (v₀).IsDiscrete := by
    obtain ⟨p,hp'⟩ := completion_generator w.maximalIdeal
    exact ⟨⟨p,hp'⟩⟩
  have he : ttLayer v₀ 0 = Units.val ⁻¹' unitShell w := by
    ext a
    change Valued.v (a:K) = ttVal 0 ↔ ‖(a:K)‖ = 1
    rw [show ttVal 0 = 1 by simp [ttVal],le_antisymm_iff,le_antisymm_iff (a := ‖(a:K)‖),
      ← not_lt (a := Valued.v (a:K)),← not_lt (a := ‖(a:K)‖),completion_lt w.maximalIdeal,completion_le w.maximalIdeal]
  have hm : MeasurableSet (ttLayer v₀ 0) := by
    rw [he]
    exact (isClosed_eq continuous_norm continuous_const).measurableSet.preimage
      Units.continuous_val.measurable
  have hμ : ν (ttLayer v₀ 0) = 1 := he.symm ▸ mass
  let t := (Q₀:ℂ)^(-u)
  have hp : 1 < Q₀ := by exact_mod_cast one_lt_absNorm w.maximalIdeal
  have ht : ‖t‖ < 1 := by
    rw [show t = _ from rfl,Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hp),Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp (neg_neg_of_pos (zero_lt_one.trans hu))
  let a := fun n : ℕ => satakeSum α (α:ℂ)⁻¹ n * t^n
  have hs := good_satake_series α ha t ht
  let S := fun n : ℕ => ttLayer v₀ n
  have m (n : ℕ) : MeasurableSet (S n) := (tt_layer_mass v₀ ν hm hμ n).1
  have dis : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro y hi hj
    exact hij (Int.ofNat_inj.mp ((ttVal_eq i j).mp (Eq.trans (Eq.symm hi) hj)))
  have c (n : ℕ) : Set.EqOn f (fun _ => a n) (S n) := by
    intro y hy
    unfold f a t
    rw [hpos n y hy,(tt_norm_val w _ n).mpr hy,sphericalWhittaker,satake_laurent _ α.ne_zero,
      mul_comm (shellWeight w n : ℂ),mul_assoc,good_mellin_scale]
  have hnrm (n : ℕ) : (∫ y in S n, ‖f y‖ ∂ν) = ‖a n‖ := by
    rw [setIntegral_congr_fun (m n) (g := fun _ => ‖a n‖)
      (fun y hy => congrArg norm (c n hy)),setIntegral_const,measureReal_def]
    simp [S,(tt_layer_mass v₀ ν hm hμ n).2]
  have hF : (⋃ n, S n).indicator f = f := by
    funext y
    by_cases hy : y ∈ ⋃ n, S n
    · exact Set.indicator_of_mem hy _
    rw [Set.indicator_of_not_mem hy]
    obtain ⟨i,hi'⟩ := tt_layer_cover v₀ y
    have hn : i < 0 := by
      by_contra! h
      exact hy (Set.mem_iUnion.mpr ⟨i.toNat,by unfold S; rw [Int.toNat_of_nonneg h]; exact hi'⟩)
    simp [f,hneg i hn y hi']
  have hM := MeasurableSet.iUnion m
  have hfn : Integrable (fun y => ‖f y‖) ν := hInt.norm
  have hT := (hasSum_integral_iUnion m dis (hfn.integrableOn (s:=⋃ n, S n))).tsum_eq
  simp_rw [hnrm] at hT
  have hn : (⋃ n, S n).indicator (fun y => ‖f y‖) = fun y => ‖f y‖ := by
    funext y
    by_cases h : y ∈ ⋃ n, S n
    · exact Set.indicator_of_mem h _
    have h0 := congrFun hF y
    rw [Set.indicator_of_not_mem h] at h0
    rw [Set.indicator_of_not_mem h,← h0,norm_zero]
  rw [← integral_indicator hM,hn] at hT
  rw [← hT]
  have H := good_satake_series (1:ℂˣ) (by simp) (‖t‖:ℂ) (by simpa using ht)
  simp only [Units.val_one,inv_one,one_mul] at H
  have H' := Complex.reCLM.hasSum H
  refine (hs.summable.norm.tsum_le_tsum (fun n => ?_) H'.summable).trans (H'.tsum_eq.trans_le ?_)
  · have h : ‖satakeSum α (α:ℂ)⁻¹ n‖ ≤ n+1 := by
      unfold satakeSum
      exact (norm_sum_le _ _).trans (by simp [norm_mul,norm_pow,ha])
    change ‖a n‖ ≤ _
    unfold a
    rw [norm_mul,norm_pow]
    refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ‖t‖^n)).trans ?_
    simp [satakeSum,← Complex.ofReal_pow]
  have he : ‖t‖ = Q₀^(-u.re) := by
    unfold t
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hp),Complex.neg_re]
  have hq2 : 2 ≤ Q₀ := by exact_mod_cast (show 2 ≤ Ideal.absNorm w.maximalIdeal.asIdeal from one_lt_absNorm w.maximalIdeal)
  have hm' : ‖t‖ ≤ 1/2 := by
    rw [he]
    refine (Real.rpow_le_rpow_of_exponent_le hp.le (by linarith : -u.re ≤ -1)).trans ?_
    rw [Real.rpow_neg (by linarith : 0 ≤ Q₀),Real.rpow_one,one_div]
    exact inv_anti₀ (by norm_num) hq2
  have H₀ := (good_euler_bound (‖t‖:ℂ) (‖t‖:ℂ) ‖t‖ (by simp) (by simp) hm').2
  have hr := (Complex.re_le_norm _).trans H₀
  rw [Complex.sub_re,Complex.one_re] at hr
  rw [← he]
  simp only [Complex.reCLM_apply]
  linarith
end Spherical

variable (E : Finset (FinitePlace F))
    (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) (ρ : Measure ℝˣ)
    [∀ w, (ν w).IsHaarMeasure] [ρ.IsHaarMeasure]
    (μ : Measure (AdeleRing (𝓞 F) F)ˣ) [μ.IsHaarMeasure]
    (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (hm : μ (mixedIdeleStd F) = (∏ _v : InfinitePlace F, ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)))
    (hρ : ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))

/- Cylinder exhaustion for a Whittaker tensor. The control of the
absolute integral is independent of the possibly complex Euler product. -/
include mass hm in
theorem tt_whittaker_cylinders (s : ℂ)
    (W : ∀ w : P, (fieldAt w)ˣ → ℂ) (R : V → ℝˣ → ℂ)
    (hu : ∀ w ∉ E, ∀ x : (fieldAt w)ˣ, ‖x.val‖ = 1 → W w x = 1)
    (hi : ∀ w, Integrable (fun y => W w y * (‖y.val‖:ℂ)^s) (ν w))
    (hr : ∀ v, Integrable (fun y => R v y * (‖y.val‖:ℂ)^s) ρ)
    (hc : Summable (fun w => max 0 ((∫ y, ‖W w y * (‖y.val‖:ℂ)^s‖ ∂ν w) - 1)))
    {Z : ℂ} (hp : HasProd (fun w => ∫ y, W w y * (‖y.val‖:ℂ)^s ∂ν w) Z) :
    let f := fun y : U => ((∏ᶠ w, W w (mellinFiniteUnit w y)) *
      ∏ v, R v (mellinRealUnit v y)) * (mellinNorm y:ℂ)^s
    Integrable f μ ∧ (∫ y, f y ∂μ) = Z * ∏ v, ∫ y, R v y * (‖y.val‖:ℂ)^s ∂ρ := by
  intro f
  letI : Countable P := finite_places_countable F
  letI : ∀ w, SigmaFinite (ν w) := fun w => mixed_finite_unit_sigma w _
  letI : SigmaFinite ρ := mixed_real_unit_sigma _
  let F₀ := fun (w : P) (x : (fieldAt w)ˣ) => W w x * (‖x.val‖:ℂ)^s
  let G := fun (v : V) (x : ℝˣ) => R v x * (‖x.val‖:ℂ)^s
  let C := fun w => max 0 ((∫ x, ‖F₀ w x‖ ∂ν w) - 1)
  let b := Measure.pi (fun _ : V => ρ)
  let g := fun y : V → ℝˣ => ∏ v, G v (y v)
  obtain ⟨hg,hv⟩ := mixed_pi_integral (fun _ : V => ρ) G hr
  let D := Real.exp (∑' w, C w) * ∫ x, ‖g x‖ ∂b
  have stage (T : Finset P) (hT : E ⊆ T) :
      IntegrableOn f (mixedCylinder T) μ ∧ (∫ y in mixedCylinder T, ‖f y‖ ∂μ) ≤ D ∧
      (∫ y in mixedCylinder T, f y ∂μ) = (∏ w ∈ T, ∫ x, F₀ w x ∂ν w) * ∏ v, ∫ y, G v y ∂ρ := by
    let m := Measure.pi (fun w : T => ν w.val)
    let r := fun x : ∀ w : T, (fieldAt w.val)ˣ => ∏ w : T, F₀ w.val (x w)
    let H := fun p : (∀ w : T, (fieldAt w.val)ˣ) × (V → ℝˣ) => r p.1 * g p.2
    obtain ⟨h₁,h₂⟩ := mixed_pi_integral (ι:=↥T) (X:=fun w => (fieldAt w.val)ˣ)
      (fun w => ν w.val) (fun w => F₀ w.val) (fun w => hi w.val)
    have hH : Integrable H (m.prod b) := h₁.mul_prod hg
    have proj := mixed_idele_projection T ν ρ μ mass hm
    have he : f =ᵐ[μ.restrict (mixedCylinder T)] H ∘ mixedIdeleProj T := by
      filter_upwards [ae_restrict_mem (mixed_cylinder_open T).measurableSet] with y hy
      have hf : Function.mulSupport (fun w => W w (mellinFiniteUnit w y)) ⊆ (T:Set P) :=
        fun w hw => by_contra fun e => hw (hu w (mt (@hT w) e) _ (hy w e))
      have hn : Function.mulSupport (fun w : P => ‖finiteAxisCoord w y.val‖) ⊆ (T:Set P) :=
        fun w hw => by_contra fun e => hw (hy w e)
      unfold f
      rw [finprod_eq_prod_of_mulSupport_subset _ hf,mellinNorm,
        finprod_eq_prod_of_mulSupport_subset _ hn,Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (prod_nonneg fun _ _ => norm_nonneg _)
          (prod_nonneg fun _ _ => norm_nonneg _)]
      rw [← mellin_cpow_prod univ (fun v => ‖realAxisCoord v y.val‖) (fun _ => norm_nonneg _),
        ← mellin_cpow_prod T (fun w => ‖finiteAxisCoord w y.val‖) (fun _ => norm_nonneg _),
        mul_comm (∏ i, (↑‖realAxisCoord i y.val‖:ℂ)^s) (∏ i ∈ T, (↑‖finiteAxisCoord i y.val‖:ℂ)^s),
        mul_mul_mul_comm,← prod_mul_distrib,← prod_mul_distrib,← prod_coe_sort T]
      rfl
    refine ⟨((proj.integrable_comp hH.aestronglyMeasurable).mpr hH).congr he.symm,?_,?_⟩
    · have hn : (fun y => ‖f y‖) =ᵐ[μ.restrict (mixedCylinder T)] fun y => ‖H (mixedIdeleProj T y)‖ :=
        he.mono fun _ e => congrArg norm e
      have ht : AEStronglyMeasurable (fun p => ‖H p‖) (m.prod b) := hH.norm.aestronglyMeasurable
      rw [← proj.map_eq] at ht
      rw [integral_congr_ae hn,← integral_map proj.measurable.aemeasurable ht,proj.map_eq]
      simp only [H,norm_mul]
      rw [integral_prod_mul (fun x => ‖r x‖) (fun y => ‖g y‖)]
      refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => norm_nonneg _)
      refine (mixed_pi_norm (ι:=↥T) (X:=fun w => (fieldAt w.val)ˣ)
        (fun w => ν w.val) (fun w => F₀ w.val)).trans_le ?_
      refine le_trans ?_ (Real.exp_le_exp.mpr
        (hc.sum_le_tsum T (fun _ _ => le_max_left _ _)))
      rw [Real.exp_sum,← prod_coe_sort T]
      refine prod_le_prod (fun w _ => integral_nonneg (fun _ => norm_nonneg _)) ?_
      intro w _
      refine le_trans ?_ (Real.add_one_le_exp (C w.val))
      exact sub_le_iff_le_add.mp (le_max_right _ _)
    have ht := hH.aestronglyMeasurable
    rw [← proj.map_eq] at ht
    refine (integral_congr_ae he).trans ?_
    refine (integral_map proj.measurable.aemeasurable ht).symm.trans ?_
    rw [proj.map_eq,show (∫ p, H p ∂m.prod b) = _ from integral_prod_mul r g,← prod_coe_sort T]
    exact congrArg₂ (· * ·) h₂ hv
  have ha := tt_idele_cover μ E
  have h (T : Finset P) := stage (E ∪ T) subset_union_left
  have hf := ha.integrable_of_integral_norm_bounded D (fun T => (h T).1)
    (Eventually.of_forall fun T => (h T).2.1)
  have he : Tendsto (fun T : Finset P => E ∪ T) atTop atTop :=
    tendsto_atTop_mono (fun _ => subset_union_right) tendsto_id
  refine ⟨hf,tendsto_nhds_unique (ha.integral_tendsto_of_countably_generated hf) ?_⟩
  exact ((hp.comp he).mul_const _).congr' (Eventually.of_forall fun T => (h T).2.2.symm)

variable (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (σ : ∀ w (hw : w ∈ E), (L w hw).D.Ω)
    (W : ∀ w : FinitePlace F, LocalPGL (fieldAt w) → ℂ)
    (R : InfinitePlace F → RealPGL → ℂ)
    (α : FinitePlace F → ℂˣ) (ha : ∀ w ∉ E, ‖(α w : ℂ)‖ = 1)
    (shell : ∀ w (hw : w ∈ E) y (hy : y ≠ 0), W w (shiftAt w y hy) =
      whittakerAt w (L w hw) (σ w hw) ((L w hw).h (σ w hw)) y)
    (tables : ∀ w ∉ E, MixedSphericalTable w (W w) (α w))

include shell mass in
omit [Countable F] [IsTotallyReal F] in
theorem tt_whittaker_bad (w : E) (s : ℂ) :
    let x := fun y : (fieldAt w.val)ˣ =>
      W w.val (shiftAt w.val y.val y.ne_zero) * (‖y.val‖:ℂ)^s
    Integrable x (ν w.val) ∧
    (∫ y, x y ∂ν w.val) = goodMellin w.val (W w.val) (L w.val w.property).P.ν s := by
  intro x
  let t := w.val
  let D := L t w.property
  let a := σ t w.property
  let p := (Ideal.absNorm t.maximalIdeal.asIdeal : ℝ) ^ localExponent (differentIdeal ℤ (𝓞 F)) t
  let b := Units.mk0 D.Δ (delta_ne t (placeModel t D))
  let h := fun y : (fieldAt t)ˣ => unitIndicator t y.val
  have hh : (∫ y, h y ∂ν t) = 1 := by
    have hm : MeasurableSet (Units.val ⁻¹' unitShell t) :=
      (isClosed_eq continuous_norm continuous_const).measurableSet.preimage Units.continuous_val.measurable
    have he : h = (Units.val ⁻¹' unitShell t).indicator (fun _ => 1) := by
      funext y
      by_cases hy : y.val ∈ unitShell t <;> simp [h,unitIndicator,Set.indicator,hy]
    rw [he,integral_indicator hm,setIntegral_const,measureReal_def,mass]
    simp
  have he : x = fun y => h (b⁻¹*y) * (p:ℂ)^s := by
    funext y
    unfold x
    rw [shell _ w.property,mellinShell_weight]
    change whittakerAt t D a (D.h a) y.val * _ = _
    rw [whittakerAt,D.H.vector]
    rfl
  have hv : (∫ y, x y ∂ν w.val) = (p:ℂ)^s := by
    rw [he,integral_mul_const,integral_mul_left_eq_self,hh,one_mul]
  have hp : 0 < p := by
    unfold p
    apply pow_pos
    exact_mod_cast (zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm t.maximalIdeal))
  refine ⟨Integrable.of_integral_ne_zero (hv.trans_ne
    (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr hp.ne')))),?_⟩
  refine hv.trans ((mellinShell t D a s).2.symm.trans ?_)
  unfold goodMellin
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ≠ 0
  · rw [dif_pos hy,shell _ w.property]
  have ho : (0 : fieldAt t) ∉ unitShell t := by change ‖(0 : fieldAt t)‖ ≠ 1; simp
  simp [not_ne_iff.mp hy,whittakerAt,D.H.vector,unitIndicator,ho]

def ttWhittakerTensor (y : U) : ℂ :=
  (∏ᶠ w, W w ((mellinRepresentative y).1 w)) *
    ∏ v, R v ((mellinRepresentative y).2 v)

include mass hm hρ shell tables ha in
theorem tt_whittaker_product (h : V → ℕ)
    (profile : ∀ v y hy, R v (mellinDiag y hy) = lowestWhittaker (h v) y)
    (z : ℂ) (hz : 1 < z.re) :
    let H := fun y : U => ttWhittakerTensor W R y * (mellinNorm y:ℂ)^(z-1/2)
    Integrable H μ ∧
    (∫ y, H y ∂μ) = mellinProduct E mixedTraceChar L W R
      (fun w => (ν w.val).map Units.val) (z-1/2) := by
  intro H
  let s := z-1/2
  let f := fun (w : P) (y : (fieldAt w)ˣ) => W w (shiftAt w y.val y.ne_zero)
  let g := fun (v : V) (y : ℝˣ) => R v (mellinDiag y.val y.ne_zero)
  let k := fun (w : P) (y : (fieldAt w)ˣ) => f w y * (‖y.val‖:ℂ)^s
  let m := fun w => ∫ y, k w y ∂ν w
  have good (w : P) (hw : w ∉ E) :=
    tt_whittaker_good w (W w) (α w) (ha w hw) (ν w) (mass w) (tables w hw) z hz
  have bad (w : E) := tt_whittaker_bad E ν mass L σ W shell w s
  have hi (w : P) : Integrable (k w) (ν w) := by
    by_cases hw : w ∈ E
    · exact (bad ⟨w,hw⟩).1
    exact (good w hw).1
  have hsum : Summable (fun w => max 0 ((∫ y, ‖k w y‖ ∂ν w) - 1)) := by
    refine (Finset.summable_compl_iff E).mp ?_
    refine Summable.of_nonneg_of_le (fun w => le_max_left _ _) (fun w => ?_)
      (((good_norm_summable (F:=F) z.re hz).subtype (fun w => w ∉ E)).mul_left 6)
    exact max_le (by exact mul_nonneg (by norm_num : (0:ℝ) ≤ 6) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (sub_le_iff_le_add.mpr ((good w.val w.property).2.2.trans_eq
      (add_comm _ _)))
  let M := fun w : {w : P // w ∉ E} => goodMellin w.val (W w.val) ((ν w.val).map Units.val) s
  have hp : HasProd (fun w : {w : P // w ∉ E} => m w.val) (∏' w, M w) := by
    have he (w : {w : P // w ∉ E}) : m w.val = M w := by
      unfold M goodMellin
      rw [(mixed_unit_embedding _).integral_map]
      simp only [dif_pos (Units.ne_zero _)]
      rfl
    obtain ⟨Z,_,hZ⟩ := (good_euler_product E (fun w => (α w.val:ℂ))
      (fun w => ha _ w.property) z hz).2
    have ht : HasProd M Z := hZ.congr_fun fun w =>
      ((mixed_spherical_mellin w.val _ _ (ha _ w.property) _ (mass w.val)
        (tables _ w.property)).2 z (zero_lt_one.trans hz))
    exact ht.multipliable.hasProd.congr_fun fun w => he w
  have hp' := HasProd.compl_mul (s := (E : Set P)) (f := m) hp (E.hasProd m)
  have hg (v : V) :
      let p := fun y : ℝˣ => g v y * (‖y.val‖:ℂ)^s
      Integrable p ρ ∧ (∫ y, p y ∂ρ) = realMellinAt (R v) s := by
    intro p
    have hpos : 0 < ((h v:ℂ)+s).re := by
      simp [s]
      linarith [Nat.cast_nonneg (α:=ℝ) (h v)]
    have he : (∫ y, p y ∂ρ) =
        Complex.Gamma (h v+s) / (↑(2*Real.pi:ℝ):ℂ)^((h v:ℂ)+s) := by
      unfold p g
      simp_rw [profile,Real.norm_eq_abs]
      exact (tt_real_density ρ hρ (fun t => lowestWhittaker (h v) t * (↑|t|:ℂ)^s)).trans
        (mellinReal (h v) s hpos).2
    have hb : (↑(2*Real.pi:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    exact ⟨Integrable.of_integral_ne_zero (he.trans_ne (div_ne_zero
      (Complex.Gamma_ne_zero_of_re_pos hpos) (Complex.cpow_ne_zero_iff.mpr (.inl hb)))),
      he.trans (realMellinAt_eq _ _ (profile v) s hpos).symm⟩
  obtain ⟨h₁,h₂⟩ := tt_whittaker_cylinders E ν ρ μ mass hm s f g
    (fun w hw => (good w hw).2.1) hi (fun v => (hg v).1) hsum hp'
  refine ⟨h₁,h₂.trans ?_⟩
  have hb : (∏ w ∈ E, m w) = ∏ w : E, goodMellin w.val (W w.val) (L w.val w.property).P.ν s := by
    rw [← prod_coe_sort E]
    exact prod_congr rfl fun w _ => (bad w).2
  rw [hb]
  simp_rw [fun v => (hg v).2]
  change _ = _ * _ * (∏' w, M w)
  ring

local notation "G" => Additive Fˣ
variable (u : Set (AdeleRing (𝓞 F) F)ˣ) (hu : IsAddFundamentalDomain (Additive Fˣ) u μ)
  (ξ : Measure (AdeleRing (𝓞 F) F)) (S : Set (AdeleRing (𝓞 F) F))
  (φ : TraceQuotient F → ℂ) (hφ : Continuous φ)
  (fourier : ∀ y : (AdeleRing (𝓞 F) F)ˣ,
    φ (mellinPoint (F:=F) (y : mellinClass F)) = ∑' b : Additive Fˣ,
      whittakerAxis (mixedDomainChar (F:=F) mixedTraceChar) ξ S φ (mellinRepresentative (b +ᵥ y)))

local notation "ψ" => mixedDomainChar (F:=F) mixedTraceChar

include mass hm hρ shell tables ha hu hφ fourier in
theorem tt_whittaker_unfold (h : V → ℕ)
    (profile : ∀ v y hy, R v (mellinDiag y hy) = lowestWhittaker (h v) y)
    (a : ℂ) (factor : ∀ g : TraceGroup F, whittakerAxis ψ ξ S φ g =
      a * ((∏ᶠ w, W w (g.1 w)) * ∏ v, R v (g.2 v)))
    (z : ℂ) (hz : 1 < z.re) :
    mellinPeriod ((μ.restrict u).map q) φ (z-1/2) = a * mellinProduct E mixedTraceChar L W R
      (fun w => (ν w.val).map Units.val) (z-1/2) := by
  letI : Countable Fˣ := Function.Injective.countable
    ((fun _ _ h => Units.ext h) : Function.Injective (Units.val : Fˣ → F))
  letI : Countable G := (Additive.toMul : G ≃ Fˣ).injective.countable
  letI : MeasurableSpace G := ⊤
  have mp (g : G) : MeasurePreserving (fun y : U => g +ᵥ y) μ μ :=
    measurePreserving_mul_left μ (Units.map (algebraMap F A).toMonoidHom g.toMul)
  letI : MeasurableConstVAdd G U := ⟨fun g => (mp g).measurable⟩
  letI : MeasurableVAdd G U := ⟨fun _ => measurable_of_countable _⟩
  letI : VAddInvariantMeasure G U μ :=
    ⟨fun g s h => (mp g).measure_preimage h.nullMeasurableSet⟩
  let f := fun y : U => ttWhittakerTensor W R y * (mellinNorm y:ℂ)^(z-1/2)
  let H := fun y : Y => φ (mellinPoint (F:=F) y) * (mellinClassNorm (F:=F) y:ℂ)^(z-1/2)
  have hH : Measurable H := by
    have hm' := mixed_class_norm_measurable (F:=F)
    unfold H
    refine (mixed_mellin_measurable φ hφ).mul ?_
    fun_prop
  have eq (x : U) : H (q x) = a * ∑' b : G, f (b +ᵥ x) := by
    unfold H
    rw [fourier,← tsum_mul_right,← tsum_mul_left]
    refine tsum_congr fun b => ?_
    rw [factor,mul_assoc,← tt_class_vadd b x]
    rfl
  obtain ⟨hi,he⟩ := tt_whittaker_product E ν ρ μ mass hm hρ L σ W R α ha shell tables h profile z hz
  change (∫ y, H y ∂(μ.restrict u).map q) = _
  rw [integral_map QuotientGroup.measurable_coe.aemeasurable hH.aestronglyMeasurable]
  simp_rw [eq]
  rw [integral_const_mul,unfold_free hu (show Integrable f μ from hi),← he]


/- Fourier and local data on a single selected line. The two bounded
finite coefficients are allowed to differ after the Weyl translation.
The forward expansion uses the actual global Whittaker functional. -/
def TTSelectedWhittaker (h : V → ℕ) (Lfin : ℂ → ℂ) : Prop :=
  Differentiable ℂ Lfin ∧ MixedEulerRay E α Lfin ∧
  (∀ w ∉ E, ‖(α w : ℂ)‖ = 1) ∧
  (∀ y : U, φ (mellinPoint (F:=F) (q y)) = ∑' b : G,
    whittakerAxis ψ ξ S φ (mellinRepresentative (b +ᵥ y))) ∧
  (∃ (f : Bool → Af → ℂ) (B : ℝ), 0 ≤ B ∧
    (∀ i, HasCompactSupport (f i) ∧ ∀ z, ‖f i z‖ ≤ B) ∧
    (∀ y : U, whittakerAxis ψ ξ S φ (mellinRepresentative y) =
      f false y.val.2 * ∏ v, lowestWhittaker (h v) (realAxisCoord v y.val)) ∧
    ∀ y : U, φ (mellinPoint (F:=F) (q y⁻¹)) = ttWhittakerSeries h (f true) y) ∧
  ∃ (W₀ : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R₀ : V → RealPGL → ℂ),
    (∀ w (hw : w ∈ E) y (hy : y ≠ 0), W₀ w (shiftAt w y hy) =
      whittakerAt w (L w hw) (σ w hw) ((L w hw).h (σ w hw)) y) ∧
    (∀ v y hy, R₀ v (mellinDiag y hy) = lowestWhittaker (h v) y) ∧
    (∀ w ∉ E, MixedSphericalTable w (W₀ w) (α w)) ∧
    ∃ a : ℂ, ∀ g : TraceGroup F, whittakerAxis ψ ξ S φ g =
      a * ((∏ᶠ w, W₀ w (g.1 w)) * ∏ v, R₀ v (g.2 v))

def ttLineCoefficient : ℂ :=
  (∫ x in S, conj (ψ x) * φ (traceAxis E mixedTraceChar L x) ∂ξ) / (spectralExp F : ℂ)

variable (v : InfinitePlace F) (compact : IsCompact {y : mellinClass F | mellinClassNorm (F:=F) y = 1})
  (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)

include mass hm hρ hu hφ v compact cover in
theorem tt_selected_whittaker (h : V → ℕ) (hh : ∀ j, 2 ≤ h j)
    (Lfin : ℂ → ℂ) (data : TTSelectedWhittaker E L σ α ξ S φ h Lfin) :
    let dm := (μ.restrict u).map q
    let n := fun j => 2*h j-1
    MixedCentralInputs ν dm ξ S E L σ n α φ Lfin ∧
    conj (Lfin (1/2)) = Lfin (1/2) ∧
    (∃ D : ℝ, 0 ≤ D ∧ ∀ y : Y, let t := mellinClassNorm (F:=F) y
      ‖φ (mellinPoint (F:=F) y)‖ * max t t⁻¹ ≤ D) ∧
    (∫ y, φ (mellinPoint (F:=F) y) ∂dm) =
      ttLineCoefficient E L ξ S φ * (spectralGamma h:ℂ) * Lfin (1/2) := by
  intro dm n
  obtain ⟨hf,ray,hα,expansion,⟨f,B,hB,bnd,forward,inverse⟩,W₀,R₀,sh,prof,tab,fac⟩ := data
  have hxp : TTWhittakerExpansion h φ := by
    intro side
    refine ⟨f side,B,(bnd side).1,hB,(bnd side).2,?_⟩
    cases side
    · intro y
      simp only [Bool.false_eq_true,if_false,expansion,forward]
      exact (Additive.toMul : G ≃ Fˣ).tsum_eq (fun b => f false (algebraMap F Af (b:F) * y.val.2) *
        ∏ j, lowestWhittaker (h j) (realAxisCoord j (algebraMap F A (b:F) * y.val)))
    exact inverse
  have rapid := tt_whittaker_rapid compact h hh φ hxp
  have he (j : V) : (n j + 1)/2 = h j := by have := hh j; unfold n; omega
  have hc : MixedCentralInputs ν dm ξ S E L σ n α φ Lfin := by
    refine mixed_rapid_to_central v compact ν mass μ u hu ξ S E L σ n α hα φ hφ Lfin hf ray W₀ R₀
      sh (fun j y hy => by rw [he]; exact prof j y hy) tab rapid fac ⟨1,?_⟩
    exact tt_whittaker_unfold E ν ρ μ mass hm hρ L σ W₀ R₀ α hα sh tab u hu ξ S φ hφ expansion h prof
  refine ⟨hc,?_,?_,?_⟩
  · simpa using mixed_ray_real E α hα Lfin hf ray (1/2)
  · simpa only [pow_one] using rapid 1
  obtain ⟨Wf,Rf,b,c,_,_,_,sh',prof',loc,pr,good,hp,hf',law,eul,_⟩ := hc
  obtain ⟨r,⟨hw,ht⟩,_⟩ := coefficient_pair dm φ E mixedTraceChar L σ
    (mixed_different_support E cover) (different_norm_discriminant F) Wf sh' Rf h
    (fun j => by have := hh j; omega) (fun j y hy => by simpa only [he] using prof' j y hy)
    (fun w => (ν w.val).map Units.val) (fun w => (α w.val:ℂ)) (fun w => (α w.val:ℂ)⁻¹)
    b loc (fun w => mul_inv_cancel₀ (α w.val).ne_zero) Lfin pr ψ ξ S good hp hf' c law eul
  have er : ttLineCoefficient E L ξ S φ = r := by
    unfold ttLineCoefficient
    rw [hw]
    exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (spectralExp_pos F).ne')
  rw [er]
  exact ht

variable (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    {κ δ D : ℝ} (hk : 0 < κ) (hd : 0 < δ) (hc : 0 ≤ D)
    (count : ∀ y : ℝ, 1 ≤ y → |ttIdealCount F y - κ*y| ≤ D*y^(1-δ))
local notation "f₀" => originalTests E mixedTraceChar L

include mass hm hρ v compact hu cover hk hd hc count in
theorem tt_whittaker_packet :
    ∃ (M₀ : ℝ) (A₀ : {ε : ℝ // 0 < ε} → ℝ), (∀ ε, 0 ≤ A₀ ε) ∧
    ∀ h : V → ℕ, ∀ hh : ∀ j, 2 ≤ h j, ∃ C₀ : ℂ, ‖C₀‖ ≤ M₀ ∧
    ∀ (X : ℝ) (m : (Ideal (𝓞 F))⁰), (Ideal.absNorm m.val:ℝ) ≤ X →
    (∀ w ∈ E, ¬ w.maximalIdeal.asIdeal ∣ m.val) →
    let n₀ := fun j => 2*h j-1
    let r₀ := heckeExponents (S:=mixedPrimeSet E) (K:=X) m.val
    let R := ttRegularRemainder E (mixedPrimeSet E) ρ f₀ ν (absDiscWW F) (zetaWW E) h m.val
    let K₀ := ∏ j, 2 * (h j : ℝ)
    (∀ ε, ‖R‖ ≤ A₀ ε * K₀^(-(1:ℝ)/2) * (Ideal.absNorm m.val:ℝ)^((1:ℝ)/2 + ε.val)) ∧
    let even : ∀ j, Even (n₀ j+1) := fun j => ⟨h j,by have := hh j; unfold n₀; omega⟩
    let kl := fun j => tt_real_projector_integrable (η j)
      (show 3 ≤ n₀ j by have := hh j; unfold n₀; omega) (even j)
    ∀ {ι β H : Type} [Fintype β]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {α₀ : ι → P → ℂˣ}
    {levels : TraceLevels E mixedTraceChar L component l}
    (vol : ∀ w : E, (L w.val w.property).D.μ ((levels.family w).levels 0) = 1)
    {emb : H →ₗᵢ[ℂ] Lp ℂ 2 (traceVolume (finitePGLHaar F) η)}
    {M : PacketModel E mixedTraceChar L component l r₀ (fun i p => 2 * (α₀ i (goodPlace p) : ℂ).re) η n₀
      (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))}
    (Q : PacketSpace M levels emb)
    (_basis : OrthonormalBasis β ℂ H) (op : H →ₗ[ℂ] H)
    (_right : TraceConvolution (finitePGLHaar F) η
      (finitePGLTest r₀ E (originalTests E mixedTraceChar L)) n₀ even (M.operator even kl))
    (action : ∀ y, M.operator even kl (emb y) = emb (op y))
    (_kill : ∀ w, (∀ y, ⟪emb y,w⟫_ℂ = 0) → M.operator even kl w = 0)
    (evalAt : TraceQuotient F → H →ₗ[ℂ] ℂ)
    (_rep : ∀ y, ∀ᵐ z ∂traceVolume (finitePGLHaar F) η, emb y z = evalAt z y)
    (_evalCont : ∀ y, Continuous (fun z => evalAt z y))
    (Lfin : ι → ℂ → ℂ),
    let bad := fun w => (mixed_prime_mem E w).symm
    let line := (Q.toTraceTensor even kl op vol bad action).line
    let φ := fun i z => evalAt z (line i)
    let c := fun i => ((∏ w ∈ E, if hw : w ∈ E then (L w hw).B.A (component w hw i) else 1 : ℝ) : ℂ)
    let lam := fun i => (Primes.basis r₀ (fun p => 2 * (α₀ i (goodPlace p) : ℂ).re) : ℂ)
    let a := fun i => ttLineCoefficient E L ξ S (φ i)
    (∀ i ∈ l, TTSelectedWhittaker E L (fun w hw => component w hw i) (α₀ i) ξ S (φ i) h (Lfin i)) →
    spectralSum E n₀ l a c (fun i => lam i * Lfin i (1/2) ^ 2) =
      ttPacketMain E L κ h C₀ X m.val + R := by
  obtain ⟨M₀,A₀,hA,result⟩ := tt_packet_formula E L η ν ρ μ mass hm hρ v compact u hu
    cover hk hd hc count
  refine ⟨M₀,A₀,hA,?_⟩
  intro h hh
  obtain ⟨C₀,hC₀,row⟩ := result h hh
  refine ⟨C₀,hC₀,?_⟩
  intro X m hx cop n₀ r₀ rem K₀
  refine ⟨(row X m hx cop).1,?_⟩
  intro even kl ι β H _ _ _ component l α₀ levels vol emb M Q basis op right action kill
    evalAt rep evalCont Lfin bad line φ₀ c lam a data
  have hl (i : ι) (hi : i ∈ l) := tt_selected_whittaker E ν ρ μ mass hm hρ L
    (fun w hw => component w hw i) (α₀ i) u hu ξ S (φ₀ i) (evalCont (line i))
    v compact cover h hh (Lfin i) (data i hi)
  exact (row X m hx cop).2 even kl vol Q basis op right action kill evalAt rep evalCont
    a (fun i => Lfin i (1/2)) (fun i hi => (hl i hi).2.1)
    (fun i hi => (hl i hi).2.2.1) (fun i hi => (hl i hi).2.2.2)

end QuadraticTwists.Hilbert.Hecke
