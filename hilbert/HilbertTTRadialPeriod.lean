import HilbertTraceOrthogonality
import HilbertUnfold
import HilbertTTRadialTransform

/-!
# §26, TeX lines 5923–5946. Adelic Poisson summation for the radial tests

For the periodizations needed at lines 5889–5891 and 5927–5929,
apply Takloo-Bighash's fractional lattice majorant to every additive
translate and idèle dilation in a compact family. This includes weight
four. Unfold the Fourier coefficients for the trace character and synthesize
their absolutely convergent series. Apply Fourier uniqueness on the
compact additive quotient under the volume and dilation normalizations.
-/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Oscillation Filter
open scoped Classical nonZeroDivisors
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "Af" => FiniteAdeleRing (𝓞 F) F
local notation "V" => InfinitePlace F
local notation "J" => FractionalIdeal (𝓞 F)⁰ F

theorem tt_period_finite {K : Set (A × Aˣ)} (hk : IsCompact K)
    (f : Af → ℂ) (hf : Continuous f) (hs : HasCompactSupport f) :
    ∃ (I : Ideal (𝓞 F)) (B : ℝ), I ≠ 0 ∧ 0 ≤ B ∧
      ∀ p ∈ K, ∀ x : F, let a := f ((algebraMap F Af x + p.1.2) * p.2.val.2)
      ‖a‖ ≤ B ∧ (a ≠ 0 → x ∈ (1:J)/(I:J)) := by
  have ht : IsCompact (tsupport f) := hs
  obtain ⟨B,hB⟩ := ht.exists_bound_of_continuousOn hf.continuousOn
  let g := fun q : Af × (A × Aˣ) => q.1 * (q.2.2⁻¹).val.2 - q.2.1.2
  have hg : Continuous g := (continuous_fst.mul
    (continuous_snd.comp (Units.continuous_val.comp
      (continuous_snd.comp continuous_snd).inv))).sub
        (continuous_snd.comp (continuous_fst.comp continuous_snd))
  obtain ⟨I,hi,he⟩ := tt_radial_support ((ht.prod hk).image hg)
  refine ⟨I,max B 0,hi,le_max_right _ _,?_⟩
  intro p hp x a
  by_cases ha : a = 0
  · simp [ha]
  have hz : (algebraMap F Af x + p.1.2) * p.2.val.2 ∈ tsupport f := subset_tsupport f ha
  refine ⟨(hB _ hz).trans (le_max_left _ _),fun _ => he _ ?_⟩
  refine ⟨(_,p),⟨hz,hp⟩,?_⟩
  change (algebraMap F Af x + p.1.2) * p.2.val.2 * (p.2⁻¹).val.2 - p.1.2 = _
  rw [mul_assoc,show p.2.val.2 * (p.2⁻¹).val.2 = (1:Af) from congrArg Prod.snd p.2.val_inv,
    mul_one,add_sub_cancel_right]

theorem tt_period_axis (dual : Bool) (h : ℕ) (hh : 2 ≤ h)
    {M δ : ℝ} (hm : 0 ≤ M) (hd : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a x u : ℝ, |x| ≤ M → δ ≤ |u| →
      ‖ttRadialAxis dual h (u * (a+x))‖ ≤ C * (max 1 |a|)^((0:ℝ)-2) := by
  let B := (2 + 2/δ^2) + (Real.exp δ * (2:ℝ) / δ^2) * ((h-1).factorial : ℝ)
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨B * (1+M)^2,by positivity,?_⟩
  intro a x u hx hu
  let t := |a+x|
  have ht : 0 ≤ t := abs_nonneg _
  have h1 := tt_radial_axis_bound hd ht
    (y:=u*(a+x)) (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hu ht) hh
  have h2 : ‖ttRadialAxis dual h (u*(a+x))‖ * (1+t)^2 ≤ B := by
    cases dual
    · exact h1.1.trans (le_add_of_nonneg_right (by positivity))
    have he : (1+t)^2 ≤ Real.exp δ * 2 / δ^2 * Real.exp (δ*t) := by
      have h3 := Real.pow_div_factorial_le_exp (δ*(1+t)) (by positivity) 2
      rw [mul_pow,div_le_iff₀ (by positivity),mul_add,mul_one,Real.exp_add] at h3
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
      convert h3 using 1
      norm_num [Nat.factorial]
      ring
    refine (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left h1.2 (by positivity)).trans
      (le_add_of_nonneg_left (by positivity))
  have hm' : max 1 |a| ≤ (1+t)*(1+M) := by
    have h3 : |a| ≤ t + |x| := by simpa [t] using abs_sub (a+x) x
    exact max_le (by nlinarith) (by nlinarith)
  rw [zero_sub,Real.rpow_neg (by positivity),Real.rpow_two,← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm' 2)
    (norm_nonneg _)).trans ?_
  rw [mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)

variable [IsTotallyReal F]

def ttPeriodWeight (I : Ideal (𝓞 F)) (x : F) : ℝ :=
  if x ∈ (1:J)/(I:J) then
    ∏ j, (max 1 |arch IsTotallyReal.isReal x j|)^((0:ℝ)-2)
  else 0

theorem tt_period_weight_sum (I : Ideal (𝓞 F)) (hi : I ≠ 0) :
    Summable (ttPeriodWeight I) := by
  let g := fun x : Fˣ => ttPeriodWeight I (x:F)
  have hp : 0 < (Ideal.absNorm I : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hi)
  have hs (x : Fˣ) (hx : g x ≠ 0) : (x:F) ∈ (1:J)/(I:J) :=
    by by_contra h; exact hx (if_neg h)
  have ht : Summable g :=
    (mixed_lattice_sum (Classical.arbitrary V) (fun _ => 1) (fun _ => zero_lt_one)
      I hp g (C:=1) (e:=0) (p:=1) zero_le_one le_rfl le_rfl (by norm_num)
      (fun x => by unfold g ttPeriodWeight; split <;> positivity) hs
      (fun x hx => by simp only [g,ttPeriodWeight,if_pos (hs x hx),mixedCoords,one_mul]; exact le_rfl)).1
  have hv : Summable (fun x : {x : F // x ≠ 0} => ttPeriodWeight I x.val) :=
    unitsEquivNeZero.summable_iff.mp ht
  have h0 : Summable (fun x : F => if x = 0 then ttPeriodWeight I 0 else 0) :=
    summable_of_ne_finset_zero (s:={0}) fun x hx => if_neg (by simpa using hx)
  refine (h0.add (summable_subtype_iff_indicator (s:={x : F | x ≠ 0})
    (f:=ttPeriodWeight I) |>.mp hv)).congr (fun x => ?_)
  by_cases hx : x = 0 <;> simp [Set.indicator,hx]

def ttPeriodSample (φ : A → ℂ) (x : F) (p : A × Aˣ) : ℂ :=
  φ ((algebraMap F A x + p.1) * p.2.val)

theorem tt_period_majorant {K : Set (A × Aˣ)} (hk : IsCompact K)
    (dual : Bool) (h : V → ℕ) (hh : ∀ j, 2 ≤ h j)
    (ε : V → ℝ) (hε : ∀ j, |ε j| = 1) (f : Af → ℂ) (hf : Continuous f)
    (hs : HasCompactSupport f) :
    ∃ g : F → ℝ, Summable g ∧ ∀ x, ∀ p ∈ K,
      ‖ttPeriodSample (ttRadialTest dual h ε f) x p‖ ≤ g x := by
  obtain ⟨I,B,hi,hB,hf'⟩ := tt_period_finite hk f hf hs
  obtain ⟨δ,hd,hd'⟩ := tt_radial_scales (hk.image continuous_snd)
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn
    (upper_proj_continuous.comp continuous_fst).continuousOn
  choose C hc hc' using fun j => tt_period_axis dual (h j) (hh j)
    (le_max_right M 0) hd
  refine ⟨_,(tt_period_weight_sum I hi).mul_left (B * ∏ j, C j),?_⟩
  intro x p hp
  have hn : 0 ≤ B * (∏ j, C j) * ttPeriodWeight I x :=
    mul_nonneg (mul_nonneg hB (prod_nonneg fun j _ => hc j))
      (by unfold ttPeriodWeight; split <;> positivity)
  let a := (algebraMap F Af x + p.1.2) * p.2.val.2
  change ‖f a * ∏ j, ttRadialAxis dual (h j)
    (ε j * realAxisCoord j ((algebraMap F A x + p.1)*p.2.val))‖ ≤ _
  by_cases ha : f a = 0
  · rw [ha,zero_mul,norm_zero]; exact hn
  obtain ⟨hb,hs'⟩ := hf' p hp x
  rw [ttPeriodWeight,if_pos (hs' ha),norm_mul,norm_prod,mul_assoc B,← prod_mul_distrib]
  refine mul_le_mul hb (prod_le_prod (fun _ _ => norm_nonneg _) ?_) (by positivity) hB
  intro j _
  have he : realAxisCoord j (algebraMap F A x) = arch IsTotallyReal.isReal x j :=
    InfinitePlace.Completion.extensionEmbedding_of_isReal_coe (IsTotallyReal.isReal j) x
  rw [map_mul,map_add,he,mul_comm (_+_),← mul_assoc]
  apply hc'
  · have hl := (norm_le_pi_norm (upperProj p.1) j).trans (hM p hp)
    rw [Real.norm_eq_abs] at hl
    exact hl.trans (le_max_left _ _)
  rw [abs_mul,hε,one_mul]
  exact hd' _ (Set.mem_image_of_mem _ hp) j

theorem tt_period_uniform {K : Set (A × Aˣ)} (hk : IsCompact K)
    (dual : Bool) (h : V → ℕ) (hh : ∀ j, 2 ≤ h j)
    (ε : V → ℝ) (hε : ∀ j, |ε j| = 1) (f : Af → ℂ) (hf : Continuous f)
    (hs : HasCompactSupport f) :
    let w := ttPeriodSample (ttRadialTest dual h ε f)
    TendstoUniformlyOn (fun t : Finset F => fun p => ∑ x ∈ t, w x p)
      (fun p => ∑' x, w x p) atTop K ∧
    TendstoUniformlyOn (fun t : Finset F => fun p => ∑ x ∈ t, ‖w x p‖)
      (fun p => ∑' x, ‖w x p‖) atTop K := by
  intro w
  obtain ⟨g,hg,hw⟩ := tt_period_majorant hk dual h hh ε hε f hf hs
  refine ⟨tendstoUniformlyOn_tsum hg hw,tendstoUniformlyOn_tsum hg ?_⟩
  intro x p hp
  rw [norm_norm]
  exact hw x p hp

theorem tt_period_continuous_adelic
    (dual : Bool) (h : V → ℕ) (hh : ∀ j, 2 ≤ h j)
    (ε : V → ℝ) (hε : ∀ j, |ε j| = 1) (f : Af → ℂ) (hf : Continuous f)
    (hs : HasCompactSupport f) :
    let w := ttPeriodSample (ttRadialTest dual h ε f)
    ∀ p : A × Aˣ, Summable (fun x => ‖w x p‖) ∧
      ContinuousAt (fun q => ∑' x, w x q) p ∧
      ContinuousAt (fun q => ∑' x, ‖w x q‖) p := by
  letI := adelic_local F
  letI : T2Space A := by
    unfold AdeleRing InfiniteAdeleRing IsDedekindDomain.FiniteAdeleRing
    infer_instance
  letI : LocallyCompactSpace Aˣ := (mixed_units_closed (M:=A)).locallyCompactSpace
  intro w p
  obtain ⟨K,hk,hp⟩ := exists_compact_mem_nhds p
  obtain ⟨g,hg,hw⟩ := tt_period_majorant hk dual h hh ε hε f hf hs
  have hc : Continuous (ttRadialTest dual h ε f) :=
    (hf.comp continuous_snd).mul (continuous_finset_prod univ fun j _ =>
      (tt_radial_axis_continuous _ (hh j) dual).comp (continuous_const.mul
        ((continuous_apply j).comp upper_proj_continuous)))
  have hm (x : F) : Continuous (w x) := hc.comp ((continuous_const.add continuous_fst).mul
    (Units.continuous_val.comp continuous_snd))
  refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x =>
    hw x p (mem_of_mem_nhds hp)) hg,
    (continuousOn_tsum (fun x => (hm x).continuousOn) hg hw).continuousAt hp,?_⟩
  exact (continuousOn_tsum (fun x => (hm x).norm.continuousOn) hg
    (fun x q hq => by rw [norm_norm]; exact hw x q hq)).continuousAt hp

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel fieldMeas addA
  axisAction axisConst axisMeas axisInv
local notation "ι" => algebraMap F A
local notation "Ψ" => (mixedDomainChar (F:=F) mixedTraceChar)

def ttPeriodPhase (x : Af) := ∏ᶠ w : FinitePlace F, mixedTraceChar w (x w.maximalIdeal)

theorem tt_period_phase_continuous : Continuous (ttPeriodPhase (F:=F)) := by
  have he : ttPeriodPhase (F:=F) = fun x : Af => Ψ (0,x) := by
    funext x
    have hz (j : V) : archCoord j ((0 : InfiniteAdeleRing F) j) = 0 := map_zero _
    simp [mixedDomainChar,ttPeriodPhase,hz,charOne]
  rw [he]
  exact trace_character_continuous.comp (continuous_const.prodMk continuous_id)

def ttAdelicPeriod (φ : A → ℂ) (z : Aˣ) (x : A) :=
  ∑' a : F, ttPeriodSample φ a (x,z)

omit [IsTotallyReal F] in
theorem tt_period_adelic_invariant (φ : A → ℂ) (z : Aˣ) (a : F) (x : A) :
    ttAdelicPeriod φ z (ι a + x) = ttAdelicPeriod φ z x := by
  unfold ttAdelicPeriod ttPeriodSample
  simpa only [show ∀ c : F, (Equiv.addRight a) c = c+a from fun _ => rfl,map_add,add_assoc] using
    (Equiv.addRight a).tsum_eq (fun b : F => φ ((ι b + x) * z.val))

variable [Countable F]
theorem tt_period_coefficient
    (ν : Measure Af) [SigmaFinite ν] [IsLocallyFiniteMeasure ν]
    [(ttRadialAdditive ν).IsAddLeftInvariant] {s : Set A}
    (hs : IsAddFundamentalDomain F s (ttRadialAdditive ν))
    (h : V → ℕ) (hh : ∀ j, 2 ≤ h j)
    (ε : V → ℝ) (hε : ∀ j, |ε j| = 1) (f : Af → ℂ) (hf : Continuous f)
    (hfs : HasCompactSupport f) (z : Aˣ)
    (scale : (ttRadialAdditive ν).map (fun x => x * (z⁻¹).val) =
      ENNReal.ofReal (mellinNorm z) • ttRadialAdditive ν) (a : F) :
    (∫ x in s, Ψ (ι a*x) * ttAdelicPeriod (ttRadialTest false h ε f) z⁻¹ x ∂ttRadialAdditive ν) =
      (mellinNorm z : ℂ) * ttRadialTest true h ε (ttRadialDual ν ttPeriodPhase f h)
        (ι a * z.val) := by
  let μ := ttRadialAdditive ν
  let H := fun x => Ψ (x * (ι a * z.val)) * ttRadialTest false h ε f x
  let D := fun x : A => x * (z⁻¹).val
  have hd : Measurable D := (continuous_id.mul continuous_const).measurable
  have hi : Integrable H μ ∧ (∫ x, H x ∂μ) = ttRadialTest true h ε
      (ttRadialDual ν ttPeriodPhase f h) (ι a * z.val) :=
    tt_radial_adelic_transform ν ttPeriodPhase f tt_period_phase_continuous hf hfs h hh ε hε _
  have him : Integrable H (μ.map D) := by
    rw [show μ.map D = _ from scale]
    exact hi.1.smul_measure ENNReal.ofReal_ne_top
  have he : (fun x => Ψ (ι a*x) * ttRadialTest false h ε f (D x)) = H ∘ D := by
    funext x
    have e : D x * (ι a * z.val) = ι a*x := by
      unfold D
      rw [mul_mul_mul_comm, show (z⁻¹).val * z.val = 1 from z.inv_val, mul_one, mul_comm]
    simp only [Function.comp_apply,H,e]
  have hp (b : F) (x : A) : Ψ (ι a * (b +ᵥ x)) = Ψ (ι a*x) := by
    change Ψ (ι a * (ι b + x)) = _
    rw [add_comm,trace_frequency_period]
  have hu := unfold_twist hs (fun x => Ψ (ι a*x)) (fun x => ttRadialTest false h ε f (D x))
    hp (he.symm ▸ him.comp_measurable hd)
  refine hu.trans ?_
  rw [he]
  refine (integral_map hd.aemeasurable him.aestronglyMeasurable).symm.trans ?_
  rw [show μ.map D = _ from scale,
    integral_smul_measure,ENNReal.toReal_ofReal (mellinNorm_pos z).le,hi.2,
    Complex.real_smul]

theorem tt_period_synthesis {μ : Measure A} [μ.IsAddLeftInvariant] {s : Set A}
    [IsFiniteMeasure (μ.restrict s)] (hs : IsAddFundamentalDomain F s μ)
    (vol : (μ.restrict s).real Set.univ = 1) (c : F → ℂ) (hc : Summable c) :
    let G := fun x : A => ∑' a, c a * star (Ψ (ι a*x))
    Continuous G ∧ (∀ b : F, ∀ x, G (ι b + x) = G x) ∧ G 0 = ∑' a, c a ∧
      ∀ a, (∫ x in s, Ψ (ι a*x) * G x ∂μ) = c a := by
  intro G
  have hn := (mixed_global_trace (Classical.arbitrary V)).2.2.2.1
  refine ⟨continuous_iff_continuousOn_univ.mpr (continuousOn_tsum (fun a =>
    (continuous_const.mul (trace_character_continuous.comp
      (continuous_const.mul continuous_id)).star).continuousOn) hc.norm ?_),?_,?_,?_⟩
  · intro a x _
    simp [norm_mul,hn]
  · intro b x
    unfold G
    rw [add_comm]
    simp only [trace_frequency_period]
  · have h0 : Ψ 0 = 1 := by simpa using mixed_trace_diagonal (0:F)
    simp [G,h0]
  intro a
  let L := fun (b : F) (x : A) => c b * (Ψ (ι a*x) * star (Ψ (ι b*x)))
  have hi (b : F) : Integrable (L b) (μ.restrict s) :=
    (trace_orthogonality hs a b).1.const_mul _
  have hu : Summable (fun b => ∫ x in s, ‖L b x‖ ∂μ) := by
    refine hc.norm.congr fun b => ?_
    simp [L,norm_mul,hn,integral_const,vol]
  have he (x : A) : Ψ (ι a*x) * G x = ∑' b, L b x := by
    unfold G
    rw [← tsum_mul_left]
    exact tsum_congr fun b => mul_left_comm _ _ _
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm hi hu,tsum_eq_single a]
  · unfold L
    rw [integral_const_mul,(trace_orthogonality hs a a).2,if_pos rfl,vol,Complex.ofReal_one,mul_one]
  intro b hb
  unfold L
  rw [integral_const_mul,(trace_orthogonality hs a b).2,if_neg (Ne.symm hb),mul_zero]


/-- Poisson for the radial tests, using Fourier uniqueness on the compact
additive quotient and the change-of-variables law for additive Haar measure. -/
theorem tt_period_poisson
    (ν : Measure Af) [SigmaFinite ν] [IsLocallyFiniteMeasure ν]
    [(ttRadialAdditive ν).IsAddLeftInvariant] {s : Set A}
    (hs : IsAddFundamentalDomain F s (ttRadialAdditive ν))
    (vol : ((ttRadialAdditive ν).restrict s).real Set.univ = 1)
    (unique : ∀ P Q : A → ℂ, Continuous P → Continuous Q →
      (∀ a : F, ∀ x, P (ι a+x) = P x) → (∀ a : F, ∀ x, Q (ι a+x) = Q x) →
      (∀ a : F, (∫ x in s, Ψ (ι a*x) * P x ∂ttRadialAdditive ν) =
        ∫ x in s, Ψ (ι a*x) * Q x ∂ttRadialAdditive ν) → P = Q)
    (h : V → ℕ) (hh : ∀ j, 2 ≤ h j)
    (ε : V → ℝ) (hε : ∀ j, |ε j| = 1) (f : Af → ℂ) (hf : Continuous f)
    (hfs : HasCompactSupport f)
    (hg : Continuous (ttRadialDual ν ttPeriodPhase f h))
    (hgs : HasCompactSupport (ttRadialDual ν ttPeriodPhase f h))
    (z : Aˣ) (scale : (ttRadialAdditive ν).map (fun x => x * (z⁻¹).val) =
      ENNReal.ofReal (mellinNorm z) • ttRadialAdditive ν) :
    (mellinNorm z : ℂ) * (∑' a : F, ttRadialTest true h ε
      (ttRadialDual ν ttPeriodPhase f h) (ι a * z.val)) =
        ∑' a : F, ttRadialTest false h ε f (ι a * (z⁻¹).val) := by
  letI : IsFiniteMeasure ((ttRadialAdditive ν).restrict s) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,volume_one_iff.mp vol]
    exact ENNReal.one_lt_top⟩
  let c := fun a : F => (mellinNorm z : ℂ) * ttRadialTest true h ε
      (ttRadialDual ν ttPeriodPhase f h) (ι a * z.val)
  have hc : Summable c :=
    (tt_radial_full_sum true h hh ε hε _ hg hgs z).1.mul_left _
  obtain ⟨hQ,hper,hQ0,hcoeff⟩ := tt_period_synthesis hs vol c hc
  let φ := ttRadialTest false h ε f
  have hcont : Continuous (fun p => ∑' a : F, ttPeriodSample φ a p) :=
    continuous_iff_continuousAt.mpr fun p =>
      (tt_period_continuous_adelic false h hh ε hε f hf hfs p).2.1
  have hP : Continuous (ttAdelicPeriod φ z⁻¹) := hcont.comp (continuous_id.prodMk continuous_const)
  have he := unique _ _ hP hQ (tt_period_adelic_invariant φ z⁻¹) hper fun a =>
    (tt_period_coefficient ν hs h hh ε hε f hf hfs z scale a).trans (hcoeff a).symm
  have hp := (congrFun he 0).trans hQ0
  simpa only [c,φ,ttAdelicPeriod,ttPeriodSample,add_zero,tsum_mul_left] using hp.symm

end QuadraticTwists.Hilbert.Hecke
