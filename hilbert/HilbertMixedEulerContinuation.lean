import HilbertGoodEulerProduct
import HilbertMixedShellProfiles
import HilbertSpectralReality
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! §§24–25, v1 lines 5427–5448 and 5500–5550. Identification on
a real ray determines the entire continuation. No Euler product at
the center or positivity at the center is assumed. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Filter Finset MeasureTheory
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical ComplexConjugate Topology ENNReal
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F]
variable (E : Finset (FinitePlace F))

theorem mixed_euler_half (a : {w : FinitePlace F // w ∉ E} → ℂ) (ha : ∀ w, ‖a w‖ = 1) (σ : ℝ) (hs : 1 < σ) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f {z | σ < z.re} ∧
    ∀ z : ℂ, σ < z.re → HasProd (fun w : {w : FinitePlace F // w ∉ E} =>
      (1 - a w * (Ideal.absNorm w.val.maximalIdeal.asIdeal : ℂ)^(-z))⁻¹) (f z) := by
  let U := {z : ℂ | σ < z.re}
  let q := fun w : {w : FinitePlace F // w ∉ E} => (Ideal.absNorm w.val.maximalIdeal.asIdeal : ℝ)
  let b := fun w : {w : FinitePlace F // w ∉ E} => fun z : ℂ => -(a w * (q w : ℂ)^(-z))
  let t := fun w : {w : FinitePlace F // w ∉ E} => fun z : ℂ => -Complex.log (1 + b w z)
  have hq (w) : 2 ≤ q w := by
    unfold q
    exact_mod_cast (show 2 ≤ Ideal.absNorm w.val.maximalIdeal.asIdeal from one_lt_absNorm _)
  have hp (w) : 0 < q w := by linarith [hq w]
  have bound (w) (z : ℂ) (hz : z ∈ U) : ‖b w z‖ ≤ q w ^ (-σ) ∧ q w ^ (-σ) ≤ 1/2 := by
    change σ < z.re at hz
    rw [show b w z = _ from rfl,norm_neg,norm_mul,ha,one_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos (hp w),Complex.neg_re]
    refine ⟨Real.rpow_le_rpow_of_exponent_le (by linarith [hq w]) (by linarith),?_⟩
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith [hq w] : 1 ≤ q w)
      (by linarith : -σ ≤ -1)).trans ?_
    rw [Real.rpow_neg (hp w).le,Real.rpow_one,one_div]
    exact inv_anti₀ (by norm_num) (hq w)
  have slit (w) (z) (hz : z ∈ U) : 1 + b w z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_of_norm_lt_one ((bound w z hz).1.trans_lt
      ((bound w z hz).2.trans_lt (by norm_num)))
  have dt (w) : DifferentiableOn ℂ (t w) U := by
    have db : DifferentiableOn ℂ (b w) U := by
      intro z _
      exact (((differentiableAt_id.neg.const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr (hp w).ne'))).const_mul (a w)).neg).differentiableWithinAt
    exact ((differentiableOn_const (1:ℂ) |>.add db).clog (slit w)).neg
  have dom (w) (z) (hz : z ∈ U) : ‖t w z‖ ≤ (3/2) * q w ^ (-σ) := by
    unfold t
    rw [norm_neg]
    exact (Complex.norm_log_one_add_half_le_self ((bound w z hz).1.trans (bound w z hz).2)).trans
      (mul_le_mul_of_nonneg_left (bound w z hz).1 (by norm_num))
  have sm := ((good_norm_summable (F:=F) σ hs).subtype (fun w => w ∉ E)).mul_left (3/2)
  have hd := Complex.differentiableOn_tsum_of_summable_norm sm dt
    (isOpen_lt continuous_const Complex.continuous_re) dom
  refine ⟨_,hd.cexp,?_⟩
  intro z hz
  have hsum : Summable (fun w => t w z) := .of_norm_bounded _ sm (fun w => dom w z hz)
  have h := (Complex.continuous_exp.tendsto _).comp hsum.hasSum
  apply h.congr'
  filter_upwards with s
  rw [Function.comp_apply,Complex.exp_sum]
  refine prod_congr rfl fun w _ => ?_
  rw [show t w z = _ from rfl,Complex.exp_neg,Complex.exp_log (Complex.slitPlane_ne_zero (slit w z hz))]
  simp only [b,q,Complex.ofReal_natCast,sub_eq_add_neg]

theorem mixed_real_ray_freq {f g : ℂ → ℂ} (x : ℝ) (h : ∀ y : ℝ, x < y → f y = g y) :
    ∃ᶠ z in 𝓝[≠] (x : ℂ), f z = g z := by
  have ht : Tendsto Complex.ofReal (𝓝[>] x) (𝓝[≠] (x:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨Complex.continuous_ofReal.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact Complex.ofReal_injective.ne (ne_of_gt hy)
  intro he
  obtain ⟨y,hy,hn⟩ := ((show ∀ᶠ y in 𝓝[>] x, x < y from self_mem_nhdsWithin).and (ht.eventually he)).exists
  exact hn (h y hy)

def MixedEulerRay (α : FinitePlace F → ℂˣ) (L : ℂ → ℂ) : Prop :=
  ∃ B : ℝ, ∀ x : ℝ, B < x → L x =
    ∏' w : {w : FinitePlace F // w ∉ E}, goodEuler w.val (α w.val) (α w.val : ℂ)⁻¹ x

theorem mixed_ray_product (α : FinitePlace F → ℂˣ) (ha : ∀ w ∉ E, ‖(α w:ℂ)‖ = 1)
    (L : ℂ → ℂ) (hf : Differentiable ℂ L) (ray : MixedEulerRay E α L)
    (z : ℂ) (hz : 1 < z.re) :
    HasProd (fun w : {w : FinitePlace F // w ∉ E} => goodEuler w.val (α w.val) (α w.val:ℂ)⁻¹ z) (L z) := by
  obtain ⟨σ,hs,hz'⟩ := exists_between hz
  let a := fun w : {w : FinitePlace F // w ∉ E} => (α w.val : ℂ)
  have h (w : {w : FinitePlace F // w ∉ E}) : ‖a w‖ = 1 := ha _ w.property
  obtain ⟨f,df,pf⟩ := mixed_euler_half E a h σ hs
  obtain ⟨g,dg,pg⟩ := mixed_euler_half E (fun w => (a w)⁻¹)
    (fun w => by rw [norm_inv,h,inv_one]) σ hs
  obtain ⟨B,hr⟩ := ray
  obtain ⟨x,hx⟩ := exists_gt (max B σ)
  obtain ⟨xb,xs⟩ := max_lt_iff.mp hx
  have ho : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have eq : L z = f z * g z := by
    refine (hf.differentiableOn.analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq
      ((df.mul dg).analyticOnNhd ho) (convex_halfSpace_re_gt σ).isPreconnected
      (show (x:ℂ) ∈ {s : ℂ | σ < s.re} from xs) (mixed_real_ray_freq x ?_) hz'
    intro y hy
    exact (hr y (xb.trans hy)).trans (((pf y (xs.trans hy)).mul (pg y (xs.trans hy))).tprod_eq)
  rw [eq]
  exact (pf z hz').mul (pg z hz')

theorem mixed_ray_unique (α : FinitePlace F → ℂˣ) {L M : ℂ → ℂ} (hl : Differentiable ℂ L)
    (hm : Differentiable ℂ M) (rl : MixedEulerRay E α L) (rm : MixedEulerRay E α M) : L = M := by
  obtain ⟨B,h⟩ := rl
  obtain ⟨C,g⟩ := rm
  funext z
  exact (hl.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_frequently_eq
    (hm.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (Set.mem_univ _)
    (mixed_real_ray_freq (max B C) (fun y hy =>
      (h y (max_lt_iff.mp hy).1).trans (g y (max_lt_iff.mp hy).2).symm)) (Set.mem_univ z)

theorem mixed_ray_real (α : FinitePlace F → ℂˣ) (ha : ∀ w ∉ E, ‖(α w:ℂ)‖ = 1)
    (L : ℂ → ℂ) (hf : Differentiable ℂ L) (ray : MixedEulerRay E α L) (x : ℝ) :
    conj (L x) = L x := by
  refine spectralReality E (fun w => (α w.val : ℂ)) (fun w => (α w.val).ne_zero)
    ?_ L hf 1 (mixed_ray_product E α ha L hf ray) x
  intro w
  rw [ww_unitary_trace _ (ha _ w.property),Complex.conj_ofReal]

theorem mixed_ray_positive (α : FinitePlace F → ℂˣ) (ha : ∀ w ∉ E, ‖(α w:ℂ)‖ = 1)
    (L : ℂ → ℂ) (hf : Differentiable ℂ L) (ray : MixedEulerRay E α L) (x : ℝ) (hx : 1 < x) :
    0 < (L x).re := by
  let a := fun w : {w : FinitePlace F // w ∉ E} => (α w.val : ℂ)
  have h (w) : ‖a w‖ = 1 := ha _ w.property
  obtain ⟨σ,hs,hx'⟩ := exists_between hx
  obtain ⟨f,_,pf⟩ := mixed_euler_half E a h σ hs
  have p := pf x hx'
  have pp := p.mul (p.map (starRingEnd ℂ) Complex.continuous_conj)
  have hp := mixed_ray_product E α ha L hf ray x hx
  obtain ⟨r,hr,pr⟩ := (good_euler_product E a h x hx).2
  have hn : L x ≠ 0 := (hp.unique pr).symm ▸ hr
  have he : L x = f x * conj (f x) := by
    apply hp.unique
    refine pp.congr_fun fun w => ?_
    have hc : conj (a w) = (a w)⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h]
      simp
    have ht := Complex.conj_cpow ((Ideal.absNorm w.val.maximalIdeal.asIdeal : ℝ) : ℂ) (-(x:ℂ))
      (by rw [Complex.arg_ofReal_of_nonneg (by positivity)]; exact Real.pi_pos.ne)
    simp only [Complex.ofReal_natCast,map_neg,Complex.conj_ofReal,map_natCast] at ht
    simp only [Function.comp_apply,map_inv₀,map_sub,map_one,map_mul,hc,← ht,goodEuler,a]
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at he
  rw [he] at hn ⊢
  rw [Complex.ofReal_re]
  exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm fun e => hn (by rw [e,Complex.ofReal_zero]))

local notation "U" => AdeleRing (𝓞 F) F
local notation "V" => InfinitePlace F


variable [IsTotallyReal F] [Countable F]
attribute [local instance] mixedIdeleMeas mixedIdeleBorel
attribute [local instance] adelicMeas adelicBorel fieldMeas localMeas localBorel
  localProper hHaar

attribute [local instance] addA axisAction axisConst axisMeas axisInv
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right

attribute [local instance] mixedUnitBorel mixedUnitCountable mixedTorusAction mixedTorusVAdd mixedPlaneAction
open Oscillation

def MixedRayInputs (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ)
    (dm : Measure (mellinClass F)) (μ : Measure U) (s : Set U)
    (E : Finset (FinitePlace F))
    (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (σ : ∀ w (hw : w ∈ E), (L w hw).D.Ω)
    (n : V → ℕ) (α : FinitePlace F → ℂˣ)
    (φ : TraceQuotient F → ℂ) (Lfin : ℂ → ℂ) : Prop :=
  let ψ := mixedDomainChar (F:=F) mixedTraceChar
  let ν₀ := fun w : {w : FinitePlace F // w ∉ E} => (ν w.val).map Units.val
  ∃ (W : ∀ w : FinitePlace F, LocalPGL (fieldAt w) → ℂ) (R : V → RealPGL → ℂ)
    (C : ℝ) (bands : ℕ → Set (mellinClass F)) (M D : ℝ),
    (∀ w (hw : w ∈ E) y (hy : y ≠ 0), W w (shiftAt w y hy) =
      whittakerAt w (L w hw) (σ w hw) ((L w hw).h (σ w hw)) y) ∧
    (∀ v y hy, R v (mellinDiag y hy) = lowestWhittaker ((n v+1)/2) y) ∧
    (∀ w ∉ E, MixedSphericalTable w (W w) (α w)) ∧
    MixedEulerRay E α Lfin ∧
    Differentiable ℂ (mellinPeriod dm φ) ∧ Differentiable ℂ Lfin ∧
    (∀ r : ℂ, (∀ g : TraceGroup F, whittakerAxis ψ μ s φ g =
        r * ((∏ᶠ w, W w (g.1 w)) * ∏ v, R v (g.2 v))) →
      ∀ z : ℂ, C < z.re →
        mellinPeriod dm φ (z - 1/2) = r * mellinProduct E mixedTraceChar L W R ν₀ (z - 1/2)) ∧
    (∃ r : ℂ, ∀ g : TraceGroup F, whittakerAxis ψ μ s φ g =
        r * ((∏ᶠ w, W w (g.1 w)) * ∏ v, R v (g.2 v))) ∧
    AEStronglyMeasurable (fun y => φ (mellinPoint (F:=F) y)) dm ∧
    (⋃ k, bands k) = Set.univ ∧ (∀ k, MeasurableSet (bands k)) ∧
    0 ≤ D ∧ (∀ k, dm (bands k) ≤ ENNReal.ofReal M) ∧
    ∀ k, ∀ y ∈ bands k, ‖φ (mellinPoint (F:=F) y)‖ ≤ D * (1/2 : ℝ)^k


set_option maxHeartbeats 9000000 in
theorem mixed_ray_estimate {ι : Type} (v : V)
    (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) (ρ : Measure ℝˣ)
    [∀ w, (ν w).IsHaarMeasure] [ρ.IsHaarMeasure]
    (ξ : Measure Uˣ) [ξ.IsHaarMeasure]
    (h : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (hm : ξ (mixedIdeleStd F) = (∏ _v : V, ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)))
    (hr : ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (u : Set Uˣ) (hu : IsAddFundamentalDomain (Additive Fˣ) u ξ)
    (μ : Measure U) [μ.IsAddHaarMeasure] [μ.Regular]
    (s : Set U)
    (axis : IsAddFundamentalDomain F s μ)
    (ha : μ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
    (bad : Finset (FinitePlace F))
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ bad)
    (data : ∀ w ∈ bad, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (family : ∀ w hw, MixedFamily w (data w hw)) {ε : ℝ} (hε : 0 < ε) :
    let S := mixedPrimeSet bad
    let bad_eq := fun w => (mixed_prime_mem bad w).symm
    let τ := mixedTraceChar (F:=F)
    let ψ := mixedDomainChar τ
    let dm := (ξ.restrict u).map (fun y : Uˣ => (y : mellinClass F))
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : V → ℕ) (_hn : ∀ j, 3 ≤ n j) (even : ∀ j, Even (n j + 1))
      (K : ℝ) (_hK : (∏ j, mixedWeights n j) = K) (l : Finset ι)
    (component : ∀ w (hw : w ∈ bad), ι → (data w hw).D.Ω)
    (α : ι → FinitePlace F → ℂˣ)
    (_unitary : ∀ i ∈ l, ∀ w ∉ bad, ‖(α i w : ℂ)‖ = 1)
    {η : InfinitePlace F → Measure RealPGL} [∀ j, (η j).IsHaarMeasure]
    (_kl : ∀ j, Integrable (realTestPGL (n j) (even j)) (η j))
    {levels : TraceLevels bad τ data component l}
    (_hMass : ∀ w : bad, (data w.val w.property).D.μ ((levels.family w).levels 0) = 1)
    {P : PacketModel bad τ data component l (fun _ => 0)
      (fun i (q : Places S K) => 2 * (α i (goodPlace q) : ℂ).re) η n
      (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))}
    (_powers : P.AllPowers)
    (regular : P.ρ = traceRight (finitePGLHaar F) η)
    (_support : levels.wwLevel.FullSupport)
    {cusp : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))}
    (_law : KLOperatorLaw η cusp n even)
    (low : ∀ i u, P.fixedVector levels i u ∈ cusp)
    (_exhaust : KLFixed η cusp (wwLevelIdeal bad levels.R) ≤ P.fixedSpan levels)
    (_dim : FiniteDimensional ℂ ↥(KLFixed η cusp (wwLevelIdeal bad levels.R)))
    (reps : ContinuousReps (KLFixed η cusp (wwLevelIdeal bad levels.R))),
    let vec := P.shellIn levels regular (fun w => (bad_eq w).mp) low
    let evalAt := evaluation (KLFixed η cusp (wwLevelIdeal bad levels.R)) reps
    let φ := fun i y => evalAt y (vec i)
    let A := fun i => ∏ w ∈ bad, if hw : w ∈ bad then (data w hw).B.A (component w hw i) else 1
    ∀ I : Ideal (𝓞 F), 1 ≤ (Ideal.absNorm I : ℝ) → (Ideal.absNorm I : ℝ) ≤ K →
    (∀ w ∈ bad, ¬ w.maximalIdeal.asIdeal ∣ I) →
    let lam := fun i => wwEulerCoeff bad (fun w => (α i w : ℂ)) I
    let active := l.filter (fun i => (A i : ℂ) * lam i ≠ 0)

    let W := fun i => ∫ b in s, conj (ψ b) * φ i (traceAxis bad τ data b) ∂μ
    let coeff := fun i => W i / (spectralExp F : ℂ)
    ∀ Lfin : ι → ℂ → ℂ,
    (∀ i ∈ active, MixedRayInputs ν dm μ s bad data (fun w hw => component w hw i)
      n (α i) (φ i) (Lfin i)) →
    let Z := spectralSum bad n l coeff (fun i => (A i : ℂ)) (fun i => lam i * Lfin i (1/2))
    (∀ i ∈ active, (∀ x : ℝ, conj (Lfin i x) = Lfin i x) ∧
      (∀ x : ℝ, 1 < x → 0 < (Lfin i x).re)) ∧
    Z = mixedTraceIntegral ξ μ bad data u s n K I / (mixedDen bad n : ℂ) ∧
    ‖Z -
      mixedBPlus n (mixedBProduct bad τ data false) (mixedBProduct bad τ data true) *
        (↑((Ideal.absNorm I:ℝ)^(-(1:ℝ)/2)) : ℂ)‖ ≤
      C * K^(-3/2+ε) * (Ideal.absNorm I:ℝ)^(5/2+ε) := by
  intro S bad_eq τ ψ dm

  obtain ⟨C,hC,bound⟩ := mixed_shell_estimate (ι:=ι) v ν ρ ξ h hm hr u hu μ s axis ha
    bad cover data family hε
  refine ⟨C,hC,?_⟩
  intro n hn even K hK l component α unitary η hη kl levels hMass P powers regular support
    cusp law low exhaust dim reps vec ev φ A I hl hI cop lam active W coeff Lfin inputs Z

  have line (i) (hi : i ∈ active) :
      MixedShellInputs ν dm μ s bad data (fun w hw => component w hw i)
        n (α i) (φ i) (Lfin i) ∧
      (∀ x : ℝ, conj (Lfin i x) = Lfin i x) ∧ (∀ x : ℝ, 1 < x → 0 < (Lfin i x).re) := by
    obtain ⟨Wf,R,B,bands,M,D,sh,pr,tb,ray,hp,hf,rest⟩ := inputs i hi
    have hα := unitary i (mem_filter.mp hi).1
    exact ⟨⟨Wf,R,1,B,bands,M,D,sh,pr,tb,mixed_ray_product bad (α i) hα (Lfin i) hf ray,hp,hf,rest⟩,
      mixed_ray_real bad (α i) hα (Lfin i) hf ray,
      mixed_ray_positive bad (α i) hα (Lfin i) hf ray⟩
  exact ⟨fun i hi => (line i hi).2,
    bound n hn even K hK l component α unitary kl (levels:=levels) hMass (P:=P)
      powers regular support law low exhaust dim reps I hl hI cop Lfin (fun i hi => (line i hi).1)⟩

end QuadraticTwists.Hilbert.Hecke
