import HilbertIdealPoisson
import HilbertTTBoxCounting
import HilbertUnfold
import Mathlib.Analysis.Fourier.AddCircleMulti

/-! §27 lines 6403–6433. Periodize the actual compact packet
on the embedded ideal, and unfold its coefficients at every
trace-dual frequency. The period convention is in cycles. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Oscillation Real Filter Topology
open scoped Classical nonZeroDivisors ContDiff
set_option maxHeartbeats 1800000

theorem tt_packet_compact {ι : Type} [Fintype ι] {L C : ι → ℝ} {b : ℕ}
    (a : ∀ j, LocalAxis (L j) (C j) b) (W : ι → ℝ) (hw : ∀ j, 0 < W j) :
    Continuous (packet a W) ∧ HasCompactSupport (packet a W) := by
  have h (j : ι) : Continuous (wave (a j).p * (a j).f) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ tsupport (a j).f
    · have hp := ((a j).regular x hx).continuousAt
      exact (((Complex.continuous_ofReal.continuousAt.comp hp).mul
        continuousAt_const).cexp).mul (a j).smooth.continuous.continuousAt
    apply (continuousAt_const (y:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [hy]
  constructor
  · unfold packet
    apply continuous_finset_prod _ (f:=fun j (x : ι → ℝ) => (wave (a j).p * (a j).f) (x j/W j))
    intro j _
    exact (h j).comp (show Continuous (fun x : ι → ℝ => x j / W j) by fun_prop)
  · apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi (fun j => (show IsCompact (tsupport (a j).f) from
        (a j).compact).image (continuous_id.mul (continuous_const (y:=W j)))))
    intro x hx j _
    refine ⟨x j/W j,subset_closure ?_,div_mul_cancel₀ _ (hw j).ne'⟩
    intro he
    exact hx (prod_eq_zero (mem_univ j) (by simp [he]))

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "e₀" => arch IsTotallyReal.isReal
local notation "J" => FractionalIdeal (𝓞 F)⁰ F
local notation "X" => (InfinitePlace F → ℝ)

def ttArchMap (I : J) : groupOf I →+ X where
  toFun z := e₀ z.val
  map_zero' := by ext; simp [arch]
  map_add' := by intros; ext; simp [arch]

def ttArchEquiv (I : J) : groupOf I ≃+ (ttArchMap I).range :=
  AddMonoidHom.ofInjective (f:=ttArchMap I) (by
    intro z w h
    let v : V := Classical.arbitrary V
    exact Subtype.ext ((InfinitePlace.embedding_of_isReal
      (IsTotallyReal.isReal v)).injective (congrFun h v)))

def ttPeriod (I : J) (f : X → ℂ) (x : X) := ∑' z : groupOf I, f (e₀ z.val + x)

theorem tt_period_invariant (I : J) (f : X → ℂ) (x : X) (a : (ttArchMap I).range) :
    ttPeriod I f (a.val+x) = ttPeriod I f x := by
  obtain ⟨b,rfl⟩ := (ttArchEquiv I).surjective a
  refine (tsum_congr (fun z : groupOf I => ?_)).trans
    ((Equiv.addRight b).tsum_eq (fun z : groupOf I => f (e₀ z.val+x)))
  change f (ttArchMap I z + (ttArchMap I b + x)) = f (ttArchMap I (z+b) + x)
  rw [map_add,add_assoc]

theorem tt_period_continuous (I : J) (f : X → ℂ) (hf : Continuous f)
    (hc : HasCompactSupport f) : Continuous (ttPeriod I f) := by
  obtain ⟨M,hM⟩ := (show IsCompact (tsupport f) from hc).exists_bound_of_continuousOn
    (continuous_id : Continuous (fun x : X => x)).continuousOn
  obtain ⟨_,_,hl⟩ := tt_lattice_symmetric I
  rw [continuous_iff_continuousAt]
  intro x
  let R := |M| + (1+‖x‖)
  obtain ⟨u,hu,_⟩ := hl (fun _ => R) (fun _ => by unfold R; positivity)
  let s := u.preimage (fun z : groupOf I => z.val) Subtype.val_injective.injOn
  have he : ttPeriod I f =ᶠ[𝓝 x] fun y => ∑ z ∈ s, f (e₀ z.val + y) := by
    filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
    apply tsum_eq_sum
    intro z hz
    by_contra h
    have hn : ‖e₀ z.val+y‖ ≤ M := hM _ (subset_closure h)
    have hy' : ‖y‖ ≤ 1+‖x‖ := by
      rw [Metric.mem_ball,dist_eq_norm] at hy
      linarith [norm_sub_norm_le y x]
    have hz' : ‖e₀ z.val‖ ≤ R := by
      unfold R
      have ht := norm_sub_le (e₀ z.val+y) y
      rw [add_sub_cancel_right] at ht
      linarith [le_abs_self M]
    apply hz
    rw [mem_preimage,hu]
    exact ⟨z.property,fun v => by simpa using (norm_le_pi_norm (e₀ z.val) v).trans hz'⟩
  exact (continuous_finset_sum s (fun z _ =>
    hf.comp (continuous_const.add continuous_id))).continuousAt.congr_of_eventuallyEq he

def ttCycle (ξ x : X) : ℂ :=
  Complex.exp ((↑(-2*π*(∑ v, ξ v*x v)) : ℂ)*Complex.I)

theorem tt_cycle_dual (I : Jˣ) (ξ : groupOf (FractionalIdeal.dual ℤ ℚ I.val))
    (z : (ttArchMap I.val).range) (x : X) :
    ttCycle (e₀ ξ.val) (z.val+x) = ttCycle (e₀ ξ.val) x := by
  obtain ⟨a,ha⟩ := z.property
  obtain ⟨n,hn⟩ := (dual_dot IsTotallyReal.isReal I ξ.val).mp ξ.property a.val a.property
  rw [← ha]
  change ttCycle (e₀ ξ.val) (e₀ a.val+x) = _
  simp only [ttCycle,Pi.add_apply,mul_add,sum_add_distrib,← hn,Complex.ofReal_add,
    add_mul,Complex.exp_add]
  rw [show (↑(-2*π*(n:ℝ)):ℂ)*Complex.I = (↑(-n:ℤ):ℂ)*(2*π*Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I,one_mul]

theorem tt_period_coeff (I : Jˣ) [Countable (ttArchMap I.val).range]
    (D : Set X) (hd : IsAddFundamentalDomain (ttArchMap I.val).range D volume)
    (f : X → ℂ) (hf : Continuous f) (hc : HasCompactSupport f)
    (ξ : groupOf (FractionalIdeal.dual ℤ ℚ I.val)) :
    (∫ x in D, ttCycle (e₀ ξ.val) x * ttPeriod I.val f x) = transform f (e₀ ξ.val) := by
  have he (x : X) : ttPeriod I.val f x = ∑' z : (ttArchMap I.val).range, f (z +ᵥ x) :=
    (ttArchEquiv I.val).toEquiv.tsum_eq (fun z : (ttArchMap I.val).range => f (z +ᵥ x))
  simp_rw [he]
  have hχ : Continuous (ttCycle (e₀ ξ.val)) := by unfold ttCycle; fun_prop
  have hi : Integrable (fun x => ttCycle (e₀ ξ.val) x * f x) :=
    (hχ.mul hf).integrable_of_hasCompactSupport hc.mul_left
  exact unfold_twist hd _ f (tt_cycle_dual I ξ) hi

open UnitAddTorus

theorem tt_period_inversion (I : Jˣ) [Countable (ttArchMap I.val).range]
    (D : Set X) (hd : IsAddFundamentalDomain (ttArchMap I.val).range D volume)
    (q : X → UnitAddTorus V) (hq : IsQuotientMap q) (hq0 : q 0 = 0)
    (hk : ∀ x y, q x = q y → x-y ∈ (ttArchMap I.val).range)
    (hv : Measure.map q (volume.restrict D) = ENNReal.ofReal (idealCov I) • Measure.pi (fun _ : V => (AddCircle.haarAddCircle : Measure UnitAddCircle)))
    (e : (V → ℤ) ≃ groupOf (FractionalIdeal.dual ℤ ℚ I.val))
    (he : ∀ n x, mFourier (-n) (q x) = ttCycle (e₀ (e n).val) x)
    {L C : V → ℝ} {b : ℕ} (a : ∀ j, LocalAxis (L j) (C j) b)
    (W : V → ℝ) (hw : ∀ j, 0 < W j)
    (hs : Summable (fun ξ : groupOf (FractionalIdeal.dual ℤ ℚ I.val) =>
      transform (packet a W) (e₀ ξ.val)/(idealCov I:ℂ))) :
    HasSum (fun ξ : groupOf (FractionalIdeal.dual ℤ ℚ I.val) =>
      transform (packet a W) (e₀ ξ.val)/(idealCov I:ℂ))
      (∑' x : groupOf I.val, packet a W (e₀ x.val)) := by
  obtain ⟨hf,hc⟩ := tt_packet_compact a W hw
  let f := packet a W
  let g := fun t => ttPeriod I.val f (Function.surjInv hq.surjective t)
  have hg (x : X) : g (q x) = ttPeriod I.val f x := by
    let y := Function.surjInv hq.surjective (q x)
    have hy : q y = q x := Function.surjInv_eq hq.surjective _
    have h := tt_period_invariant I.val f x ⟨y-x,hk _ _ hy⟩
    change ttPeriod I.val f ((y-x)+x) = _ at h
    rw [sub_add_cancel] at h
    exact h
  let u : C(UnitAddTorus V, ℂ) := ⟨g,hq.continuous_iff.mpr
    (by rw [show g ∘ q = ttPeriod I.val f from funext hg]; exact tt_period_continuous I.val f hf hc)⟩
  let c := fun ξ : groupOf (FractionalIdeal.dual ℤ ℚ I.val) =>
    transform f (e₀ ξ.val)/(idealCov I:ℂ)
  have hcoeff (n : V → ℤ) : mFourierCoeff u n = c (e n) := by
    have hi := integral_map (μ:=volume.restrict D) hq.continuous.measurable.aemeasurable
      ((mFourier (-n)).continuous.mul u.continuous).aestronglyMeasurable
    rw [hv,integral_smul_measure,ENNReal.toReal_ofReal (idealCov_pos I).le,
      Complex.real_smul] at hi
    simp only [he,show ∀ x, u (q x) = ttPeriod I.val f x from hg,
      tt_period_coeff I D hd f hf hc] at hi
    apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (idealCov_pos I).ne')).mpr
    rw [mul_comm]
    simpa only [mFourierCoeff,smul_eq_mul] using hi
  have hs' : Summable (mFourierCoeff u) :=
    (show Summable (fun n => c (e n)) from e.summable_iff.mpr hs).congr
      (fun n => (hcoeff n).symm)
  have hu : u 0 = ∑' x : groupOf I.val, f (e₀ x.val) := by
    have h := hg 0
    rw [hq0] at h
    simpa only [ttPeriod,add_zero] using h
  have hj := hasSum_mFourier_series_apply_of_summable hs' 0
  rw [hu] at hj
  apply e.hasSum_iff.mp
  simpa only [hcoeff,mFourier,ContinuousMap.coe_mk,Pi.zero_apply,fourier_eval_zero,
    prod_const_one,smul_eq_mul,mul_one,c,f,Function.comp_def] using hj

end QuadraticTwists.Hilbert.Hecke
