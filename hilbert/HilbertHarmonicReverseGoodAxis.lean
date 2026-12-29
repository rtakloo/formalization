import HilbertHarmonicGaussScalar
import HilbertHarmonicPacketEigen
import HilbertHarmonicNormalizedCuspImage
import HilbertHarmonicTranslateConverse

/-! §22, line 5097. Recover the good-prime Fourier coefficient from an adelized
level vector in a specified irreducible summand. The upper axis can be any
nonzero scalar multiple of the normalized classical form. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Function.Periodic
open scoped Classical
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 250000

local notation "P" => FinitePlace ℚ
local notation "m₀" => finitePGLHaar ℚ
local notation "Forms" => ({z : ℂ // 0 < Complex.im z} → ℂ)

/-- Level invariance and the local slices determine the unramified labels and
the classical coefficients on the same vector, independently of its scale. -/
theorem harmonic_reverse_good_axis
    (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
    (N n : ℕ) (f : Forms) (b : ℕ → ℂ)
    (new : harmonicNormalizedCusp N (2*(n+2)) f b)
    (A : Ideal (𝓞 ℚ))
    (lev : ∀ w : P, localExponent A w = N.factorization (harmonicRatNorm w))
    (M : ∀ w : P, TracePlace w (mixedTraceChar w)
      (localExponent (differentIdeal ℤ (𝓞 ℚ)) w))
    (J : ∀ w, MixedFamily w (M w)) (σ : ∀ w, (M w).D.Ω)
    (T : Submodule ℂ (Lp ℂ 2 (traceVolume m₀ ν)))
    (red : harmonicReducing ν T)
    (irr : ∀ Y, Y ≤ T → Y ≠ ⊥ → harmonicReducing ν Y → Y = T)
    (slice : ∀ w, harmonicHasSlice w (M w) m₀ ν T (σ w))
    (v : KLFixed ν (harmonicArchSpace ν (fun _ => 2*(n+1)+1)) A)
    (mem : v.val ∈ T)
    (φ : TraceQuotient ℚ → ℂ) (hc : Continuous φ)
    (ha : ⇑v.val =ᵐ[traceVolume m₀ ν] φ)
    (c : ℂ) (cn : c ≠ 0)
    (axis : ∀ z : {z : ℂ // 0 < z.im}, harmonicUpperAxis (n+1) φ z.val = c * f z)
    (p : ℕ) (hp : p.Prime) (good : ¬ p ∣ N) :
    let w := harmonicRatPlace p
    ((J w).label (σ w)).1 = 0 ∧
      b p = (p:ℂ)^(n+1) * (Real.sqrt p:ℂ) *
        (harmonicEigen w (M w) (J w) (σ w):ℂ) := by
  intro w
  let a := fun m => if m = 0 then (0:ℂ) else c * b m
  have h0 : a 0 = 0 := if_pos rfl
  have hs : ∀ z : ℂ, 0 < z.im →
      HasSum (fun m => a m * qParam 1 z ^ m) (harmonicUpperAxis (n+1) φ z) := by
    intro z hz
    let u := fun m : ℕ => a m * qParam 1 z ^ m
    have tail : HasSum (fun m => u (m+1)) (harmonicUpperAxis (n+1) φ z) := by
      rw [show harmonicUpperAxis (n+1) φ z = c * f ⟨z,hz⟩ from axis ⟨z,hz⟩]
      convert (new.2.2.1 ⟨z,hz⟩).mul_left c using 1
      funext m
      have pow : qParam 1 z ^ (m+1) = Complex.exp (2*Real.pi*Complex.I*((m:ℂ)+1)*z) := by
        unfold qParam
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      simp only [u,a,Nat.succ_ne_zero,if_false,pow,mul_assoc]
    rw [hasSum_nat_add_iff] at tail
    simpa only [u,Finset.sum_range_one,h0,zero_mul,add_zero,zero_add] using tail
  have ne : v.val ≠ 0 := by
    intro h
    rw [h] at ha
    have zero : φ = (fun _ => (0:ℂ)) :=
      Measure.eq_of_ae_eq (ha.symm.trans (Lp.coeFn_zero ℂ 2 _)) hc continuous_const
    have van : a = 0 := by
      apply harmonic_translate_unique a h0
      intro z hz
      simpa only [zero,harmonicUpperAxis,mul_zero] using hs z hz
    exact cn (by simpa [a,new.2.1] using congrFun van 1)
  have hw : harmonicRatNorm w = p := (harmonic_rat_place p hp).2
  have away : localExponent A w = 0 := by
    rw [lev,hw,Nat.factorization_eq_zero_of_not_dvd good]
  have sph := harmonic_gauss_level_fixed ν w (n+1) A v away
  have unram := harmonic_slice_unramified w ν (M w) (J w) (σ w) T red irr
    (slice w) ⟨v.val,mem,sph,ne⟩
  refine ⟨unram,?_⟩
  obtain ⟨z,hz,fz,nz,he⟩ :=
    harmonic_slice_new_eigen w ν (M w) (J w) (σ w) T (slice w) unram
  have all := (harmonic_cartan_occurrence w ν (M w) (J w) (σ w) unram T z hz nz fz he).2
  let q := (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
  have hq : 0 < q := by
    change (0:ℝ) < (harmonicRatNorm w:ℝ)
    rw [hw]
    exact_mod_cast hp.pos
  have scale : ((q:ℂ)+1)*((J w).x (σ w):ℂ) =
      (Real.sqrt q:ℂ)*(harmonicEigen w (M w) (J w) (σ w):ℂ) := by
    have hr := Real.sqrt_pos.mpr hq
    rw [← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_mul,← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    rw [harmonicEigen,← mul_assoc,mul_add,← pow_two,Real.sq_sqrt hq.le,mul_inv_cancel₀ hr.ne']
  have eigen : harmonicDegreeOne w ν v.val =
      ((Real.sqrt p:ℂ)*(harmonicEigen w (M w) (J w) (σ w):ℂ)) • v.val := by
    refine (all red.1 red.2 (fun Y h hn cl inv => irr Y h hn ⟨cl,inv⟩) _ mem sph).trans ?_
    have eq : q = (p:ℝ) := congrArg Nat.cast hw
    rw [show Real.sqrt p = Real.sqrt q by rw [eq],← scale]
  have law := harmonic_good_pointwise ν w A (n+1) v φ hc ha away p hp hw
    (harmonicEigen w (M w) (J w) (σ w):ℂ) eigen
  have eq := (harmonic_translate_converse _ a h0 hs p hp.pos _ _).mp law 1 one_pos
  simp only [mul_one,if_neg hp.not_dvd_one,mul_zero,add_zero,a,if_neg hp.ne_zero,
    if_neg one_ne_zero,new.2.1] at eq
  exact mul_left_cancel₀ cn (eq.trans (mul_comm _ c))

end QuadraticTwists.Hilbert.Hecke
