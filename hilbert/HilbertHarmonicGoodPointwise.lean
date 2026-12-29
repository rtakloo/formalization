import HilbertHarmonicArchRealization
import HilbertHarmonicGoodIntegral
import HilbertHarmonicDegreeCommute

/-! §22, line 5097. Transfer the degree-one eigenrelation to the
continuous representative by comparing a finite sum of translates. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter
open scoped Classical
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "m" => finitePGLHaar ℚ
local notation "Ω" => traceVolume (finitePGLHaar ℚ) ν
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) ν)
local notation "R" => traceRight (finitePGLHaar ℚ) ν
local notation "Q" => TraceQuotient ℚ
local notation "Λ" => MonoidHom.range (diagonalPGL ℚ)
local notation "G" => TraceGroup ℚ

theorem harmonic_finite_pointwise (z : H) (φ : Q → ℂ)
    (hc : Continuous φ) (ha : ⇑z =ᵐ[Ω] φ)
    (a : ℕ → G) (b : G) (s : Finset ℕ) (c : ℂ)
    (eq : (∑ j ∈ s, R (a j) z) + R b z = c • z) (x : Q) :
    (∑ j ∈ s, φ (quotientRight Λ (a j) x)) + φ (quotientRight Λ b x) = c * φ x := by
  have trans (g : G) : ⇑(R g z) =ᵐ[Ω] fun y => φ (quotientRight Λ g y) := by
    have hp : MeasurePreserving (quotientRight Λ g) Ω Ω :=
      quotientRight_preserving Λ ((finitePGLHaar ℚ).prod (Measure.pi ν)) g
    filter_upwards [traceRight_ae m ν g z,hp.quasiMeasurePreserving.ae ha] with y h h₁
    exact h.trans h₁
  have hs (t : Finset ℕ) :
      ⇑(∑ j ∈ t, R (a j) z) =ᵐ[Ω] fun y => ∑ j ∈ t, φ (quotientRight Λ (a j) y) := by
    induction t using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℂ 2 Ω
    | @insert j t hj ih =>
      simp only [Finset.sum_insert hj]
      exact (Lp.coeFn_add _ _).trans ((trans (a j)).add ih)
  have h : ⇑((∑ j ∈ s, R (a j) z) + R b z) =ᵐ[Ω]
      fun y => (∑ j ∈ s, φ (quotientRight Λ (a j) y)) + φ (quotientRight Λ b y) :=
    (Lp.coeFn_add _ _).trans ((hs s).add (trans b))
  rw [eq] at h
  have cont (g : G) : Continuous (fun y => φ (quotientRight Λ g y)) :=
    hc.comp ((quotientRight_joint Λ).comp (continuous_const.prodMk continuous_id))
  exact congrFun (Measure.eq_of_ae_eq
    (h.symm.trans ((Lp.coeFn_smul c z).trans (ha.const_smul c)))
    ((continuous_finset_sum s (fun j _ => cont (a j))).add (cont b))
    (continuous_const.smul hc)) x

variable (w : FinitePlace ℚ)
local notation "J" => (fun g => ((ttFiniteInsert w g,1) : TraceGroup ℚ))
local notation "U" => LocalPGL (fieldAt w)

theorem harmonic_good_pointwise (M : Ideal (𝓞 ℚ)) (n : ℕ)
    (v : KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) M)
    (φ : Q → ℂ) (hc : Continuous φ) (ha : ⇑v.val =ᵐ[Ω] φ)
    (away : localExponent M w = 0) (p : ℕ) (hp : p.Prime) (hw : harmonicRatNorm w = p)
    (l : ℂ) (eigen : harmonicDegreeOne w ν v.val = ((Real.sqrt p:ℂ)*l) • v.val) :
    harmonicTranslateLaw (harmonicUpperAxis n φ) p ((p:ℂ)^(2*n+1))
      ((p:ℂ)^n * (Real.sqrt p : ℂ) * l) := by
  have lev (b : FinitePGL ℚ) (hb : b ∈ KLLevelSet M) (x : Q) :
      φ (quotientRight Λ (b,1) x) = φ x := by
    have h := harmonic_finite_pointwise ν v.val φ hc ha (fun _ => 1) (b,1) ∅ 1
      (by simpa using v.property.2 b hb) x
    simpa using h
  have fix (g k : U) (hk : k ∈ unitAt w) : R (J (g*k)) v.val = R (J g) v.val := by
    have hu : ttFiniteInsert w k ∈ KLLevelSet M := by
      intro j
      by_cases h : j = w
      · subst j
        rwa [tt_finsert_same,away,kOneImage_zero]
      rw [tt_finsert_other _ _ h]
      exact harmonic_kl_one M j
    rw [harmonic_level_insert_mul,traceRight_mul,v.property.2 _ hu]
  unfold harmonicDegreeOne at eigen
  rw [harmonic_good_integral w p hp hw (fun g => R (J g) v.val) fix] at eigen
  apply harmonic_good_local M φ lev n p hp l
  rw [← show w = harmonicRatPlace p from
    (harmonic_rat_inverse w).symm.trans (congrArg harmonicRatPlace hw)]
  intro x
  have h := harmonic_finite_pointwise ν v.val φ hc ha
    (fun j => J (harmonicGoodAt w j p (by exact_mod_cast hp.ne_zero)))
    (J (harmonicGoodAt w 0 (p:ℚ)⁻¹ (inv_ne_zero (by exact_mod_cast hp.ne_zero))))
    (Finset.range p) _ eigen x
  have hs : (Real.sqrt p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.2 (by exact_mod_cast hp.pos)).ne'
  rw [h,mul_assoc,inv_mul_cancel_left₀ hs]

theorem harmonic_good_realized (M : Ideal (𝓞 ℚ)) (hM : M ≠ 0) (n : ℕ)
    (v : KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) M)
    (away : localExponent M w = 0) (l : ℂ)
    (eigen : harmonicDegreeOne w ν v.val =
      ((Real.sqrt (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ):ℂ)*l) • v.val) :
    let u : harmonicFiniteSmooth ν (fun _ => 2*n+1) :=
      ⟨v.val,harmonic_level_incl ν (fun _ => 2*n+1) M hM v.property⟩
    let p := harmonicRatNorm w
    harmonicTranslateLaw (harmonicUpperAxis n (harmonicRealization ν (fun _ => 2*n+1) u))
      p ((p:ℂ)^(2*n+1)) ((p:ℂ)^n * (Real.sqrt p : ℂ) * l) := by
  intro u p
  exact harmonic_good_pointwise ν w M n v _
    (harmonicRealization ν (fun _ => 2*n+1) u).continuous
    (harmonic_realization_ae ν (fun _ => 2*n+1) u)
    away p (harmonic_rat_prime w) rfl l eigen

end QuadraticTwists.Hilbert.Hecke
