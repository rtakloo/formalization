import Manin.HomLocalFourier

/-! Proposition 13.1, local measures. The self-dual additive Haar measure at a finite place,
for the character of the global trace, gives the local integers volume N(d_v)^(-1/2). Here
self-dual means Fourier inversion for every locally constant function of compact support. -/
namespace Manin
open IsDedekindDomain MeasureTheory
open scoped NumberField Topology

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

/-- Membership in the coset c + π^(-m) O_v is stable near every point. -/
theorem hom_local_coset_nhds (x : v.adicCompletion K) (m : ℤ) :
    {y | y - x ∈ homLocalBall v m} ∈ 𝓝 x := by
  refine ((hom_local_ball_open v m).preimage (continuous_id.sub continuous_const)).mem_nhds ?_
  change x - x ∈ homLocalBall v m
  rw [sub_self]
  exact (homLocalBall v m).zero_mem

/-- The indicator of a coset is locally constant. -/
theorem hom_local_coset_constant (c : v.adicCompletion K) (m : ℤ) :
    IsLocallyConstant (homLocalCoset v c m) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  filter_upwards [hom_local_coset_nhds v x m] with y hy
  refine hom_local_coset_congr v ?_
  rw [← sub_add_sub_cancel y x c]
  exact (homLocalBall v m).add_mem_cancel_left hy

/-- The indicator of a coset has compact support. -/
theorem hom_local_coset_support (c : v.adicCompletion K) (m : ℤ) :
    HasCompactSupport (homLocalCoset v c m) := by
  refine HasCompactSupport.intro
    ((hom_local_ball_compact v m).image (continuous_id.add (continuous_const (y := c))))
    fun x hx => if_neg fun h => hx ⟨x - c, h, sub_add_cancel x c⟩

/-- A locally constant function of compact support is constant on the cosets of one
fractional module. -/
theorem hom_local_uniform {f : v.adicCompletion K → ℂ} (hf : IsLocallyConstant f)
    (hc : HasCompactSupport f) :
    ∃ m : ℤ, ∀ x y, y - x ∈ homLocalBall v m → f y = f x := by
  have h1 (x : v.adicCompletion K) : ∃ n : ℕ, ∀ y, y - x ∈ homLocalBall v (-(n : ℤ)) →
      f y = f x := hom_local_ball_basis v ((IsLocallyConstant.iff_eventually_eq f).mp hf x)
  choose n hn using h1
  obtain ⟨t, _, ht⟩ := hc.isCompact.elim_nhds_subcover
    (fun x => {y | y - x ∈ homLocalBall v (-(n x : ℤ))}) fun x _ => hom_local_coset_nhds v x _
  have hS {x y : v.adicCompletion K} (hx : x ∈ tsupport f)
      (hy : y - x ∈ homLocalBall v (-((t.sup n : ℕ) : ℤ))) : f y = f x := by
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (ht hx)
    have hle : -((t.sup n : ℕ) : ℤ) ≤ -(n i : ℤ) := by
      have h := Finset.le_sup (f := n) hi
      omega
    have h2 := (homLocalBall v _).add_mem (hom_local_ball_mono v hle hy) hxi
    rw [sub_add_sub_cancel] at h2
    exact (hn i y h2).trans (hn i x hxi).symm
  refine ⟨-((t.sup n : ℕ) : ℤ), fun x y hy => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact hS hx hy
  by_cases hy' : y ∈ tsupport f
  · refine (hS hy' ?_).symm
    have h := (homLocalBall v _).neg_mem hy
    rwa [neg_sub] at h
  · rw [image_eq_zero_of_nmem_tsupport hx, image_eq_zero_of_nmem_tsupport hy']

/-- A locally constant function of compact support is a finite combination of indicators of
cosets of one fractional module. -/
theorem hom_local_coset_sum {f : v.adicCompletion K → ℂ} (hf : IsLocallyConstant f)
    (hc : HasCompactSupport f) : ∃ (m : ℤ) (T : Finset (v.adicCompletion K)),
      ∀ x, f x = ∑ t ∈ T, f t * homLocalCoset v t m x := by
  classical
  obtain ⟨m, hm⟩ := hom_local_uniform v hf hc
  obtain ⟨T, _, hT⟩ := hc.isCompact.elim_nhds_subcover
    (fun x => {y | y - x ∈ homLocalBall v m}) fun x _ => hom_local_coset_nhds v x _
  let q : v.adicCompletion K → v.adicCompletion K ⧸ homLocalBall v m := QuotientAddGroup.mk
  have hq {x y : v.adicCompletion K} : q x = q y ↔ y - x ∈ homLocalBall v m := by
    refine QuotientAddGroup.eq.trans ?_
    rw [neg_add_eq_sub]
  let r : v.adicCompletion K → v.adicCompletion K := fun x => Quotient.out (q x)
  have hr (x : v.adicCompletion K) : q (r x) = q x := Quotient.out_eq _
  refine ⟨m, T.image r, fun x => ?_⟩
  have hx : f (r x) * homLocalCoset v (r x) m x = f x := by
    have h := hq.mp (hr x)
    rw [homLocalCoset, if_pos h, mul_one, hm _ _ h]
  rw [Finset.sum_eq_single (r x), hx]
  · intro t ht hne
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ht
    rw [homLocalCoset, if_neg, mul_zero]
    intro h
    refine hne ?_
    have h1 := (hr s).symm.trans (hq.mpr h)
    exact congrArg Quotient.out h1
  · intro hn
    rw [hx]
    refine image_eq_zero_of_nmem_tsupport fun hs => hn ?_
    obtain ⟨s, hs', hxs⟩ := Set.mem_iUnion₂.mp (hT hs)
    exact Finset.mem_image.mpr ⟨s, hs', congrArg Quotient.out (hq.mpr hxs)⟩

variable [MeasurableSpace (v.adicCompletion K)] [BorelSpace (v.adicCompletion K)]
    (μ : Measure (v.adicCompletion K)) [μ.IsAddHaarMeasure]

/-- For a locally constant function of compact support the double Fourier transform at x is
vol(O_v) vol(D_v^(-1)) times the value at -x. -/
theorem hom_local_double_fourier {f : v.adicCompletion K → ℂ} (hf : IsLocallyConstant f)
    (hc : HasCompactSupport f) (x : v.adicCompletion K) :
    Fourier.fourierIntegral (homLocalCharacter v) μ
      (Fourier.fourierIntegral (homLocalCharacter v) μ f) x =
        ((μ.real (v.adicCompletionIntegers K : Set (v.adicCompletion K)) *
          μ.real (homLocalInverseDifferent v) : ℝ) : ℂ) * f (-x) := by
  obtain ⟨m, T, hT⟩ := hom_local_coset_sum v hf hc
  have h1 (w : v.adicCompletion K) : Fourier.fourierIntegral (homLocalCharacter v) μ f w =
      ∑ t ∈ T, f t * Fourier.fourierIntegral (homLocalCharacter v) μ (homLocalCoset v t m) w := by
    simp only [Fourier.fourierIntegral_def, ← integral_const_mul]
    rw [← integral_finset_sum]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [Circle.smul_def, smul_eq_mul]
      rw [hT y, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    · intro t _
      refine (hom_local_coset_integrable v μ t w m (f t)).congr
        (Filter.Eventually.of_forall fun y => ?_)
      simp only [Circle.smul_def, smul_eq_mul]
      ring
  have h2 : Fourier.fourierIntegral (homLocalCharacter v) μ
      (Fourier.fourierIntegral (homLocalCharacter v) μ f) x =
        ∑ t ∈ T, f t * Fourier.fourierIntegral (homLocalCharacter v) μ
          (Fourier.fourierIntegral (homLocalCharacter v) μ (homLocalCoset v t m)) x := by
    rw [Fourier.fourierIntegral_def]
    simp only [Fourier.fourierIntegral_def (homLocalCharacter v) μ
      (Fourier.fourierIntegral (homLocalCharacter v) μ (homLocalCoset v _ m)),
      ← integral_const_mul]
    rw [← integral_finset_sum]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [Circle.smul_def, smul_eq_mul]
      rw [h1 y, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    · intro t _
      refine (hom_local_coset_integrable v μ 0 (x + t) (homLocalExponent v - m)
        (f t * μ.real (homLocalBall v m))).congr (Filter.Eventually.of_forall fun y => ?_)
      have h3 : -(y * (x + t)) = -(y * x) + -(y * t) := by ring
      simp only [Circle.smul_def, smul_eq_mul]
      rw [hom_local_coset_fourier, h3, AddChar.map_add_eq_mul, Circle.coe_mul]
      ring
  rw [h2, hT (-x), Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hom_local_coset_double]
  ring

/-- Fourier inversion holds for an additive Haar measure at v exactly when the volume of the
local integers is N(d_v)^(-1/2). -/
theorem hom_local_self_dual_iff :
    (∀ f : v.adicCompletion K → ℂ, IsLocallyConstant f → HasCompactSupport f → ∀ x,
      Fourier.fourierIntegral (homLocalCharacter v) μ
        (Fourier.fourierIntegral (homLocalCharacter v) μ f) x = f (-x)) ↔
    μ.real (v.adicCompletionIntegers K : Set (v.adicCompletion K)) = homLocalVolume v := by
  rw [← hom_local_normal_iff]
  constructor
  · intro h
    have h1 := h _ (hom_local_coset_constant v 0 0) (hom_local_coset_support v 0 0) 0
    have h2 : homLocalCoset v 0 0 (-0) = 1 := by
      refine if_pos ?_
      rw [neg_zero, sub_zero]
      exact (homLocalBall v 0).zero_mem
    rw [hom_local_coset_double, h2, mul_one] at h1
    exact_mod_cast h1
  · intro h f hf hc x
    rw [hom_local_double_fourier v μ hf hc, h, Complex.ofReal_one, one_mul]

omit μ [μ.IsAddHaarMeasure] in
/-- There is exactly one self-dual additive Haar measure at a finite place. -/
theorem hom_local_self_dual_unique : ∃! μ : Measure (v.adicCompletion K),
    μ.IsAddHaarMeasure ∧ ∀ f : v.adicCompletion K → ℂ, IsLocallyConstant f →
      HasCompactSupport f → ∀ x, Fourier.fourierIntegral (homLocalCharacter v) μ
        (Fourier.fourierIntegral (homLocalCharacter v) μ f) x = f (-x) := by
  have h (μ : Measure (v.adicCompletion K)) : (μ.IsAddHaarMeasure ∧
      ∀ f : v.adicCompletion K → ℂ, IsLocallyConstant f → HasCompactSupport f → ∀ x,
        Fourier.fourierIntegral (homLocalCharacter v) μ
          (Fourier.fourierIntegral (homLocalCharacter v) μ f) x = f (-x)) ↔
      (μ.IsAddHaarMeasure ∧
        μ.real (v.adicCompletionIntegers K : Set (v.adicCompletion K)) *
          μ.real (homLocalInverseDifferent v) = 1) := by
    refine and_congr_right fun hμ => ?_
    haveI := hμ
    rw [hom_local_self_dual_iff, hom_local_normal_iff]
  simp only [h]
  exact hom_local_normal_unique v

end Manin
