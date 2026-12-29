import HilbertMaskBalls

/-! §23. Compact Fourier inversion on functions supported on the
integer ring. On a function constant modulo the radius q⁻ʳ ball,
the inverse transform only requires the radius qʳ ball. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "μv" => localHaar w.maximalIdeal
attribute [local instance] localMeas localBorel localProper hHaar
variable {ψ : fieldAt w → ℂ}

def inverseMask (ψ f : K → ℂ) (y : K) := ∫ u, f u * ψ (-u*y) ∂μv

theorem inverse_constant (h : BallConductor (F:=F) w ψ 0) (f : K → ℂ)
    (hs : ∀ x, f x ≠ 0 → ‖x‖ ≤ 1) : IsLocallyConstant (inverseMask w ψ f) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro y
  filter_upwards [Metric.closedBall_mem_nhds y zero_lt_one] with z hz
  unfold inverseMask
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  by_cases hu : f u = 0
  · rw [hu,zero_mul,zero_mul]
  rw [Metric.mem_closedBall,dist_eq_norm] at hz
  have e : ψ (-u*(z-y)) = 1 := h.trivial _ (by
    rw [norm_mul,norm_neg,pow_zero]
    exact mul_le_one₀ (hs u hu) (norm_nonneg _) hz)
  have h' := h.add (-u*(z-y)) (-u*y)
  rw [← mul_add,sub_add_cancel,e,one_mul] at h'
  rw [h']

theorem inverse_inner (h : BallConductor (F:=F) w ψ 0) (f : K → ℂ)
    (r : ℕ) (hr : ∀ x y, ‖y‖ ≤ (q^r)⁻¹ → f (x+y) = f x) (x : K) :
    (∫ u, f u * (∫ y in Metric.closedBall (0:K) (q^r), ψ ((x-u)*y) ∂μv) ∂μv) = f x := by
  have hq : 0 < q := by
    exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  rw [← integral_add_left_eq_self _ x]
  let B := Metric.closedBall (0:K) (q^r)⁻¹
  have he (v : K) : f (x+v) * (∫ y in Metric.closedBall (0:K) (q^r), ψ ((x-(x+v))*y) ∂μv) =
      B.indicator (fun _ => f x * (↑(q^r):ℂ)) v := by
    simp only [inverse_ball w h,show x-(x+v) = -v by abel,norm_neg,B,Set.indicator,
      Metric.mem_closedBall,dist_zero_right]
    split
    · rename_i hv
      rw [hr _ _ hv]
    rw [mul_zero]
  simp_rw [he]
  rw [integral_indicator Metric.isClosed_closedBall.measurableSet,setIntegral_const,
    Complex.real_smul,tiny_radius,Complex.ofReal_inv]
  have hz : (↑(q^r):ℂ) ≠ 0 := by exact_mod_cast (pow_pos hq r).ne'
  rw [mul_comm (f x),inv_mul_cancel_left₀ hz]

theorem mask_inversion (h : BallConductor (F:=F) w ψ 0) (f : K → ℂ) (hf : IsLocallyConstant f)
    (hs : ∀ x, f x ≠ 0 → ‖x‖ ≤ 1) :
    ∃ g : K → ℂ, Continuous g ∧ HasCompactSupport g ∧
      ∀ x, (∫ y, g y * ψ (x*y) ∂μv) = f x := by
  have hq : 0 < q := by
    exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have hc : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall (0:K) 1)
    fun x hx => not_ne_iff.mp fun h' => hx (by rw [Metric.mem_closedBall,dist_zero_right]; exact hs x h')
  obtain ⟨r,hr⟩ := uniform_mask w f hf hc
  let B := Metric.closedBall (0:K) (q^r)
  have hb : IsClopen B :=
    ⟨Metric.isClosed_closedBall,IsUltrametricDist.isOpen_closedBall _ (pow_pos hq r).ne'⟩
  have hk : IsCompact B := isCompact_closedBall _ _
  let g := B.indicator (inverseMask w ψ f)
  refine ⟨g,hb.continuous_indicator (inverse_constant w h f hs).continuous,
    HasCompactSupport.intro hk (fun y hy => by simp [g,hy]),?_⟩
  intro x
  haveI : IsFiniteMeasure ((μv).restrict B) :=
    isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  obtain ⟨hψ,hn⟩ := conductor_character w h
  have hi : Integrable (Function.uncurry fun y u => f u * ψ ((x-u)*y))
      (((μv).restrict B).prod μv) := by
    have hi := (integrable_const (μ:=(μv).restrict B) (1:ℂ)).mul_prod
      (hf.continuous.integrable_of_hasCompactSupport (μ:=μv) hc)
    have he : Continuous (Function.uncurry fun y u => f u * ψ ((x-u)*y)) :=
      (hf.continuous.comp continuous_snd).mul (hψ.comp
        ((continuous_const.sub continuous_snd).mul continuous_fst))
    exact hi.mono he.aestronglyMeasurable (Eventually.of_forall fun z => by
      simp [Function.uncurry,norm_mul,hn])
  have he (y) : g y * ψ (x*y) =
      B.indicator (fun t => ∫ u, f u * ψ ((x-u)*t) ∂μv) y := by
    by_cases hy : y ∈ B
    · rw [show g y = inverseMask w ψ f y from Set.indicator_of_mem hy _,Set.indicator_of_mem hy,
        inverseMask,← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with u
      rw [mul_assoc,← h.add,← add_mul,neg_add_eq_sub]
    simp [g,hy]
  simp_rw [he]
  rw [integral_indicator hb.1.measurableSet,integral_integral_swap hi]
  simp_rw [integral_const_mul]
  exact inverse_inner w h f r hr x

/-- The trace character rescaled by the inverse different generator. -/
theorem normalized_mask_inversion {τ : fieldAt w → ℂ} {d : ℕ}
    (h : BallConductor (F:=F) w τ d) (Δ : K) (hΔ : ‖Δ‖ = q^d)
    (f : K → ℂ) (hf : IsLocallyConstant f) (hs : ∀ x, f x ≠ 0 → ‖x‖ ≤ 1) :
    ∃ g : K → ℂ, Continuous g ∧ HasCompactSupport g ∧
      ∀ x, (∫ y, g y * τ (Δ*(x*y)) ∂μv) = f x :=
  mask_inversion w (normalized_conductor w h Δ hΔ) f hf hs

end QuadraticTwists.Hilbert.Hecke
