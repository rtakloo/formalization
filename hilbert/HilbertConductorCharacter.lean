import HilbertExceptionalLine
import HilbertGlobalCharacter

/-! §§24–25. The local conductor forces continuity and unit norm.
Additivity of the global character then needs only its product formula. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Filter
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
attribute [local instance] localMeas localBorel localProper hHaar
variable {τ : fieldAt w → ℂ} {d : ℕ}

theorem conductor_character (h : BallConductor (F:=F) w τ d) :
    Continuous τ ∧ ∀ z, ‖τ z‖ = 1 := by
  have hq : 0 < q := by
    exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have h0 := h.trivial 0 (by rw [norm_zero]; positivity)
  have hc : Continuous τ := by
    rw [continuous_iff_continuousAt]
    intro x
    apply (continuousAt_const (y:=τ x)).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds x (pow_pos hq d)] with y hy
    have e := h.trivial (y-x) (by rw [Metric.mem_ball,dist_eq_norm] at hy; exact hy.le)
    simpa [e] using h.add (y-x) x
  have hb (x) : ‖τ x‖ ≤ 1 := by
    by_contra! hx
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0:K) ‖x‖).exists_bound_of_continuousOn hc.continuousOn
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt C hx
    have e (m : ℕ) : τ (m • x) = (τ x)^m := by
      induction m with
      | zero => simp [h0]
      | succ m ih => rw [succ_nsmul,h.add,ih,pow_succ]
    have hle := hC (n • x) (by rw [Metric.mem_closedBall,dist_zero_right]; exact IsUltrametricDist.norm_nsmul_le x n)
    rw [e,norm_pow] at hle
    exact (not_le_of_gt hn) hle
  refine ⟨hc,fun x => le_antisymm (hb x) ?_⟩
  calc
    1 = ‖τ x‖ * ‖τ (-x)‖ := by rw [← norm_mul,← h.add,add_neg_cancel,h0,norm_one]
    _ ≤ ‖τ x‖ := mul_le_of_le_one_right (norm_nonneg _) (hb (-x))

variable [IsTotallyReal F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F

theorem conductor_add (E : Finset P) (τ : ∀ w : P, fieldAt w → ℂ)
    (d : P → ℕ) (hc : ∀ w, BallConductor (F:=F) w (τ w) (d w))
    (h0 : ∀ w ∉ E, d w = 0) (ψ : U → ℂ)
    (hp : ∀ y, ψ y = (∏ᶠ w, τ w (y.2 w.maximalIdeal)) * ∏ j, charOne (archCoord j (y.1 j)))
    (x y : U) : ψ (x+y) = ψ x * ψ y := by
  have hs (z : U) : (Function.mulSupport fun w => τ w (z.2 w.maximalIdeal)).Finite := by
    refine (E.finite_toSet.union (integral_cofinite (z,0))).subset ?_
    intro v hv
    by_cases h : v ∈ E
    · exact Or.inl h
    exact Or.inr fun hx => hv ((hc v).trivial _ (by rw [h0 v h,pow_zero]; exact (completion_le _ _).mpr hx.1))
  have he (j) : charOne (archCoord j ((x+y).1 j)) =
      charOne (archCoord j (x.1 j)) * charOne (archCoord j (y.1 j)) := by
    change charOne (archCoord j (x.1 j+y.1 j)) = _
    rw [map_add]
    simp only [charOne,Complex.ofReal_add,mul_add,add_mul,Complex.exp_add]
  have hf (v : P) : τ v ((x+y).2 v.maximalIdeal) =
      τ v (x.2 v.maximalIdeal) * τ v (y.2 v.maximalIdeal) := (hc v).add _ _
  rw [hp,hp,hp]
  simp_rw [he,hf]
  rw [finprod_mul_distrib (hs x) (hs y),prod_mul_distrib,mul_mul_mul_comm]

end QuadraticTwists.Hilbert.Hecke
