import HilbertBallCharacters

/-! §23. Fourier transform of the normalized unit shell. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory IsLocalRing Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "O" => w.maximalIdeal.adicCompletionIntegers F
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "μv" => localHaar w.maximalIdeal
attribute [local instance] localMeas localBorel localProper hHaar

structure BallConductor (τ : K → ℂ) (d : ℕ) : Prop where
  add : ∀ x y, τ (x+y) = τ x * τ y
  trivial : ∀ x, ‖x‖ ≤ q^d → τ x = 1
  witness : ∃ y, ‖y‖ ≤ q^(d+1) ∧ τ y ≠ 1



theorem ball_fourier {τ : fieldAt w → ℂ} {d : ℕ} (h : BallConductor (F:=F) w τ d) (x : K) (r : ℝ)
    (hj : q^d < ‖x‖*r → q^(d+1) ≤ ‖x‖*r) :
    (∫ y in Metric.closedBall (0:K) r, τ (x*y) ∂μv) =
      if ‖x‖ * r ≤ q^d then ((μv).real (Metric.closedBall (0:K) r):ℂ) else 0 := by
  split
  · rename_i hx
    apply ball_constant w (fun y => τ (x*y)) r
    intro y hy
    exact h.trivial (x*y) (by rw [norm_mul]; exact (mul_le_mul_of_nonneg_left hy (norm_nonneg x)).trans hx)
  rename_i hx
  have hl := lt_of_not_ge hx
  have hx' : x ≠ 0 := by
    intro he
    rw [he,norm_zero,zero_mul] at hl
    exact (not_lt_of_ge (by positivity)) hl
  obtain ⟨y,hy,hn⟩ := h.witness
  refine ball_cancel w (fun u => τ (x*u)) (fun a b => by dsimp only; rw [mul_add,h.add]) r ⟨y/x,?_,?_⟩
  · rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr hx'),mul_comm]
    exact hy.trans (hj hl)
  dsimp only; rwa [mul_div_cancel₀ _ hx']

def unitShell := {x : K | ‖x‖ = 1}

theorem shell_diff :
    unitShell w = Metric.closedBall (0:K) 1 \ Metric.closedBall (0:K) q⁻¹ := by
  ext x
  simp only [unitShell,Set.mem_setOf_eq,Set.mem_diff,Metric.mem_closedBall,dist_zero_right,
    ← norm_residue,not_lt,le_antisymm_iff]

theorem shell_fourier {τ : fieldAt w → ℂ} {d : ℕ} (h : BallConductor (F:=F) w τ d) (ht : Continuous τ) (x : K) :
    (∫ y in unitShell w, τ (x*y) ∂μv) =
      (if ‖x‖ ≤ q^d then (1:ℂ) else 0) -
      (if ‖x‖ ≤ q^(d+1) then (↑(q⁻¹):ℂ) else 0) := by
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hp := zero_lt_one.trans hq
  have hj : q^d < ‖x‖ * q⁻¹ → q^(d+1) ≤ ‖x‖ * q⁻¹ := by
    rw [← div_eq_mul_inv,lt_div_iff₀ hp,le_div_iff₀ hp,← pow_succ,← pow_succ]
    exact radius_jump w x (d+1)
  have hf : Continuous (fun y : K => τ (x*y)) := ht.comp (continuous_const.mul continuous_id)
  have hi := ContinuousOn.integrableOn_compact (μ:=μv)
    (isCompact_closedBall (0:K) 1) hf.continuousOn
  rw [shell_diff,integral_diff Metric.isClosed_closedBall.measurableSet hi
      (Metric.closedBall_subset_closedBall (inv_lt_one_of_one_lt₀ hq).le),
    ball_fourier w h x 1 (by simpa using radius_jump w x d),mul_one,unit_radius,Complex.ofReal_one,
    ball_fourier w h x q⁻¹ hj,small_radius,← div_eq_mul_inv]
  simp only [div_le_iff₀ hp,← pow_succ]

end QuadraticTwists.Hilbert.Hecke
