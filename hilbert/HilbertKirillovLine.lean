import HilbertKirillovTransport
import HilbertLocalInversion

/-! §§23–25. Local relative inputs for the exceptional factors.
We use Michel–Venkatesh §3.2 (3.8) for the trace-character realization,
§§3.1.2 and 3.1.5 for its measure, and the unipotent action of
Schmidt, Some remarks on local newforms for GL(2), §2.4, (48).
The scalar test transform and the identification of its conjugated
matrix values are data. Lean's inner product is linear in slot two. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped ComplexConjugate Classical
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "μv" => localHaar w.maximalIdeal
attribute [local instance] localMeas localBorel localProper hHaar

/-- W gives representatives in the trace-character model. Pointwise
action is required only for the smooth vector h, not general L² data. -/
structure KirillovModel (τ : K → ℂ) (d : ℕ) where
  P : LocalPlancherel
  iA : Integrable P.A P.pl
  Δ : K
  delta : ‖Δ‖ = q^d
  N : K → P.G
  W : ∀ σ, P.X σ → K → ℂ
  ν : Measure K
  inv : ∀ a : K, a ≠ 0 → MeasurePreserving (fun y => a*y) ν ν
  density : ν.restrict (unitShell w) =
    ENNReal.ofReal ((Real.sqrt (q^d))⁻¹ * (1-q⁻¹)⁻¹) • (μv).restrict (unitShell w)
  isometry : ∀ σ u v, inner (𝕜:=ℂ) u v = ∫ y, conj (W σ u y) * W σ v y ∂ν
  vector : ∀ σ, normalizedKirillov (Real.sqrt (q^d)) Δ (W σ (P.h σ)) =
    (unitShell w).indicator (fun _ => 1)
  action : ∀ σ b y, W σ (P.ρ σ (N b)⁻¹ (P.h σ)) y =
    τ (-b*y) * W σ (P.h σ) y

variable {τ : fieldAt w → ℂ} {d : ℕ} (M : KirillovModel (F:=F) w τ d)

theorem kirillov_coefficient (σ : M.P.Ω) (x : K) :
    inner (𝕜:=ℂ) (M.P.h σ) (M.P.ρ σ (M.N (-(x/M.Δ)))⁻¹ (M.P.h σ)) =
      unitAverage w τ x := by
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hpos := zero_lt_one.trans hq
  have hd : M.Δ ≠ 0 := norm_pos_iff.mp (M.delta.symm ▸ (pow_pos hpos d))
  let c := Real.sqrt (q^d)
  have hc : 0 < c := Real.sqrt_pos.mpr (pow_pos hpos d)
  let U := M.W σ (M.P.h σ)
  let V := M.W σ (M.P.ρ σ (M.N (-(x/M.Δ)))⁻¹ (M.P.h σ))
  have hu : normalizedKirillov c M.Δ U = (unitShell w).indicator (fun _ => 1) := M.vector σ
  have hv (y) : V y = τ (x/M.Δ*y) * U y := by
    unfold V U
    rw [M.action,neg_neg]
  have he (y) : conj (normalizedKirillov c M.Δ U y) * normalizedKirillov c M.Δ V y =
      (unitShell w).indicator (fun z => τ (x*z)) y := by
    rw [kirillov_action c hd τ x V U hv, hu]
    by_cases hy : y ∈ unitShell w <;> simp [hy]
  have hs : MeasurableSet (unitShell w) := by
    rw [shell_diff]
    exact Metric.isClosed_closedBall.measurableSet.diff Metric.isClosed_closedBall.measurableSet
  have hz := sub_pos.mpr (inv_lt_one_of_one_lt₀ hq)
  rw [M.isometry,← kirillov_transport hc hd M.ν (M.inv M.Δ hd) U V]
  simp_rw [he]
  rw [integral_indicator hs,kirillov_density hc _ M.ν μv _ M.density,integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.mpr hz).le,Complex.real_smul]
  rfl

theorem kirillov_profile (t : LocalTests F)
    (hn : ∀ x, exceptionalLine t w x = M.P.f (M.N (-(x/M.Δ)))) (x : K) :
    exceptionalLine t w x = (∫ σ, M.P.A σ ∂M.P.pl) * unitAverage w τ x := by
  rw [hn,local_inversion]
  simp_rw [kirillov_coefficient w M _ x,integral_mul_const]

theorem kirillov_diagonal (h : BallConductor (F:=F) w τ d) (ht : Continuous τ)
    (t : LocalTests F) (hn : ∀ x, exceptionalLine t w x = M.P.f (M.N (-(x/M.Δ)))) :
    (∫ x, τ (-x) * exceptionalLine t w x ∂μv) =
      (↑(q^d * (1-q⁻¹)⁻¹):ℂ) * ∫ σ, M.P.A σ ∂M.P.pl :=
  exceptional_from_profile w h ht t _ (kirillov_profile w M t hn)

end QuadraticTwists.Hilbert.Hecke
