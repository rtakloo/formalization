import HilbertUnitTransform

/-! §§23–25. Fourier integral of the exceptional unipotent line. -/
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

theorem twisted_shell {τ : fieldAt w → ℂ} {d : ℕ}
    (h : BallConductor (F:=F) w τ d) (ht : Continuous τ) :
    (∫ x, τ (-x) * (∫ y in unitShell w, τ (x*y) ∂μv) ∂μv) = (↑(q^d):ℂ) := by
  let f := fun x : K => τ (-x)
  let B := fun i : ℕ => Metric.closedBall (0:K) (q^i)
  have hm (i) : MeasurableSet (B i) := Metric.isClosed_closedBall.measurableSet
  have hi (i) : Integrable ((B i).indicator f) μv :=
    (ContinuousOn.integrableOn_compact (isCompact_closedBall (0:K) _)
      (ht.comp continuous_neg).continuousOn).integrable_indicator (hm i)
  have he (x) : τ (-x) * (∫ y in unitShell w, τ (x*y) ∂μv) =
      (B d).indicator f x - (B (d+1)).indicator f x * (↑(q⁻¹):ℂ) := by
    rw [shell_fourier w h ht,mul_sub]
    simp only [B,f,Set.indicator,Metric.mem_closedBall,dist_zero_right]
    split_ifs <;> ring
  have h1 := ball_constant w f (q^d) (fun x hx => h.trivial (-x) (by rwa [norm_neg]))
  have h2 : ∫ x in B (d+1), f x ∂μv = 0 := by
    obtain ⟨y,hy,hn⟩ := h.witness
    exact ball_cancel w f (fun x y => by unfold f; rw [neg_add,h.add]) _
      ⟨-y,by rwa [norm_neg],by unfold f; rwa [neg_neg]⟩
  simp_rw [he]
  rw [integral_sub (hi d) ((hi _).mul_const _),integral_mul_const,
    integral_indicator (hm _),integral_indicator (hm _),h2,zero_mul,sub_zero]
  rw [large_radius] at h1
  exact h1

def unitAverage (τ : fieldAt w → ℂ) (x : K) : ℂ :=
  (↑((1-q⁻¹)⁻¹):ℂ) * ∫ y in unitShell w, τ (x*y) ∂μv

theorem exceptional_from_profile {τ : fieldAt w → ℂ} {d : ℕ}
    (h : BallConductor (F:=F) w τ d) (ht : Continuous τ)
    (t : LocalTests F) (B : ℂ)
    (hp : ∀ x, exceptionalLine t w x = B * unitAverage w τ x) :
    (∫ x, τ (-x) * exceptionalLine t w x ∂μv) =
      (↑(q^d * (1-q⁻¹)⁻¹):ℂ) * B := by
  have he (x : K) : τ (-x) * exceptionalLine t w x =
      B * (↑((1-q⁻¹)⁻¹):ℂ) * (τ (-x) * (∫ y in unitShell w, τ (x*y) ∂μv)) := by
    rw [hp,unitAverage]
    ring
  simp_rw [he]
  rw [integral_const_mul,twisted_shell w h ht,Complex.ofReal_mul]
  ring

end QuadraticTwists.Hilbert.Hecke
