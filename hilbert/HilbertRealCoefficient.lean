import HilbertRealRadial

/-! §24, v1 lines 5475–5487. Local discrete series data in the
conventions of Knightly–Li §3.2, (8), (16). The overline before (16)
is essential. Lean's inner product is linear in the second variable.
The formal degree is relative to the indicated Haar measure modulo
the center. It does not include the Fourier normalization. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Complex
open scoped ComplexConjugate InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

def lowestCoeff (ρ : RealPGL → X ≃ₗᵢ[ℂ] X) (v : X) (g : RealPGL) := ⟪v,ρ g v⟫_ℂ

/-- Discrete series coefficient formula and the equal-vector case
of formal-degree orthogonality. The coefficient is given on lifts,
with its phase before conjugation by the test. -/
structure LowestInput (μ : Measure RealPGL) (n : ℕ) (ρ : RealPGL → X ≃ₗᵢ[ℂ] X)
    (v : X) : Prop where
  haar : μ.IsHaarMeasure
  weight : 3 ≤ n
  even : Even (n+1)
  rep : ∀ g h u, ρ (g*h) u = ρ g (ρ h u)
  cont : ∀ u, Continuous (fun g => ρ g u)
  unit : ‖v‖ = 1
  pos : ∀ g : RealMatˣ, 0 < g.val.det →
    lowestCoeff ρ v (realClass g) =
      (g.val.det:ℂ)^((n+1)/2) * (-2*I)^(n+1) / (conj (realDen g.val))^(n+1)
  neg : ∀ g : RealMatˣ, g.val.det < 0 → lowestCoeff ρ v (realClass g) = 0
  orth : (∫ g, ‖lowestCoeff ρ v g‖^2 ∂μ) = ‖v‖^4 / realDegree n

theorem realDegree_pos {n : ℕ} (hn : 3 ≤ n) : 0 < realDegree n := by
  have hp : 0 < n := by omega
  unfold realDegree
  positivity

theorem sqrt_det_weight {n : ℕ} (even : Even (n+1)) {a : ℝ} (ha : 0 < a) :
    (Real.sqrt a:ℂ)^(n+1) = (a:ℂ)^((n+1)/2) := by
  have he : 2*((n+1)/2) = n+1 := Nat.mul_div_cancel' even.two_dvd
  calc
    _ = (Real.sqrt a:ℂ)^(2*((n+1)/2)) := congrArg _ he.symm
    _ = _ := by rw [pow_mul,← ofReal_pow,Real.sq_sqrt ha.le]

variable {μ : Measure RealPGL} {n : ℕ} {ρ : RealPGL → X ≃ₗᵢ[ℂ] X} {v : X}

theorem lowest_projector (H : LowestInput μ n ρ v) (g : RealPGL) :
    realTestPGL n H.even g = (realDegree n:ℂ) * conj (lowestCoeff ρ v g) := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective g
  rw [show QuotientGroup.mk a = realClass a from rfl,realTest_lift,realProjector]
  rcases lt_or_gt_of_ne (real_det_ne a) with hd|hd
  · rw [if_neg (not_lt.mpr hd.le),H.neg a hd,map_zero,mul_zero]
  rw [if_pos hd,H.pos a hd,sqrt_det_weight H.even hd]
  simp only [realDegree,ofReal_div,ofReal_mul,ofReal_natCast,ofReal_ofNat,map_div₀,
    map_mul,map_pow,map_neg,map_ofNat,conj_I,conj_ofReal,starRingEnd_self_apply]
  unfold realDen
  ring

end QuadraticTwists.Hilbert.Hecke
