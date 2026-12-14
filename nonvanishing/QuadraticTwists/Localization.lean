import QuadraticTwists.Exterior
import QuadraticTwists.FiniteWindow
import QuadraticTwists.Pointwise

/-! # Local hypotheses sufficient for the square-moment saddle estimate
The analytical tasks are separated into an estimate for the exterior
modes on the retained boxes, the cost of extending candidate integrals
to the quadrant, and local Fourier data for those integrals. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.Localization
open Finset Real Sieve TraceError Transform Exterior DoublePoisson Poisson SaddleSum

variable (J : Instance) (u v : ℕ) (ξ : ℝ)

def far :=
  ∑ k ∈ Window.moduli (K J) J.D.q v ξ,
    ∑ b ∈ Window.boxes J J.D.q v ξ k, packetValue J u v k b

def partialCandidate (t : Triple) :=
  ∑ k ∈ Window.moduli (K J) J.D.q v ξ,
    ∑ b ∈ Window.boxes J J.D.q v ξ k,
      if k+1 = t.1 then cutEntry J u v t b else 0

def tails :=
  ∑ t ∈ candidatesAt J v, ‖partialCandidate J u v ξ t - fullEntry J u v t‖

theorem split (A : Formula) (hu : 0 < u) (hv : 0 < v) :
    Window.square J u v ξ =
      far J u v ξ + ∑ t ∈ candidatesAt J v, partialCandidate J u v ξ t := by
  unfold Window.square Window.finiteSum far partialCandidate
  change (∑ k ∈ Window.moduli (K J) J.D.q v ξ, ∑ b ∈ Window.boxes J J.D.q v ξ k,
    ∑' z, wave Dyadic.partition J u v k b z) = _
  rw [Finset.sum_comm (s:=candidatesAt J v),← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm (s:=candidatesAt J v),← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  exact (sub_eq_iff_eq_add.mp (packet_split J A hu hv k b).tsum_eq.symm)

theorem estimate (A : Formula) (H : MellinBounds.Inputs)
    (hk : 6 ≤ K J) (hu : 0 < u) (hv : 0 < v) :
    ‖outside J u v‖ ≤ ‖Hyperbola.raw J u v - Window.square J u v ξ‖ +
      ‖far J u v ξ‖ + tails J u v ξ := by
  have he : outside J u v =
      (Hyperbola.raw J u v - Window.square J u v ξ) + far J u v ξ +
      ∑ t ∈ candidatesAt J v, (partialCandidate J u v ξ t - fullEntry J u v t) := by
    rw [split J u v ξ A hu hv,reduction J A H hk hu hv,sum_sub_distrib]
    unfold SaddleSum.sum fullEntry
    ring
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_sum_le _ _))

/-- These three bounds on explicit terms are still to be proved. -/
structure Local (B F : ℝ) : Prop where
  nonstationary : ‖far J u v ξ‖ ≤ F*K J ^ (-(2:ℝ))
  extension : tails J u v ξ ≤ F*K J ^ (-(2:ℝ))
  saddle : ∀ t ∈ candidatesAt J v, coefficient (period J) (period J) v t ≠ 0 →
    Nonempty (Boxes B F (K J) (K J-1) J.D.q (J.D.q^2*v) t (Reduction.integral J u v t)
      (weights J J (K J-1) u J.D.q (J.D.q^2*v) t))

def Bounds (η : ℝ) : Prop :=
  ∃ B F K₀ : ℝ, 0 < B ∧ 0 ≤ F ∧ ∀ I : Instance, K₀ ≤ K I → sign I.F I.D = 1 →
    ∀ a b : ℕ, 0 < a → 0 < b → (I.D.q:ℝ)^2*((a:ℝ)*b) ≤ K I ^ (1-η) →
      Local I a b ξ B F

theorem stationary {η : ℝ} (hη : 0 < η) (hx : 0 < ξ) (hx' : ξ ≤ 1/20)
    (H : SquareTrace.External) (h : Bounds ξ η) : Reduction.Stationary η := by
  obtain ⟨B,F,K₁,hB,hF,h₁⟩ := h
  obtain ⟨C,K₂,hC,h₂⟩ := Window.square_truncate H.poisson H.first.contour hx hx'
    (show (0:ℝ) < 2 by norm_num)
  refine ⟨B,C+F+F,max 6 (max K₁ K₂),hB,by positivity,?_⟩
  intro I hk hs a b ha hb hq
  obtain ⟨hk₀,hk₁,hk₂⟩ := (max_le_iff.mp hk).imp_right (fun hh => max_le_iff.mp hh)
  have hl := h₁ I hk₁ hs a b ha hb hq
  apply expansion I H.poisson H.first.contour hk₀ ha hb
  · have hu := Reduction.range hη I ha hq
    rw [Nat.cast_mul,Nat.cast_pow] at hu
    rw [add_mul,add_mul]
    exact (estimate I a b ξ H.poisson H.first.contour hk₀ ha hb).trans
      (add_le_add (add_le_add (h₂ I hk₂ a b ha hb hu) hl.nonstationary) hl.extension)
  · intro t ht hc
    obtain ⟨d⟩ := hl.saddle t ht hc
    refine ⟨⟨d.n,d.b,d.count.trans ?_,d.outside,d.partition⟩⟩
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

end QuadraticTwists.Arithmetic.Localization
