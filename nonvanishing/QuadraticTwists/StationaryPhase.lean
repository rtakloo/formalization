import QuadraticTwists.ActiveLocal

/-! # Lemma 6.1, with uniformity in both primitive conductors
The constants precede the forms, the common period and both insertion
parameters. No bound on the first Hecke factor u is needed here. -/
noncomputable section
namespace QuadraticTwists.Arithmetic.StationaryPhase
open Real Sieve TraceError DoublePoisson Poisson
variable {η ε : ℝ}

/-- The inputs from outside §6. Fourier contains general transform
identities and estimates and no reference to the angular variables. -/
structure Inputs : Prop where
  contour : MellinBounds.Inputs
  poisson : Formula
  fourier : Active.Fourier

theorem expansion (hη : 0 < η) (H : Inputs) :
    ∃ B F K₀ : ℝ, 0 < B ∧ 0 ≤ F ∧ ∀ J L : Instance, K₀ ≤ K J → K J = K L →
      ∀ {Q : ℕ} (i : Period Q (Gauss.data J.D)) (e : Period Q (Gauss.data L.D))
      (u v : ℕ), 0 < u → 0 < v → (Q:ℝ)^2*v ≤ K J^(1-η) →
      ∃ I : SaddleSum.Triple → ℂ, SaddleSum.Expansion J L B F (K J) i e u v I
        (Window.full J L i e u v) := by
  let ξ := min (η/20) (1/40)
  have hp : 0 < ξ := by unfold ξ; positivity
  have hx : ξ ≤ 1/20 := (min_le_right _ _).trans (by norm_num)
  have hg : 2*ξ < η := by linarith [show ξ ≤ η/20 from min_le_left _ _]
  obtain ⟨B,F,K₀,hB,hF,h⟩ := CandidateTrace.expansion H.poisson H.contour hp hx hg
    (Active.local_data H.contour H.fourier hp hx hg)
  refine ⟨B,F,K₀,hB,hF,?_⟩
  intro J L hk he Q i e u v hu hv hs
  exact ⟨CandidateSum.integral J L Q u v ξ, h J L hk he i e u v hu hv hs⟩

/-- The main term is the explicit signed sum over all c,a,b in
SaddleSum.candidates, with both uncut Mellin weights. -/
theorem lemma_6_1 (hη : 0 < η) (he : 0 < ε) (H : Inputs) (h : Cost.DivisorBound) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J L : Instance, K₀ ≤ K J → K J = K L →
      ∀ {Q : ℕ} (i : Period Q (Gauss.data J.D)) (e : Period Q (Gauss.data L.D))
      (u v : ℕ), 0 < u → 0 < v → (Q:ℝ)^2*v ≤ K J^(1-η) →
      ‖Window.full J L i e u v - SaddleSum.main J L (K J) i e u v‖ ≤
        C * ((Q:ℝ) / √((J.D.q:ℝ)*L.D.q)) * K J ^ (-(3/2:ℝ)+ε) * ((Q:ℝ)^2*v) := by
  obtain ⟨B,F,K₀,hB,hF,h₀⟩ := expansion hη H
  obtain ⟨C,hC,hc⟩ := SaddleSum.summed_remainder h he hB hF
  refine ⟨C,max 2 K₀,hC,?_⟩
  intro J L hk heq Q i e u v hu hv hs
  obtain ⟨I,hi⟩ := h₀ J L (le_of_max_le_right hk) heq i e u v hu hv hs
  have hz : ((Q^2*v:ℕ):ℝ) ≤ K J := by
    rw [Nat.cast_mul,Nat.cast_pow]
    exact hs.trans ((Real.rpow_le_rpow_of_exponent_le (weight_gt J).le
      (by linarith : 1-η ≤ 1)).trans_eq (Real.rpow_one _))
  have hr := hc (K J) (le_of_max_le_left hk) Q u v hv hz i e J L I _ hi
  rw [Nat.cast_mul,Nat.cast_pow] at hr
  exact hr

end QuadraticTwists.Arithmetic.StationaryPhase

namespace QuadraticTwists.Arithmetic.StationaryPhase
open Real Sieve TraceError DoublePoisson Poisson
variable {η ε : ℝ}

theorem insertion (J : Instance) (Q u v : ℕ) (hu : 0 < u)
    (hs : (Q:ℝ)^2*((u:ℝ)*v) ≤ K J ^ (1-η)) :
    (Q:ℝ)^2*v ≤ K J^(1-η) :=
  (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Nat.cast_nonneg _)
    (show (1:ℝ) ≤ u by exact_mod_cast hu)) (sq_nonneg _)).trans hs

theorem square (hη : 0 < η) (H : Inputs) : Reduction.ExpansionAt η := by
  obtain ⟨B,F,K₀,hB,hF,h⟩ := expansion hη H
  refine ⟨B,F,K₀,hB,hF,?_⟩
  intro J hk _ u v hu hv hs
  exact h J J hk rfl (Exterior.period J) (Exterior.period J) u v hu hv
    (insertion J J.D.q u v hu hs)

theorem pair (X Y : Twist) (H : Inputs) : MixedReduction.ExpansionAt X Y := by
  obtain ⟨B,F,K₀,hB,hF,h⟩ := expansion (by norm_num : (0:ℝ)<1/4) H
  refine ⟨B,F,K₀,hB,hF,?_⟩
  intro P _ _ hk u v hu hv hs
  rw [show (3/4:ℝ) = 1-1/4 by norm_num] at hs
  exact h (left P) (Joint.second P) hk rfl (MixedTrace.firstPeriod P)
    (MixedTrace.secondPeriod P) u v hu hv (insertion (η:=1/4) (left P) (MixedTrace.Q P) u v hu hs)

/-- Equation (2.3) without a saddle or a separation hypothesis. -/
theorem equation_2_3 (hη : 0 < η) (he : 0 < ε) (H : SquareTrace.External)
    (F : Active.Fourier) (h : Cost.DivisorBound) :
    ∃ C K₀ : ℝ, 0 < C ∧ ∀ J : Instance, K₀ ≤ K J → sign J.F J.D = 1 →
      ∀ r : ℕ, 0 < r → (J.D.q:ℝ)^2*r ≤ K J ^ (1-η) →
      |squareError J r| ≤ C * K J ^ (-(1/2:ℝ)+ε) * J.D.q * √(r:ℝ) :=
  Pointwise.equation_2_3_of_expansion hη he H h (square hη ⟨H.first.contour,H.poisson,F⟩)

/-- The finite leading-sum decomposition is an internal obligation. -/
theorem equation_2_1 (hη : 0 < η) (he : 0 < ε) (H : SquareTrace.External)
    (F : Active.Fourier) (h : Cost.DivisorBound) (hp : Reduction.Separated η (ε/2)) :
    SquareConclusion η ε :=
  Reduction.equation_2_1_of_expansion hη he H h
    (square hη ⟨H.first.contour,H.poisson,F⟩) hp

theorem equation_2_4 (P : Pair) (he : 0 < ε) (H : MixedReduction.External)
    (F : Active.Fourier) (h : Cost.DivisorBound) (hclass : MixedTrace.Classification)
    (hp : ∀ X Y : Twist, Y.q < X.q → MixedReduction.Separated X Y (ε/2)) :
    MixedConclusion P.D₁ P.D₂ ε :=
  MixedReduction.both_orders_of_expansion P he H h hclass
    (fun X Y _ => pair X Y ⟨H.first.contour,H.poisson,F⟩) hp

end QuadraticTwists.Arithmetic.StationaryPhase
