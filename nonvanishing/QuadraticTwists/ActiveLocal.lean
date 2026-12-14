import QuadraticTwists.ActiveCore
import QuadraticTwists.ActiveGeometry
import QuadraticTwists.ActiveIntegral
import QuadraticTwists.Profile

/-! # The actual Fourier data on every retained active box -/
noncomputable section
namespace QuadraticTwists.Active
open Real Arithmetic Arithmetic.Sieve SaddleGeometry SaddleSum
variable {η ξ : ℝ}

theorem profile_bound {f : ℝ → ℝ → ℂ} {D : ℕ → ℕ → ℝ} {R : ℝ}
    (h : SmoothFamily f D R) : ∀ w y, ‖f w y‖ ≤ |D 0 0| := by
  obtain ⟨g,rfl,_,_,_,_,hg⟩ := h
  exact fun w y => (hg 0 0 w y).trans (le_abs_self _)

theorem local_data (H : MellinBounds.Inputs) (F : Fourier)
    (hξ : 0 < ξ) (hx : ξ ≤ 1/20) (hg : 2*ξ < η) : CandidateTrace.Local η ξ := by
  obtain ⟨D,R,hR,h⟩ := profile_jets H
  obtain ⟨O,ho,hw⟩ := Active.omit R |D 0 0| hR (abs_nonneg _)
  obtain ⟨E,he,hf⟩ := fresnel F D R
  obtain ⟨P,hp,hκ⟩ := Frequency.positiveCut_lip
  obtain ⟨B,K₀,hB,hb⟩ := assemble P O E hp ho he hκ
  obtain ⟨K₁,hU⟩ := u_lower hx hg hξ
  refine ⟨B,max 4 (max K₀ K₁),hB,?_⟩
  intro J L hk hj Q u v hu hs t ht b hg' ha
  obtain ⟨hk₄,h₀,h₁⟩ := (show 4 ≤ K J ∧ K₀ ≤ K J ∧ K₁ ≤ K J by simpa [max_le_iff] using hk)
  have hi : SmoothFamily (SaddleGeometry.profile J L Q u t b) D R :=
    h J L hk₄ hj Q u hu t b (center_bound ht hg')
  have hu' := hU J h₁ Q v hs t ht b hg'
  have hc := (scales ht hx hg hξ hs hg').1
  obtain ⟨hd,hu''⟩ := delta_le ht b
  have arc := Saddle.arcData (geom ht b) (sign_choice t)
  have hn : (Petersson.order J:ℝ) = K J-1 := by linarith [Petersson.order_eq J]
  have hcut := hw _ hi.continuous hi.support (profile_bound hi)
    (K J) (C v t b) (signOf t) (U Q t b) (Petersson.order J)
    hk₄ (by linarith) (by linarith) arc.pc hc
  have ht' : ‖normalized J L Q u v t b - Saddle.ShortArc.angular Frequency.positiveCut
      (K J-1) (C v t b) (2*signOf t*U Q t b) (fourier (Active.radial
        (SaddleGeometry.profile J L Q u t b) (signOf t) (U Q t b)))‖ ≤ O*K J^(-(4:ℝ)) := by
    rw [as_quadratic ht hu]
    rw [hn] at hcut
    exact hcut
  have hresult := hb (K J) _ _ _ (K J-1) _ _ _ _ h₀ hk₄ (by linarith) (by linarith)
    (by linarith [ha.1]) ha.2 hd hc hu' hu'' arc hi.continuous hi.support
    (hf _ hi _ _ _ _ (sign_choice t) hu' (by linarith) arc.pd) ht'
  rw [profile_zero ht hu J L b] at hresult
  exact hresult

end QuadraticTwists.Active
