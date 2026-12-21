import QuadraticTwists.RankProfileJets
import QuadraticTwists.RankCandidateExpansion
import QuadraticTwists.ActiveLocal

/-! # The Fourier data on every retained active differentiated box, §21.1

The §6 construction is generic in the radial profile: the omitted arc,
the Fresnel expansion and the assembly need only that the profile is a
smooth family of bounded jets supported in the unit annulus.
`RankProfileJets` supplies exactly that for the differentiated profile,
once the retained box is known to have logarithmic size at most four
times the tilt, which `box_range` provides.
-/
noncomputable section
namespace QuadraticTwists.Active.Rank
open Real Arithmetic Arithmetic.Sieve DoublePoisson SaddleGeometry SaddleSum
open Arithmetic.MellinBounds (ell)
open Arithmetic.Joint.LogTilt.RankProfile (T)
variable {η ξ : ℝ}

/-- **Every retained active differentiated box carries its local
Fourier datum.** -/
theorem local_data (st : DiffTrace.StirlingRatio) (hgs : DiffTrace.GaussianShift)
    (F : Active.Fourier) (j l : ℕ)
    (hξ : 0 < ξ) (hx : ξ ≤ 1/20) (hg : 2*ξ < η) :
    Arithmetic.CandidateTrace.Rank.Local j l η ξ := by
  obtain ⟨D,R,K₀,hR,h⟩ := SaddleGeometry.Rank.profile_jets st hgs j l 4
  obtain ⟨O,ho,hw⟩ := Active.omit R |D 0 0| hR (abs_nonneg _)
  obtain ⟨E,he,hf⟩ := Active.fresnel F D R
  obtain ⟨P,hp,hκ⟩ := Frequency.positiveCut_lip
  obtain ⟨B,K₁,hB,hb⟩ := Active.assemble P O E hp ho he hκ
  obtain ⟨K₂,hU⟩ := Active.u_lower hx hg hξ
  refine ⟨B,max (max 4 (1+Window.κ^2)) (max K₀ (max K₁ K₂)),hB,?_⟩
  intro J hk hT hTe hell Q u v hu hul hs t ht b hg' ha
  obtain ⟨⟨hk₄,hκ'⟩,h₀,h₁,h₂⟩ := (show (4 ≤ K J ∧ 1+Window.κ^2 ≤ K J) ∧
    K₀ ≤ K J ∧ K₁ ≤ K J ∧ K₂ ≤ K J by simpa only [max_le_iff] using hk)
  have hj : (0:ℝ) < K J := by linarith
  have hTK : Real.log (K J) ≤ T J := by
    rw [hTe]
    refine Real.log_le_log hj (le_mul_of_one_le_right hj.le ?_)
    exact_mod_cast (J.D.positive)
  have hd : Window.Data (K J) Q v ξ := by
    refine ⟨(weight_gt J).le,by exact_mod_cast SaddleCut.q_pos ht,
      by exact_mod_cast SaddleCut.v_pos ht,hs.trans ?_,hx⟩
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (weight_gt J).le (show 1-η ≤ 1 by linarith)
  obtain ⟨hm,hnn⟩ := SaddleGeometry.Rank.box_range J hd hκ' hg' hu hul hTK
  have hi : Active.SmoothFamily (SaddleGeometry.Rank.profile J j l Q u t b) D R :=
    h J h₀ hT hTe hell Q u hu t b (center_bound ht hg') hm hnn
  have hu' := hU J h₂ Q v hs t ht b hg'
  have hc := (scales ht hx hg hξ hs hg').1
  obtain ⟨hδ,hu''⟩ := delta_le ht b
  have arc := Saddle.arcData (geom ht b) (sign_choice t)
  have hn : (Petersson.order J:ℝ) = K J-1 := by linarith [Petersson.order_eq J]
  have hcut := hw _ hi.continuous hi.support (Active.profile_bound hi)
    (K J) (C v t b) (signOf t) (U Q t b) (Petersson.order J)
    hk₄ (by linarith) (by linarith) arc.pc hc
  have ht' : ‖SaddleGeometry.Rank.normalized J j l Q u v t b -
      Saddle.ShortArc.angular Frequency.positiveCut
        (K J-1) (C v t b) (2*signOf t*U Q t b) (Active.fourier (Active.radial
          (SaddleGeometry.Rank.profile J j l Q u t b) (signOf t) (U Q t b)))‖ ≤
      O*K J^(-(4:ℝ)) := by
    rw [SaddleGeometry.Rank.as_quadratic J hT j l ht hu]
    rw [hn] at hcut
    exact hcut
  have hresult := hb (K J) _ _ _ (K J-1) _ _ _ _ h₁ hk₄ (by linarith) (by linarith)
    (by linarith [ha.1]) ha.2 hδ hc hu' hu'' arc hi.continuous hi.support
    (hf _ hi _ _ _ _ (sign_choice t) hu' (by linarith) arc.pd) ht'
  rw [SaddleGeometry.Rank.profile_zero ht J j l u b] at hresult
  exact hresult

end QuadraticTwists.Active.Rank
