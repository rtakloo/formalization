import QuadraticTwists.ActiveScale
import QuadraticTwists.PositiveAngle
import QuadraticTwists.Fresnel

/-! # Matching the Fourier and Gaussian estimates with the local error budget -/
noncomputable section
namespace QuadraticTwists.Active
open Real MeasureTheory Set Saddle Frequency

theorem support {f : ℝ → ℝ → ℂ} {ν d R : ℝ} (hn : 0 < ν) (hd : 0 < d)
    (hf : ∀ w h, f w h ≠ 0 → 1/2 ≤ w ∧ w ≤ 2 ∧ |h| ≤ R) (σ U : ℝ) :
    radial f σ U (ν/d) = 0 ∨ positiveCut (d/ν) = 1 := by
  apply or_iff_not_imp_left.mpr
  intro h
  obtain ⟨hl,hu⟩ := radial_support hf σ U h
  rw [le_div_iff₀ hd] at hl
  rw [div_le_iff₀ hd] at hu
  apply positiveCut_one
  · rw [le_div_iff₀ hn]; linarith
  · rw [div_le_iff₀ hn]; linarith

theorem assemble (L O E : ℝ) (hL : 0 < L) (hO : 0 < O) (he : 0 < E)
    (hl : ∀ x y, |positiveCut x - positiveCut y| ≤ L*|x-y|) :
    ∃ B K₀ : ℝ, 32 ≤ B ∧ ∀ (k C U d ν σ R : ℝ) (I : ℂ) (f : ℝ → ℝ → ℂ),
      K₀ ≤ k → 4 ≤ k → k/2 ≤ ν → ν ≤ k → k/32 ≤ d → d ≤ 32*k →
      d ≤ C → C ≤ 4*π*k^(3/2:ℝ) → 1 ≤ U → U ≤ C →
      ArcData C (2*σ*U) d →
      Continuous (Function.uncurry f) →
      (∀ w h, f w h ≠ 0 → 1/2 ≤ w ∧ w ≤ 2 ∧ |h| ≤ R) →
      FresnelData E f σ U ν d →
      ‖I - ShortArc.angular positiveCut ν C (2*σ*U) (fourier (radial f σ U))‖ ≤ O*k^(-(4:ℝ)) →
      Nonempty (SaddleSum.FourierData B k ν C U d σ I (f (ν/d) 0)) := by
  let P := L+O+E
  have hP : 0 < P := by unfold P; positivity
  obtain ⟨B,K₀,hB,h⟩ := scale P hP
  refine ⟨B,K₀,hB,?_⟩
  intro k C U d ν σ R I f hk hk' hn hn' hd hd' hc hc' hu hu' arc hf hs data ho
  obtain ⟨hshort,_,hm,ht,hy,hb⟩ := h k C U d ν hk hk' hn hn' hd hd' hc hc' hu hu'
  have pk : 0 < k := by linarith
  have pd := arc.pd
  have pn : 0 < ν := by linarith
  have hu₀ : 0 < U := by linarith
  have hr : 0 ≤ radius k := by unfold radius; positivity
  have hw := fourier_radial_continuous hf hs σ U
  have hκ : ∀ x, |positiveCut x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (positiveCut_bounds _).1]; exact (positiveCut_bounds _).2
  have hep : E ≤ P := by unfold P; linarith
  have hdec : ∀ s, ‖fourier (radial f σ U) s‖ ≤ P/√U/(1+|s|)^18 :=
    fun s => (data.decay s).trans (by gcongr)
  have hz : 0 ≤ P/√U := by positivity
  refine ⟨⟨positiveCut, fourier (radial f σ U),radial f σ U,hat (f (ν/d)),radius k,
    hshort,data.inv,support pn pd hs σ U,hκ,?_,?_,?_,?_,?_,?_,?_,data.gaussian,
    data.inversion,data.fourier,data.second,?_⟩⟩
  · exact fun x y => (hl x y).trans (mul_le_mul_of_nonneg_right
      ((show L ≤ P by unfold P; linarith).trans hb) (abs_nonneg _))
  · exact (show Continuous (fun s : ℝ => (|s|+s^2)*‖fourier (radial f σ U) s‖)
      by fun_prop).continuousOn.integrableOn_Icc
  · exact (ShortArc.moment (j:=16) (by decide) hw hz hdec _).trans hm
  · exact ShortArc.integrable_main arc hshort positiveCut_continuous hw
  · exact (show Continuous (fun s : ℝ => linearized positiveCut ν C (2*σ*U) d s *
      fourier (radial f σ U) s) by unfold linearized wave; fun_prop).continuousOn.integrableOn_Icc
  · exact (ShortArc.linear_tail (j:=16) pd hr hκ hw hz hdec).trans ht
  · refine (norm_sub_le_norm_sub_add_norm_sub _
      (ShortArc.angular positiveCut ν C (2*σ*U) (fourier (radial f σ U))) _).trans ?_
    exact (add_le_add (ho.trans (mul_le_mul_of_nonneg_right
      (show O ≤ P by unfold P; linarith) (by positivity)))
      (ShortArc.rapid arc hr hshort pn positiveCut_continuous (fun _ hx => positiveCut_nonpos hx)
        hκ hw hz 18 hdec)).trans hy
  · exact data.fourier_moment.trans (mul_le_mul_of_nonneg_left (hep.trans hb) (by positivity))

end QuadraticTwists.Active
