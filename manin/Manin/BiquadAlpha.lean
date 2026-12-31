import Manin.BiquadCovolume
import Manin.BiquadSlice

/-! Example 9.3. Combine the invariant Picard index with the transverse
volume. The distinguished orbit is the hyperplane, numbered zero. -/
namespace Manin
open MeasureTheory Set

variable {S : Type} {P : Type*} [MulAction (Multiplicative BiquadFour) S] [AddCommGroup P]
    (D : BiquadSequence S P)
    [Fintype (BiquadOrbit S)] [DecidableEq (BiquadOrbit S)]
    (b : Basis (BiquadOrbit S) ℤ (biquadFixedPicard D))
    {n : ℕ} (o : Fin (n+1) ≃ BiquadOrbit S)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace (E →L[ℝ] ℝ)] [BorelSpace (E →L[ℝ] ℝ)]
    (v : biquadFixedPicard D →+ E) (A : Fin n → E) (Δ : E)
    (hA : ∀ j, v (biquadOrbitClass D (o j.succ)) = A j)
    (hΔ : v (biquadOrbitClass D (o 0)) = Δ)
    (e : (E →L[ℝ] ℝ) ≃L[ℝ] ((Fin n → ℝ) × ℝ))
    (he : ∀ t, e t = ((fun j => t (A j)),t Δ))
    (dt : Measure (E →L[ℝ] ℝ)) [dt.IsAddHaarMeasure]
    (hd : dt.map (fun t i => t (v (b i))) = volume)
    {C : Set E}

include hA hΔ he hd in
theorem biquad_alpha_of_sequence
    (hC : C = {z | ∃ (u : Fin n → ℝ) (w : ℝ), (∀ j, 0 ≤ u j) ∧ 0 ≤ w ∧
      z = (∑ j, u j • A j) + w • Δ}) :
    (quotientSlice dt (e.trans (biquadSliceChart n)) C).real univ =
      1 / (20 * (n.factorial : ℝ)) := by
  let φ := fun t : E →L[ℝ] ℝ => t.toLinearMap.toAddMonoidHom.comp v
  have hm : Measurable (fun t i => φ t (b i)) := measurable_pi_iff.mpr fun i =>
    (ContinuousLinearMap.apply ℝ ℝ (v (b i)) : (E →L[ℝ] ℝ) →L[ℝ] ℝ).continuous.measurable
  have h := biquad_boundary_volume D b dt φ hm hd o
  have hx : (fun t => ((fun j : Fin n => φ t (biquadOrbitClass D (o j.succ))),
      φ t (biquadOrbitClass D (o 0)))) = ⇑e := by
    funext t
    rw [he]
    exact Prod.ext (funext fun j => congrArg t (hA j)) (congrArg t hΔ)
  rw [hx] at h
  exact biquad_alpha e he dt h (biquad_slice_dual hC)

end Manin
