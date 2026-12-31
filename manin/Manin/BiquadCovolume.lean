import Manin.BiquadOrbitMap
import Manin.TorusCoordinates

/-! Example 9.3. Pass from a Picard lattice basis to the coordinates
indexed by boundary orbits, then single out the hyperplane at infinity. -/
namespace Manin
open MeasureTheory

variable {S : Type} {P : Type*} [MulAction (Multiplicative BiquadFour) S]
    [AddCommGroup P] (D : BiquadSequence S P)
    [Fintype (BiquadOrbit S)] [DecidableEq (BiquadOrbit S)]
    (b : Basis (BiquadOrbit S) ℤ (biquadFixedPicard D))
    {X : Type*} [MeasurableSpace X] (dt : Measure X) (φ : X → biquadFixedPicard D →+ ℝ)
    (hm : Measurable (fun t i => φ t (b i))) (hd : dt.map (fun t i => φ t (b i)) = volume)

include hm hd in
theorem biquad_orbit_volume :
    dt.map (fun t i => φ t (biquadOrbitClass D i)) =
      ENNReal.ofReal (1 / 4 : ℝ) • (volume : Measure (BiquadOrbit S → ℝ)) := by
  let a := Pi.basisFun ℤ (BiquadOrbit S)
  let T := torusDualMatrix a b (biquadOrbitMap D)
  have h (t : X) (i : BiquadOrbit S) :
      Matrix.toLin' T (fun j => φ t (b j)) i = φ t (biquadOrbitClass D i) := by
    rw [show T = torusDualMatrix a b (biquadOrbitMap D) from rfl,
      torus_dual_matrix_apply a b (biquadOrbitMap D) (φ t) i,biquad_orbit_map_basis]
  have he : (fun t i => φ t (biquadOrbitClass D i)) =
      (Matrix.toLin' T) ∘ (fun t i => φ t (b i)) := funext fun t => funext fun i => (h t i).symm
  have hp : |T.det| = (4 : ℝ) := by
    have hw := torus_index_transpose a b (biquadOrbitMap D) (biquad_orbit_map_injective D)
    rw [biquad_orbit_map_index] at hw
    simpa only [Nat.cast_ofNat] using hw
  rw [he,← Measure.map_map (Matrix.toLin' T).continuous_of_finiteDimensional.measurable hm,
    hd,torus_matrix_measure T (by norm_num : (0:ℝ)<4) hp,one_div]

variable {n : ℕ}

theorem biquad_split_preserving {J : Type} [Fintype J] (e : Fin (n+1) ≃ J) :
    MeasurePreserving (fun x : J → ℝ => ((fun j : Fin n => x (e j.succ)),x (e 0)))
      volume ((volume : Measure (Fin n → ℝ)).prod volume) := by
  have h₁ : MeasurePreserving (fun x : J → ℝ => fun i => x (e i)) volume volume := by
    let r := MeasurableEquiv.piCongrLeft (fun _ : J => ℝ) e
    have h : (fun x : J → ℝ => fun i => x (e i)) = r.symm := by
      funext x i
      exact (Equiv.piCongrLeft_symm_apply (fun _ : J => ℝ) e x i).symm
    rw [h]
    exact (volume_measurePreserving_piCongrLeft _ e).symm
  have h₂ := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have h₃ := Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (Fin n → ℝ)))
  have h : (fun x : J → ℝ => ((fun j : Fin n => x (e j.succ)),x (e 0))) =
      Prod.swap ∘ (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0) ∘
        (fun x : J → ℝ => fun i => x (e i)) := by
    funext x
    refine Prod.ext (funext fun j => ?_) rfl
    change x (e j.succ) = x (e ((0 : Fin (n+1)).succAbove j))
    rw [Fin.succAbove_zero]
  rw [h]
  exact h₃.comp (h₂.comp h₁)

include hm hd in
theorem biquad_boundary_volume (e : Fin (n+1) ≃ BiquadOrbit S) :
    dt.map (fun t => ((fun j : Fin n => φ t (biquadOrbitClass D (e j.succ))),
      φ t (biquadOrbitClass D (e 0)))) =
      ENNReal.ofReal (1 / 4 : ℝ) • ((volume : Measure (Fin n → ℝ)).prod volume) := by
  let f := fun t i => φ t (biquadOrbitClass D i)
  let a := Pi.basisFun ℤ (BiquadOrbit S)
  have hf : Measurable f := by
    let T := torusDualMatrix a b (biquadOrbitMap D)
    have he : f = (Matrix.toLin' T) ∘ (fun t i => φ t (b i)) := by
      funext t i
      exact (congrArg (φ t) (biquad_orbit_map_basis D i)).symm.trans
        (torus_dual_matrix_apply a b (biquadOrbitMap D) (φ t) i).symm
    rw [he]
    exact (Matrix.toLin' T).continuous_of_finiteDimensional.measurable.comp hm
  have hp := biquad_split_preserving e
  change dt.map ((fun x : BiquadOrbit S → ℝ =>
    ((fun j : Fin n => x (e j.succ)),x (e 0))) ∘ f) = _
  rw [← Measure.map_map hp.measurable hf, show dt.map f = _ from biquad_orbit_volume D b dt φ hm hd,
    Measure.map_smul,hp.map_eq]

end Manin
