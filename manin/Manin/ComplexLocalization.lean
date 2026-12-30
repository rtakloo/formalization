import Manin.Weights
import Manin.PositiveMeasures

/-! Positive measures representing complex weights in the displacement
coordinate. This construction works with arbitrary finite atom sets and
does not divide by the total mass of a limiting measure. -/

namespace Manin

open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction

variable {P : Type*}

/-- Each component is a positive atomic measure, even if some weights vanish. -/
noncomputable def pieceAtoms (s : Finset P) (z : P → ℝ) (w : P → ℂ) (j : Fin 3) :=
  weightedDiracs s z (fun x => ‖w x‖ + component j (w x))

theorem recover_atoms (s : Finset P) (z : P → ℝ) (w : P → ℂ) (u v : ℝ) :
    ∑ x ∈ s.filter (fun x => z x ∈ Icc u v), w x =
      ∑ j, recovery j * ((pieceAtoms s z w j : Measure ℝ).real (Icc u v) : ℂ) := by
  classical
  let t := s.filter fun x => z x ∈ Icc u v
  refine (recover_components (∑ x ∈ t, ‖w x‖) (∑ x ∈ t, w x)).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp (x : P) (_ : x ∈ s) : 0 ≤ ‖w x‖ + component j (w x) :=
    component_nonneg j le_rfl
  rw [pieceAtoms, weightedDiracs_real_Icc hp, Finset.sum_add_distrib, map_sum]

variable {m : ℝ → ℝ} {W : ℝ → ℂ}

noncomputable def pieceDensity (hm : Integrable m) (hw : Integrable W) (j : Fin 3) :=
  finiteDensity (fun t => m t + component j (W t)) (hm.add ((component j).integrable_comp hw))

theorem pieceDensity_ac (hm : Integrable m) (hw : Integrable W) (j : Fin 3) :
    (pieceDensity hm hw j : Measure ℝ) ≪ volume :=
  finiteDensity_absolutelyContinuous _

theorem recover_density (hm : Integrable m) (hw : Integrable W)
    (h : ∀ t, ‖W t‖ ≤ m t) (u v : ℝ) :
    (∫ t in Icc u v, W t) =
      ∑ j, recovery j * ((pieceDensity hm hw j : Measure ℝ).real (Icc u v) : ℂ) := by
  refine (recover_components (∫ t in Icc u v, m t) _).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pieceDensity, finiteDensity_real_Icc _ (fun t => component_nonneg j (h t)),
    integral_component hm.restrict hw.restrict]

/-- It suffices to know convergence against bounded continuous functions
for the original complex weights and for their absolute values. -/
theorem tendsto_pieceAtoms {s : ℝ → Finset P} {z : ℝ → P → ℝ} {w : ℝ → P → ℂ}
    (hm : Integrable m) (hw : Integrable W) (h : ∀ t, ‖W t‖ ≤ m t)
    (g : ℝ →ᵇ ℝ) (j : Fin 3)
    (hmg : Integrable (fun t => m t * g t)) (hwg : Integrable (fun t => g t • W t))
    (hlim : Tendsto (fun B => ∑ x ∈ s B, ‖w B x‖ * g (z B x)) atTop (𝓝 (∫ t, m t * g t)) ∧
      Tendsto (fun B => ∑ x ∈ s B, g (z B x) • w B x) atTop (𝓝 (∫ t, g t • W t))) :
    Tendsto (fun B => ∫ t, g t ∂(pieceAtoms (s B) (z B) (w B) j : Measure ℝ)) atTop
      (𝓝 (∫ t, g t ∂(pieceDensity hm hw j : Measure ℝ))) := by
  have hl := hlim.1.add (((component j).continuous.tendsto _).comp hlim.2)
  rw [pieceDensity, integral_finiteDensity _ (fun t => component_nonneg j (h t))]
  have heq : (∫ t, (m t + component j (W t)) * g t) =
      (∫ t, m t * g t) + component j (∫ t, g t • W t) := by
    rw [← integral_component hmg hwg]
    apply integral_congr_ae
    filter_upwards with t
    rw [add_mul, map_smul, smul_eq_mul, mul_comm (g t)]
  rw [heq]
  refine hl.congr' (Eventually.of_forall fun B => ?_)
  have hp (x : P) (_ : x ∈ s B) : 0 ≤ ‖w B x‖ + component j (w B x) :=
    component_nonneg j le_rfl
  change _ + component j (∑ x ∈ s B, g (z B x) • w B x) =
    ∫ t, g t ∂(pieceAtoms (s B) (z B) (w B) j : Measure ℝ)
  rw [pieceAtoms, integral_weightedDiracs hp]
  exact (sum_component (s B) (fun x => ‖w B x‖) (w B) (fun x => g (z B x)) j).symm

end Manin
