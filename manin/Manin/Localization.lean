import Manin.Endpoints
import Manin.ComplexLocalization
import Manin.CutoffDensity

/-! Passage from continuous product tests in (4.8) to sharp interval
tests, §4, p. 31. The same cutoff and the same three measures work for
every subinterval of the original compact interval. -/

namespace Manin

open Filter MeasureTheory Set Topology

variable {P A V : Type*} [MeasurableSpace A] [MeasurableSpace V] [SMul ℝ V]
    [TopologicalSpace A] [TopologicalSpace V]

/-- Construct the witnesses for the closed interval argument from (4.8).
The sharp interval convergence is not assumed in the product-test input. -/
theorem localizedMeasures_of_vagueProducts {D : CountingData P A V}
    (hv : VagueProducts D) (hβ : 0 ≤ D.beta) : LocalizedMeasures D := by
  intro φ ψ hφ hψ hc a c _ f hf
  obtain ⟨χ, hχ, _, hχc, _⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_Icc (a := a) (b := c)) isClosed_empty (Set.disjoint_empty _)
  let q := fun t => χ t * f t
  have hq : Continuous q := χ.continuous.mul hf
  have hk : HasCompactSupport q := hχc.mul_right (f' := f)
  have heq : EqOn q f (Icc a c) := by
    intro t ht
    have hone : χ t = 1 := hχ ht
    simp [q, hone]
  obtain ⟨r, hr⟩ := exists_displacement_cutoff hk
  let R := max c r
  have hR : ∀ z, R < z → q z = 0 := fun z hz => hr z ((le_max_right c r).trans_lt hz)
  let s := fun B => D.window (B * Real.exp R)
  let z := fun (B : ℝ) (x : P) => Real.log (D.height x) - Real.log B
  let w := atomWeight D φ ψ q
  obtain ⟨hm, hw, hd, hg⟩ := cutoffDensity_bounds hβ φ ψ hq hk
  refine ⟨3, recovery, (fun j B => pieceAtoms (s B) (z B) (w B) j),
    pieceDensity hm hw, pieceDensity_ac hm hw, ?_, ?_⟩
  · intro j g
    exact tendsto_pieceAtoms (s := s) (z := z) (w := w) hm hw hd g j
      (hg g).1 (hg g).2 (tendsto_cutoff_weights hv hφ hψ hc hq hk hR g)
  intro u v hau _ hvc
  have hsub : Icc u v ⊆ Icc a c := Icc_subset_Icc hau hvc
  constructor
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with B hB
    refine Eq.trans ?_ (recover_atoms (s B) (z B) (w B) u v)
    have hfilter : (s B).filter (fun x => z B x ∈ Icc u v) = intervalPoints D B u v :=
      filter_window_eq_intervalPoints D hB (hvc.trans (le_max_left c r))
    rw [Finset.sum_div, ← hfilter]
    refine Finset.sum_congr rfl fun x hx => ?_
    have he : q (z B x) = f (z B x) := heq (hsub (Finset.mem_filter.mp hx).2)
    unfold w atomWeight
    rw [show q (Real.log (D.height x) - Real.log B) = _ from he]
  · refine Eq.trans ?_ (recover_density hm hw hd u v)
    have hi : (∫ t in Icc u v, q t) = ∫ t in Icc u v, f t :=
      setIntegral_congr_fun measurableSet_Icc (fun _ ht => heq (hsub ht))
    rw [integral_mul_const, integral_complex_ofReal, hi]
    rfl

/-- The null endpoints needed on p. 31 follow from the constructed densities. -/
theorem intervalTests_of_vagueProducts {D : CountingData P A V}
    (hv : VagueProducts D) (hβ : 0 ≤ D.beta) : IntervalTests D :=
  intervalTests_of_localizedMeasures (localizedMeasures_of_vagueProducts hv hβ)

end Manin
