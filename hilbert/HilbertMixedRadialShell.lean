import HilbertMixedTorus
import HilbertScalarLift

/-! §23. The punctured local field decomposes into disjoint
measurable shells indexed by the integer exponent of the norm. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)

def mixedRadialShell (k : ℤ) : Set K := {z | ‖z‖ = q^k}

theorem mixed_radial_shells :
    (∀ k, MeasurableSet (mixedRadialShell w k)) ∧
    (Pairwise fun i j => Disjoint (mixedRadialShell w i) (mixedRadialShell w j)) ∧
    (⋃ k, mixedRadialShell w k) = {0}ᶜ := by
  have hq : 1 < q := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have hp := zero_lt_one.trans hq
  refine ⟨fun _ => (isClosed_eq continuous_norm continuous_const).measurableSet,?_,?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    have h : q^i = q^j := (show ‖z‖ = q^i from hi).symm.trans hj
    rw [← Real.rpow_intCast,← Real.rpow_intCast] at h
    have hm : StrictMono (fun x : ℝ => q^x) :=
      fun _ _ e => Real.rpow_lt_rpow_of_exponent_lt hq e
    exact hij (Int.cast_injective (hm.injective h))
  ext z
  rw [Set.mem_iUnion]
  change (∃ k : ℤ, ‖z‖ = q^k) ↔ z ≠ 0
  constructor
  · rintro ⟨k,hk⟩
    exact norm_ne_zero_iff.mp (hk.trans_ne (zpow_pos hp k).ne')
  intro hz
  by_cases hn : ‖z‖ ≤ 1
  · obtain ⟨j,hj⟩ := integral_order w z hn hz
    refine ⟨-(j:ℤ),?_⟩
    rw [← Real.rpow_intCast,Int.cast_neg,Int.cast_natCast,hj]
  have hi : ‖z⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact (inv_lt_one_of_one_lt₀ (lt_of_not_ge hn)).le
  obtain ⟨j,hj⟩ := integral_order w z⁻¹ hi (inv_ne_zero hz)
  rw [norm_inv,Real.rpow_neg hp.le,Real.rpow_natCast,inv_inj] at hj
  exact ⟨j,by rw [zpow_natCast,hj]⟩

theorem mixed_radial_mass (ν : Measure K)
    (inv : ∀ a : K, a ≠ 0 → MeasurePreserving (fun z => a*z) ν ν)
    (mass : ν (unitShell w) = 1) (k : ℤ) : ν (mixedRadialShell w k) = 1 := by
  simpa only [mixedRadialShell,Real.rpow_intCast] using mixed_torus_mass w ν inv mass k

end QuadraticTwists.Hilbert.Hecke
