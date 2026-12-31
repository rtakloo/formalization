import Manin.UnitaryGlobal
import Manin.PrimeListing
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A19. Exhaust the idèles by allowing arbitrary components at the
omitted primes and at a growing finite set of the remaining primes. -/

namespace Manin

open NumberField IsDedekindDomain MeasureTheory Filter
open scoped Classical nonZeroDivisors Topology

attribute [local instance] unitaryBorel

variable {K : Type} [Field K] [NumberField K] {q : (Ideal (𝓞 K))⁰}

def unitaryCylinder (S : Finset (PrimeAway q)) : Set (NarrowIdele K) :=
  {x | ∀ P : PrimeAway q, P ∉ S → Valued.v (x.val.2 (narrowPlace P)) = 1}

private theorem place_injective : Function.Injective (narrowPlace (q := q)) :=
  fun _ _ h => Subtype.ext (congrArg HeightOneSpectrum.asIdeal h)

private theorem countable_away (q : (Ideal (𝓞 K))⁰) : Countable (PrimeAway q) := by
  haveI := countable_heightOneSpectrum K
  exact (place_injective (q := q)).countable

theorem unitaryCylinder_measurable (S : Finset (PrimeAway q)) :
    MeasurableSet (unitaryCylinder S) := by
  haveI := countable_away q
  haveI : BorelSpace (NarrowIdele K) := ⟨rfl⟩
  unfold unitaryCylinder
  simp only [Set.setOf_forall]
  refine MeasurableSet.iInter fun P => MeasurableSet.iInter fun _ => ?_
  let v := narrowPlace P
  have hf : Continuous (fun x : NarrowIdele K => x.val.2) := Units.continuous_val.snd
  have he : Continuous (fun a : FiniteAdeleRing (𝓞 K) K => a v) :=
    (continuous_apply (π := fun w : HeightOneSpectrum (𝓞 K) => w.adicCompletion K) v).comp
      RestrictedProduct.continuous_coe
  exact ((Valued.isOpen_sphere (v.adicCompletion K) one_ne_zero).preimage
    (he.comp hf)).measurableSet

theorem unitaryCylinder_eventually (q : (Ideal (𝓞 K))⁰) (x : NarrowIdele K) :
    ∀ᶠ S : Finset (PrimeAway q) in atTop, x ∈ unitaryCylinder S := by
  have hu : ∀ᶠ v in cofinite, Valued.v (x.val.2 v) = 1 := by
    filter_upwards [x.val.2.property, x.inv.2.property] with v hv hi
    have he : x.val.2 v * x.inv.2 v = 1 :=
      congrArg (fun a : AdeleRing (𝓞 K) K => a.2 v) x.val_inv
    change Valued.v (x.inv.2 v) ≤ 1 at hi
    refine le_antisymm hv ?_
    calc
      1 = Valued.v (x.val.2 v) * Valued.v (x.inv.2 v) := by rw [← map_mul, he, map_one]
      _ ≤ Valued.v (x.val.2 v) * 1 := mul_le_mul_left' hi _
      _ = Valued.v (x.val.2 v) := mul_one _
  have hfin := eventually_cofinite.mp ((place_injective (q := q)).tendsto_cofinite.eventually hu)
  filter_upwards [eventually_ge_atTop hfin.toFinset] with S hS
  intro P hP
  exact Classical.byContradiction fun h => hP (hS (hfin.mem_toFinset.mpr h))

theorem unitary_exhaust {μ : Measure (NarrowIdele K)} {f : NarrowIdele K → ℂ}
    (hf : Integrable f μ) :
    Tendsto (fun S : Finset (PrimeAway q) => ∫ x in unitaryCylinder S, f x ∂μ)
      atTop (𝓝 (∫ x, f x ∂μ)) := by
  haveI := countable_away q
  simp_rw [← integral_indicator (unitaryCylinder_measurable _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    (.of_forall fun S => (hf.indicator (unitaryCylinder_measurable S)).aestronglyMeasurable)
    (.of_forall fun S => .of_forall fun x => ?_) hf.norm (.of_forall fun x => ?_)
  · by_cases hx : x ∈ unitaryCylinder S <;> simp [hx]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [unitaryCylinder_eventually q x] with S hS
    exact (Set.indicator_of_mem hS f).symm

end Manin
