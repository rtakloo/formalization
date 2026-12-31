import Manin.RelativeHaar
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-! Proposition 9.2, Steps 3 and 4. On a noncritical cell the scaled
difference can be used as the first transverse coordinate. The other
coordinates contribute their total mass to the invariant measure. -/

namespace Manin

open MeasureTheory Set TopologicalSpace
open scoped ENNReal

/-- Project away a finite transverse factor, keeping its mass in the
translation-invariant measure before restricting to the residue ball. -/
theorem relative_product_marginal {A Y : Type*} [Add A] [MeasurableSpace A]
    [MeasurableSpace Y] (σ : Measure A) [σ.IsAddLeftInvariant]
    (τ : Measure Y) [IsFiniteMeasure τ] (U : Set A) :
    (τ univ • σ).IsAddLeftInvariant ∧
      ((σ.restrict U).prod τ).map Prod.fst = (τ univ • σ).restrict U := by
  refine ⟨inferInstance, ?_⟩
  rw [Measure.map_fst_prod, Measure.restrict_smul]

variable {T N : Type*} [Group T] [Group N] [TopologicalSpace T] [TopologicalSpace N]
    [IsTopologicalGroup T] [IsTopologicalGroup N] {Ω : Set (T × N)}
    [MeasurableSpace T] [OpensMeasurableSpace T] [MeasurableSpace N]
    {μ : Measure T} {ν : Measure N} [μ.IsOpenPosMeasure] [SFinite ν] {B : Set T}
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [T2Space Y] [CompactSpace Y] [TotallyDisconnectedSpace Y] [SecondCountableTopology Y]

/-- Apply a continuous coordinate to the joint chart law after fixing
an arbitrary parameter in B. -/
theorem relative_fixed_project {W : Type*} [TopologicalSpace W] [MeasurableSpace W]
    [BorelSpace W] {σ : Measure Y} [IsFiniteMeasure σ]
    (hc : IsCompact Ω) (ho : IsOpen Ω) (hB : IsOpen B) (hfin : μ B ≠ ⊤)
    (y : T × N → Y) (hy : Continuous y) (hm : Measurable y)
    (hj : ((μ.prod ν).restrict Ω).map (fun a => (a.1,y a)) = (μ.restrict B).prod σ)
    (π : Y → W) (hπ : Continuous π) {t : T} (ht : t ∈ B) :
    (ν.restrict {n : N | (t,n) ∈ Ω}).map (fun n => π (y (t,n))) = σ.map π := by
  have h : Measurable (fun n : N => y (t,n)) := hm.comp (measurable_prodMk_left (x := t))
  have he := relative_fixed_haar hc ho hB hfin y hy hm hj ht
  have hp : ((ν.restrict {n : N | (t,n) ∈ Ω}).map (fun n => y (t,n))).map π = σ.map π :=
    congrArg (fun ρ : Measure Y => ρ.map π) he
  rw [Measure.map_map hπ.measurable h] at hp
  exact hp

/-- The first coordinate on each noncritical ball has the restricted
additive law needed for cancellation, at every fixed t in B. -/
theorem relative_fixed_product {p m : ℕ} [Fact p.Prime] [MeasurableSpace ℤ_[p]]
    [BorelSpace ℤ_[p]] (hc : IsCompact Ω) (ho : IsOpen Ω)
    (hB : IsOpen B) (hfin : μ B ≠ ⊤)
    (y : T × N → ℤ_[p] × Y) (hy : Continuous y) (hm : Measurable y)
    (σ : Measure ℤ_[p]) [IsFiniteMeasure σ] [σ.IsAddLeftInvariant]
    (τ : Measure Y) [IsFiniteMeasure τ] (b : ZMod p)
    (hj : ((μ.prod ν).restrict Ω).map (fun a => (a.1,y a)) =
      (μ.restrict B).prod ((σ.restrict {a | PadicInt.toZMod a = b}).prod τ))
    {t : T} (ht : t ∈ B) {f : N → ℚ_[p]} {c : ℚ_[p]}
    (hscaled : ∀ n, (t,n) ∈ Ω → ((y (t,n)).1 : ℚ_[p]) =
      (p : ℚ_[p]) ^ m * (f n - c)) :
    ∃ (r : N → ℤ_[p]) (σ' : Measure ℤ_[p]), σ'.IsAddLeftInvariant ∧
      Measurable r ∧ (∀ n ∈ {n : N | (t,n) ∈ Ω},
        (r n : ℚ_[p]) = (p : ℚ_[p]) ^ m * (f n - c)) ∧
      (ν.restrict {n : N | (t,n) ∈ Ω}).map r =
        σ'.restrict {a | PadicInt.toZMod a = b} := by
  obtain ⟨hi,hlaw⟩ := relative_product_marginal σ τ {a | PadicInt.toZMod a = b}
  have hr : Measurable (fun n : N => (y (t,n)).1) :=
    measurable_fst.comp (hm.comp (measurable_prodMk_left (x := t)))
  exact ⟨fun n => (y (t,n)).1, τ univ • σ, hi, hr, hscaled,
    (relative_fixed_project hc ho hB hfin y hy hm hj Prod.fst continuous_fst ht).trans hlaw⟩

end Manin
