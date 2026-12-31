import Manin.ChartPolynomial
import Manin.PolynomialCharts
import Mathlib.RingTheory.Localization.Integral

/-! §6. Boundary equations algebraic over the coordinate field. -/

namespace Manin

open MeasureTheory Set

/-- Clear denominators in an algebraic relation over the field of coordinates
and descend it along the injection of the chart ring into its fraction field. -/
theorem chart_algebraic_of_fraction (R : Type*) [CommRing R] [IsDomain R]
    {A : Type*} [CommRing A] [IsDomain A] [Algebra R A]
    {F L : Type*} [Field F] [Field L] [Algebra R F] [IsFractionRing R F]
    [Algebra A L] [IsFractionRing A L] [Algebra R L] [Algebra F L]
    [IsScalarTower R A L] [IsScalarTower R F L] {f : A}
    (ha : IsAlgebraic F (algebraMap A L f)) : IsAlgebraic R f :=
  (isAlgebraic_algebraMap_iff (IsFractionRing.injective A L)).mp
    ((IsFractionRing.isAlgebraic_iff R F L).mpr ha)

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] {ν : Measure Y}
    {K : Type*} [NontriviallyNormedField K] [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] [LocallyCompactSpace K] (μ : Measure K) [μ.IsAddHaarMeasure]
    {ι : Type*} {O : Set Y} {U : ι → Set Y} {d : ι → ℕ} {p : ∀ i, Y → Fin (d i) → K}
    (hO : IsOpen O) (hopen : ∀ i, IsOpen (U i)) (hcover : Oᶜ ⊆ ⋃ i, U i)
    (hmeas : ∀ i, AEMeasurable (p i) (ν.restrict (U i)))
    (hac : ∀ i, (ν.restrict (U i)).map (p i) ≪ Measure.pi (fun _ : Fin (d i) => μ))
    {A : ι → Type*} [∀ i, CommRing (A i)] [∀ i, IsDomain (A i)]
    [∀ i, Algebra (MvPolynomial (Fin (d i)) K) (A i)]
    {f : ∀ i, A i}

include hO hopen hcover hmeas hac

theorem boundary_algebraic_charts_null
    (ha : ∀ i, IsAlgebraic (MvPolynomial (Fin (d i)) K) (f i))
    (hf : ∀ i, f i ≠ 0)
    (hpoints : ∀ i, ∀ y ∈ Oᶜ ∩ U i, ∃ x : A i →+* K,
      x.comp (algebraMap (MvPolynomial (Fin (d i)) K) (A i)) = MvPolynomial.eval (p i y) ∧
      x (f i) = 0) :
    ν Oᶜ = 0 :=
  boundary_polynomial_charts_null μ hO hopen hcover hmeas hac
    (fun i => chart_polynomial_of_algebraic (ha i) (hf i) (hpoints i))

/-- A finite extension of fraction fields suffices. The chart ring itself
need not be finite over the polynomial ring. -/
theorem boundary_finite_extension_charts_null (F L : ι → Type*)
    [∀ i, Field (F i)] [∀ i, Field (L i)]
    [∀ i, Algebra (MvPolynomial (Fin (d i)) K) (F i)]
    [∀ i, IsFractionRing (MvPolynomial (Fin (d i)) K) (F i)]
    [∀ i, Algebra (A i) (L i)] [∀ i, IsFractionRing (A i) (L i)]
    [∀ i, Algebra (MvPolynomial (Fin (d i)) K) (L i)]
    [∀ i, Algebra (F i) (L i)]
    [∀ i, IsScalarTower (MvPolynomial (Fin (d i)) K) (A i) (L i)]
    [∀ i, IsScalarTower (MvPolynomial (Fin (d i)) K) (F i) (L i)]
    [∀ i, FiniteDimensional (F i) (L i)]
    (hf : ∀ i, f i ≠ 0)
    (hpoints : ∀ i, ∀ y ∈ Oᶜ ∩ U i, ∃ x : A i →+* K,
      x.comp (algebraMap (MvPolynomial (Fin (d i)) K) (A i)) = MvPolynomial.eval (p i y) ∧
      x (f i) = 0) :
    ν Oᶜ = 0 :=
  boundary_algebraic_charts_null μ hO hopen hcover hmeas hac
    (fun i => chart_algebraic_of_fraction (MvPolynomial (Fin (d i)) K)
      (IsAlgebraic.of_finite (F i) (algebraMap (A i) (L i) (f i)))) hf hpoints

end Manin
