import Manin.UnitaryRayInterval
import Manin.UnitaryRayLocal
import Mathlib.Data.Fintype.Pi

namespace Manin
open Filter Topology IsDedekindDomain NumberField
open scoped Classical nonZeroDivisors

variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]

abbrev UnitaryTuple (q : ∀ i, (Ideal (𝓞 (K i)))⁰) := ∀ i, PrimeToIdeal (q i)
abbrev UnitaryLabels (q : ∀ i, (Ideal (𝓞 (K i)))⁰) := ∀ i, NarrowClass (q i)
abbrev UnitaryPlace (K : ι → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)] :=
  Σ i, HeightOneSpectrum (𝓞 (K i))

variable (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)

noncomputable def unitaryBoxes (c : UnitaryLabels q) (X : ι → ℝ) : Finset (UnitaryTuple q) :=
  Fintype.piFinset fun i => unitaryRayBox (q i) (c i) (I i) (X i)

noncomputable def unitaryPlaces (K : ι → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (p : ℕ) : Finset (UnitaryPlace K) :=
  Finset.univ.sigma fun i => unitaryAbove (K i) p

noncomputable def unitaryPlaceNorm (v : UnitaryPlace K) : ℕ := Ideal.absNorm v.2.asIdeal

def unitaryHits (v : UnitaryPlace K) (J : UnitaryTuple q) : Prop :=
  v.2.asIdeal ∣ (J v.1).val

noncomputable def unitaryTupleNorm (J : UnitaryTuple q) : ℕ :=
  ∏ i, Ideal.absNorm (J i).val

noncomputable def unitaryTimes (D J : UnitaryTuple q) : UnitaryTuple q :=
  fun i => narrowMul (D i) (J i)

noncomputable def unitaryDivClass (D : UnitaryTuple q) (c : UnitaryLabels q) : UnitaryLabels q :=
  fun i => (narrowClass (D i))⁻¹ * c i

noncomputable def unitaryDivScale (D : UnitaryTuple q) (X : ι → ℝ) : ι → ℝ :=
  fun i => X i / idealNorm (D i)

noncomputable def unitaryVolume (X : ι → ℝ) : ℝ := ∏ i, X i

noncomputable def unitaryBoxMain (a b : ι → ℝ) : ℝ :=
  ∏ i, unitaryRayDensity (q i) * (b i - a i)

def UnitaryAsymptotic (f : UnitaryLabels q → (ι → ℝ) → ℝ) (A : ℝ) : Prop :=
  ∀ c : UnitaryLabels q, Tendsto (fun X : ι → ℝ => f c X / unitaryVolume X) atTop (𝓝 A)

noncomputable def unitaryPopulation (e : UnitaryTuple q → Prop) (c : UnitaryLabels q)
    (X : ι → ℝ) : ℝ := ((unitaryBoxes q I c X).filter e).card

def UnitaryLimit (e : UnitaryTuple q → Prop) (A : ℝ) : Prop :=
  UnitaryAsymptotic q (unitaryPopulation q I e) A

def unitaryGood (T : Finset ℕ) (J : UnitaryTuple q) : Prop :=
  ∀ p ∈ T, ¬ p^2 ∣ unitaryTupleNorm q J

noncomputable def unitaryLinearPlaces (K : ι → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (p : ℕ) : Finset (UnitaryPlace K) :=
  (unitaryPlaces K p).filter fun v => unitaryPlaceNorm v = p

noncomputable def unitarySieveFactor (K : ι → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (p : ℕ) : ℝ :=
  (1 + (unitaryLinearPlaces K p).card / (p : ℝ)) * ∏ i, (unitaryLocalZeta (K i) p)⁻¹

end Manin
