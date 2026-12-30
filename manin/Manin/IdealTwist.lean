import Manin.FieldCounts
import Manin.HeckeTauberian
import Manin.RowExpansion

/-! §3. Choose the trivial ideal character, a nontrivial unitary twist,
or no prime factors in a coordinate. The local phases on the spaces
of points are separate from these ideal characters. -/

namespace Manin
open IsDedekindDomain Filter Topology
open scoped NumberField nonZeroDivisors

variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra K E]
    {q : (Ideal (𝓞 E))⁰}

inductive IdealTwist (q : (Ideal (𝓞 E))⁰)
  | omitted
  | trivial
  | twisted (χ : PrimeToIdeal q → ℂ)

/-- The nontrivial branch requires a separate verification of the
analytic input. The ordinary count is supplied independently. -/
def TwistInput : IdealTwist q → Prop
  | .omitted => True
  | .trivial => True
  | .twisted χ => IdealMultiplicative χ ∧ (∀ i, ‖χ i‖ = 1) ∧
      ∃ A, 0 < A ∧ IdealContinuations χ A

/-- The bounded-set convolution does not use cancellation of the twist. -/
def TwistBounds : IdealTwist q → Prop
  | .omitted => True
  | .trivial => True
  | .twisted χ => IdealMultiplicative χ ∧ (∀ i, ‖χ i‖ ≤ 1)

theorem twistBounds_of_input {t : IdealTwist q} (h : TwistInput t) : TwistBounds t := by
  cases t with
  | omitted | trivial => trivial
  | twisted χ => exact ⟨h.1,fun i => (h.2.1 i).le⟩

def twistIndex : IdealTwist q → Type
  | .omitted => Unit
  | .trivial => PrimeToIdeal q
  | .twisted _ => PrimeToIdeal q

noncomputable def twistLog : (t : IdealTwist q) → twistIndex t → ℝ
  | .omitted => fun _ => 0
  | .trivial => fun i => Real.log (idealNorm i)
  | .twisted _ => fun i => Real.log (idealNorm i)

noncomputable def twistWeight : (t : IdealTwist q) → twistIndex t → ℂ
  | .omitted => fun _ => 1
  | .trivial => fun i => 1 / (idealNorm i : ℂ)
  | .twisted χ => fun i => χ i / (idealNorm i : ℂ)

noncomputable def twistMean (α : ℝ) : IdealTwist q → ℂ
  | .omitted => 0
  | .trivial => rayResidue q α
  | .twisted _ => 0

theorem twistMean_zero {t : IdealTwist q} (ht : t ≠ .trivial) (α : ℝ) :
    twistMean α t = 0 := by
  cases t with
  | omitted => rfl
  | trivial => exact (ht rfl).elim
  | twisted _ => rfl

variable {S : Finset (HeightOneSpectrum (𝓞 K))} {V : ℕ → HeightOneSpectrum (𝓞 K)}
    (hV : Function.Injective V) (hcov : ∀ v, v ∉ S ↔ ∃ n, V n = v)
    {α : ℝ} (hc : FieldCountInput (primeModulus E S) α)

noncomputable def twistRow : IdealTwist (primeModulus E S) → PrimeRow
  | .omitted => missingRow
  | .trivial => fieldRow E hcov
  | .twisted χ => arithmeticRow (not_dvd_primeModulus_iff E hcov) χ

theorem rowBounds_twist {t : IdealTwist (primeModulus E S)} (ht : TwistBounds t) :
    RowBounds (twistRow hcov t) := by
  cases t with
  | omitted => exact rowBounds_missing
  | trivial =>
    exact rowBounds_arithmetic (not_dvd_primeModulus_iff E hcov)
      (χ := fun _ => 1) (fun _ => (norm_one (α := ℂ)).le)
  | twisted χ => exact rowBounds_arithmetic (not_dvd_primeModulus_iff E hcov) (χ := χ) ht.2

include hV hc

theorem validRow_twist (hta : SimplePoleTauberian)
    {t : IdealTwist (primeModulus E S)} (ht : TwistInput t) :
    ValidRow (placeNorm V) (twistRow hcov t) (twistMean α t) := by
  cases t with
  | omitted => exact validRow_missing _
  | trivial =>
    change ValidRow (placeNorm V) (fieldRow E hcov) (rayResidue (primeModulus E S) α : ℂ)
    rw [rayResidue_primeModulus_complex]
    exact validRow_field E hV hcov hc
  | twisted χ =>
    obtain ⟨hm,hn,A,ha,hχ⟩ := ht
    exact validRow_arithmetic hV hcov (ψ := χ) (fun i => (hn i).le)
      (hecke_coordinate_of_continuations hta hm hn ha hχ)

theorem rowExpansion_twist {t : IdealTwist (primeModulus E S)} (ht : TwistBounds t) :
    RowExpansion (placeNorm V) (twistRow hcov t) (twistLog t) (twistWeight t) := by
  cases t with
  | omitted => exact rowExpansion_missing _
  | trivial =>
    have hm : IdealMultiplicative (fun _ : PrimeToIdeal (primeModulus E S) => (1 : ℂ)) :=
      ⟨fun _ _ => rfl,fun _ _ _ _ => (one_mul _).symm⟩
    exact rowExpansion_ideal hV (not_dvd_primeModulus_iff E hcov) hm
      (fun _ => (norm_one (α := ℂ)).le) (tendsto_field_count hc)
  | twisted χ =>
    obtain ⟨hm,hn⟩ := ht
    exact rowExpansion_ideal hV (not_dvd_primeModulus_iff E hcov) hm
      hn (tendsto_field_count hc)

end Manin
