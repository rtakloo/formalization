import Manin.SplitNorm
import Manin.DegreeOneSplit
import Manin.NilOnPrimes

/-! §6. Use the rational primes that split completely in a fixed field.
A splitting field of degree one needs no analytic hypothesis. -/
namespace Manin
open MeasureTheory Filter Topology IsDedekindDomain Set
open scoped NumberField Classical

def nilSplitPrimes (E : Type) [Field E] [NumberField E] : Set ℕ :=
  {p | Nat.Prime p ∧ ((Ideal.span {(p : ℤ)}).primesOver (𝓞 E)).ncard = Module.finrank ℚ E}

/-- The normalized counting function at integer arguments in the
nontrivial case is the fixed-field input from Chebotarev. -/
def NilSplitCount (E : Type) [Field E] [NumberField E] : Prop :=
  1 < Module.finrank ℚ E →
    Tendsto (fun n : ℕ => (((Finset.Ioc 0 n).filter (· ∈ nilSplitPrimes E)).card : ℝ) *
      Real.log n / n) atTop (𝓝 ((Module.finrank ℚ E : ℝ)⁻¹))

theorem nil_prime_set_of_split_count {E : Type} [Field E] [NumberField E] (h : NilSplitCount E) :
    NilPrimeSet (nilSplitPrimes E) := by
  have hpos : 0 < Module.finrank ℚ E := Module.finrank_pos
  rcases (show 1 ≤ Module.finrank ℚ E from hpos).eq_or_lt with he | hl
  · left
    ext p
    exact ⟨fun hp => hp.1, fun hp => ⟨hp,degree_one_split E he.symm hp⟩⟩
  · exact Or.inr ⟨_,inv_pos.mpr (Nat.cast_pos.mpr hpos),h hl⟩

theorem nil_norm_place_split (K : Type) [Field K] [NumberField K]
    (E : Type) [Field E] [NumberField E] [Algebra K E] (p : nilSplitPrimes E) :
    ∃ v : HeightOneSpectrum (𝓞 K), Ideal.absNorm v.asIdeal = p.val :=
  exists_place_absNorm_of_split_extension K (E := E) p.property.1 p.property.2

end Manin
