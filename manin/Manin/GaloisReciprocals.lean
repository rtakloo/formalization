import Manin.LatticeBox
import Manin.LatticeDensity
import Manin.PrimeIdealSum
import Manin.PrimeLower
import Manin.GaloisSplit
import Manin.NilSplitting

/-! §6. The reciprocal sum for completely split rational primes
diverges by elementary ideal counting and Galois symmetry. -/
namespace Manin
open Filter IsDedekindDomain
open scoped NumberField nonZeroDivisors

theorem numberField_prime_divergence (E : Type*) [Field E] [NumberField E] :
    ¬ Summable (fun v : HeightOneSpectrum (𝓞 E) => (Ideal.absNorm v.asIdeal : ℝ)⁻¹) :=
  prime_reciprocals_of_ideal_divergence (ideal_reciprocals_of_box (lattice_box_count E))

theorem galois_split_reciprocals (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] :
    ¬ Summable (fun p : nilSplitPrimes E => (p.val : ℝ)⁻¹) := by
  intro hs
  apply numberField_prime_divergence E
  refine summable_primes_of_selection hs ?_
  filter_upwards [eventually_split_of_place_absNorm E] with p h hp hv
  exact ⟨hp,h hp hv⟩

end Manin
