import HilbertHarmonicOriginalRay

/-! §29, lines 6856–6868. The finite places used for the inducing modulus
are the prime divisors of extended level primes. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain
open scoped Classical
variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

def harmonicBelow (w : FinitePlace K) : FinitePlace F :=
  FinitePlace.mk ⟨w.maximalIdeal.asIdeal.comap (algebraMap (𝓞 F) (𝓞 K)),
    Ideal.comap_isPrime _ _, fun h => w.maximalIdeal.ne_bot (Ideal.eq_bot_of_comap_eq_bot h)⟩

theorem harmonic_below_ideal (w : FinitePlace K) :
    (harmonicBelow F K w).maximalIdeal.asIdeal =
      w.maximalIdeal.asIdeal.comap (algebraMap (𝓞 F) (𝓞 K)) := by
  rw [harmonicBelow, FinitePlace.maximalIdeal_mk]

theorem harmonic_below_dvd (w : FinitePlace K) (v : FinitePlace F) :
    harmonicBelow F K w = v ↔
    w.maximalIdeal.asIdeal ∣ v.maximalIdeal.asIdeal.map (algebraMap (𝓞 F) (𝓞 K)) := by
  rw [Ideal.dvd_iff_le, Ideal.map_le_iff_le_comap, ← harmonic_below_ideal]
  constructor
  · rintro rfl
    exact le_rfl
  intro h
  exact FinitePlace.maximalIdeal_injective (HeightOneSpectrum.ext
    (v.maximalIdeal.isMaximal.eq_of_le (harmonicBelow F K w).maximalIdeal.isPrime.ne_top h).symm)

theorem harmonic_below_finite (v : FinitePlace F) :
    {w : FinitePlace K | harmonicBelow F K w = v}.Finite := by
  have nz : v.maximalIdeal.asIdeal.map (algebraMap (𝓞 F) (𝓞 K)) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot v.maximalIdeal.ne_bot
  refine ((Ideal.finite_factors nz).preimage FinitePlace.maximalIdeal_injective.injOn).subset ?_
  exact fun w hw => (harmonic_below_dvd F K w v).mp hw

end QuadraticTwists.Hilbert.Hecke
