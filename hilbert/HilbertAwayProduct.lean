import HilbertSphericalScalar
import Mathlib.MeasureTheory.Integral.Pi

/-! §24. The finite product over the same primes and ideal exponents
as in the geometric calculation. The residual coordinate is reserved
for the archimedean factors and the omitted maximal compacts. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped Classical
variable {F Z : Type} [Field F] [NumberField F] [MeasurableSpace Z]
  {S : Set (Ideal (𝓞 F))} {K : ℝ}
attribute [local instance] projMeas projBorel localMeas localBorel localProper hHaar

abbrev GoodPoints (S : Set (Ideal (𝓞 F))) (K : ℝ) := ∀ j : Places S K, ProjectiveAt (goodPlace j)

variable (I : Ideal (𝓞 F)) (μ : ∀ j : Places S K, Measure (ProjectiveAt (goodPlace j)))
  [∀ j, IsFiniteMeasureOnCompacts (μ j)]
  (b : ∀ j : Places S K, ProjectiveAt (goodPlace j) → ℂ) (x : Places S K → ℝ)

def goodTest (g : GoodPoints S K) : ℂ :=
  ∏ j, sphericalTest (goodPlace j) (heckeExponents I j) (g j)

def goodCoeff (g : GoodPoints S K) : ℂ := ∏ j, b j (g j)

theorem good_sigma : SigmaFinite (Measure.pi μ) := by
  letI : ∀ j, SigmaFinite (μ j) := fun j => spherical_sigma (goodPlace j) (μ j)
  infer_instance

theorem good_scalar (H : ∀ j, SphericalInput (goodPlace j) (μ j) (b j) (x j) (heckeExponents I j)) :
    Integrable (fun g => goodTest I g * goodCoeff b g) (Measure.pi μ) ∧
    (∫ g, goodTest I g * goodCoeff b g ∂Measure.pi μ) =
      (Primes.basis (heckeExponents I) x:ℂ) := by
  letI : ∀ j, MeasureSpace (ProjectiveAt (goodPlace j)) := fun j => ⟨μ j⟩
  letI : ∀ j, SigmaFinite (volume : Measure (ProjectiveAt (goodPlace j))) :=
    fun j => spherical_sigma (goodPlace j) (μ j)
  let f := fun j (g : ProjectiveAt (goodPlace j)) =>
    sphericalTest (goodPlace j) (heckeExponents I j) g * b j g
  have he (j) := spherical_scalar (goodPlace j) (μ j) (b j) (x j) (heckeExponents I j) (H j)
  simp only [goodTest,goodCoeff,← prod_mul_distrib,Primes.basis,Complex.ofReal_prod]
  exact ⟨Integrable.fintype_prod_dep (f:=f) (fun j => (he j).1),
    (integral_fintype_prod_eq_prod (Places S K) f).trans (prod_congr rfl fun j _ => (he j).2)⟩

variable (ν : Measure Z) [SFinite ν] (f a : Z → ℂ)

def awayTest (z : Z × GoodPoints S K) := f z.1 * goodTest I z.2
def awayCoefficient (z : Z × GoodPoints S K) := a z.1 * goodCoeff b z.2

theorem away_sfinite : SFinite (ν.prod (Measure.pi μ)) := by
  letI := good_sigma μ
  infer_instance

theorem away_integral
    (H : ∀ j, SphericalInput (goodPlace j) (μ j) (b j) (x j) (heckeExponents I j))
    (hi : Integrable (fun z => f z * a z) ν) (hu : (∫ z, f z * a z ∂ν) = 1) :
    Integrable (fun z => awayTest I f z * awayCoefficient b a z) (ν.prod (Measure.pi μ)) ∧
    (∫ z, awayTest I f z * awayCoefficient b a z ∂ν.prod (Measure.pi μ)) =
      (Primes.basis (heckeExponents I) x:ℂ) := by
  letI := good_sigma μ
  obtain ⟨hg,he⟩ := good_scalar I μ b x H
  have eq : (fun z : Z × GoodPoints S K => awayTest I f z * awayCoefficient b a z) =
      fun z => (f z.1 * a z.1) * (goodTest I z.2 * goodCoeff b z.2) :=
    funext fun _ => mul_mul_mul_comm _ _ _ _
  rw [eq]
  refine ⟨hi.mul_prod hg,?_⟩
  rw [integral_prod_mul (fun z => f z * a z) (fun g => goodTest I g * goodCoeff b g),hu,he,one_mul]

end QuadraticTwists.Hilbert.Hecke
