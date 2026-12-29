import HilbertAwayProduct
import HilbertTraceComponents

/-! §24. Use the local spherical law on each determinant shell.
The residual coefficient paired with its test has integral one. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
local notation "ip" => inner (𝕜:=ℂ)
variable {F W ι X Z : Type} [Field F] [NumberField F] [Fintype W]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [MeasurableSpace Z]
  {S : Set (Ideal (𝓞 F))} {K : ℝ}
attribute [local instance] projMeas projBorel localMeas localBorel localProper hHaar

structure SphericalTensor (D : W → TestDual) (h : ∀ w σ, (D w).X σ)
    (B : ∀ w, SpectralTest (D w) (h w)) (σ : ι → ∀ w, (D w).Ω)
    (l : Finset ι) (op : X →ₗ[ℂ] X)
    (L : ∀ w, Subgroup (D w).G) (I : Ideal (𝓞 F))
    (μ : ∀ j : Places S K, Measure (ProjectiveAt (goodPlace j)))
    (x : ι → Places S K → ℝ) (ν : Measure Z) where
  tensor : ∀ i ∈ l, MultilinearMap ℂ (fun w => ↥(invariantSpace (D w) (L w) (σ i w))) X
  pair : ∀ i hi u v,
    ip (tensor i hi u) (tensor i hi v) = ∏ w, ip (u w).val (v w).val
  orth : ∀ i hi j hj, i ≠ j → ∀ u v, ip (tensor i hi u) (tensor j hj v) = 0
  total : Submodule.span ℂ {x | ∃ i hi u, tensor i hi u = x} = ⊤
  f : Z → ℂ
  rest : ι → Z → ℂ
  integrable : ∀ i ∈ l, Integrable (fun z => f z * rest i z) ν
  unit : ∀ i ∈ l, (∫ z, f z * rest i z ∂ν) = 1
  good : ι → ∀ j : Places S K, ProjectiveAt (goodPlace j) → ℂ
  localLaw : ∀ i ∈ l, ∀ j, SphericalInput (goodPlace j) (μ j) (good i j) (x i j) (heckeExponents I j)
  coeff : (Z × GoodPoints S K) × localPoints D → X → X → ℂ
  diagonal : ∀ i hi u v, ∀ᵐ z ∂(ν.prod (Measure.pi μ)).prod (tensorHaar D),
    coeff z (tensor i hi u) (tensor i hi v) =
      awayCoefficient (good i) (rest i) z.1 * ∏ w, ip (u w).val ((D w).ρ (σ i w) (z.2 w) (v w).val)
  separate : ∀ i hi j hj, i ≠ j → ∀ u v, ∀ᵐ z ∂(ν.prod (Measure.pi μ)).prod (tensorHaar D),
    coeff z (tensor i hi u) (tensor j hj v) = 0
  weak : ∀ i hi j hj u v, ip (tensor i hi u) (op (tensor j hj v)) =
    ∫ z, testCoefficient D h B (awayTest I f) coeff (tensor i hi u) (tensor j hj v) z
      ∂(ν.prod (Measure.pi μ)).prod (tensorHaar D)

variable {l : Finset ι} {op : X →ₗ[ℂ] X}
  {I : Ideal (𝓞 F)} {μ : ∀ j : Places S K, Measure (ProjectiveAt (goodPlace j))}
  [∀ j, IsFiniteMeasureOnCompacts (μ j)] {x : ι → Places S K → ℝ} {ν : Measure Z} [SFinite ν]

def sphericalCoefficients {D : W → TestDual} {h : ∀ w σ, (D w).X σ}
    {B : ∀ w, SpectralTest (D w) (h w)} {σ : ι → ∀ w, (D w).Ω}
    {L : ∀ w, Subgroup (D w).G} (T : SphericalTensor D h B σ l op L I μ x ν) :
    CoefficientTensor D h B σ l (fun i => Primes.basis (heckeExponents I) (x i))
      op L (ν.prod (Measure.pi μ)) where
  tensor := T.tensor
  pair := T.pair
  orth := T.orth
  total := T.total
  f := awayTest I T.f
  away := fun i => awayCoefficient (T.good i) (T.rest i)
  integrable := fun i hi => (away_integral I μ (T.good i) (x i) ν T.f (T.rest i)
    (T.localLaw i hi) (T.integrable i hi) (T.unit i hi)).1
  scalar := fun i hi => (away_integral I μ (T.good i) (x i) ν T.f (T.rest i)
    (T.localLaw i hi) (T.integrable i hi) (T.unit i hi)).2
  coeff := T.coeff
  diagonal := T.diagonal
  separate := T.separate
  weak := T.weak

/-- Concrete input to coefficient_ww. The s-finite product instance
for that theorem is provided by away_sfinite. -/
def sphericalTrace {bad : Finset (FinitePlace F)} {τ : ∀ w : FinitePlace F, fieldAt w → ℂ}
    {data : ∀ w ∈ bad, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w)}
    {component : ∀ w (hw : w ∈ bad), ι → (data w hw).D.Ω}
    (A : TraceLevels bad τ data component l)
    (T : SphericalTensor (fun v : ↥bad => (data v.val v.property).D)
      (fun v => (data v.val v.property).h) (fun v => (data v.val v.property).B)
      (fun i v => component v.val v.property i) l op
      (fun v => (A.family v).levels (A.R v)) I μ x ν) :
    TraceCoefficients bad τ data component l (fun i => Primes.basis (heckeExponents I) (x i))
      op A (ν.prod (Measure.pi μ)) := sphericalCoefficients T

end QuadraticTwists.Hilbert.Hecke
