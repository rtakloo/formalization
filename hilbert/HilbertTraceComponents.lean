import HilbertTensorWW
import HilbertCoefficientTensor

/-! §24. Use the local levels of the original tests, in the coordinates
before the fixed inverse-different translation. All the local invariant
spaces are taken at these levels, including the zero-multiplier summands. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical
variable {ι F X Z : Type} [Field F] [NumberField F]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [MeasurableSpace Z]
attribute [local instance] localMeas localBorel localProper hHaar
variable (bad : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (data : ∀ w ∈ bad, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (component : ∀ w (hw : w ∈ bad), ι → (data w hw).D.Ω)
  (l : Finset ι) (lam : ι → ℝ) (op : X →ₗ[ℂ] X)

/-- Choose the local newform data once, and a level controlling
all representations in the finite space, not only the support of A. -/
structure TraceLevels where
  label : ∀ v : ↥bad, (data v.val v.property).D.Ω → LocalLabel
  x : ∀ v : ↥bad, (data v.val v.property).D.Ω → ℝ
  family : ∀ v : ↥bad, let T := data v.val v.property
    LocalFamily v.val T.D T.ψ T.P T.h T.H (label v) (x v)
  R : ↥bad → ℕ
  large : ∀ v, 2 ≤ R v
  bound : ∀ i ∈ l, ∀ v : ↥bad, (label v (component v.val v.property i)).1 ≤ R v

/-- A nonzero level-fixed summand can occur only up to the level,
by the local dimension formula. -/
def levelsOfOccurrence
    (label : ∀ v : ↥bad, (data v.val v.property).D.Ω → LocalLabel)
    (x : ∀ v : ↥bad, (data v.val v.property).D.Ω → ℝ)
    (family : ∀ v : ↥bad, let T := data v.val v.property
      LocalFamily v.val T.D T.ψ T.P T.h T.H (label v) (x v))
    (R : ↥bad → ℕ) (large : ∀ v, 2 ≤ R v)
    (occ : ∀ i ∈ l, ∀ v : ↥bad, Nontrivial (invariantSpace (data v.val v.property).D
      ((family v).levels (R v)) (component v.val v.property i))) :
    TraceLevels bad τ data component l where
  label := label
  x := x
  family := family
  R := R
  large := large
  bound := by
    intro i hi v
    let t := data v.val v.property
    let σ := component v.val v.property i
    letI := (family v).finite (R v) σ
    have hp : 0 < Module.finrank ℂ (invariantSpace t.D ((family v).levels (R v)) σ) :=
      Module.finrank_pos_iff.mpr (occ i hi v)
    rw [(family v).dim] at hp
    change (label v σ).1 ≤ R v
    omega

variable (A : TraceLevels bad τ data component l) (ν : Measure Z)

abbrev TraceCoefficients :=
  CoefficientTensor (fun v : ↥bad => (data v.val v.property).D)
    (fun v => (data v.val v.property).h) (fun v => (data v.val v.property).B)
    (fun i v => component v.val v.property i) l lam op
    (fun v => (A.family v).levels (A.R v)) ν

variable [SFinite ν] (T : TraceCoefficients bad τ data component l lam op A ν)

def tensorFromPlaces : TraceTensor bad τ data component l lam op := by
  letI : ∀ v : ↥bad, SigmaFinite (data v.val v.property).D.μ :=
    fun v => trace_sigma_finite v.val (data v.val v.property)
  apply tensorOfCoefficients T
  intro i hi v
  let t := data v.val v.property
  exact family_shell_fixed v.val t.D t.ψ t.P t.h t.H (A.label v) (A.x v)
    (A.family v) (A.R v) (A.large v) (component v.val v.property i) (A.bound i hi v)

theorem tensor_from_places (i : ι) (hi : i ∈ l) :
    (tensorFromPlaces bad τ data component l lam op A ν T).line i =
      T.tensor i hi (fun v =>
        let t := data v.val v.property
        ⟨t.h (component v.val v.property i),
          family_shell_fixed v.val t.D t.ψ t.P t.h t.H (A.label v) (A.x v)
            (A.family v) (A.R v) (A.large v) (component v.val v.property i) (A.bound i hi v)⟩) :=
  (tensorFromPlaces bad τ data component l lam op A ν T).line_eq i hi

end QuadraticTwists.Hilbert.Hecke
