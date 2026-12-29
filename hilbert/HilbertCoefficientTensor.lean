import HilbertTensorHaar

/-! §24. Weak integration against all pure tensors.

The coefficient law is imposed before multiplication by the local
tests, and separately from the weak definition of the operator.
A group translate need not lie in the fixed space. Only the test
integral is restricted to that space. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Finset
open scoped Classical
local notation "ip" => inner (𝕜:=ℂ)
variable {W ι X Z : Type} [Fintype W] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [MeasurableSpace Z]

def testCoefficient (D : W → TestDual) (h : ∀ w σ, (D w).X σ)
    (B : ∀ w, SpectralTest (D w) (h w)) (f : Z → ℂ)
    (C : Z × localPoints D → X → X → ℂ) (u v : X) (z : Z × localPoints D) :=
  f z.1 * (∏ w, (B w).f (z.2 w)) * C z u v

/-- Z carries the remaining factors. The product law for the raw
coefficient has no multiplier or local test in it. -/
structure CoefficientTensor (D : W → TestDual) (h : ∀ w σ, (D w).X σ)
    (B : ∀ w, SpectralTest (D w) (h w)) (σ : ι → ∀ w, (D w).Ω)
    (l : Finset ι) (lam : ι → ℝ) (op : X →ₗ[ℂ] X)
    (L : ∀ w, Subgroup (D w).G) (ν : Measure Z) where
  tensor : ∀ i ∈ l, MultilinearMap ℂ (fun w => ↥(invariantSpace (D w) (L w) (σ i w))) X
  pair : ∀ i hi u v,
    ip (tensor i hi u) (tensor i hi v) = ∏ w, ip (u w).val (v w).val
  orth : ∀ i hi j hj, i ≠ j → ∀ u v, ip (tensor i hi u) (tensor j hj v) = 0
  total : Submodule.span ℂ {x | ∃ i hi u, tensor i hi u = x} = ⊤
  f : Z → ℂ
  away : ι → Z → ℂ
  integrable : ∀ i ∈ l, Integrable (fun z => f z * away i z) ν
  scalar : ∀ i ∈ l, (∫ z, f z * away i z ∂ν) = (lam i:ℂ)
  coeff : Z × localPoints D → X → X → ℂ
  diagonal : ∀ i hi u v, ∀ᵐ z ∂ν.prod (tensorHaar D),
    coeff z (tensor i hi u) (tensor i hi v) =
      away i z.1 * ∏ w, ip (u w).val ((D w).ρ (σ i w) (z.2 w) (v w).val)
  separate : ∀ i hi j hj, i ≠ j → ∀ u v, ∀ᵐ z ∂ν.prod (tensorHaar D),
    coeff z (tensor i hi u) (tensor j hj v) = 0
  weak : ∀ i hi j hj u v, ip (tensor i hi u) (op (tensor j hj v)) =
    ∫ z, testCoefficient D h B f coeff (tensor i hi u) (tensor j hj v) z ∂ν.prod (tensorHaar D)

variable {D : W → TestDual} {h : ∀ w σ, (D w).X σ}
  {B : ∀ w, SpectralTest (D w) (h w)} {σ : ι → ∀ w, (D w).Ω}
  {l : Finset ι} {lam : ι → ℝ} {op : X →ₗ[ℂ] X}
  {L : ∀ w, Subgroup (D w).G} {ν : Measure Z}
  (T : CoefficientTensor D h B σ l lam op L ν)

abbrev tensorFixed (D : W → TestDual) (σ : ι → ∀ w, (D w).Ω)
    (L : ∀ w, Subgroup (D w).G) (i : ι) := ∀ w, ↥(invariantSpace (D w) (L w) (σ i w))

theorem coefficient_separate (i : ι) (hi : i ∈ l) (j : ι) (hj : j ∈ l)
    (hne : i ≠ j) (u : tensorFixed D σ L i) (v : tensorFixed D σ L j) :
    Integrable (testCoefficient D h B T.f T.coeff (T.tensor i hi u) (T.tensor j hj v))
      (ν.prod (tensorHaar D)) ∧ ip (T.tensor i hi u) (op (T.tensor j hj v)) = 0 := by
  have he : testCoefficient D h B T.f T.coeff (T.tensor i hi u) (T.tensor j hj v)
      =ᵐ[ν.prod (tensorHaar D)] 0 := by
    filter_upwards [T.separate i hi j hj hne u v] with z hz
    simp only [testCoefficient,hz,mul_zero,Pi.zero_apply]
  rw [T.weak,integral_congr_ae he]
  exact ⟨(integrable_zero _ _ _).congr he.symm,integral_zero _ _⟩

variable [∀ w, SigmaFinite (D w).μ] [SFinite ν]
  (hh : ∀ i ∈ l, ∀ w, h w (σ i w) ∈ invariantSpace (D w) (L w) (σ i w))

theorem coefficient_diagonal (i : ι) (hi : i ∈ l) (u v : tensorFixed D σ L i) :
    Integrable (testCoefficient D h B T.f T.coeff (T.tensor i hi u) (T.tensor i hi v))
      (ν.prod (tensorHaar D)) ∧
    ip (T.tensor i hi u) (op (T.tensor i hi v)) =
      ip (T.tensor i hi u) ((lam i:ℂ) • T.tensor i hi (fun w =>
        fixedTest (D w) (h w) (B w) (L w) (σ i w) (hh i hi w) (v w))) := by
  letI : SigmaFinite (tensorHaar D) := by unfold tensorHaar; infer_instance
  let a := fun z => T.f z * T.away i z
  let b := fun g : localPoints D =>
    ∏ w, (B w).f (g w) * ip (u w).val ((D w).ρ (σ i w) (g w) (v w).val)
  obtain ⟨hb,he⟩ := tensor_coefficients D h B L (σ i) (hh i hi) u v
  have hc : testCoefficient D h B T.f T.coeff (T.tensor i hi u) (T.tensor i hi v)
      =ᵐ[ν.prod (tensorHaar D)] fun z => a z.1 * b z.2 := by
    filter_upwards [T.diagonal i hi u v] with z hz
    rw [testCoefficient,hz]
    unfold a b
    rw [prod_mul_distrib]
    ring
  refine ⟨((T.integrable i hi).mul_prod hb).congr hc.symm,?_⟩
  rw [T.weak,integral_congr_ae hc,integral_prod_mul a b,inner_smul_right,T.pair]
  unfold a b
  rw [T.scalar i hi,he]

/-- All matrix coefficients against spanning pure tensors agree with
the proposed vector. This also tests the components not containing i. -/
theorem coefficient_factor (i : ι) (hi : i ∈ l) (v : tensorFixed D σ L i) :
    op (T.tensor i hi v) = (lam i:ℂ) • T.tensor i hi (fun w =>
      fixedTest (D w) (h w) (B w) (L w) (σ i w) (hh i hi w) (v w)) := by
  apply ext_inner_left ℂ
  intro y
  have hy : y ∈ Submodule.span ℂ {x | ∃ j hj u, T.tensor j hj u = x} := by rw [T.total]; simp
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨j,hj,u,rfl⟩
    by_cases hj' : j = i
    · subst j
      exact (coefficient_diagonal T hh i hi u v).2
    rw [(coefficient_separate T j hj i hi hj' u v).2,inner_smul_right,
      T.orth j hj i hi hj',mul_zero]
  · simp
  · intro a b _ _ ha hb
    rw [inner_add_left,inner_add_left,ha,hb]
  intro a x _ hx
  rw [inner_smul_left,inner_smul_left,hx]

def tensorOfCoefficients : FixedTensor D h B σ l lam op where
  level := L
  fixed := hh
  tensor := T.tensor
  pair := T.pair
  orth := T.orth
  total := T.total
  factor := coefficient_factor T hh

end QuadraticTwists.Hilbert.Hecke
