import Manin.UnitarySpectralMultiplicity
import Mathlib.RepresentationTheory.Tannaka
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RepresentationTheory.Maschke
import Mathlib.Data.Complex.FiniteDimensional

/-! Provisional A213, §29 v1 lines 6804–6814. The complex ordered left-convolution operator
commutes with the complex right-regular action. This is the precise
representation orientation needed for the Gram eigenspace argument. -/

namespace Manin

open Finset
open scoped Classical

variable {G : Type} [Group G] [Fintype G]

noncomputable def unitaryComplexLeftConvolution
    (f ψ : G → ℂ) (x : G) : ℂ :=
  ∑ y : G, f y * ψ (y⁻¹ * x)

/-- Left convolution intertwines every right regular translation,
including in noncommutative groups. -/
theorem unitary_complex_left_commutes_right_regular
    (f ψ : G → ℂ) (s x : G) :
    unitaryComplexLeftConvolution f
      (TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G) s ψ) x =
      TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G) s
        (unitaryComplexLeftConvolution f ψ) x := by
  simp [unitaryComplexLeftConvolution,
    TannakaDuality.FiniteGroup.rightRegular_apply, mul_assoc]

noncomputable def unitaryComplexRightProjection
    (H : Subgroup G) (ψ : G → ℂ) (x : G) : ℂ :=
  (∑ h : H, ψ (x * (h : G)⁻¹)) / (Fintype.card H : ℂ)

noncomputable def unitaryComplexProjectionLinear (H : Subgroup G) :
    Module.End ℂ (G → ℂ) where
  toFun ψ := unitaryComplexRightProjection H ψ
  map_add' ψ φ := by
    funext x
    simp [unitaryComplexRightProjection, sum_add_distrib, add_div]
  map_smul' a ψ := by
    funext x
    change (∑ h : H, a * ψ (x * (h : G)⁻¹)) /
      (Fintype.card H : ℂ) =
      a * ((∑ h : H, ψ (x * (h : G)⁻¹)) / (Fintype.card H : ℂ))
    rw [← mul_sum]
    ring

/-- For normal `H`, the complex right projector intertwines the actual
right-regular representation. -/
theorem unitary_complex_projection_right_regular
    (H : Subgroup G) [H.Normal] (ψ : G → ℂ) (s x : G) :
    unitaryComplexRightProjection H
      (TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G) s ψ) x =
      TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G) s
        (unitaryComplexRightProjection H ψ) x := by
  unfold unitaryComplexRightProjection
  simp only [TannakaDuality.FiniteGroup.rightRegular_apply]
  congr 1
  let e : H ≃ H := (MulAut.conjNormal s⁻¹).toEquiv
  have hsum := Equiv.sum_comp e
    (fun h : H => ψ (x * s * (h : G)⁻¹))
  simpa [e, mul_inv_rev, mul_assoc] using hsum

/-- The complex right-regular representation preserves the projector
kernel when `H` is normal. -/
theorem unitary_complex_projection_kernel_right_stable
    (H : Subgroup G) [H.Normal] (ψ : G → ℂ)
    (hker : ∀ x, unitaryComplexRightProjection H ψ x = 0)
    (s x : G) :
    unitaryComplexRightProjection H
      (TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G) s ψ) x = 0 := by
  rw [unitary_complex_projection_right_regular]
  exact hker (x * s)

/-- Ordered complex left convolution as a finite-dimensional linear map. -/
noncomputable def unitaryComplexLeftLinear (f : G → ℂ) :
    Module.End ℂ (G → ℂ) where
  toFun ψ := unitaryComplexLeftConvolution f ψ
  map_add' ψ φ := by
    funext x
    simp [unitaryComplexLeftConvolution, mul_add, sum_add_distrib]
  map_smul' a ψ := by
    funext x
    simp [unitaryComplexLeftConvolution, smul_eq_mul,
      mul_assoc, mul_left_comm, mul_comm, ← Finset.mul_sum]

/-- Complex Gram operator; for real `f`, this is the complexification of
the A209 real Gram operator. -/
noncomputable def unitaryComplexGram (f : G → ℂ) :
    Module.End ℂ (G → ℂ) :=
  (unitaryComplexLeftLinear (fun z => star (f z⁻¹))).comp
    (unitaryComplexLeftLinear f)

theorem unitary_complex_left_linear_commutes_right_regular
    (f : G → ℂ) (s : G) :
    (unitaryComplexLeftLinear f).comp
      (TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G) s) =
    (TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G) s).comp
      (unitaryComplexLeftLinear f) := by
  apply LinearMap.ext
  intro ψ
  funext x
  exact unitary_complex_left_commutes_right_regular f ψ s x

theorem unitary_complex_gram_commutes_right_regular
    (f : G → ℂ) (s : G) :
    (unitaryComplexGram f).comp
      (TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G) s) =
    (TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G) s).comp
      (unitaryComplexGram f) := by
  simp only [unitaryComplexGram, LinearMap.comp_assoc]
  rw [unitary_complex_left_linear_commutes_right_regular,
    ← LinearMap.comp_assoc,
    unitary_complex_left_linear_commutes_right_regular,
    LinearMap.comp_assoc]

/-- Every complex Gram eigenspace is a right-regular subrepresentation. -/
theorem unitary_complex_gram_eigenspace_right_stable
    (f : G → ℂ) (z : ℂ) (s : G) (ψ : G → ℂ)
    (hψ : ψ ∈ (unitaryComplexGram f).eigenspace z) :
    TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G) s ψ ∈
      (unitaryComplexGram f).eigenspace z := by
  exact unitary_commuting_eigenspace_stable
    (unitaryComplexGram f)
    (fun s => TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G) s)
    (unitary_complex_gram_commutes_right_regular f) z s ψ hψ

/-- The intersection of a Gram eigenspace with the normal-subgroup
projector kernel is stable under the actual complex right regular action. -/
theorem unitary_complex_gram_kernel_eigenspace_right_stable
    (H : Subgroup G) [H.Normal]
    (f : G → ℂ) (z : ℂ) (s : G) (ψ : G → ℂ)
    (heig : ψ ∈ (unitaryComplexGram f).eigenspace z)
    (hker : ∀ x, unitaryComplexRightProjection H ψ x = 0) :
    (TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G) s ψ ∈
      (unitaryComplexGram f).eigenspace z) ∧
    (∀ x, unitaryComplexRightProjection H
      (TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G) s ψ) x = 0) :=
  ⟨unitary_complex_gram_eigenspace_right_stable f z s ψ heig,
    unitary_complex_projection_kernel_right_stable H ψ hker s⟩

/-- Ordered complex convolution agrees with the complexification of
the real counting convolution on real-valued functions. -/
theorem unitary_complex_left_of_real
    (f g : G → ℝ) (x : G) :
    unitaryComplexLeftConvolution
      (fun y => (f y : ℂ)) (fun y => (g y : ℂ)) x =
      (unitaryFiniteConvolution f g x : ℂ) := by
  simp [unitaryComplexLeftConvolution, unitaryFiniteConvolution]

/-- The complex Gram operator restricts on real vectors to the real Gram
operator already checked in A209. -/
theorem unitary_complex_gram_of_real
    (f g : G → ℝ) (x : G) :
    unitaryComplexGram (fun y => (f y : ℂ))
      (fun y => (g y : ℂ)) x =
      (unitaryGramLinear f g x : ℂ) := by
  simp only [unitaryComplexGram, LinearMap.comp_apply,
    unitaryComplexLeftLinear, unitaryGramLinear,
    unitaryLeftConvolutionLinear]
  change unitaryComplexLeftConvolution
    (fun z => star ((f z⁻¹ : ℝ) : ℂ))
      (unitaryComplexLeftConvolution (fun y => (f y : ℂ))
        (fun y => (g y : ℂ))) x =
    (unitaryFiniteConvolution (fun z => f z⁻¹)
      (unitaryFiniteConvolution f g) x : ℂ)
  simp only [Complex.star_def, Complex.conj_ofReal]
  have hfirst (y : G) :
      unitaryComplexLeftConvolution (fun z => (f z : ℂ))
        (fun z => (g z : ℂ)) y =
        (unitaryFiniteConvolution f g y : ℂ) :=
    unitary_complex_left_of_real f g y
  have hfun : unitaryComplexLeftConvolution (fun z => (f z : ℂ))
      (fun z => (g z : ℂ)) =
      fun y => (unitaryFiniteConvolution f g y : ℂ) := by
    funext y
    exact hfirst y
  rw [hfun]
  simpa using unitary_complex_left_of_real
    (fun y => f y⁻¹) (unitaryFiniteConvolution f g) x

theorem unitary_complex_projection_of_real
    (H : Subgroup G) (ψ : G → ℝ) (x : G) :
    unitaryComplexRightProjection H (fun y => (ψ y : ℂ)) x =
      (unitaryContactProjection H ψ x : ℂ) := by
  simp [unitaryComplexRightProjection, unitaryContactProjection]

omit [Group G] [Fintype G] in
/-- A complex-valued function is the sum of its real and imaginary parts. -/
theorem unitary_complex_function_decompose (ψ : G → ℂ) :
    ψ = (fun y => ((ψ y).re : ℂ)) +
      (Complex.I : ℂ) • (fun y => ((ψ y).im : ℂ)) := by
  funext y
  simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
    (Complex.re_add_im (ψ y)).symm

/-- Complex Gram on an arbitrary vector splits into the real Gram operator
on its real and imaginary parts. -/
theorem unitary_complex_gram_decompose
    (f : G → ℝ) (ψ : G → ℂ) (x : G) :
    unitaryComplexGram (fun y => (f y : ℂ)) ψ x =
      (unitaryGramLinear f (fun y => (ψ y).re) x : ℂ) +
        Complex.I * (unitaryGramLinear f (fun y => (ψ y).im) x : ℂ) := by
  conv_lhs => rw [unitary_complex_function_decompose ψ]
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [unitary_complex_gram_of_real, unitary_complex_gram_of_real]

/-- The normal-subgroup projector has the same real/imaginary split. -/
theorem unitary_complex_projection_decompose
    (H : Subgroup G) (ψ : G → ℂ) (x : G) :
    unitaryComplexRightProjection H ψ x =
      (unitaryContactProjection H (fun y => (ψ y).re) x : ℂ) +
        Complex.I * (unitaryContactProjection H (fun y => (ψ y).im) x : ℂ) := by
  change unitaryComplexProjectionLinear H ψ x = _
  conv_lhs => rw [unitary_complex_function_decompose ψ]
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change unitaryComplexRightProjection H (fun y => ((ψ y).re : ℂ)) x +
      Complex.I * unitaryComplexRightProjection H (fun y => ((ψ y).im : ℂ)) x = _
  rw [unitary_complex_projection_of_real, unitary_complex_projection_of_real]

/-- The complex Gram eigenspace inside the normal-subgroup projector
kernel, as an actual finite-dimensional submodule. -/
noncomputable def unitaryComplexGramKernelEigenspace
    (H : Subgroup G) (f : G → ℂ) (z : ℂ) :
    Submodule ℂ (G → ℂ) :=
  (unitaryComplexGram f).eigenspace z ⊓
    LinearMap.ker (unitaryComplexProjectionLinear H)

noncomputable def unitaryRealProjectionLinear (H : Subgroup G) :
    Module.End ℝ (G → ℝ) where
  toFun ψ := unitaryContactProjection H ψ
  map_add' ψ φ := by
    funext x
    simp [unitaryContactProjection, sum_add_distrib, add_div]
  map_smul' c ψ := by
    funext x
    change (∑ h : H, c * ψ (x * (h : G)⁻¹)) /
        (Fintype.card H : ℝ) =
      c * ((∑ h : H, ψ (x * (h : G)⁻¹)) / (Fintype.card H : ℝ))
    rw [← Finset.mul_sum]
    ring

noncomputable def unitaryRealGramKernelEigenspace
    (H : Subgroup G) (f : G → ℝ) (z : ℝ) :
    Submodule ℝ (G → ℝ) :=
  (unitaryGramLinear f).eigenspace z ⊓
    LinearMap.ker (unitaryRealProjectionLinear H)

/-- Real Gram-kernel eigenvectors map into the corresponding complex
right-regular stable eigenspace. The converse dimension comparison remains
an independent real/complex spectral bridge. -/
theorem unitary_real_gram_kernel_to_complex
    (H : Subgroup G) (f ψ : G → ℝ) (z : ℝ)
    (heig : ψ ∈ (unitaryGramLinear f).eigenspace z)
    (hker : ∀ x, unitaryContactProjection H ψ x = 0) :
    (fun y => (ψ y : ℂ)) ∈
      unitaryComplexGramKernelEigenspace H (fun y => (f y : ℂ)) (z : ℂ) := by
  have heq : unitaryGramLinear f ψ = z • ψ :=
    (Module.End.mem_eigenspace_iff).mp heig
  constructor
  · apply (Module.End.mem_eigenspace_iff).mpr
    funext x
    rw [unitary_complex_gram_of_real]
    have hx := congrFun heq x
    simpa [Pi.smul_apply, smul_eq_mul] using congrArg (fun r : ℝ => (r : ℂ)) hx
  · apply LinearMap.mem_ker.mpr
    funext x
    change unitaryComplexRightProjection H (fun y => (ψ y : ℂ)) x = 0
    rw [unitary_complex_projection_of_real, hker]
    norm_num

/-- The converse direction: a complex eigenvector in the projector kernel
has real and imaginary parts in the corresponding real eigenspace and
projector kernel. -/
theorem unitary_complex_gram_kernel_parts_real
    (H : Subgroup G) (f : G → ℝ) (z : ℝ) (ψ : G → ℂ)
    (heig : ψ ∈ unitaryComplexGramKernelEigenspace H
      (fun y => (f y : ℂ)) (z : ℂ)) :
    ((fun y => (ψ y).re) ∈ (unitaryGramLinear f).eigenspace z ∧
      ∀ x, unitaryContactProjection H (fun y => (ψ y).re) x = 0) ∧
    ((fun y => (ψ y).im) ∈ (unitaryGramLinear f).eigenspace z ∧
      ∀ x, unitaryContactProjection H (fun y => (ψ y).im) x = 0) := by
  rcases heig with ⟨heig, hker⟩
  have heq := (Module.End.mem_eigenspace_iff).mp heig
  have hgramRe (x : G) :
      unitaryGramLinear f (fun y => (ψ y).re) x = z * (ψ x).re := by
    have hx := congrFun heq x
    rw [unitary_complex_gram_decompose] at hx
    have hr := congrArg Complex.re hx
    simpa [Pi.smul_apply, smul_eq_mul, Complex.add_re, Complex.mul_re] using hr
  have hgramIm (x : G) :
      unitaryGramLinear f (fun y => (ψ y).im) x = z * (ψ x).im := by
    have hx := congrFun heq x
    rw [unitary_complex_gram_decompose] at hx
    have hi := congrArg Complex.im hx
    simpa [Pi.smul_apply, smul_eq_mul, Complex.add_im, Complex.mul_im] using hi
  have hprojRe (x : G) :
      unitaryContactProjection H (fun y => (ψ y).re) x = 0 := by
    have hx := congrFun (LinearMap.mem_ker.mp hker) x
    change unitaryComplexRightProjection H ψ x = 0 at hx
    rw [unitary_complex_projection_decompose] at hx
    have hr := congrArg Complex.re hx
    simpa [Complex.add_re, Complex.mul_re] using hr
  have hprojIm (x : G) :
      unitaryContactProjection H (fun y => (ψ y).im) x = 0 := by
    have hx := congrFun (LinearMap.mem_ker.mp hker) x
    change unitaryComplexRightProjection H ψ x = 0 at hx
    rw [unitary_complex_projection_decompose] at hx
    have hi := congrArg Complex.im hx
    simpa [Complex.add_im, Complex.mul_im] using hi
  refine ⟨⟨?_, hprojRe⟩, ⟨?_, hprojIm⟩⟩
  · apply (Module.End.mem_eigenspace_iff).mpr
    funext x
    simpa [Pi.smul_apply, smul_eq_mul] using hgramRe x
  · apply (Module.End.mem_eigenspace_iff).mpr
    funext x
    simpa [Pi.smul_apply, smul_eq_mul] using hgramIm x

/-- Real and imaginary parts identify the complex Gram-kernel eigenspace,
viewed over `ℝ`, with two copies of the real Gram-kernel eigenspace. -/
noncomputable def unitaryGramKernelRealEquiv
    (H : Subgroup G) (f : G → ℝ) (z : ℝ) :
    unitaryComplexGramKernelEigenspace H (fun y => (f y : ℂ)) (z : ℂ) ≃ₗ[ℝ]
      (unitaryRealGramKernelEigenspace H f z ×
        unitaryRealGramKernelEigenspace H f z) where
  toFun ψ := by
    have hp := unitary_complex_gram_kernel_parts_real H f z ψ.1 ψ.2
    exact (⟨fun x => (ψ.1 x).re, hp.1.1, by
      apply LinearMap.mem_ker.mpr
      funext x
      exact hp.1.2 x⟩,
      ⟨fun x => (ψ.1 x).im, hp.2.1, by
      apply LinearMap.mem_ker.mpr
      funext x
      exact hp.2.2 x⟩)
  invFun p := by
    have hfirst : (fun x => (p.1.1 x : ℂ)) ∈
        unitaryComplexGramKernelEigenspace H (fun y => (f y : ℂ)) (z : ℂ) := by
      apply unitary_real_gram_kernel_to_complex H f p.1.1 z p.1.2.1
      intro x
      exact congrFun (LinearMap.mem_ker.mp p.1.2.2) x
    have hsecond : (fun x => (p.2.1 x : ℂ)) ∈
        unitaryComplexGramKernelEigenspace H (fun y => (f y : ℂ)) (z : ℂ) := by
      apply unitary_real_gram_kernel_to_complex H f p.2.1 z p.2.2.1
      intro x
      exact congrFun (LinearMap.mem_ker.mp p.2.2.2) x
    exact ⟨(fun x => (p.1.1 x : ℂ)) +
      Complex.I • (fun x => (p.2.1 x : ℂ)),
      (unitaryComplexGramKernelEigenspace H (fun y => (f y : ℂ)) (z : ℂ)).add_mem
        hfirst ((unitaryComplexGramKernelEigenspace H (fun y => (f y : ℂ)) (z : ℂ)).smul_mem
          Complex.I hsecond)⟩
  left_inv ψ := by
    apply Subtype.ext
    funext x
    change ((ψ.1 x).re : ℂ) + Complex.I * ((ψ.1 x).im : ℂ) = ψ.1 x
    simpa [mul_comm] using (Complex.re_add_im (ψ.1 x))
  right_inv p := by
    apply Prod.ext <;> apply Subtype.ext <;> funext x
    · simp
    · simp
  map_add' ψ φ := by
    apply Prod.ext <;> apply Subtype.ext <;> funext x
    · simp
    · simp
  map_smul' c ψ := by
    apply Prod.ext <;> apply Subtype.ext <;> funext x
    · simp [Pi.smul_apply, smul_eq_mul]
    · simp [Pi.smul_apply, smul_eq_mul]

/-- Exact dimension transfer for the real spectral space and its complex
counterpart. No spectral multiplicity premise is used here. -/
theorem unitary_gram_kernel_real_complex_finrank
    (H : Subgroup G) (f : G → ℝ) (z : ℝ) :
    Module.finrank ℝ (unitaryRealGramKernelEigenspace H f z) =
      Module.finrank ℂ
        (unitaryComplexGramKernelEigenspace H (fun y => (f y : ℂ)) (z : ℂ)) := by
  have h := (unitaryGramKernelRealEquiv H f z).finrank_eq
  rw [finrank_real_of_complex, Module.finrank_prod] at h
  omega

/-- A nonzero Gram-kernel eigenspace has dimension at least `D` once the
independent representation theorem supplies that bound for every nonzero
right-regular stable subspace of the projector kernel. -/
theorem unitary_complex_gram_kernel_eigenspace_finrank_lower
    (H : Subgroup G) [H.Normal]
    (f : G → ℂ) (z : ℂ) (D : ℕ)
    (hminKer : ∀ W : Submodule ℂ (G → ℂ),
      W ≠ ⊥ → W ≤ LinearMap.ker (unitaryComplexProjectionLinear H) →
      (∀ s ψ, ψ ∈ W →
        TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G) s ψ ∈ W) →
      D ≤ Module.finrank ℂ W)
    (hne : unitaryComplexGramKernelEigenspace H f z ≠ ⊥) :
    D ≤ Module.finrank ℂ (unitaryComplexGramKernelEigenspace H f z) := by
  apply hminKer (unitaryComplexGramKernelEigenspace H f z) hne
  · exact inf_le_right
  · intro s ψ hψ
    rcases hψ with ⟨heig, hker⟩
    have hker' : ∀ x, unitaryComplexRightProjection H ψ x = 0 := by
      intro x
      exact congrFun (LinearMap.mem_ker.mp hker) x
    refine ⟨unitary_complex_gram_eigenspace_right_stable f z s ψ heig, ?_⟩
    apply LinearMap.mem_ker.mpr
    funext x
    exact unitary_complex_projection_kernel_right_stable H ψ hker' s x

/-- Semisimplicity extracts a simple constituent from every nonzero
submodule. A lower bound on simple constituents therefore bounds the
dimension of every nonzero stable submodule. -/
theorem unitary_semisimple_submodule_finrank_lower
    {A V : Type} [Ring A] [Algebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [Module A V]
    [IsScalarTower ℂ A V] [Module.Finite ℂ V]
    [IsSemisimpleModule A V]
    (D : ℕ) (W : Submodule A V)
    (hminSimple : ∀ S : Submodule A V,
      S ≤ W → IsSimpleModule A S → D ≤ Module.finrank ℂ S)
    (hW : W ≠ ⊥) :
    D ≤ Module.finrank ℂ W := by
  rcases IsSemisimpleModule.eq_bot_or_exists_simple_le W with hbot | ⟨S, hSW, hS⟩
  · exact False.elim (hW hbot)
  have hdim : Module.finrank ℂ S ≤ Module.finrank ℂ W := by
    have hSWc : S.restrictScalars ℂ ≤ W.restrictScalars ℂ := hSW
    simpa using Submodule.finrank_mono hSWc
  exact (hminSimple S hSW hS).trans hdim

/-- Maschke's theorem reduces a dimension bound for every nonzero stable
subspace of a finite complex representation to a bound for its simple
constituents. The simple-constituent bound is the independent irrep input. -/
theorem unitary_finite_group_module_finrank_lower
    {J U : Type} [Group J] [Fintype J]
    [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    (ρ : Representation ℂ J U) (D : ℕ)
    (W : Submodule (MonoidAlgebra ℂ J) ρ.asModule)
    (hminSimple : ∀ S : Submodule (MonoidAlgebra ℂ J) ρ.asModule,
      S ≤ W → IsSimpleModule (MonoidAlgebra ℂ J) S →
        D ≤ Module.finrank ℂ S)
    (hW : W ≠ ⊥) :
    D ≤ Module.finrank ℂ W := by
  letI : NeZero (Fintype.card J : ℂ) := inferInstance
  letI : Module.Finite ℂ ρ.asModule := by
    change Module.Finite ℂ U
    infer_instance
  exact unitary_semisimple_submodule_finrank_lower D W hminSimple hW

/-- Stability under each group element implies stability under the full
group algebra. This is the algebraic bridge needed to apply Maschke to a
Gram-kernel eigenspace. -/
theorem unitary_group_stable_algebra_stable
    {J U : Type} [Group J] [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ J U) (W : Submodule ℂ U)
    (hstable : ∀ g x, x ∈ W → ρ g x ∈ W)
    (a : MonoidAlgebra ℂ J) (x : U) (hx : x ∈ W) :
    ρ.asAlgebraHom a x ∈ W := by
  induction a using MonoidAlgebra.induction_on with
  | hM g =>
      simpa [Representation.asAlgebraHom_of] using hstable g x hx
  | hadd a b ha hb =>
      simpa using W.add_mem ha hb
  | hsmul c a ha =>
      simpa using W.smul_mem c ha

/-- A complex subspace stable under a representation is a module over the
group algebra, with the same underlying vectors. -/
noncomputable def unitaryGroupStableAsModule
    {J U : Type} [Group J] [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ J U) (W : Submodule ℂ U)
    (hstable : ∀ g x, x ∈ W → ρ g x ∈ W) :
    Submodule (MonoidAlgebra ℂ J) ρ.asModule where
  carrier := {x | ρ.asModuleEquiv x ∈ W}
  zero_mem' := W.zero_mem
  add_mem' := fun hx hy => W.add_mem hx hy
  smul_mem' := by
    intro a x hx
    change ρ.asAlgebraHom a (ρ.asModuleEquiv x) ∈ W
    exact unitary_group_stable_algebra_stable ρ W hstable a _ hx

/-- The group-algebra submodule has exactly the original complex dimension. -/
noncomputable def unitaryGroupStableAsModuleEquiv
    {J U : Type} [Group J] [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ J U) (W : Submodule ℂ U)
    (hstable : ∀ g x, x ∈ W → ρ g x ∈ W) :
    unitaryGroupStableAsModule ρ W hstable ≃ₗ[ℂ] W where
  toFun x := ⟨ρ.asModuleEquiv x.1, x.2⟩
  invFun x := ⟨ρ.asModuleEquiv.symm x.1, x.2⟩
  left_inv x := by ext; rfl
  right_inv x := by ext; rfl
  map_add' x y := by ext; rfl
  map_smul' c x := by ext; rfl

/-- The representation-theoretic minimum dimension passes from simple
constituents to every nonzero complex subspace stable under the group. -/
theorem unitary_finite_group_stable_finrank_lower
    {J U : Type} [Group J] [Fintype J]
    [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    (ρ : Representation ℂ J U) (D : ℕ)
    (W : Submodule ℂ U) (hW : W ≠ ⊥)
    (hstable : ∀ g x, x ∈ W → ρ g x ∈ W)
    (hminSimple : ∀ S : Submodule (MonoidAlgebra ℂ J) ρ.asModule,
      S ≤ unitaryGroupStableAsModule ρ W hstable →
      IsSimpleModule (MonoidAlgebra ℂ J) S → D ≤ Module.finrank ℂ S)
    :
    D ≤ Module.finrank ℂ W := by
  let W' := unitaryGroupStableAsModule ρ W hstable
  have hW' : W' ≠ ⊥ := by
    intro hb
    apply hW
    apply (Submodule.eq_bot_iff W).mpr
    intro x hx
    have hx' : (⟨ρ.asModuleEquiv.symm x, hx⟩ : W') = 0 := by
      apply Subtype.ext
      have hm : (ρ.asModuleEquiv.symm x : ρ.asModule) ∈ W' := hx
      have hz : (ρ.asModuleEquiv.symm x : ρ.asModule) ∈
          (⊥ : Submodule (MonoidAlgebra ℂ J) ρ.asModule) := hb ▸ hm
      simpa using hz
    exact congrArg (fun y : W' => ρ.asModuleEquiv y.1) hx'
  have hbound := unitary_finite_group_module_finrank_lower ρ D W' hminSimple hW'
  rw [(unitaryGroupStableAsModuleEquiv ρ W hstable).finrank_eq] at hbound
  exact hbound

/-- The precise remaining representation input is a minimum dimension for
simple constituents whose vectors lie in the normal-subgroup projector
kernel. Maschke and complexification then give the real active Gram
eigenspace multiplicity needed by A209. -/
theorem unitary_real_gram_kernel_finrank_lower_of_simple
    (H : Subgroup G) [H.Normal]
    (f : G → ℝ) (z : ℝ) (D : ℕ)
    (hminSimple : ∀ S : Submodule (MonoidAlgebra ℂ G)
        (TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G)).asModule,
      IsSimpleModule (MonoidAlgebra ℂ G) S →
      (∀ ψ, ψ ∈ S →
        unitaryComplexRightProjection H
          ((TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G)).asModuleEquiv ψ) = 0) →
      D ≤ Module.finrank ℂ S)
    (hne : unitaryRealGramKernelEigenspace H f z ≠ ⊥) :
    D ≤ Module.finrank ℝ (unitaryRealGramKernelEigenspace H f z) := by
  let ρ := TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G)
  let Wc := unitaryComplexGramKernelEigenspace H (fun y => (f y : ℂ)) (z : ℂ)
  have hWc : Wc ≠ ⊥ := by
    intro hz
    apply hne
    apply (Submodule.finrank_eq_zero).mp
    rw [unitary_gram_kernel_real_complex_finrank]
    simpa [Wc] using congrArg (fun T : Submodule ℂ (G → ℂ) => Module.finrank ℂ T) hz
  have hstable : ∀ g ψ, ψ ∈ Wc → ρ g ψ ∈ Wc := by
    intro g ψ hψ
    rcases hψ with ⟨heig, hker⟩
    have hker' : ∀ x, unitaryComplexRightProjection H ψ x = 0 := by
      intro x
      exact congrFun (LinearMap.mem_ker.mp hker) x
    refine ⟨unitary_complex_gram_eigenspace_right_stable
      (fun y => (f y : ℂ)) (z : ℂ) g ψ heig, ?_⟩
    apply LinearMap.mem_ker.mpr
    funext x
    exact unitary_complex_projection_kernel_right_stable H ψ hker' g x
  have hbound : D ≤ Module.finrank ℂ Wc := by
    apply unitary_finite_group_stable_finrank_lower ρ D Wc hWc hstable
    intro S hSW hS
    apply hminSimple S hS
    intro ψ hψ
    have hψW : ρ.asModuleEquiv ψ ∈ Wc := hSW hψ
    exact LinearMap.mem_ker.mp hψW.2
  rw [unitary_gram_kernel_real_complex_finrank]
  exact hbound

/-- A diagonalizing basis bounds the dimension of an eigenspace by the
number of basis vectors carrying that eigenvalue. -/
theorem unitary_diagonal_eigenspace_finrank_le_card
    {I V : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℝ V]
    (b : Basis I ℝ V) (T : Module.End ℝ V) (eig : I → ℝ)
    (heig : ∀ i, T (b i) = eig i • b i) (z : ℝ) :
    Module.finrank ℝ (T.eigenspace z) ≤
      (Finset.univ.filter (fun j => eig j = z)).card := by
  let s : Finset V := (Finset.univ.filter (fun j => eig j = z)).image b
  have hspan : T.eigenspace z ≤ Submodule.span ℝ (s : Set V) := by
    intro v hv
    have hTv : T v = z • v := (Module.End.mem_eigenspace_iff).mp hv
    have hcoord (j : I) : eig j * b.repr v j = z * b.repr v j := by
      have hdecomp : T v = ∑ i : I, (eig i * b.repr v i) • b i := by
        conv_lhs => rw [← b.sum_repr v]
        simp [map_sum, map_smul, heig, smul_smul, mul_comm]
      rw [hdecomp] at hTv
      have hj := congrArg (fun w : V => b.repr w j) hTv
      simpa [b.repr_sum_self, Finsupp.single_apply] using hj
    rw [← b.sum_repr v]
    apply Submodule.sum_mem
    intro j _
    by_cases hj : eig j = z
    · apply Submodule.smul_mem
      apply Submodule.subset_span
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
    · have hz : b.repr v j = 0 := by
        have h := hcoord j
        exact (mul_eq_mul_right_iff.mp h).resolve_left hj
      simp [hz]
  have hle := Submodule.finrank_mono hspan
  exact hle.trans ((finrank_span_finset_le_card s).trans
    (Finset.card_image_le))

/-- A209's Euclidean Gram eigenbasis transports to a basis of ordinary
functions with the same eigenvalues. -/
theorem unitary_gram_function_basis_eigen
    {N : ℕ} (f : G → ℝ)
    (b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ G))
    (eig : Fin N → ℝ)
    (heig : ∀ i, unitaryGramEuclidean f (b i) = eig i • b i)
    (i : Fin N) :
    unitaryGramLinear f
        ((b.toBasis.map (EuclideanSpace.equiv G ℝ).toLinearEquiv) i) =
      eig i • ((b.toBasis.map (EuclideanSpace.equiv G ℝ).toLinearEquiv) i) := by
  have hi := congrArg (EuclideanSpace.equiv G ℝ).toLinearEquiv (heig i)
  simpa [unitaryGramEuclidean, Basis.map_apply] using hi

/-- A basis vector lying in the normal-subgroup projector kernel makes its
Gram eigenvalue active. The simple-constituent lower bound supplies the
required multiplicity of that eigenvalue in the full eigenbasis. -/
theorem unitary_gram_active_index_multiplicity
    {N D : ℕ} (H : Subgroup G) [H.Normal] (f : G → ℝ)
    (hminSimple : ∀ S : Submodule (MonoidAlgebra ℂ G)
        (TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G)).asModule,
      IsSimpleModule (MonoidAlgebra ℂ G) S →
      (∀ ψ, ψ ∈ S →
        unitaryComplexRightProjection H
          ((TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G)).asModuleEquiv ψ) = 0) →
      D ≤ Module.finrank ℂ S)
    (b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ G))
    (eig : Fin N → ℝ)
    (heig : ∀ i, unitaryGramEuclidean f (b i) = eig i • b i)
    (i : Fin N)
    (hker : ∀ x, unitaryContactProjection H (fun y => b i y) x = 0) :
    D ≤ (Finset.univ.filter (fun j => eig j = eig i)).card := by
  let bf : Basis (Fin N) ℝ (G → ℝ) :=
    b.toBasis.map (EuclideanSpace.equiv G ℝ).toLinearEquiv
  have hbf : ∀ j, unitaryGramLinear f (bf j) = eig j • bf j :=
    unitary_gram_function_basis_eigen f b eig heig
  have hker' : ∀ x, unitaryContactProjection H (bf i) x = 0 := by
    simpa [bf, Basis.map_apply] using hker
  have hW : unitaryRealGramKernelEigenspace H f (eig i) ≠ ⊥ := by
    intro hbot
    have hm : bf i ∈ unitaryRealGramKernelEigenspace H f (eig i) := by
      constructor
      · exact (Module.End.mem_eigenspace_iff).mpr (hbf i)
      · apply LinearMap.mem_ker.mpr
        funext x
        exact hker' x
    have hz : bf i = 0 := by simpa [hbot] using hm
    exact bf.ne_zero i hz
  have hlow := unitary_real_gram_kernel_finrank_lower_of_simple
    H f (eig i) D hminSimple hW
  have hmono : Module.finrank ℝ (unitaryRealGramKernelEigenspace H f (eig i)) ≤
      Module.finrank ℝ ((unitaryGramLinear f).eigenspace (eig i)) :=
    Submodule.finrank_mono inf_le_left
  exact hlow.trans (hmono.trans
    (unitary_diagonal_eigenspace_finrank_le_card bf
      (unitaryGramLinear f) eig hbf (eig i)))

/-- The squared counting-convolution bound on `ker(P_H)` follows from one
kernel-scoped minimum-simple-dimension input and a genuine orthonormal
Gram eigenbasis aligned with the projector kernel. The alignment hypothesis
only identifies which basis vectors support kernel vectors; it is not an
operator estimate or a multiplicity assumption. -/
theorem unitary_left_convolution_square_of_simple_kernel
    {N D : ℕ} (H : Subgroup G) [H.Normal] (f : G → ℝ) (hD : 0 < D)
    (hminSimple : ∀ S : Submodule (MonoidAlgebra ℂ G)
        (TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G)).asModule,
      IsSimpleModule (MonoidAlgebra ℂ G) S →
      (∀ ψ, ψ ∈ S →
        unitaryComplexRightProjection H
          ((TannakaDuality.FiniteGroup.rightRegular (k := ℂ) (G := G)).asModuleEquiv ψ) = 0) →
      D ≤ Module.finrank ℂ S)
    (b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ G))
    (eig : Fin N → ℝ)
    (heig : ∀ i, unitaryGramEuclidean f (b i) = eig i • b i)
    (hkernelBasis : ∀ v : EuclideanSpace ℝ G,
      (∀ x, unitaryContactProjection H (fun y => v y) x = 0) →
      ∀ i, (¬ ∀ x, unitaryContactProjection H (fun y => b i y) x = 0) →
        b.repr v i = 0)
    (v : EuclideanSpace ℝ G)
    (hker : ∀ x, unitaryContactProjection H (fun y => v y) x = 0) :
    (∑ x : G, unitaryFiniteConvolution f (fun y => v y) x ^ 2) ≤
      (((Fintype.card G : ℝ) * ∑ z : G, f z ^ 2) / (D : ℝ)) *
        ∑ x : G, (v x) ^ 2 := by
  apply unitary_left_convolution_square_of_orthonormal_gram H f hD b eig heig
    (fun i => ∀ x, unitaryContactProjection H (fun y => b i y) x = 0)
  · intro i hi _
    exact unitary_gram_active_index_multiplicity H f hminSimple b eig heig i hi
  · exact hkernelBasis
  · exact hker



end Manin
