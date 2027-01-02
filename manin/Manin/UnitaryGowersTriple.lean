import Manin.UnitaryDyadicConvolution
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! External A208 draft, §29 v1 lines 6804–6814. The right subgroup
projector is kept in the same orientation as the ordered convolution.
The representation-theoretic singular-value estimate is still an input. -/

namespace Manin

open Finset Real
open scoped Classical

variable {G : Type} [Group G] [Fintype G]

/-- Right subgroup projection commutes with left convolution, without
normality. This identifies the side on which the projected factor sits. -/
theorem unitary_projection_left_convolution (H : Subgroup G)
    (f g : G → ℝ) (x : G) :
    unitaryContactProjection H (unitaryFiniteConvolution f g) x =
      unitaryFiniteConvolution f (unitaryContactProjection H g) x := by
  unfold unitaryContactProjection unitaryFiniteConvolution
  simp only [sum_div, mul_div_assoc, ← sum_mul]
  rw [sum_comm]
  simp only [mul_sum]
  apply sum_congr rfl
  intro y hy
  apply sum_congr rfl
  intro h hh
  congr 1
  simp [mul_assoc]

/-- The range of the right projector consists of right `H` invariant
functions, matching the right-coset orientation of the contact average. -/
theorem unitary_projection_right_invariant (H : Subgroup G)
    (f : G → ℝ) (x : G) (h : H) :
    unitaryContactProjection H f (x * h) =
      unitaryContactProjection H f x := by
  unfold unitaryContactProjection
  congr 1
  simpa [mul_inv_rev, mul_assoc] using
    (Equiv.sum_comp (Equiv.mulRight h⁻¹)
      (fun k : H => f (x * (k : G)⁻¹)))

/-- Averaging twice over the same right subgroup changes nothing. -/
theorem unitary_projection_idempotent (H : Subgroup G)
    (f : G → ℝ) (x : G) :
    unitaryContactProjection H (unitaryContactProjection H f) x =
      unitaryContactProjection H f x := by
  change (∑ h : H, unitaryContactProjection H f (x * (h : G)⁻¹)) /
    (Fintype.card H : ℝ) = unitaryContactProjection H f x
  have hconst (h : H) :
      unitaryContactProjection H f (x * (h : G)⁻¹) =
        unitaryContactProjection H f x := by
    simpa using unitary_projection_right_invariant H f x h⁻¹
  simp only [hconst, sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- Subtracting the right projector lands in its kernel. -/
theorem unitary_projection_complement_kernel (H : Subgroup G)
    (f : G → ℝ) (x : G) :
    unitaryContactProjection H
      (fun z => f z - unitaryContactProjection H f z) x = 0 := by
  calc
    _ = unitaryContactProjection H f x -
        unitaryContactProjection H (unitaryContactProjection H f) x := by
          simp only [unitaryContactProjection, sub_div, sum_sub_distrib]
    _ = 0 := by rw [unitary_projection_idempotent]; ring

/-- The right projector is orthogonal in finite counting measure. -/
theorem unitary_projection_inner_identity (H : Subgroup G)
    (f : G → ℝ) :
    (∑ x : G, unitaryContactProjection H f x ^ 2) =
      ∑ x : G, unitaryContactProjection H f x * f x := by
  have hshift (h : H) :
      (∑ x : G, unitaryContactProjection H f x *
        f (x * (h : G)⁻¹)) =
      ∑ x : G, unitaryContactProjection H f x * f x := by
    calc
      _ = ∑ x : G, unitaryContactProjection H f (x * (h : G)) * f x := by
        simpa [mul_assoc] using
          (Equiv.sum_comp (Equiv.mulRight (h : G))
            (fun x : G => unitaryContactProjection H f x *
              f (x * (h : G)⁻¹))).symm
      _ = _ := by
        apply sum_congr rfl
        intro x hx
        rw [unitary_projection_right_invariant H f x h]
  calc
    (∑ x : G, unitaryContactProjection H f x ^ 2) =
        ∑ x : G, unitaryContactProjection H f x *
          ((∑ h : H, f (x * (h : G)⁻¹)) / (Fintype.card H : ℝ)) := by
            simp [unitaryContactProjection, pow_two]
    _ = (∑ h : H, ∑ x : G, unitaryContactProjection H f x *
          f (x * (h : G)⁻¹)) / (Fintype.card H : ℝ) := by
            simp_rw [← mul_div_assoc, mul_sum]
            simp only [← sum_div]
            rw [sum_comm]
    _ = (∑ h : H, ∑ x : G, unitaryContactProjection H f x * f x) /
          (Fintype.card H : ℝ) := by simp_rw [hshift]
    _ = ∑ x : G, unitaryContactProjection H f x * f x := by
          simp [sum_const, nsmul_eq_mul]

/-- The orthogonal complement of the right projector contracts counting
L². This is finite-group averaging, with no spectral assumption. -/
theorem unitary_projection_complement_l2_le (H : Subgroup G)
    (f : G → ℝ) :
    unitaryCountingL2 (fun x => f x - unitaryContactProjection H f x) ≤
      unitaryCountingL2 f := by
  unfold unitaryCountingL2
  apply Real.sqrt_le_sqrt
  have hinner := unitary_projection_inner_identity H f
  simp_rw [sub_sq]
  simp only [sum_sub_distrib, sum_add_distrib]
  have htwice : (∑ x : G, 2 * f x * unitaryContactProjection H f x) =
      2 * ∑ x : G, unitaryContactProjection H f x * f x := by
    rw [mul_sum]
    apply sum_congr rfl
    intro x hx
    ring
  rw [htwice, ← hinner]
  have hnonneg : 0 ≤ ∑ x : G, unitaryContactProjection H f x ^ 2 :=
    sum_nonneg (fun x _ => sq_nonneg _)
  linarith

/-- Normality makes the right projector commute with every right
translation. The subgroup summation is reindexed by conjugation. -/
theorem unitary_projection_right_translate (H : Subgroup G) [H.Normal]
    (f : G → ℝ) (x a : G) :
    unitaryContactProjection H (fun z => f (z * a)) x =
      unitaryContactProjection H f (x * a) := by
  unfold unitaryContactProjection
  congr 1
  let e : H ≃ H := (MulAut.conjNormal a⁻¹).toEquiv
  have hsum := Equiv.sum_comp e
    (fun h : H => f (x * a * (h : G)⁻¹))
  simpa [e, mul_inv_rev, mul_assoc] using hsum

/-- The right-translation representation of `G` preserves the kernel of
the right `H` projector when `H` is normal. -/
theorem unitary_projection_kernel_right_stable (H : Subgroup G) [H.Normal]
    (f : G → ℝ) (hker : ∀ x, unitaryContactProjection H f x = 0)
    (a x : G) :
    unitaryContactProjection H (fun z => f (z * a)) x = 0 := by
  rw [unitary_projection_right_translate]
  exact hker (x * a)

/-- The same ordered convolution, summed over its right factor. -/
theorem unitary_convolution_right_form (f g : G → ℝ) (x : G) :
    unitaryFiniteConvolution f g x =
      ∑ y : G, f (x * y⁻¹) * g y := by
  unfold unitaryFiniteConvolution
  let e : G ≃ G := (Equiv.inv G).trans (Equiv.mulLeft x)
  have h := Equiv.sum_comp e (fun t : G => f t * g (t⁻¹ * x))
  simpa [e, mul_inv_rev, mul_assoc] using h.symm

/-- For normal `H`, right projection also commutes with right
convolution. The proof applies right-translation compatibility inside the
sum over the right factor. -/
theorem unitary_projection_right_convolution (H : Subgroup G) [H.Normal]
    (f g : G → ℝ) (x : G) :
    unitaryContactProjection H (unitaryFiniteConvolution f g) x =
      unitaryFiniteConvolution (unitaryContactProjection H f) g x := by
  calc
    unitaryContactProjection H (unitaryFiniteConvolution f g) x =
        (∑ h : H, ∑ y : G, f ((x * (h : G)⁻¹) * y⁻¹) * g y) /
          (Fintype.card H : ℝ) := by
            simp only [unitaryContactProjection, unitary_convolution_right_form]
    _ = ∑ y : G,
        unitaryContactProjection H (fun z => f (z * y⁻¹)) x * g y := by
          simp only [unitaryContactProjection]
          rw [sum_comm, sum_div]
          apply sum_congr rfl
          intro y hy
          rw [← sum_mul]
          ring
    _ = ∑ y : G, unitaryContactProjection H f (x * y⁻¹) * g y := by
          apply sum_congr rfl
          intro y hy
          rw [unitary_projection_right_translate]
    _ = unitaryFiniteConvolution (unitaryContactProjection H f) g x := by
          rw [unitary_convolution_right_form]

/-- Counting L² Cauchy--Schwarz for a single ordered convolution value.
The second norm is unchanged by the inverse-right translate `y ↦ y⁻¹*x`. -/
theorem unitary_convolution_pointwise_cs (f g : G → ℝ) (x : G) :
    |unitaryFiniteConvolution f g x| ≤
      unitaryCountingL2 f * unitaryCountingL2 g := by
  have hshift : (∑ y : G, g (y⁻¹ * x) ^ 2) = ∑ y : G, g y ^ 2 := by
    calc
      _ = ∑ y : G, g (y * x) ^ 2 :=
        Equiv.sum_comp (Equiv.inv G) (fun y => g (y * x) ^ 2)
      _ = ∑ y : G, g y ^ 2 :=
        Equiv.sum_comp (Equiv.mulRight x) (fun y => g y ^ 2)
  have hupper := sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset G)
    f (fun y => g (y⁻¹ * x))
  have hlower := sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset G)
    (fun y => -f y) (fun y => g (y⁻¹ * x))
  simp only [sum_neg_distrib, neg_mul, neg_sq] at hlower
  rw [hshift] at hupper hlower
  change |∑ y : G, f y * g (y⁻¹ * x)| ≤
    √(∑ y : G, f y ^ 2) * √(∑ y : G, g y ^ 2)
  exact abs_le.mpr ⟨by simpa using (neg_le_neg hlower), hupper⟩

/-- Left convolution as a real linear operator on the finite counting
function space. No Hilbert-space norm is built into this definition. -/
noncomputable def unitaryLeftConvolutionLinear (f : G → ℝ) :
    (G → ℝ) →ₗ[ℝ] (G → ℝ) where
  toFun g := unitaryFiniteConvolution f g
  map_add' g h := by
    funext x
    simp [unitaryFiniteConvolution, mul_add, sum_add_distrib]
  map_smul' a g := by
    funext x
    simp [unitaryFiniteConvolution, smul_eq_mul, mul_assoc, mul_left_comm,
      mul_comm, ← Finset.mul_sum]

/-- Matrix entry of the left-convolution operator in the point-mass basis. -/
theorem unitary_left_convolution_matrix_entry (f : G → ℝ) (x y : G) :
    unitaryLeftConvolutionLinear f (Pi.single y (1 : ℝ)) x =
      f (x * y⁻¹) := by
  change unitaryFiniteConvolution f (Pi.single y (1 : ℝ)) x = _
  rw [unitary_convolution_right_form]
  classical
  simp only [Pi.single_apply]
  simp

/-- Squared Hilbert--Schmidt norm of the left-convolution matrix. Its
`(x,y)` entry is `f (x*y⁻¹)`, so each column is a permutation of `f`. -/
theorem unitary_left_convolution_hs_square (f : G → ℝ) :
    (∑ x : G, ∑ y : G, f (x * y⁻¹) ^ 2) =
      (Fintype.card G : ℝ) * ∑ z : G, f z ^ 2 := by
  rw [sum_comm]
  have hcolumn (y : G) : (∑ x : G, f (x * y⁻¹) ^ 2) =
      ∑ z : G, f z ^ 2 :=
    Equiv.sum_comp (Equiv.mulRight y⁻¹) (fun z => f z ^ 2)
  simp only [hcolumn, sum_const, card_univ, nsmul_eq_mul]

/-- Hilbert--Schmidt identity stated directly for the finite-dimensional
linear operator and its point-mass basis. -/
theorem unitary_left_convolution_linear_hs_square (f : G → ℝ) :
    (∑ x : G, ∑ y : G,
      unitaryLeftConvolutionLinear f (Pi.single y (1 : ℝ)) x ^ 2) =
        (Fintype.card G : ℝ) * ∑ z : G, f z ^ 2 := by
  simp_rw [unitary_left_convolution_matrix_entry]
  exact unitary_left_convolution_hs_square f

/-- The numerical HS-to-operator step. In the application, `u` is the
operator norm of left convolution restricted to `ker(P_H)`, `N=|G|`,
`v=‖f‖₂`, and the independent representation-theoretic input supplies
`D*u² ≤ HS²`. Precisely, every irreducible complex representation of `G`
on which normal `H` acts nontrivially must have dimension at least `D`;
right translation then forces each nonzero singular value on `ker(P_H)`
to have multiplicity at least `D`. That implication is not proved here. -/
theorem unitary_hs_multiplicity_operator_bound
    {D N u v : ℝ} (hD : 0 < D) (hN : 0 ≤ N) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hmult : D * u ^ 2 ≤ N * v ^ 2) :
    u ≤ √(N / D) * v := by
  have hdiv : u ^ 2 ≤ N / D * v ^ 2 := by
    calc
      u ^ 2 ≤ (N * v ^ 2) / D :=
        (le_div_iff₀ hD).mpr (by nlinarith [hmult])
      _ = N / D * v ^ 2 := by ring
  have hsqrt : (√(N / D)) ^ 2 = N / D :=
    Real.sq_sqrt (div_nonneg hN hD.le)
  have hr : 0 ≤ √(N / D) := Real.sqrt_nonneg _
  apply (sq_le_sq₀ hu (mul_nonneg hr hv)).mp
  rwa [mul_pow, hsqrt]

/-- A conditional ordered triple estimate from a two-factor spectral L²
bound. Normality supplies right-convolution compatibility of the projector. -/
theorem unitary_triple_of_spectral_l2 (H : Subgroup G) [H.Normal]
    {D : ℝ}
    (hSpectral : ∀ (v w : G → ℝ),
      unitaryCountingL2 (fun x => unitaryFiniteConvolution v w x -
        unitaryContactProjection H (unitaryFiniteConvolution v w) x) ≤
        √((Fintype.card G : ℝ) / D) *
          unitaryCountingL2 v * unitaryCountingL2 w)
    (f g h : G → ℝ) (x : G) :
    |unitaryFiniteConvolution (unitaryFiniteConvolution f g) h x -
      unitaryContactProjection H
        (unitaryFiniteConvolution (unitaryFiniteConvolution f g) h) x| ≤
      √((Fintype.card G : ℝ) / D) *
        unitaryCountingL2 f * unitaryCountingL2 g * unitaryCountingL2 h := by
  let v := fun y => unitaryFiniteConvolution f g y -
    unitaryContactProjection H (unitaryFiniteConvolution f g) y
  have heq : unitaryFiniteConvolution v h x =
      unitaryFiniteConvolution (unitaryFiniteConvolution f g) h x -
        unitaryContactProjection H
          (unitaryFiniteConvolution (unitaryFiniteConvolution f g) h) x := by
    rw [unitary_projection_right_convolution]
    simp only [v, unitaryFiniteConvolution, sub_mul, sum_sub_distrib]
  rw [← heq]
  exact (unitary_convolution_pointwise_cs v h x).trans
    (mul_le_mul_of_nonneg_right (hSpectral f g)
      (Real.sqrt_nonneg _))

/-- Reduce the two-factor spectral estimate to a squared HS/multiplicity
input on the projector kernel. Projector contraction is proved above;
the multiplicity input is the remaining representation-theoretic step. -/
theorem unitary_spectral_l2_of_hs_multiplicity (H : Subgroup G)
    {D : ℝ} (hD : 0 < D)
    (hMultiplicity : ∀ (f ψ : G → ℝ),
      (∀ x, unitaryContactProjection H ψ x = 0) →
      D * unitaryCountingL2 (unitaryFiniteConvolution f ψ) ^ 2 ≤
        (Fintype.card G : ℝ) *
          (unitaryCountingL2 f * unitaryCountingL2 ψ) ^ 2)
    (f g : G → ℝ) :
    unitaryCountingL2 (fun x => unitaryFiniteConvolution f g x -
      unitaryContactProjection H (unitaryFiniteConvolution f g) x) ≤
      √((Fintype.card G : ℝ) / D) *
        unitaryCountingL2 f * unitaryCountingL2 g := by
  let ψ := fun x => g x - unitaryContactProjection H g x
  have hker : ∀ x, unitaryContactProjection H ψ x = 0 :=
    unitary_projection_complement_kernel H g
  have hdiff : (fun x => unitaryFiniteConvolution f g x -
      unitaryContactProjection H (unitaryFiniteConvolution f g) x) =
      unitaryFiniteConvolution f ψ := by
    funext x
    rw [unitary_projection_left_convolution]
    simp only [ψ, unitaryFiniteConvolution, mul_sub, sum_sub_distrib]
  rw [hdiff]
  have hnorm : 0 ≤ unitaryCountingL2 (unitaryFiniteConvolution f ψ) :=
    Real.sqrt_nonneg _
  have hprod : 0 ≤ unitaryCountingL2 f * unitaryCountingL2 ψ :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hop := unitary_hs_multiplicity_operator_bound hD
    (by positivity : 0 ≤ (Fintype.card G : ℝ)) hnorm hprod
    (hMultiplicity f ψ hker)
  calc
    unitaryCountingL2 (unitaryFiniteConvolution f ψ) ≤
        √((Fintype.card G : ℝ) / D) *
          (unitaryCountingL2 f * unitaryCountingL2 ψ) := hop
    _ ≤ √((Fintype.card G : ℝ) / D) *
          (unitaryCountingL2 f * unitaryCountingL2 g) := by
          apply mul_le_mul_of_nonneg_left
          · exact mul_le_mul_of_nonneg_left (unitary_projection_complement_l2_le H g)
              (Real.sqrt_nonneg _)
          · exact Real.sqrt_nonneg _
    _ = √((Fintype.card G : ℝ) / D) *
          unitaryCountingL2 f * unitaryCountingL2 g := by ring

/-- The full conditional triple bound is now reduced to the squared
singular-value multiplicity estimate alone. -/
theorem unitary_triple_of_hs_multiplicity (H : Subgroup G) [H.Normal]
    {D : ℝ} (hD : 0 < D)
    (hMultiplicity : ∀ (f ψ : G → ℝ),
      (∀ x, unitaryContactProjection H ψ x = 0) →
      D * unitaryCountingL2 (unitaryFiniteConvolution f ψ) ^ 2 ≤
        (Fintype.card G : ℝ) *
          (unitaryCountingL2 f * unitaryCountingL2 ψ) ^ 2)
    (f g h : G → ℝ) (x : G) :
    |unitaryFiniteConvolution (unitaryFiniteConvolution f g) h x -
      unitaryContactProjection H
        (unitaryFiniteConvolution (unitaryFiniteConvolution f g) h) x| ≤
      √((Fintype.card G : ℝ) / D) *
        unitaryCountingL2 f * unitaryCountingL2 g * unitaryCountingL2 h := by
  exact unitary_triple_of_spectral_l2 H
    (unitary_spectral_l2_of_hs_multiplicity H hD hMultiplicity) f g h x

/-- The manuscript's triple predicate follows when the independent
representation argument supplies multiplicity `(q-1)/2` on `ker(P_H)`. -/
theorem unitary_dyadic_triple_of_multiplicity (H : Subgroup G) [H.Normal]
    {q : ℝ} (hq : 1 < q)
    (hMultiplicity : ∀ (f ψ : G → ℝ),
      (∀ x, unitaryContactProjection H ψ x = 0) →
      ((q - 1) / 2) *
        unitaryCountingL2 (unitaryFiniteConvolution f ψ) ^ 2 ≤
          (Fintype.card G : ℝ) *
            (unitaryCountingL2 f * unitaryCountingL2 ψ) ^ 2) :
    UnitaryDyadicTriple q H := by
  intro μ ν ρ hμ hν hρ hmμ hmν hmρ g
  have hD : 0 < (q - 1) / 2 := by linarith
  have h := unitary_triple_of_hs_multiplicity H hD hMultiplicity μ ν ρ g
  have hcoef : (Fintype.card G : ℝ) / ((q - 1) / 2) =
      2 * (Fintype.card G : ℝ) / (q - 1) := by
    field_simp
    ring
  simpa only [hcoef] using h

end Manin
