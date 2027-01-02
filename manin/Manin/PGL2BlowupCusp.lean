import Manin.PGL2BlowupSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Harmonic.Bounds

/-! The elementary lattice and probability reductions in the direct cusp
argument of Proposition 36.2. The geometric contact law and comparison with
the actual adelic adjoint minimum are separate, explicit inputs. -/

namespace Manin

/-- A choice of the nonvertical lines at the primes of `a₁` can be encoded by
one residue `t` modulo squarefree `a₁`. The primes of `a₂` select the vertical
line. This is the resulting integral column lattice. -/
def pgl2CuspColumnLattice (a₁ a₂ : ℕ) (t : ℤ) (v : ℤ × ℤ) : Prop :=
  (a₂ : ℤ) ∣ v.1 ∧ (a₁ : ℤ) ∣ v.2 - t * v.1

theorem pgl2_cusp_vertical (a₁ a₂ : ℕ) (t y : ℤ)
    (h : pgl2CuspColumnLattice a₁ a₂ t (0, y)) : (a₁ : ℤ) ∣ y := by
  simpa [pgl2CuspColumnLattice] using h.2

/-- Explicit column basis; its determinant is the product of the two norms. -/
def pgl2CuspBasis (a₁ a₂ : ℕ) (t : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(a₂ : ℤ), 0; t * (a₂ : ℤ), (a₁ : ℤ)]

def pgl2CuspBasisMap (a₁ a₂ : ℕ) (t : ℤ) :
    (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) :=
  Matrix.toLin' (pgl2CuspBasis a₁ a₂ t)

theorem pgl2_cusp_basis_det (a₁ a₂ : ℕ) (t : ℤ) :
    (pgl2CuspBasis a₁ a₂ t).det = (a₁ : ℤ) * a₂ := by
  simp [pgl2CuspBasis, Matrix.det_fin_two]
  ring

theorem pgl2_cusp_basis_injective {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (t : ℤ) : Function.Injective (pgl2CuspBasisMap a₁ a₂ t) := by
  intro x y h
  have h0 := congrFun h (0 : Fin 2)
  have h1 := congrFun h (1 : Fin 2)
  simp [pgl2CuspBasisMap, pgl2CuspBasis, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have ha₂' : (a₂ : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha₂)
  have ha₁' : (a₁ : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha₁)
  have hx : x 0 = y 0 := h0.resolve_right (Nat.ne_of_gt ha₂)
  have hy : x 1 = y 1 := by
    rw [hx] at h1
    exact mul_left_cancel₀ ha₁' (add_left_cancel h1)
  funext i
  fin_cases i
  · exact hx
  · exact hy

/-- The index of the explicit column-lattice model is `a₁ a₂`. The model
still needs identification with the actual local column cosets. -/
theorem pgl2_cusp_basis_index {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (t : ℤ) :
    Nat.card ((Fin 2 → ℤ) ⧸ LinearMap.range (pgl2CuspBasisMap a₁ a₂ t)) =
      a₁ * a₂ := by
  rw [← torus_index_natAbs (Pi.basisFun ℤ (Fin 2))
    (Pi.basisFun ℤ (Fin 2)) (pgl2CuspBasisMap a₁ a₂ t)
    (pgl2_cusp_basis_injective ha₁ ha₂ t)]
  simp [pgl2CuspBasisMap, pgl2CuspBasis, Matrix.det_fin_two,
    LinearMap.toMatrix_apply, Pi.basisFun_apply, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, ha₁, ha₂]
  simp [Int.natAbs_mul, Nat.mul_comm]

theorem pgl2_cusp_basis_range (a₁ a₂ : ℕ) (t x y : ℤ) :
    pgl2CuspColumnLattice a₁ a₂ t (x, y) ↔
      (fun i : Fin 2 => if i = 0 then x else y) ∈
        LinearMap.range (pgl2CuspBasisMap a₁ a₂ t) := by
  constructor
  · rintro ⟨⟨n, hn⟩, ⟨m, hm⟩⟩
    refine ⟨![n, m], ?_⟩
    funext i
    fin_cases i <;>
      simp [pgl2CuspBasisMap, pgl2CuspBasis, Matrix.toLin'_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two] at *
    · exact hn.symm
    · calc
        t * (a₂ : ℤ) * n + (a₁ : ℤ) * m = t * x + (y - t * x) := by
          linear_combination -t * hn - hm
        _ = y := by ring
  · rintro ⟨v, hv⟩
    have h0 := congrFun hv (0 : Fin 2)
    have h1 := congrFun hv (1 : Fin 2)
    simp [pgl2CuspBasisMap, pgl2CuspBasis, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    constructor
    · exact ⟨v 0, h0.symm⟩
    · refine ⟨v 1, ?_⟩
      rw [← h0, ← h1]
      ring

theorem pgl2_cusp_basis_first_mem (a₁ a₂ : ℕ) (t : ℤ) :
    pgl2CuspColumnLattice a₁ a₂ t (a₂, t * a₂) := by
  simp [pgl2CuspColumnLattice]

theorem pgl2_cusp_basis_second_mem (a₁ a₂ : ℕ) (t : ℤ) :
    pgl2CuspColumnLattice a₁ a₂ t (0, a₁) := by
  simp [pgl2CuspColumnLattice]

/-- The `a₂ = 1` endpoint still excludes short nonzero vertical vectors when
the first norm exceeds the radius. -/
theorem pgl2_cusp_no_short_vertical {a₁ a₂ R : ℕ} {t y : ℤ}
    (hR : R < a₁)
    (hy : y ≠ 0) (hsize : y.natAbs ≤ R)
    (hmem : pgl2CuspColumnLattice a₁ a₂ t (0, y)) : False := by
  have hdiv : a₁ ∣ y.natAbs := by
    exact_mod_cast (Int.natAbs_dvd_natAbs.mpr (pgl2_cusp_vertical a₁ a₂ t y hmem))
  have hpos : 0 < y.natAbs := Int.natAbs_pos.mpr hy
  exact (not_le_of_gt hR) ((Nat.le_of_dvd hpos hdiv).trans hsize)

/-- The affine-line law is normalized when the contact law really is uniform
on the `p` available nonvertical lines. The identification of these labels
with geometric contact cosets is not part of this statement. -/
theorem pgl2_cusp_affine_line_mass (p : ℕ) (hp : 0 < p) :
    ∑ _t : Fin p, (1 / (p : ℝ)) = 1 := by
  simp [hp.ne']

/-- A single selected affine line has mass `1/p` in that model. -/
theorem pgl2_cusp_affine_line_singleton (p : ℕ) (t : Fin p) :
    (∑ _s ∈ ({t} : Finset (Fin p)), (1 / (p : ℝ))) = 1 / p := by
  simp

/-- The divisor-class union bound is the uniform quantitative core of the
short-vector argument. `count e` and `contact e` are the candidate count and
unshrunk probability for vectors with `gcd(x,y,a₁)=e`. The hypotheses are
exactly the two bounds that the integer lattice and contact law must supply.
The set `divisors` can be instantiated by the positive divisors of `a₁`. -/
theorem pgl2_cusp_divisor_union_bound
    (a₁ a₂ R u : ℝ) (divisors : Finset ℕ)
    (count contact : ℕ → ℝ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hR : R ^ 2 = u ^ 2 * (a₁ * a₂))
    (he : ∀ e ∈ divisors, 0 < e)
    (hcount : ∀ e ∈ divisors, count e ≤ 6 * R ^ 2 / ((e : ℝ) ^ 2 * a₂))
    (hcontact : ∀ e ∈ divisors, contact e ≤ (e : ℝ) / a₁)
    (hcontact_nonneg : ∀ e ∈ divisors, 0 ≤ contact e) :
    ∑ e ∈ divisors, count e * contact e ≤
      6 * u ^ 2 * ∑ e ∈ divisors, (1 / (e : ℝ)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e he_mem
  have he_pos : (0 : ℝ) < e := by exact_mod_cast he e he_mem
  have he_sq : 0 < (e : ℝ) ^ 2 * a₂ := mul_pos (sq_pos_of_pos he_pos) ha₂
  have h1 := mul_le_mul_of_nonneg_right (hcount e he_mem) (hcontact_nonneg e he_mem)
  have hcoef : 0 ≤ 6 * R ^ 2 / ((e : ℝ) ^ 2 * a₂) := by positivity
  have h2 := mul_le_mul_of_nonneg_left (hcontact e he_mem) hcoef
  calc
    count e * contact e ≤
        (6 * R ^ 2 / ((e : ℝ) ^ 2 * a₂)) * contact e := h1
    _ ≤ (6 * R ^ 2 / ((e : ℝ) ^ 2 * a₂)) * ((e : ℝ) / a₁) := h2
    _ = 6 * u ^ 2 * (1 / (e : ℝ)) := by
      rw [hR]
      field_simp
      ring

/-- The harmonic estimate gives the explicit logarithmic divisor-sum bound
used in the short-vector argument.
This includes the endpoint `a₂ = 1`, since the bound depends only on `a₁`. -/
theorem pgl2_cusp_divisor_reciprocal_le (a₁ : ℕ) :
    (∑ e ∈ a₁.divisors, (1 : ℝ) / e) ≤ 1 + Real.log a₁ := by
  have hsubset : a₁.divisors ⊆ Finset.Icc 1 a₁ := by
    intro e he
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors he, Nat.divisor_le he⟩
  calc
    (∑ e ∈ a₁.divisors, (1 : ℝ) / e) ≤
        ∑ e ∈ Finset.Icc 1 a₁, (1 : ℝ) / e := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
          intro e _ _
          positivity
    _ = (harmonic a₁ : ℝ) := by
      simp [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
        one_div]
    _ ≤ 1 + Real.log a₁ := harmonic_le_one_add_log a₁

/-- Specialize the divisor-class union bound to the actual positive divisors
of `a₁`. The geometric candidate-count and contact-law bounds are still
premises, but the divisor aggregation now has an explicit logarithmic loss. -/
theorem pgl2_cusp_divisor_sum_log_bound
    (a₁ a₂ : ℕ) (R u : ℝ) (count contact : ℕ → ℝ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hR : R ^ 2 = u ^ 2 * ((a₁ : ℝ) * a₂))
    (hcount : ∀ e ∈ a₁.divisors,
      count e ≤ 6 * R ^ 2 / ((e : ℝ) ^ 2 * a₂))
    (hcontact : ∀ e ∈ a₁.divisors, contact e ≤ (e : ℝ) / a₁)
    (hcontact_nonneg : ∀ e ∈ a₁.divisors, 0 ≤ contact e) :
    ∑ e ∈ a₁.divisors, count e * contact e ≤
      6 * u ^ 2 * (1 + Real.log a₁) := by
  calc
    _ ≤ 6 * u ^ 2 * ∑ e ∈ a₁.divisors, (1 / (e : ℝ)) :=
      pgl2_cusp_divisor_union_bound a₁ a₂ R u a₁.divisors count contact
        (by exact_mod_cast ha₁) (by exact_mod_cast ha₂) hR
        (fun e he ↦ Nat.pos_of_mem_divisors he) hcount hcontact hcontact_nonneg
    _ ≤ 6 * u ^ 2 * (1 + Real.log a₁) :=
      mul_le_mul_of_nonneg_left (pgl2_cusp_divisor_reciprocal_le a₁) (by positivity)

/-- On any fixed contact fiber, a uniform adjoint-minimum comparison makes
the deep-cusp event a subset of the short-column-vector event. The frame
comparison itself is a geometric premise `hframe`; it is not obtained from
the index computation or the conditional line law. -/
theorem pgl2_cusp_depth_tail_of_short_tail
    {Ω : Type*} (states : Finset Ω) (weight depth : Ω → ℝ)
    (short : Ω → Prop) [DecidablePred short] (B ε u C δ : ℝ)
    (hweight : ∀ s ∈ states, 0 ≤ weight s)
    (hframe : ∀ s ∈ states, ¬ short s →
      depth s ≤ 2 * Real.log (1 / u) + C)
    (hthreshold : 2 * Real.log (1 / u) + C ≤ ε * Real.log B)
    (hshort : ∑ s ∈ states, (if short s then weight s else 0) ≤ δ) :
    ∑ s ∈ states, (if ε * Real.log B < depth s then weight s else 0) ≤ δ := by
  classical
  refine (Finset.sum_le_sum ?_).trans hshort
  intro s hs
  by_cases hd : ε * Real.log B < depth s
  · have hmem : short s := by
      by_cases hs' : short s
      · exact hs'
      · have hb := hframe s hs hs'
        linarith
    simp [hd, hmem]
  · by_cases hs' : short s <;> simp [hd, hs', hweight s hs]

/-- An explicit threshold check: the loss `C` is absorbed once the box scale
is large enough. The intended choice `u=B^(-ε/4)` satisfies `hlog`. -/
theorem pgl2_cusp_threshold
    {B ε u C : ℝ} (hlog : Real.log (1 / u) ≤ ε / 4 * Real.log B)
    (hlarge : 2 * C ≤ ε * Real.log B) :
    2 * Real.log (1 / u) + C ≤ ε * Real.log B := by
  linarith

end Manin
