import Manin.UnitaryHeckeTypes
import Manin.UnitaryHeckeCompression

/-! Provisional A156. arXiv:2612.37749v1, §31, lines 7283–7339.
The two finite Cauchy–Schwarz estimates use a Weyl count, a coefficient
estimate on each slice and bounds on both averaged Sobolev energies.
The finite mixture also takes separated coset representatives as data.
The actual Weyl and GMO estimates, spectral truncation, Sobolev comparison,
Haar lift and root group construction remain open. -/

namespace Manin

open Finset Real
open scoped Classical InnerProductSpace

/-- Squared Sobolev norm of a finite family of compact-type components. -/
noncomputable def unitaryHeckeSliceEnergy {ι : Type} (s : Finset ι) (c : ι → ℝ)
    (a : ℕ) (x : ι → ℝ) : ℝ :=
  ∑ i ∈ s, c i ^ (2 * a) * x i ^ 2

/-- Insert opposite powers of the compact Laplacian before applying
Cauchy–Schwarz to the type dimensions and component norms. -/
theorem unitary_hecke_type_cauchy {ι : Type} (s : Finset ι) (d : ι → ℕ) (c x : ι → ℝ)
    (a : ℕ) (r : ℝ) (hc : ∀ i, 1 ≤ c i) :
    ∑ i ∈ s, (d i : ℝ) ^ (2 * r) * x i ≤
      √(∑ i ∈ s, (d i : ℝ) ^ (4 * r) * c i ^ (-2 * (a : ℝ))) *
        √(unitaryHeckeSliceEnergy s c a x) := by
  let f := fun i ↦ (d i : ℝ) ^ (2 * r) * c i ^ (-(a : ℝ))
  let g := fun i ↦ c i ^ a * x i
  have hprod (i : ι) : f i * g i = (d i : ℝ) ^ (2 * r) * x i := by
    have hi := zero_lt_one.trans_le (hc i)
    unfold f g
    rw [mul_assoc, ← mul_assoc (c i ^ (-(a : ℝ))), ← rpow_natCast (c i) a,
      ← rpow_add hi, neg_add_cancel, rpow_zero, one_mul]
  have hf (i : ι) : f i ^ 2 = (d i : ℝ) ^ (4 * r) * c i ^ (-2 * (a : ℝ)) := by
    unfold f
    rw [mul_pow, ← rpow_mul_natCast (Nat.cast_nonneg _),
      ← rpow_mul_natCast (zero_lt_one.trans_le (hc i)).le]
    push_cast
    ring_nf
  have hg (i : ι) : g i ^ 2 = c i ^ (2 * a) * x i ^ 2 := by
    unfold g
    rw [mul_pow, ← pow_mul, mul_comm a]
  have h := sum_mul_le_sqrt_mul_sqrt s f g
  simp_rw [hprod, hf, hg] at h
  exact h

/-- The Weyl bound controls each type sum. Cauchy–Schwarz in the remaining
variables then costs one Sobolev norm for each of the two slices. -/
theorem unitary_hecke_slice_bound {ι J : Type} (s : Finset ι) (d : ι → ℕ) (c : ι → ℝ)
    (m : ℕ) (t : Finset J) (p coeff : J → ℝ) (x y : J → ι → ℝ)
    {r K q C S : ℝ} (hr : 1 ≤ r) (hK : 0 ≤ K) (hq : 1 ≤ q) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hc : ∀ i, 1 ≤ c i)
    (hw : ∀ (D : ℝ) (b : Finset ι), 1 ≤ D → (∀ i ∈ b, c i ≤ D) →
      ∑ i ∈ b, (d i : ℝ) ^ 2 ≤ K * D ^ ((m : ℝ) / 2))
    (hp : ∀ j ∈ t, 0 ≤ p j)
    (hx : ∀ j ∈ t, ∀ i ∈ s, 0 ≤ x j i) (hy : ∀ j ∈ t, ∀ i ∈ s, 0 ≤ y j i)
    (hcoeff : ∀ j ∈ t, |coeff j| ≤ C * q ^ (-(1 : ℝ) / 8) *
      (∑ i ∈ s, (d i : ℝ) ^ (2 * r) * x j i) * (∑ i ∈ s, (d i : ℝ) ^ (2 * r) * y j i))
    (hX : ∑ j ∈ t, p j * unitaryHeckeSliceEnergy s c (unitaryHeckeOrder m r) (x j) ≤ S ^ 2)
    (hY : ∑ j ∈ t, p j * unitaryHeckeSliceEnergy s c (unitaryHeckeOrder m r) (y j) ≤ S ^ 2) :
    |∑ j ∈ t, p j * coeff j| ≤
      C * (2 * (K * (2 : ℝ) ^ ((m : ℝ) / 2)) ^ (2 * r)) * q ^ (-(1 : ℝ) / 8) * S ^ 2 := by
  let B := 2 * (K * (2 : ℝ) ^ ((m : ℝ) / 2)) ^ (2 * r)
  let D := C * q ^ (-(1 : ℝ) / 8)
  let energy := unitaryHeckeSliceEnergy s c (unitaryHeckeOrder m r)
  let size := fun z : ι → ℝ ↦ ∑ i ∈ s, (d i : ℝ) ^ (2 * r) * z i
  have hB : 0 ≤ B := by unfold B; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hsize (z : ι → ℝ) : size z ≤ √B * √(energy z) :=
    (unitary_hecke_type_cauchy s d c z _ r hc).trans
      (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (unitary_hecke_type_sum d c m hr hK hc hw s))
        (sqrt_nonneg _))
  have henergy (z : ι → ℝ) : 0 ≤ energy z := by
    refine sum_nonneg fun i _ ↦ ?_
    have hi := zero_lt_one.trans_le (hc i)
    positivity
  let f := fun j ↦ √(p j * energy (x j))
  let g := fun j ↦ √(p j * energy (y j))
  have havg : ∑ j ∈ t, f j * g j ≤ S ^ 2 := by
    have h := sum_mul_le_sqrt_mul_sqrt t f g
    have hf : ∑ j ∈ t, f j ^ 2 = ∑ j ∈ t, p j * energy (x j) :=
      sum_congr rfl fun j hj ↦ sq_sqrt (mul_nonneg (hp j hj) (henergy _))
    have hg : ∑ j ∈ t, g j ^ 2 = ∑ j ∈ t, p j * energy (y j) :=
      sum_congr rfl fun j hj ↦ sq_sqrt (mul_nonneg (hp j hj) (henergy _))
    rw [hf, hg] at h
    exact h.trans (by
      rw [sq]
      exact mul_le_mul ((sqrt_le_sqrt hX).trans_eq (sqrt_sq hS))
        ((sqrt_le_sqrt hY).trans_eq (sqrt_sq hS)) (sqrt_nonneg _) hS)
  calc
    _ ≤ ∑ j ∈ t, D * B * (f j * g j) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj ↦ ?_)
      have hpj := hp j hj
      have hleft : 0 ≤ size (x j) :=
        sum_nonneg fun i hi ↦ mul_nonneg (rpow_nonneg (Nat.cast_nonneg _) _) (hx j hj i hi)
      have hright : 0 ≤ size (y j) :=
        sum_nonneg fun i hi ↦ mul_nonneg (rpow_nonneg (Nat.cast_nonneg _) _) (hy j hj i hi)
      rw [abs_mul, abs_of_nonneg hpj]
      calc
        _ ≤ p j * (D * size (x j) * size (y j)) :=
          mul_le_mul_of_nonneg_left (hcoeff j hj) hpj
        _ ≤ p j * (D * (√B * √(energy (x j))) * (√B * √(energy (y j)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left (hsize _) hD)
            (hsize _) hright (by positivity)) hpj
        _ = _ := by
          unfold f g
          rw [sqrt_mul hpj, sqrt_mul hpj]
          conv_lhs => rw [← sq_sqrt hpj]
          conv_rhs => rw [← sq_sqrt hB]
          ring
    _ ≤ D * B * S ^ 2 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left havg (mul_nonneg hD hB)
    _ = _ := by unfold D B; ring

/-- A finite mixture of subgroup averages with a common type cutoff. Each
nonexceptional translate has a slice expansion and each coset has its own
separated representatives. The Weyl constant may be enlarged to at least one. -/
theorem unitary_hecke_slice_mixture {G E I ι J : Type} [Group G] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : Subgroup G) [Fintype U] (R : G →* E ≃ₗᵢ[ℝ] E)
    (φ : E) (A : Finset I) (w : I → ℝ) (a : I → G) (q : ℕ) (reps : I → Fin q → U)
    (s : Finset ι) (d : ι → ℕ) (c : ι → ℝ) (m : ℕ) (t : Finset J) (p : J → ℝ)
    {r K C S : ℝ} (hr : 1 ≤ r) (hK : 1 ≤ K) (hq : 0 < q) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hc : ∀ i, 1 ≤ c i)
    (hw : ∀ (D : ℝ) (b : Finset ι), 1 ≤ D → (∀ i ∈ b, c i ≤ D) →
      ∑ i ∈ b, (d i : ℝ) ^ 2 ≤ K * D ^ ((m : ℝ) / 2))
    (hp : ∀ j ∈ t, 0 ≤ p j)
    (hwgt : ∀ k ∈ A, 0 ≤ w k) (hwSum : ∑ k ∈ A, w k = 1)
    (hsep : ∀ k ∈ A, ∀ i j, i ≠ j → (reps k j)⁻¹ * reps k i ∉ unitaryHeckeExceptional U (a k))
    (hSob : ‖φ‖ ^ 2 ≤ C * S ^ 2)
    (hslice : ∀ k ∈ A, ∀ u : U, (a k)⁻¹ * ↑u * a k ∉ U →
      ∃ (coeff : J → ℝ) (x y : J → ι → ℝ),
        ⟪R ((a k)⁻¹ * ↑u * a k) φ, φ⟫_ℝ = ∑ j ∈ t, p j * coeff j ∧
        (∀ j ∈ t, ∀ i ∈ s, 0 ≤ x j i) ∧ (∀ j ∈ t, ∀ i ∈ s, 0 ≤ y j i) ∧
        (∀ j ∈ t, |coeff j| ≤ C * (q : ℝ) ^ (-(1 : ℝ) / 8) *
          (∑ i ∈ s, (d i : ℝ) ^ (2 * r) * x j i) * (∑ i ∈ s, (d i : ℝ) ^ (2 * r) * y j i)) ∧
        (∑ j ∈ t, p j * unitaryHeckeSliceEnergy s c (unitaryHeckeOrder m r) (x j) ≤ S ^ 2) ∧
        (∑ j ∈ t, p j * unitaryHeckeSliceEnergy s c (unitaryHeckeOrder m r) (y j) ≤ S ^ 2)) :
    ‖∑ k ∈ A, w k • unitaryHeckeAverage U R (a k) φ‖ ≤
      √(2 * (C * (2 * (K * (2 : ℝ) ^ ((m : ℝ) / 2)) ^ (2 * r)))) *
        (q : ℝ) ^ (-(1 : ℝ) / 16) * S := by
  let B := 2 * (K * (2 : ℝ) ^ ((m : ℝ) / 2)) ^ (2 * r)
  have hB : 1 ≤ B := by
    refine one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_rpow ?_ (by linarith))
    exact one_le_mul_of_one_le_of_one_le hK (one_le_rpow (by norm_num) (by positivity))
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  let μ := fun k ↦ (Fintype.card (unitaryHeckeExceptional U (a k)) : ℝ) / Fintype.card U
  refine unitary_hecke_mixture_norm A w μ _ hq' (mul_nonneg hC (zero_le_one.trans hB))
    hS hwgt hwSum (fun _ _ ↦ by unfold μ; positivity)
    (fun k hk ↦ unitary_hecke_exceptional_mass _ hq (reps k) (hsep k hk)) ?_
  intro k hk
  refine unitary_hecke_compression_bound U R (a k) φ q (C * B) S ?_ ?_
  · exact hSob.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC hB) (sq_nonneg _))
  · intro u hu
    obtain ⟨coeff, x, y, heq, hx, hy, hcoeff, hX, hY⟩ := hslice k hk u hu
    rw [heq]
    exact (le_abs_self _).trans (unitary_hecke_slice_bound s d c m t p coeff x y hr
      (zero_le_one.trans hK) hq' hC hS hc hw hp hx hy hcoeff hX hY)

end Manin
