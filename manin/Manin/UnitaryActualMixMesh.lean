import Manin.UnitaryActualCuspWeights
import Manin.UnitaryMarkMesh

/-! §35, proof of the mixing proposition, v1 lines 7925–7938.
Fix one parent dyadic box and one tuple of narrow classes. For the
truncated coordinates take `z = u_* − t` and `C = ∏_{p ∉ S_ℚ} k_p`.
For each ideal tuple `J`, take `g J` to be the contact-coset average of
the centered frame test `Φ − Av_𝑲(Φ)` at that tuple.

The application supplies this contact description, the common mass
bound on the enlarged support and the positive margin for the cells
meeting the support. The frame estimate supplies cancellation on those
cells after freezing, as in lines 7940–7947. The sum here runs once over
the single parent box, including any cells on which the test vanishes. -/

namespace Manin

open NumberField Filter Topology
open scoped Classical nonZeroDivisors

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) {δ C : ℝ} (mesh : UnitaryMarkMesh κ δ)
    {D : ι → ℝ} (hD : ∀ i, 0 < D i)

include hD in
/-- The frozen reciprocal is at least the original. The multiplicative
bound also applies if the common mass vanishes. -/
theorem unitary_actual_mix_cell (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (J : UnitaryTuple q) (j : ι → κ)
    (hj : ∀ i, mesh.left (j i) ≤ idealNorm (J i) / D i ∧
      idealNorm (J i) / D i < mesh.right (j i)) :
    let L := fun i ↦ D i * mesh.left (j i)
    let w := C / (unitaryTupleNorm q J : ℝ)
    let w' := C / unitaryVolume L
    let R := (unitaryTupleNorm q J : ℝ) / unitaryVolume L
    1 ≤ R ∧ R ≤ (1 + δ) ^ Fintype.card ι ∧ w' = R * w ∧
      0 ≤ w ∧ w ≤ w' ∧ w' ≤ (1 + δ) ^ Fintype.card ι * w ∧
      ‖(fun i ↦ Real.log (idealNorm (J i))) - (fun i ↦ Real.log (L i))‖ ≤ δ := by
  intro L w w' R
  have hL (i : ι) : 0 < L i :=
    mul_pos (hD i) (zero_lt_one.trans_le (mesh.lower (j i)))
  have hn (i : ι) : 0 < idealNorm (J i) := zero_lt_one.trans_le (one_le_idealNorm _)
  have hlo (i : ι) : L i ≤ idealNorm (J i) := by
    dsimp [L]
    rw [mul_comm]
    exact (le_div_iff₀ (hD i)).mp (hj i).1
  have hhi (i : ι) : idealNorm (J i) ≤ (1 + δ) * L i := by
    have hu : mesh.right (j i) ≤ (1 + δ) * mesh.left (j i) := by
      nlinarith [mesh.width (j i), mul_le_mul_of_nonneg_left (mesh.lower (j i)) hδ]
    calc
      idealNorm (J i) ≤ ((1 + δ) * mesh.left (j i)) * D i :=
        (div_le_iff₀ (hD i)).mp ((hj i).2.le.trans hu)
      _ = (1 + δ) * L i := by dsimp [L]; ring
  have hnorm : (unitaryTupleNorm q J : ℝ) = ∏ i, idealNorm (J i) := by
    simp only [unitaryTupleNorm, Nat.cast_prod, idealNorm]
  have hlow : unitaryVolume L ≤ (unitaryTupleNorm q J : ℝ) := by
    rw [hnorm]
    exact Finset.prod_le_prod (fun i _ ↦ (hL i).le) (fun i _ ↦ hlo i)
  have hupper : (unitaryTupleNorm q J : ℝ) ≤ (1 + δ) ^ Fintype.card ι * unitaryVolume L := by
    rw [hnorm]
    calc
      _ ≤ ∏ i, (1 + δ) * L i :=
        Finset.prod_le_prod (fun i _ ↦ (hn i).le) (fun i _ ↦ hhi i)
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]; rfl
  have hv := unitary_volume_pos hL
  have hp := hv.trans_le hlow
  have hr : R ≤ (1 + δ) ^ Fintype.card ι := (div_le_iff₀ hv).mpr hupper
  have he : w' = R * w := (div_mul_div_cancel₀' hp.ne' _ _).symm
  have hw : 0 ≤ w := div_nonneg hC hp.le
  refine ⟨(one_le_div hv).mpr hlow, hr, he, hw, div_le_div_of_nonneg_left hC hv hlow,
    he.trans_le (mul_le_mul_of_nonneg_right hr hw), ?_⟩
  refine (pi_norm_le_iff_of_nonneg hδ).mpr fun i ↦ ?_
  change ‖Real.log (idealNorm (J i)) - Real.log (L i)‖ ≤ δ
  rw [← Real.log_div (hn i).ne' (hL i).ne', Real.norm_of_nonneg
    (Real.log_nonneg ((one_le_div (hL i)).mpr (hlo i)))]
  exact (Real.log_le_sub_one_of_pos (div_pos (hn i) (hL i))).trans
    (sub_le_iff_le_add.mpr (by rw [add_comm]; exact (div_le_iff₀ (hL i)).mpr (hhi i)))

include hD in
/-- Sum over the parent box once, with one frozen value for each mesh cell.
The common mass bound is applied after summing, independently of the number
of cells. The test on a tuple keeps its exact value when the weights and
the height test are frozen. -/
theorem unitary_actual_mix_mesh (hδ : 0 ≤ δ) (hC : 0 ≤ C)
    (c : UnitaryLabels q) (z : ι → ℝ) (ψ : (ι → ℝ) → ℂ)
    (g : UnitaryTuple q → ℂ) {P G ω M : ℝ} (hP : 0 ≤ P) (hG : 0 ≤ G)
    (hω : 0 ≤ ω) (hψ : ∀ x, ‖ψ x‖ ≤ P)
    (hmod : ∀ x y, ‖x - y‖ ≤ δ → ‖ψ x - ψ y‖ ≤ ω)
    (hg : ∀ J, ‖g J‖ ≤ G) :
    let A := (unitaryBoxes q (fun _ ↦ Set.Ico 1 2) c D).filter (unitaryFree q)
    let w := fun J : UnitaryTuple q ↦ C / (unitaryTupleNorm q J : ℝ)
    let x := fun J : UnitaryTuple q ↦ z + fun i ↦ Real.log (idealNorm (J i))
    (∑ J ∈ A, w J) ≤ M →
    ∃ r : UnitaryTuple q → ι → κ,
      (∀ J ∈ A, ∀ i, mesh.left (r J i) ≤ idealNorm (J i) / D i ∧
        idealNorm (J i) / D i < mesh.right (r J i)) ∧
      let L := fun J i ↦ D i * mesh.left (r J i)
      let w' := fun J ↦ C / unitaryVolume (L J)
      let x' := fun J ↦ z + fun i ↦ Real.log (L J i)
      ‖(∑ J ∈ A, (w' J : ℂ) * ψ (x' J) * g J) -
        ∑ J ∈ A, (w J : ℂ) * ψ (x J) * g J‖ ≤
        (((1 + δ) ^ Fintype.card ι - 1) * P + ω) * G * M := by
  intro A w x hM
  have hcover (J : UnitaryTuple q) (hJ : J ∈ A) (i : ι) :
      ∃ j, mesh.left j ≤ idealNorm (J i) / D i ∧ idealNorm (J i) / D i < mesh.right j := by
    have hi := (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hJ).1) i
    have hI : Set.Ico (1 : ℝ) 2 ⊆ Set.Icc 1 2 := fun _ h ↦ ⟨h.1, h.2.le⟩
    have h := ((unitary_mem_ray_box (q := q i) hI (hD i)).mp hi).2
    exact (mesh.cover _ h.1 h.2).exists
  haveI : Nonempty κ := ⟨(mesh.cover 1 le_rfl one_lt_two).exists.choose⟩
  choose! r hr using hcover
  refine ⟨r, hr, ?_⟩
  intro L w' x'
  let R := (1 + δ) ^ Fintype.card ι
  have hR : 1 ≤ R := one_le_pow₀ (le_add_of_nonneg_right hδ)
  have hcoef : 0 ≤ ((R - 1) * P + ω) * G :=
    mul_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hR) hP) hω) hG
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans
    (b := ∑ J ∈ A, ((R - 1) * P + ω) * G * w J) (Finset.sum_le_sum ?_) ?_)
  · intro J hJ
    obtain ⟨_, _, _, hw, hwlo, hwhi, hx⟩ :=
      unitary_actual_mix_cell q mesh hD hδ hC J (r J) (hr J hJ)
    have hd : ‖x J - x' J‖ ≤ δ := by
      dsimp [x, x', L]
      rw [add_sub_add_left_eq_sub]
      exact hx
    have ht : w' J - w J ≤ (R - 1) * w J := by
      rw [sub_mul, one_mul]
      exact sub_le_sub_right hwhi _
    have he : (w' J : ℂ) * ψ (x' J) * g J - (w J : ℂ) * ψ (x J) * g J =
        (((w' J - w J : ℝ) : ℂ) * ψ (x' J) +
          (w J : ℂ) * (ψ (x' J) - ψ (x J))) * g J := by
      push_cast
      ring
    rw [he, norm_mul]
    calc
      _ ≤ ((w' J - w J) * P + w J * ω) * G := by
        refine mul_le_mul ?_ (hg J) (norm_nonneg _) (add_nonneg
          (mul_nonneg (sub_nonneg.mpr hwlo) hP) (mul_nonneg hw hω))
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hwlo)]
          exact mul_le_mul_of_nonneg_left (hψ _) (sub_nonneg.mpr hwlo)
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw, norm_sub_rev]
          exact mul_le_mul_of_nonneg_left (hmod _ _ hd) hw
      _ ≤ ((R - 1) * P + ω) * G * w J := by
        calc
          _ ≤ ((R - 1) * w J * P + w J * ω) * G :=
            mul_le_mul_of_nonneg_right
              (add_le_add (mul_le_mul_of_nonneg_right ht hP) le_rfl) hG
          _ = _ := by ring
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hM hcoef

/-- The bound tends to zero for any choice of mesh sizes and corresponding
modulus errors tending to zero, with fixed test and mass bounds. -/
theorem unitary_actual_mix_mesh_decay {α : Type*} {l : Filter α}
    {d ω : α → ℝ} (hd : Tendsto d l (𝓝 0)) (hω : Tendsto ω l (𝓝 0))
    (n : ℕ) (P G M : ℝ) :
    Tendsto (fun a ↦ (((1 + d a) ^ n - 1) * P + ω a) * G * M) l (𝓝 0) := by
  have h1 : Tendsto (fun _ : α ↦ (1 : ℝ)) l (𝓝 1) := tendsto_const_nhds
  have h := ((((h1.add hd).pow n).sub h1).mul_const P).add hω
  simpa only [add_zero, one_pow, sub_self, zero_mul, zero_add] using
    (h.mul_const G).mul_const M

end Manin
