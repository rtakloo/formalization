import Manin.UnitaryActualMixCover
import Manin.UnitaryActualMixMesh

/-! §35, v1 lines 7925–7947, with Proposition 34.1 at lines 7825–7833.
Fix the truncated coordinates and one ray-class tuple. The application
identifies the common factor `C` with the product of the good-place factors
and `g J` with the normalized contact-coset average of the translated test
minus its frame mean. It supplies the positive margin and the identification
of each cell with a frame box. The bound on the centered average must hold
uniformly on the relevant cells and for all the archimedean translates
under consideration. The finite net of translates and cutoff removal are
separate steps. -/

namespace Manin

open NumberField
open scoped Classical nonZeroDivisors

private theorem mix_frozen_sum {α β : Type} [Fintype β] [DecidableEq β]
    (S : Finset α) (r : α → β)
    (v : β → ℝ) (f : β → ℂ) (g : α → ℂ) {P ε : ℝ}
    (hP : 0 ≤ P) (hε : 0 ≤ ε) (hv : ∀ j, 0 ≤ v j) (hf : ∀ j, ‖f j‖ ≤ P)
    (hframe : ∀ j, f j ≠ 0 →
      ‖∑ x ∈ S.filter (fun x ↦ r x = j), g x‖ ≤
        ε * ((S.filter (fun x ↦ r x = j)).card : ℝ)) :
    ‖∑ x ∈ S, (v (r x) : ℂ) * f (r x) * g x‖ ≤ P * ε * ∑ x ∈ S, v (r x) := by
  rw [← Finset.sum_fiberwise S r (fun x ↦ (v (r x) : ℂ) * f (r x) * g x),
    ← Finset.sum_fiberwise' S r v, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  let T := S.filter (fun x ↦ r x = j)
  change ‖∑ x ∈ T, (v (r x) : ℂ) * f (r x) * g x‖ ≤ P * ε * ∑ _x ∈ T, v j
  rw [Finset.sum_congr rfl (show ∀ x ∈ T,
    (v (r x) : ℂ) * f (r x) * g x = (v j : ℂ) * f j * g x from
      fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]), ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (hv j)]
  by_cases hj : f j = 0
  · rw [hj, norm_zero, mul_zero, zero_mul]
    exact mul_nonneg (mul_nonneg hP hε) (mul_nonneg (Nat.cast_nonneg _) (hv j))
  calc
    _ ≤ v j * P * (ε * (T.card : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hf j) (hv j)) (hframe j hj)
        (norm_nonneg _) (mul_nonneg (hv j) hP)
    _ = _ := by ring

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) {δ C : ℝ} (mesh : UnitaryMarkMesh κ δ)

/-- Subdivide the actual parent by the half-open mesh in each norm coordinate. -/
noncomputable def unitaryMixFrameCell (c : UnitaryLabels q) (t : ι → ℝ)
    (d : ι → ℤ) (j : ι → κ) : Finset (UnitaryTuple q) :=
  (unitaryMixParent q c t d).filter fun J ↦ ∀ i,
    mesh.left (j i) ≤ idealNorm (J i) / unitaryMixScale t d i ∧
      idealNorm (J i) / unitaryMixScale t d i < mesh.right (j i)

/-- The frame input is the centered average on each cell with nonzero
frozen height test, multiplied by its cardinality. Empty cells contribute
zero. The same constant works for every mesh. -/
theorem unitary_actual_mix_frames_uniform
    (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i)) :
    ∃ A : ℝ, 0 < A ∧
      ∀ {κ : Type} [Fintype κ] {δ C : ℝ} (mesh : UnitaryMarkMesh κ δ)
        (N : ℕ) (c : UnitaryLabels q) (t u : ι → ℝ)
        (ψ : (ι → ℝ) → ℂ) (g : UnitaryTuple q → ℂ) {P G ω ε : ℝ},
        0 ≤ δ → 0 ≤ C → 0 ≤ P → 0 ≤ G → 0 ≤ ω → 0 ≤ ε →
        (∀ x, ‖ψ x‖ ≤ P) →
        (∀ x y, ‖x - y‖ ≤ δ → ‖ψ x - ψ y‖ ≤ ω) →
        (∀ J, ‖g J‖ ≤ G) →
        (∀ d ∈ unitaryMixOffsets ι N, ∀ j : ι → κ,
          ψ (u - t + fun i ↦ Real.log (unitaryMixScale t d i * mesh.left (j i))) ≠ 0 →
          ‖∑ J ∈ unitaryMixFrameCell q mesh c t d j, g J‖ ≤
            ε * ((unitaryMixFrameCell q mesh c t d j).card : ℝ)) →
        ‖∑ d ∈ unitaryMixOffsets ι N, ∑ J ∈ unitaryMixParent q c t d,
          ((C / (unitaryTupleNorm q J : ℝ) : ℝ) : ℂ) *
            ψ (u - t + fun i ↦ Real.log (idealNorm (J i))) * g J‖ ≤
          ((((1 + δ) ^ Fintype.card ι - 1) * P + ω) * G +
            (1 + δ) ^ Fintype.card ι * P * ε) *
            (((unitaryMixOffsets ι N).card : ℝ) * (A * C)) := by
  obtain ⟨A, hA, hmass⟩ := unitary_actual_mix_mass q h
  refine ⟨A, hA, ?_⟩
  intro κ _ δ C mesh
  intro N c t u ψ g P G ω ε hδ hC hP hG hω hε hψ hmod hg hframe
  let R := (1 + δ) ^ Fintype.card ι
  have hR : 1 ≤ R := one_le_pow₀ (le_add_of_nonneg_right hδ)
  let E := ((R - 1) * P + ω) * G
  have hE : 0 ≤ E :=
    mul_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hR) hP) hω) hG
  let w := fun J : UnitaryTuple q ↦ C / (unitaryTupleNorm q J : ℝ)
  calc
    _ ≤ (E + R * P * ε) * ∑ d ∈ unitaryMixOffsets ι N, ∑ J ∈ unitaryMixParent q c t d, w J := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd ↦ ?_)
      let S := unitaryMixParent q c t d
      let D := unitaryMixScale t d
      have hD (i : ι) : 0 < D i := zpow_pos (by norm_num : (0 : ℝ) < 2) _
      obtain ⟨r, hr, herr⟩ := unitary_actual_mix_mesh q mesh hD hδ hC c (u - t) ψ g
        (M := ∑ J ∈ S, w J) hP hG hω hψ hmod hg le_rfl
      let L := fun (j : ι → κ) i ↦ D i * mesh.left (j i)
      let v := fun j ↦ C / unitaryVolume (L j)
      let f := fun j ↦ ψ (u - t + fun i ↦ Real.log (L j i))
      have hv (j : ι → κ) : 0 ≤ v j :=
        div_nonneg hC (unitary_volume_pos fun i ↦
          mul_pos (hD i) (zero_lt_one.trans_le (mesh.lower (j i)))).le
      letI : DecidableEq (ι → κ) := Classical.typeDecidableEq _
      have hcell (j : ι → κ) :
          S.filter (fun J ↦ r J = j) = unitaryMixFrameCell q mesh c t d j := by
        ext J
        rw [unitaryMixFrameCell, Finset.mem_filter, Finset.mem_filter]
        refine and_congr_right fun hJ ↦ ⟨?_, ?_⟩
        · rintro rfl
          exact hr J hJ
        · intro hj
          funext i
          have hi := hr J hJ i
          obtain ⟨k, _, hu⟩ := mesh.cover _ ((mesh.lower _).trans hi.1)
            (hi.2.trans_le (mesh.upper _))
          exact (hu _ hi).trans (hu _ (hj i)).symm
      have hsum := mix_frozen_sum S r v f g hP hε hv (fun _ ↦ hψ _)
        (fun j hj ↦ by
          rw [hcell j]
          exact hframe d hd j hj)
      have hweight : (∑ J ∈ S, v (r J)) ≤ R * ∑ J ∈ S, w J := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun J hJ ↦ ?_
        obtain ⟨_, _, _, _, _, hu, _⟩ :=
          unitary_actual_mix_cell q mesh hD hδ hC J (r J) (hr J hJ)
        exact hu
      let F := ∑ J ∈ S, (v (r J) : ℂ) * f (r J) * g J
      let T := ∑ J ∈ S, (w J : ℂ) * ψ (u - t + fun i ↦ Real.log (idealNorm (J i))) * g J
      change ‖T‖ ≤ (E + R * P * ε) * ∑ J ∈ S, w J
      calc
        _ ≤ ‖F - T‖ + ‖F‖ := by
          rw [add_comm]
          exact norm_le_norm_add_norm_sub F T
        _ ≤ E * (∑ J ∈ S, w J) + P * ε * (R * ∑ J ∈ S, w J) :=
          add_le_add herr (hsum.trans (mul_le_mul_of_nonneg_left hweight (mul_nonneg hP hε)))
        _ = _ := by rw [add_mul, mul_assoc R P ε, mul_comm R (P * ε), mul_assoc (P * ε) R]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hmass N c t C hC)
      (add_nonneg hE (mul_nonneg (mul_nonneg (zero_le_one.trans hR) hP) hε))

/-- The frame input is the centered average on each cell with nonzero
frozen height test, multiplied by its cardinality. Empty cells contribute
zero. The constant is independent of the number of mesh cells. -/
theorem unitary_actual_mix_frames
    (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i)) :
    ∃ A : ℝ, 0 < A ∧ ∀ (N : ℕ) (c : UnitaryLabels q) (t u : ι → ℝ)
      (ψ : (ι → ℝ) → ℂ) (g : UnitaryTuple q → ℂ) {P G ω ε : ℝ},
      0 ≤ δ → 0 ≤ C → 0 ≤ P → 0 ≤ G → 0 ≤ ω → 0 ≤ ε →
      (∀ x, ‖ψ x‖ ≤ P) →
      (∀ x y, ‖x - y‖ ≤ δ → ‖ψ x - ψ y‖ ≤ ω) →
      (∀ J, ‖g J‖ ≤ G) →
      (∀ d ∈ unitaryMixOffsets ι N, ∀ j : ι → κ,
        ψ (u - t + fun i ↦ Real.log (unitaryMixScale t d i * mesh.left (j i))) ≠ 0 →
        ‖∑ J ∈ unitaryMixFrameCell q mesh c t d j, g J‖ ≤
          ε * ((unitaryMixFrameCell q mesh c t d j).card : ℝ)) →
      ‖∑ d ∈ unitaryMixOffsets ι N, ∑ J ∈ unitaryMixParent q c t d,
        ((C / (unitaryTupleNorm q J : ℝ) : ℝ) : ℂ) *
          ψ (u - t + fun i ↦ Real.log (idealNorm (J i))) * g J‖ ≤
        ((((1 + δ) ^ Fintype.card ι - 1) * P + ω) * G +
          (1 + δ) ^ Fintype.card ι * P * ε) *
          (((unitaryMixOffsets ι N).card : ℝ) * (A * C)) := by
  obtain ⟨A, hA, hbound⟩ := unitary_actual_mix_frames_uniform q h
  exact ⟨A, hA, hbound (C := C) mesh⟩

end Manin
