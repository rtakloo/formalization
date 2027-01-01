import Manin.UnitaryActualMixFrames
import Manin.UnitaryContactExhaustion

/-! §35, Proposition `prop:mix`, v1 lines 7898–7947. The filter indexes the
scale and the target together. The finite sum identity is for the replaced
and truncated test, with one summand for each choice of finite cosets and
narrow classes. The geometric input is the centered box estimate for a fixed
mesh. The modulus, number of cosets, support enlargement and box constants
may depend on the cutoff. The original test approximation and the
identification of the two exhausted integrals are separate inputs. -/

namespace Manin

open Filter Topology NumberField
open scoped Classical nonZeroDivisors

variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {τ : Type*} {l : Filter τ}

/-- A single cutoff with an exact finite sum and the fixed-mesh frame
input. The filter can encode uniformity on all admissible targets. The
centered contact averages may depend on the archimedean translate.
Uniformity in the translate, by a finite net, is part of the frame input. -/
def UnitaryMixCutoff (K : ι → Type) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (l : Filter τ) (t : τ → ι → ℝ) (ψ : (ι → ℝ) → ℂ) (v : τ → ℂ) : Prop :=
  ∃ (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (N : ℕ) (s : Finset ℕ)
    (c : ℕ → UnitaryLabels q) (w : ℕ → ℂ) (u : ℕ → ι → ℝ)
    (g : ℕ → τ → UnitaryTuple q → ℂ) (C P G : ℝ) (ω : ℕ → ℝ),
    (∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i)) ∧
    0 ≤ C ∧ 0 ≤ P ∧ 0 ≤ G ∧ (∀ x, ‖ψ x‖ ≤ P) ∧ (∀ a b J, ‖g a b J‖ ≤ G) ∧
    Tendsto ω atTop (𝓝 0) ∧
    (∀ n, 0 ≤ ω n ∧ ∀ x y, ‖x - y‖ ≤ 1 / ((n : ℝ) + 1) → ‖ψ x - ψ y‖ ≤ ω n) ∧
    (∀ b, v b = ∑ a ∈ s, w a * ∑ d ∈ unitaryMixOffsets ι N,
      ∑ J ∈ unitaryMixParent q (c a) (t b) d,
        ((C / (unitaryTupleNorm q J : ℝ) : ℝ) : ℂ) *
          ψ (u a - t b + fun i ↦ Real.log (idealNorm (J i))) * g a b J) ∧
    ∀ (n k : ℕ) (mesh : UnitaryMarkMesh (Fin k) (1 / ((n : ℝ) + 1))) (ε : ℝ), 0 < ε →
      ∀ᶠ b in l, ∀ a ∈ s, ∀ d ∈ unitaryMixOffsets ι N, ∀ j : ι → Fin k,
        ψ (u a - t b + fun i ↦ Real.log (unitaryMixScale (t b) d i * mesh.left (j i))) ≠ 0 →
        ‖∑ J ∈ unitaryMixFrameCell q mesh (c a) (t b) d j, g a b J‖ ≤
          ε * ((unitaryMixFrameCell q mesh (c a) (t b) d j).card : ℝ)

/-- At fixed cutoff, take the frame limit with the mesh held fixed.
The mesh error is then arbitrarily small, even after summing all cosets. -/
theorem unitary_actual_mix_cutoff {t : τ → ι → ℝ} {ψ : (ι → ℝ) → ℂ} {v : τ → ℂ}
    (h : UnitaryMixCutoff K l t ψ v) : Tendsto v l (𝓝 0) := by
  obtain ⟨q, N, s, c, w, u, g, C, P, G, ω, hq, hC, hP, hG, hψ, hg, hω, hmod,
    hsum, hframe⟩ := h
  obtain ⟨A, _, hbound⟩ := unitary_actual_mix_frames_uniform q hq
  let M := ((unitaryMixOffsets ι N).card : ℝ) * (A * C)
  let W := ∑ a ∈ s, ‖w a‖
  let δ := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hbase := unitary_actual_mix_mesh_decay hd hω (Fintype.card ι) P G M
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hsmall := ((((h1.add hd).pow (Fintype.card ι)).mul_const P).mul hd).mul_const M
  rw [mul_zero, zero_mul] at hsmall
  have htotal := (hbase.add hsmall).const_mul W
  rw [add_zero, mul_zero] at htotal
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := (htotal.eventually (gt_mem_nhds hε)).exists
  have hp : 0 < δ n := by unfold δ; positivity
  obtain ⟨k, ⟨mesh⟩⟩ := unitary_mark_mesh_exists hp
  filter_upwards [hframe n k mesh (δ n) hp] with b hb
  rw [dist_zero_right, hsum]
  let D := (1 + δ n) ^ Fintype.card ι
  let E := ((D - 1) * P + ω n) * G
  calc
    _ ≤ W * ((E + D * P * δ n) * M) := by
      rw [show W = ∑ a ∈ s, ‖w a‖ from rfl, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (hbound mesh N (c a) (t b) (u a) ψ (g a b) hp.le hC hP hG (hmod n).1 hp.le
          hψ (hmod n).2 (hg a b) (hb a ha)) (norm_nonneg _)
    _ = W * (E * M + D * P * δ n * M) := by rw [add_mul]
    _ < ε := hn

/-- At each approximation tolerance, the same finite tests must give the
original and replaced evaluations through the exhaustion. The displayed
difference bound is the conclusion of the contact replacement theorem.
The outer error includes the product approximation and compact truncations. -/
theorem unitary_actual_mix_limit {t : τ → ι → ℝ} {ψ : (ι → ℝ) → ℂ} {f : τ → ℂ}
    (h : ∀ ζ : ℝ, 0 < ζ → ∃ (original replaced : ℕ → τ → ℂ) (M c : ℝ),
      (∀ R b, ‖replaced R b - original R b‖ ≤
        M * (Real.exp (c * ∑' p, unitaryContactPower p) *
          (c * ∑' p : {p : ℕ // p.Prime ∧ R < p}, unitaryContactPower p))) ∧
      ∀ᶠ R in atTop, (∀ b, ‖f b - original R b‖ ≤ ζ) ∧
        UnitaryMixCutoff K l t ψ (replaced R)) :
    Tendsto f l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hp : 0 < ε / 3 := by positivity
  obtain ⟨original, replaced, M, c, htail, hcut⟩ := h (ε / 3) hp
  obtain ⟨R, ⟨happrox, hsum⟩, hdiff⟩ :=
    (hcut.and (unitary_contact_replacement_uniform htail hp)).exists
  filter_upwards [Metric.tendsto_nhds.mp (unitary_actual_mix_cutoff hsum) (ε / 3) hp]
    with b hb
  rw [dist_zero_right] at hb ⊢
  have h₁ := norm_sub_le (f b - original R b) (replaced R b - original R b)
  rw [sub_sub_sub_cancel_right] at h₁
  have h₂ := norm_le_norm_add_norm_sub (replaced R b) (f b)
  rw [norm_sub_rev] at h₂
  linarith [happrox b, hdiff b]

end Manin
