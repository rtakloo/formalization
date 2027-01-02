import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Provisional A151. arXiv:2612.37749v1, §32 lines 7433–7446 and 7469–7493.
The factors are the images under the archimedean embedding. The application
supplies the size bounds, the grid on the bounded region, the identification
of the actual and recorded outputs for fixed finite data, and the local
adjoint and smooth estimates. -/

namespace Manin

open Filter Topology

variable {A : Type*} [NormedRing A]

/-- The ordered archimedean frame after the first `m` blocks. -/
noncomputable def unitaryRecordedFrame (y : Aˣ) (h : ℕ → Aˣ) (m : ℕ) : Aˣ :=
  (List.range m).foldl (fun acc i ↦ acc * h i) y

private theorem frame_zero (y : Aˣ) (h : ℕ → Aˣ) : unitaryRecordedFrame y h 0 = y := rfl

private theorem frame_succ (y : Aˣ) (h : ℕ → Aˣ) (m : ℕ) :
    unitaryRecordedFrame y h (m + 1) = unitaryRecordedFrame y h m * h m := by
  rw [unitaryRecordedFrame, List.range_succ, List.foldl_append]
  rfl

/-- Bounds on the initial frame and the block factors, including their inverses. -/
structure UnitaryRecordedFrameBounds (R : ℝ) (m : ℕ) (y : Aˣ) (h : ℕ → Aˣ) : Prop where
  initial : ‖(y : A)‖ ≤ R
  initial_inv : ‖(↑y⁻¹ : A)‖ ≤ R
  factor : ∀ i < m, ‖(h i : A)‖ ≤ R
  factor_inv : ∀ i < m, ‖(↑(h i)⁻¹ : A)‖ ≤ R

private theorem frame_norms {R : ℝ} {m : ℕ} {y : Aˣ} {h : ℕ → Aˣ}
    (hb : UnitaryRecordedFrameBounds R m y h) (n : ℕ) (hn : n ≤ m) :
    ‖(unitaryRecordedFrame y h n : A)‖ ≤ R ^ (n + 1) ∧
      ‖(↑(unitaryRecordedFrame y h n)⁻¹ : A)‖ ≤ R ^ (n + 1) := by
  induction n with
  | zero => simpa [frame_zero] using And.intro hb.initial hb.initial_inv
  | succ n ih =>
    obtain ⟨hf, hi⟩ := ih (Nat.le_of_succ_le hn)
    rw [frame_succ, mul_inv_rev, Units.val_mul, Units.val_mul, pow_succ]
    exact ⟨norm_mul_le_of_le hf (hb.factor n hn),
      (norm_mul_le_of_le (hb.factor_inv n hn) hi).trans_eq (mul_comm _ _)⟩

/-- Telescoping in block order with a common initial factor. -/
private theorem frame_difference {R δ : ℝ} {m : ℕ} {y : Aˣ} {h h' : ℕ → Aˣ}
    (hb : UnitaryRecordedFrameBounds R m y h)
    (hb' : UnitaryRecordedFrameBounds R m y h')
    (hd : ∀ i < m, ‖(h' i : A) - h i‖ ≤ δ) (n : ℕ) (hn : n ≤ m) :
    ‖(unitaryRecordedFrame y h' n : A) - unitaryRecordedFrame y h n‖ ≤
      (n : ℝ) * (R ^ n * δ) := by
  induction n with
  | zero => simp [frame_zero]
  | succ n ih =>
    have hn' := Nat.le_of_succ_le hn
    let a : A := unitaryRecordedFrame y h n
    let b : A := unitaryRecordedFrame y h' n
    rw [frame_succ, frame_succ, Units.val_mul, Units.val_mul]
    calc
      ‖b * h' n - a * h n‖ ≤ ‖b * h' n - a * h' n‖ + ‖a * h' n - a * h n‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ (a * h' n) _
      _ ≤ (n : ℝ) * (R ^ n * δ) * R + R ^ (n + 1) * δ := by
        rw [← sub_mul, ← mul_sub]
        exact add_le_add (norm_mul_le_of_le (ih hn') (hb'.factor n hn))
          (norm_mul_le_of_le (frame_norms hb n hn').1 (hd n hn))
      _ = _ := by rw [Nat.cast_succ, pow_succ]; ring

/-- The error of the recorded frame relative to the actual frame. -/
theorem unitary_recorded_frame_perturbation {R K : ℝ} {m : ℕ} {y : Aˣ} {h h' : ℕ → Aˣ}
    (hR : 1 ≤ R) (hb : UnitaryRecordedFrameBounds R m y h)
    (hb' : UnitaryRecordedFrameBounds R m y h')
    (hd : ∀ i < m, ‖(h' i : A) - h i‖ ≤ K * R ^ (-2 * (m : ℤ) - 4)) :
    ‖(↑(unitaryRecordedFrame y h' m * (unitaryRecordedFrame y h m)⁻¹) : A) - 1‖ ≤
      (m : ℝ) * K * R ^ (-3 : ℤ) := by
  have hpos : 0 < R := zero_lt_one.trans_le hR
  let g := unitaryRecordedFrame y h m
  let g' := unitaryRecordedFrame y h' m
  calc
    ‖(↑(g' * g⁻¹) : A) - 1‖ = ‖((g' : A) - g) * ↑g⁻¹‖ := by
      rw [sub_mul, Units.mul_inv, Units.val_mul]
    _ ≤ (m : ℝ) * (R ^ m * (K * R ^ (-2 * (m : ℤ) - 4))) * R ^ (m + 1) :=
      norm_mul_le_of_le (frame_difference hb hb' hd m le_rfl) (frame_norms hb m le_rfl).2
    _ = _ := by
      rw [show -2 * (m : ℤ) - 4 = -((m + m + 4 : ℕ) : ℤ) by push_cast; ring,
        zpow_neg, zpow_natCast, pow_add R (m + m), pow_add R m m, pow_succ R m,
        show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
      field_simp
      ring

/-- The two tests at a fixed record, last prime and finite contact. The map
`I` fixes the finite arguments, and `u` is the common right insertion. -/
theorem unitary_recorded_frame_test {G X Mark : Type*} [Group G] {R K ρ L r : ℝ}
    {m : ℕ} {y : Aˣ} {h h' : ℕ → Aˣ}
    (hR : 1 ≤ R) (hb : UnitaryRecordedFrameBounds R m y h)
    (hb' : UnitaryRecordedFrameBounds R m y h')
    (cell : ℕ → Aˣ → Mark)
    (hgrid : ∀ i < m, ∀ a b : Aˣ, ‖(a : A)‖ ≤ R → ‖(b : A)‖ ≤ R →
      cell i a = cell i b → ‖(a : A) - b‖ ≤ K * R ^ (-2 * (m : ℤ) - 4))
    (hrecord : ∀ i < m, cell i (h' i) = cell i (h i))
    (hsmall : (m : ℝ) * K * R ^ (-3 : ℤ) ≤ ρ)
    (ι : G →* Aˣ) (g g' u : G)
    (hg : ι g = unitaryRecordedFrame y h m) (hg' : ι g' = unitaryRecordedFrame y h' m)
    (I : G → X) (act : G → X → X) (hI : ∀ a b, I (a * b) = act a (I b))
    (height φ : X → ℝ) (adj : G → ℝ)
    (hheight : ∀ a x, height (act a x) ≤ adj a * height x)
    (hnonneg : ∀ x, 0 ≤ height x)
    (hadj : ∀ a, ‖(ι a : A) - 1‖ ≤ ρ → adj a ≤ 2)
    (hL : 0 ≤ L)
    (hsmooth : ∀ a x, ‖(ι a : A) - 1‖ ≤ ρ → |φ (act a x) - φ x| ≤ L * ‖(ι a : A) - 1‖) :
    let x := I (g * u)
    let x' := I (g' * u)
    (g' * u) * (g * u)⁻¹ = g' * g⁻¹ ∧
      (height x < r → height x' < 2 * r) ∧
      φ x ≤ φ x' + L * ((m : ℝ) * K * R ^ (-3 : ℤ)) := by
  intro x x'
  have hd : ‖(ι (g' * g⁻¹) : A) - 1‖ ≤ (m : ℝ) * K * R ^ (-3 : ℤ) := by
    rw [map_mul, map_inv, hg, hg']
    exact unitary_recorded_frame_perturbation hR hb hb' fun i hi ↦
      hgrid i hi _ _ (hb'.factor i hi) (hb.factor i hi) (hrecord i hi)
  have hc : (g' * u) * (g * u)⁻¹ = g' * g⁻¹ := by
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
  have hx : x' = act (g' * g⁻¹) x := by
    rw [← hc]
    dsimp only [x, x']
    rw [← hI, inv_mul_cancel_right]
  refine ⟨hc, ?_, ?_⟩
  · intro hr
    rw [hx]
    exact (hheight _ _).trans_lt ((mul_le_mul_of_nonneg_right
      (hadj _ (hd.trans hsmall)) (hnonneg x)).trans_lt (mul_lt_mul_of_pos_left hr two_pos))
  · rw [hx]
    have hφ := hsmooth _ x (hd.trans hsmall)
    rw [abs_sub_comm] at hφ
    exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans hφ)).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left hd hL) _)

/-- With fixed block count and uniform grid and Lipschitz constants, the
smooth error tends to zero as the frame bound grows. -/
theorem unitary_recorded_frame_error (m : ℕ) (K L : ℝ) :
    Tendsto (fun R : ℝ ↦ L * ((m : ℝ) * K * R ^ (-3 : ℤ))) atTop (𝓝 0) := by
  simpa [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, inv_pow] using
    (((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 3).const_mul ((m : ℝ) * K)).const_mul L

end Manin
