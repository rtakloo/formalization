import Manin.Truncation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! §4, pp. 31–32. Bound successive increments of the cutoff by covering
each strip with translates of one box. The geometric sum telescopes and
the finite height window is eventually exhausted as the cutoff increases. -/

namespace Manin

open Filter

variable {P A V : Type*} [MeasurableSpace A] [MeasurableSpace V]

/-- Finite subsums of (4.6) for one fixed box shape. In use, `box t` is
the translate by t. The bound is uniform over centers and finite subsets. -/
def BoxMass (D : CountingData P A V) (box : V → Set V) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ (t : V) (s : Finset P), (∀ x ∈ s, D.multiheight x ∈ box t) →
    ∑ x ∈ s, (D.height x)⁻¹ ≤ M

/-- Cover the strip of log heights with translated boxes. Uniformity in
both B and k is essential. In rank one the number of boxes is bounded. -/
def SlabCover (D : CountingData P A V) (box : V → Set V) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ B : ℝ, 2 ≤ B → ∀ k : ℕ, ∃ T : Finset V,
    (T.card : ℝ) ≤ K * Real.log B ^ (D.b - 1) ∧
    ∀ x ∈ D.window B, Real.log (D.height x) - Real.log B ∈
      Set.Ico (-((k + 1 : ℕ) : ℝ)) (-(k : ℝ)) → ∃ t ∈ T, D.multiheight x ∈ box t

/-- Overlap is harmless since every inverse height is positive. -/
theorem mass_le_of_box_cover {D : CountingData P A V} {box : V → Set V} {M : ℝ}
    (hM : ∀ (t : V) (s : Finset P), (∀ x ∈ s, D.multiheight x ∈ box t) →
      ∑ x ∈ s, (D.height x)⁻¹ ≤ M)
    {s : Finset P} {T : Finset V} (hc : ∀ x ∈ s, ∃ t ∈ T, D.multiheight x ∈ box t) :
    ∑ x ∈ s, (D.height x)⁻¹ ≤ (T.card : ℝ) * M := by
  classical
  calc
    _ ≤ ∑ x ∈ s, ∑ t ∈ T, if D.multiheight x ∈ box t then (D.height x)⁻¹ else 0 := by
      refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨t, ht, hxt⟩ := hc x hx
      have hp : 0 ≤ (D.height x)⁻¹ := inv_nonneg.mpr (D.height_pos x).le
      simpa only [if_pos hxt] using (Finset.single_le_sum
        (f := fun u => if D.multiheight x ∈ box u then (D.height x)⁻¹ else 0)
        (fun u _ => by by_cases hh : D.multiheight x ∈ box u <;> simp [hh, hp]) ht)
    _ ≤ ∑ _t ∈ T, M := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun t _ => ?_
      rw [← Finset.sum_filter]
      exact hM t _ fun _ hx => (Finset.mem_filter.mp hx).2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Sum the unit increments from n through m−1 with geometric weights. -/
theorem norm_sub_le_of_exp_steps {f : ℕ → ℂ} {R : ℝ}
    (h : ∀ k : ℕ, ‖f (k+1) - f k‖ ≤ R * Real.exp (-(k : ℝ)))
    {n m : ℕ} (hnm : n ≤ m) :
    ‖f m - f n‖ ≤ R / (1 - Real.exp (-1)) * (Real.exp (-(n : ℝ)) - Real.exp (-(m : ℝ))) := by
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    refine (norm_sub_le_norm_sub_add_norm_sub (f (k+1)) (f k) (f n)).trans ?_
    refine (add_le_add (h k) ih).trans (le_of_eq ?_)
    have hd : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    rw [Nat.cast_add, Nat.cast_one, neg_add, Real.exp_add]
    field_simp
    ring

variable [SMul ℝ V] [TopologicalSpace V]

/-- Compact control of scaled heights for arbitrary continuous tests ψ. -/
def WindowSupport (D : CountingData P A V) : Prop :=
  ∃ W : Set V, IsCompact W ∧ ∀ B : ℝ, 2 ≤ B → ∀ x ∈ D.window B,
    (Real.log B)⁻¹ • D.multiheight x ∈ W

variable [TopologicalSpace A]

/-- Deduce the uniform exponential bound from (4.6), a geometric covering
estimate and compact control of normalized heights. -/
theorem tailBound_of_boxes [CompactSpace A] {D : CountingData P A V} {box : V → Set V}
    (hMass : BoxMass D box) (hCover : SlabCover D box) (hSupport : WindowSupport D) :
    TailBound D := by
  classical
  intro φ ψ hφ hψ
  obtain ⟨W, hW, hs⟩ := hSupport
  obtain ⟨M, hM0, hM⟩ := hMass
  obtain ⟨K, hK0, hK⟩ := hCover
  obtain ⟨U, hU⟩ := ((isCompact_univ (X := A)).prod hW).exists_bound_of_continuousOn
    ((hφ.comp continuous_fst).mul (hψ.comp continuous_snd)).continuousOn
  let R := |U| * K * M
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨R / (1 - Real.exp (-1)), fun n _ => ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with B hB
  have hB1 : 1 < B := lt_of_lt_of_le (by norm_num) hB
  have hB0 : 0 < B := zero_lt_one.trans hB1
  let f := fun k => testSum D φ ψ (slab D k B) B
  have step : ∀ k : ℕ, ‖f (k+1) - f k‖ ≤ R * Real.exp (-(k : ℝ)) := by
    intro k
    obtain ⟨T, hT, hc⟩ := hK B hB k
    have hsub : slab D k B ⊆ slab D (k+1) B := by
      intro x hx
      obtain ⟨hw, hlow⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hw, le_trans (neg_le_neg (by exact_mod_cast Nat.le_succ k)) hlow⟩
    let s := slab D (k+1) B \ slab D k B
    have hstrip : ∀ x ∈ s, x ∈ D.window B ∧ Real.log (D.height x) - Real.log B ∈
        Set.Ico (-((k + 1 : ℕ) : ℝ)) (-(k : ℝ)) := by
      intro x hx
      obtain ⟨ha, hb⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hw, hl⟩ := Finset.mem_filter.mp ha
      exact ⟨hw, hl, lt_of_not_ge fun hu => hb (Finset.mem_filter.mpr ⟨hw, hu⟩)⟩
    have hmass := mass_le_of_box_cover (s := s) (T := T) hM
      (fun x hx => hc x (hstrip x hx).1 (hstrip x hx).2)
    unfold f testSum
    rw [← sub_div, ← Finset.sum_sdiff_eq_sub hsub, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (scale_pos D.b hB1), div_le_iff₀ (scale_pos D.b hB1)]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ x ∈ s, (|U| * (Real.exp (-(k : ℝ)) * B)) * (D.height x)⁻¹ := by
        refine Finset.sum_le_sum fun x hx => ?_
        obtain ⟨hw, _, hz⟩ := hstrip x hx
        have hheight : D.height x ≤ Real.exp (-(k : ℝ)) * B := by
          have hh := Real.exp_le_exp.mpr (sub_lt_iff_lt_add.mp hz).le
          rwa [Real.exp_log (D.height_pos x), Real.exp_add, Real.exp_log hB0] at hh
        have htest := hU (D.adelic x, (Real.log B)⁻¹ • D.multiheight x)
          ⟨Set.mem_univ _, hs B hB x hw⟩
        rw [← div_eq_mul_inv, le_div_iff₀ (D.height_pos x)]
        exact mul_le_mul (htest.trans (le_abs_self U)) hheight (D.height_pos x).le (abs_nonneg _)
      _ ≤ (|U| * (Real.exp (-(k : ℝ)) * B)) * (K * Real.log B ^ (D.b-1) * M) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hmass.trans (mul_le_mul_of_nonneg_right hT hM0))
          (by positivity)
      _ = _ := by unfold R scale; ring
  have hex : ∀ᶠ m : ℕ in atTop, ∀ x ∈ D.window B,
      -(m : ℝ) ≤ Real.log (D.height x) - Real.log B := by
    rw [eventually_all_finset]
    intro x _
    exact (tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually
      (eventually_ge_atTop (-(Real.log (D.height x) - Real.log B)))).mono fun _ h => neg_le.mp h
  obtain ⟨m, hm, hm'⟩ := ((eventually_ge_atTop n).and hex).exists
  have heq : slab D m B = D.window B := Finset.filter_true_of_mem hm'
  have hfinal := norm_sub_le_of_exp_steps step hm
  unfold f at hfinal
  rw [heq] at hfinal
  exact hfinal.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le)
    (div_nonneg hR (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num)))))

end Manin
