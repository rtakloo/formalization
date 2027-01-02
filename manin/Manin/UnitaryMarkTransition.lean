import Manin.UnitaryMarkDiagonal

/-! Provisional A122. arXiv:2612.37749v1, §21, line 5859 and §33, lines
7685–7691 and 7785–7803. On one contact sample, failure at the next depth scale gives
a factor and an intervening deletion to which the restoration test applies.
The geometric depth and its Lipschitz estimate are supplied separately. -/

namespace Manin

open NumberField Real
open scoped Classical nonZeroDivisors

variable {ι α κ : Type} [Fintype ι] [Fintype α] {K : ι → Type}
    [∀ i, Field (K i)] [∀ i, NumberField (K i)] {S : Finset ℕ} {m : ℕ}
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (V : UnitaryMarkWindows K S (Fin m × α))
    (joint : UnitaryInitialJointLaw q V)

/-- The event E_k at cutoff t on the original marked tuple and contact sample. -/
def unitaryMarkGood (d k : ℕ) (t : ℝ) (z : UnitaryMarkChoice V) (J : UnitaryTuple q)
    (y : joint.Ω z J) : Prop :=
  ∀ D ⊆ Finset.univ.filter (fun a : Fin m × α ↦ k ≤ a.1.val ∧ a.1.val < k + d),
    joint.depth z J y D ≤ t

/-- The initial bad mass counts exactly the samples outside E₀. -/
theorem unitary_mark_good_initial (d : ℕ) (t : ℝ) (z : UnitaryMarkChoice V) (J : UnitaryTuple q) :
    unitaryInitialBad q V joint d t z J =
      ∑ y ∈ joint.support z J, if unitaryMarkGood q V joint d 0 t z J y then 0
        else joint.weight z J y := by
  unfold unitaryInitialBad
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have h : (∃ D ∈ (Finset.univ.filter fun a : Fin m × α ↦ a.1.val < d).powerset,
      t < joint.depth z J y D) ↔ ¬unitaryMarkGood q V joint d 0 t z J y := by
    unfold unitaryMarkGood
    push_neg
    simp [Finset.mem_powerset]
  by_cases hg : unitaryMarkGood q V joint d 0 t z J y
  · rw [if_neg (fun he ↦ h.mp he hg), if_pos hg]
  · rw [if_pos (h.mpr hg), if_neg hg]

/-- There are no marks at or beyond m. -/
theorem unitary_mark_good_final (d : ℕ) (t : ℝ) (z : UnitaryMarkChoice V) (J : UnitaryTuple q)
    (y : joint.Ω z J) :
    unitaryMarkGood q V joint d m t z J y ↔ joint.depth z J y ∅ ≤ t := by
  constructor
  · exact fun h ↦ h ∅ (Finset.empty_subset _)
  · intro h D hD
    have he : D = ∅ := Finset.eq_empty_iff_forall_not_mem.mpr fun a ha ↦
      (not_le.mpr a.1.isLt) (Finset.mem_filter.mp (hD ha)).2.1
    rwa [he]

/-- Any restored subset of round k+d costs at most the whole tail.
The same bound includes the empty round when k+d is outside the grid. -/
theorem unitary_mark_restoration_cost (z : UnitaryMarkChoice V) (k d : ℕ)
    (R : Finset (Fin m × α)) (hR : ∀ a ∈ R, a.1.val = k + d) :
    ∑ a ∈ R, log ((z a).val : ℝ) ≤ unitaryMarkTail V z k d := by
  have hlog (a : Fin m × α) : 0 ≤ log ((z a).val : ℝ) :=
    log_nonneg (by exact_mod_cast (V.eligible a _ (z a).property).1.one_lt.le)
  by_cases hj : k + d < m
  · let j : Fin m := ⟨k + d, hj⟩
    have hinj : Function.Injective (fun i : α ↦ (j, i)) := fun _ _ e ↦ congrArg Prod.snd e
    have hsub : R ⊆ Finset.univ.image (fun i : α ↦ (j, i)) := by
      intro a ha
      exact Finset.mem_image.mpr ⟨a.2, Finset.mem_univ _, Prod.ext (Fin.ext (hR a ha).symm) rfl⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ ↦ hlog a).trans ?_
    rw [Finset.sum_image hinj.injOn, unitaryMarkTail]
    let f (r : ℕ) (i : α) :=
      log (if hr : r < m then ((z (⟨r, hr⟩, i)).val : ℝ) else 1)
    have hf (r : ℕ) (i : α) : 0 ≤ f r i := by
      unfold f
      split
      · exact hlog _
      · simp
    have hle := Finset.single_le_sum (s := Finset.Ico (k + d) m) (f := fun r ↦ ∑ i, f r i)
      (fun r _ ↦ Finset.sum_nonneg fun i _ ↦ hf r i) (Finset.mem_Ico.mpr ⟨le_rfl, hj⟩)
    simpa [f, hj, j] using hle
  · have he : R = ∅ := Finset.eq_empty_iff_forall_not_mem.mpr fun a ha ↦
      hj (lt_of_eq_of_lt (hR a ha).symm a.1.isLt)
    rw [he, Finset.sum_empty, unitary_mark_tail_empty V z (not_lt.mp hj)]

/-- The slots of a single factor in the current round. -/
noncomputable def unitaryMarkActiveSlots (factor : α → κ) (k : ℕ) (i : κ) :
    Finset (Fin m × α) :=
  Finset.univ.filter fun a ↦ a.1.val = k ∧ factor a.2 = i

variable [Fintype κ] [Nonempty κ] {N d k : ℕ} {s L ε c : ℝ}

/-- Restore the last round of a failed deletion. The remaining deletion
is intervening, so removing and partially restoring the chosen factor's
current slots always stays within the earlier event's deletion window. -/
theorem unitary_mark_transition_witness (factor : α → κ)
    (factorDepth : ∀ z J, joint.Ω z J → Finset (Fin m × α) → κ → ℝ)
    (hgrid : UnitaryDeletionGrid (N := N) V d s L ε)
    (hd : 0 < d) (hk : k < m) (hc : 0 ≤ c) (hε : c * ε ≤ 1 / 2) (hL : 0 < L)
    (z : UnitaryMarkChoice V) (J : UnitaryTuple q) (y : joint.Ω z J)
    (hmax : ∀ D, joint.depth z J y D =
      max 0 (Finset.univ.sup' Finset.univ_nonempty (factorDepth z J y D)))
    (hlip : ∀ D R : Finset (Fin m × α), Disjoint D R →
      |joint.depth z J y (D ∪ R) - joint.depth z J y D| ≤
        c * ∑ a ∈ R, log ((z a).val : ℝ)) :
    let t := fun r : ℕ ↦ L * exp (-(s * (1 + unitaryScaleBeta N / 2) ^ r))
    unitaryMarkGood q V joint d k (t k) z J y →
    ¬unitaryMarkGood q V joint d (k + 1) (t (k + 1)) z J y →
    ∃ i : κ, ∃ D ∈ (unitaryIntervening k d).powerset,
      t (k + 1) / 2 < factorDepth z J y D i ∧
      ∀ U ⊆ unitaryMarkActiveSlots factor k i,
        let B := D ∪ (unitaryMarkActiveSlots factor k i \ U)
        factorDepth z J y B i ≤ joint.depth z J y B ∧ joint.depth z J y B ≤ t k := by
  intro t hgood hfail
  unfold unitaryMarkGood at hfail
  push_neg at hfail
  obtain ⟨W, hW, hw⟩ := hfail
  let D := W.filter fun a ↦ a.1.val < k + d
  let R := W \ D
  have hD : D ⊆ unitaryIntervening k d := by
    intro a ha
    obtain ⟨ha, hlt⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hW ha)).2.1, hlt⟩
  have hR : ∀ a ∈ R, a.1.val = k + d := by
    intro a ha
    obtain ⟨ha, hnot⟩ := Finset.mem_sdiff.mp ha
    have hlt := (Finset.mem_filter.mp (hW ha)).2.2
    have hge := not_lt.mp fun h ↦ hnot (Finset.mem_filter.mpr ⟨ha, h⟩)
    omega
  have hdis : Disjoint D R :=
    Finset.disjoint_left.mpr fun _ ha hb ↦ (Finset.mem_sdiff.mp hb).2 ha
  have hsplit : D ∪ R = W := by
    ext a
    simp only [R, D, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  have ht : 0 < t (k + 1) := mul_pos hL (exp_pos _)
  have hcost : c * ∑ a ∈ R, log ((z a).val : ℝ) ≤ t (k + 1) / 2 := by
    calc
      _ ≤ c * (ε * t (k + 1)) := mul_le_mul_of_nonneg_left
        ((unitary_mark_restoration_cost V z k d R hR).trans (hgrid.2.2.2 z k hk).2.2.le) hc
      _ = c * ε * t (k + 1) := (mul_assoc _ _ _).symm
      _ ≤ 1 / 2 * t (k + 1) := mul_le_mul_of_nonneg_right hε ht.le
      _ = t (k + 1) / 2 := by ring
  have hrest := (le_abs_self _).trans ((hlip D R hdis).trans hcost)
  rw [hsplit] at hrest
  have hdepth : t (k + 1) / 2 < joint.depth z J y D := by linarith only [hw, hrest]
  rw [hmax] at hdepth
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (factorDepth z J y D)
  rw [hi] at hdepth
  refine ⟨i, D, Finset.mem_powerset.mpr hD, (lt_max_iff.mp hdepth).resolve_left
    (not_lt.mpr (half_pos ht).le), ?_⟩
  intro U _
  dsimp only
  refine ⟨?_, hgood _ ?_⟩
  · rw [hmax]
    exact (Finset.le_sup' _ (Finset.mem_univ i)).trans (le_max_right _ _)
  · intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨hu, hgt, hlt⟩ := Finset.mem_filter.mp (hD ha)
      exact Finset.mem_filter.mpr ⟨hu, hgt.le, hlt⟩
    · obtain ⟨hu, heq, _⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1
      exact Finset.mem_filter.mpr ⟨hu, heq.ge, by omega⟩

end Manin
