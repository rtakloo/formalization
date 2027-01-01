import Manin.UnitaryMarkHandoff
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

/-! §34, v1 lines 7856–7859. Bound the probability of a collision with the
background after freezing divisors at cell endpoints. The cell weights are
the original full probabilities. Depth and the contact law are separate. -/

namespace Manin
open NumberField Real Filter Topology
open scoped Classical nonZeroDivisors

variable {ι α τ κ : Type} [Fintype ι] [Fintype α] [Fintype τ] [Fintype κ]
    {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {S : Finset ℕ} {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {N : ℕ} {block : α → ℕ} {δ : ℝ}
    (mesh : UnitaryMarkMesh κ δ) (w : UnitaryMarkWindows K S τ)
    (r : UnitaryMarkCells w mesh)
    (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)
    (g : UnitaryFixed E S N block) (slot : τ → α)

private theorem final_background_card {M : ℕ} {D L : ℝ} (hm : 0 < M)
    (hM : (M : ℝ) ≤ exp (D * L)) :
    (M.primeFactors.card : ℝ) ≤ D * L / log 2 := by
  have hp : 2 ^ M.primeFactors.card ≤ M := by
    calc
      2 ^ M.primeFactors.card = ∏ _p ∈ M.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ M.primeFactors, p := Finset.prod_le_prod (fun _ _ ↦ by norm_num)
        fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ M := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd M)
  have hlog := log_le_log (show 0 < (2 : ℝ) ^ M.primeFactors.card by positivity)
    ((show (2 : ℝ) ^ M.primeFactors.card ≤ M by exact_mod_cast hp).trans hM)
  rw [log_pow, log_exp] at hlog
  exact (le_div_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog

/-- A single marginal in a full product, including the case of a singleton
index type. The other coordinates sum to one before the restriction. -/
private theorem final_collision_marginal {P : τ → Type} [∀ a, Fintype (P a)]
    (f : ∀ a, P a → ℝ) (h : ∀ a, ∑ p, f a p = 1)
    (b : τ) (d : P b → Prop) [DecidablePred d] :
    (∑ x : ∀ a, P a, (∏ a, f a (x a)) * (if d (x b) then 1 else 0)) =
      ∑ p, f b p * (if d p then 1 else 0) := by
  let F (a : τ) (p : P a) : ℝ :=
    f a p * (if e : a = b then (if d (e ▸ p) then 1 else 0) else 1)
  calc
    _ = ∑ x : ∀ a, P a, ∏ a, F a (x a) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      unfold F
      rw [Finset.prod_mul_distrib, Finset.prod_eq_single (f := fun a ↦
        if e : a = b then (if d (e ▸ x a) then (1 : ℝ) else 0) else 1) b]
      · simp
      · intro a _ ha
        simp [ha]
      · simp
    _ = ∏ a, ∑ p, F a p := (Fintype.prod_sum F).symm
    _ = _ := by
      rw [Finset.prod_eq_single b]
      · simp [F]
      · intro a _ ha
        simp [F, ha, h]
      · simp

private theorem final_collision_normalized {W U : Finset ℕ} (h : U ⊆ W)
    (hs : ∑ p ∈ U, unitaryContactWeight U p = 1) :
    ∑ p : ↥W, unitaryContactWeight U p.val = 1 := by
  rw [Finset.sum_coe_sort W (unitaryContactWeight U)]
  refine (Finset.sum_subset h ?_).symm.trans hs
  intro p _ hp
  simp [unitaryContactWeight, hp]

/-- The bound for one vector of cells, uniform in the background. The
prime factors of its norm product are counted once, even for repeated labels. -/
theorem unitary_mark_final_collision_fibre (y : UnitaryMarkChoice w)
    {M : ℕ} {R : ℝ} (hm : 0 < M) (hR : 0 ≤ R)
    (hcell : ∀ a, let U := unitaryFinalCell E S mesh (r.base a (y a)) (r.cell a (y a))
      U ⊆ w.window a ∧ (∑ p ∈ U, unitaryContactWeight U p) = 1 ∧
        ∀ p, 0 ≤ unitaryContactWeight U p ∧ unitaryContactWeight U p ≤ R) :
    let z := unitaryFinalIndex mesh w r y
    (∑ x ∈ unitaryFinalFibre mesh w r z, unitaryFinalPrimeWeight mesh w E z x *
      (if ∃ a, (x a).val ∣ M then 1 else 0)) ≤
      (Fintype.card τ : ℝ) * ((M.primeFactors.card : ℝ) * R) := by
  let U a := unitaryFinalCell E S mesh (r.base a (y a)) (r.cell a (y a))
  let f (a : τ) (p : ↥(w.window a)) := unitaryContactWeight (U a) p.val
  have hn (a : τ) : ∑ p, f a p = 1 :=
    final_collision_normalized (hcell a).1 (hcell a).2.1
  have hw (x : UnitaryMarkChoice w) : 0 ≤ ∏ a, f a (x a) :=
    Finset.prod_nonneg fun a _ ↦ ((hcell a).2.2 (x a).val).1
  have hsingle (a : τ) :
      (∑ p : ↥(w.window a), f a p * (if p.val ∣ M then 1 else 0)) ≤
        (M.primeFactors.card : ℝ) * R := by
    unfold f
    rw [Finset.sum_coe_sort (w.window a)
      (fun p ↦ unitaryContactWeight (U a) p * (if p ∣ M then 1 else 0))]
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    have hsub : (w.window a).filter (· ∣ M) ⊆ M.primeFactors := by
      intro p hp
      obtain ⟨hp, hd⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(w.eligible a p hp).1, hd, hm.ne'⟩
    exact (Finset.sum_le_sum fun p _ ↦ ((hcell a).2.2 p).2).trans
      (by rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hR)
  change (∑ x ∈ unitaryFinalFibre mesh w r (unitaryFinalIndex mesh w r y),
      (∏ a, f a (x a)) * (if ∃ a, (x a).val ∣ M then 1 else 0)) ≤ _
  calc
    _ ≤ ∑ x : UnitaryMarkChoice w, (∏ a, f a (x a)) *
        (if ∃ a, (x a).val ∣ M then 1 else 0) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
      intro x _ _
      exact mul_nonneg (hw x) (by split <;> norm_num)
    _ ≤ ∑ x : UnitaryMarkChoice w, ∑ a, (∏ b, f b (x b)) *
        (if (x a).val ∣ M then 1 else 0) := by
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (hw x)
      have hp (a : τ) : 0 ≤ (if (x a).val ∣ M then (1 : ℝ) else 0) := by split <;> norm_num
      split
      · rename_i hx
        obtain ⟨a, ha⟩ := hx
        exact (if_pos ha).symm.trans_le (Finset.single_le_sum (fun b _ ↦ hp b)
          (Finset.mem_univ a))
      · exact Finset.sum_nonneg fun a _ ↦ hp a
    _ ≤ _ := by
      rw [Finset.sum_comm]
      have ha (a : τ) : (∑ x : UnitaryMarkChoice w, (∏ b, f b (x b)) *
          (if (x a).val ∣ M then 1 else 0)) ≤ (M.primeFactors.card : ℝ) * R := by
        exact (final_collision_marginal f hn a (fun p ↦ p.val ∣ M)).trans_le (hsingle a)
      exact (Finset.sum_le_sum fun a _ ↦ ha a).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ])

private theorem final_collision_fibre_mass (y : UnitaryMarkChoice w)
    (he : ∀ a (p : ↥(w.window a)),
      p.val ∈ unitaryFinalCell E S mesh (r.base a p) (r.cell a p))
    (hcell : ∀ a, let U := unitaryFinalCell E S mesh (r.base a (y a)) (r.cell a (y a))
      U ⊆ w.window a ∧ (∑ p ∈ U, unitaryContactWeight U p) = 1) :
    let z := unitaryFinalIndex mesh w r y
    (∑ x ∈ unitaryFinalFibre mesh w r z, unitaryFinalPrimeWeight mesh w E z x) = 1 := by
  let U a := unitaryFinalCell E S mesh (r.base a (y a)) (r.cell a (y a))
  let f (a : τ) (p : ↥(w.window a)) := unitaryContactWeight (U a) p.val
  have hn' (a : τ) : ∑ p, f a p = 1 :=
    final_collision_normalized (hcell a).1 (hcell a).2
  change (∑ x ∈ unitaryFinalFibre mesh w r (unitaryFinalIndex mesh w r y),
    ∏ a, f a (x a)) = 1
  calc
    _ = ∑ x : UnitaryMarkChoice w, ∏ a, f a (x a) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
      rw [unitary_mark_final_fibre mesh w r x y he] at hx
      obtain ⟨a, ha⟩ := not_forall.mp hx
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [f, U, unitaryContactWeight, ha])
    _ = 1 := by
      rw [← Fintype.prod_sum f]
      exact Finset.prod_eq_one fun a _ ↦ hn' a

/-- Average the indicator before collision-zero reinsertion, using the
same divided class and mesh scales as the final marked-box law. -/
noncomputable def unitaryFinalCollision (A : UnitaryTuple q) (c : UnitaryLabels q)
    (X : ι → ℝ) (x : UnitaryMarkChoice w) : ℝ :=
  unitaryMarkAverage q I (unitaryDivClass q A c) (unitaryMarkMeshScale w mesh q A X r x)
    (fun J ↦ if ∃ a, (x a).val ∣ unitaryTupleNorm q J then 1 else 0)

/-- The explicit bound for a fixed finite mesh tends to zero. -/
noncomputable def unitaryFinalCollisionBound (k : ℕ) (β c₀ D L : ℝ) : ℝ :=
  (k : ℝ) * (D * L / log 2 * (2 / c₀ * (L ^ β / exp (L ^ β))))

theorem unitary_final_collision_decay (k : ℕ) {β : ℝ} (hβ : 0 < β) (c₀ D : ℝ) :
    Tendsto (unitaryFinalCollisionBound k β c₀ D) atTop (𝓝 0) := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / β + 1) 1 zero_lt_one).comp
    (tendsto_rpow_atTop hβ)).const_mul ((k : ℝ) * (D / log 2 * (2 / c₀)))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  simp only [Function.comp_apply, unitaryFinalCollisionBound]
  rw [neg_one_mul, exp_neg, rpow_add (rpow_pos_of_pos hL _), rpow_one,
    ← rpow_mul hL.le, one_div, mul_inv_cancel₀ hβ.ne', rpow_one]
  ring

private theorem final_collision_average (y : UnitaryMarkChoice w)
    (A : UnitaryTuple q) (c : UnitaryLabels q) (X : ι → ℝ)
    {R D L : ℝ} (hR : 0 ≤ R) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hcell : ∀ a, let U := unitaryFinalCell E S mesh (r.base a (y a)) (r.cell a (y a))
      U ⊆ w.window a ∧ (∑ p ∈ U, unitaryContactWeight U p) = 1 ∧
        ∀ p, 0 ≤ unitaryContactWeight U p ∧ unitaryContactWeight U p ≤ R)
    (hnorm : ∀ J ∈ (unitaryBoxes q I (unitaryDivClass q A c)
        (unitaryMarkMeshScale w mesh q A X r y)).filter (unitaryFree q),
        (unitaryTupleNorm q J : ℝ) ≤ exp (D * L)) :
    let z := unitaryFinalIndex mesh w r y
    (∑ x ∈ unitaryFinalFibre mesh w r z, unitaryFinalPrimeWeight mesh w E z x *
      unitaryFinalCollision mesh w r q I A c X x) ≤
        (Fintype.card τ : ℝ) * (D * L / log 2 * R) := by
  let z := unitaryFinalIndex mesh w r y
  let F := unitaryFinalFibre mesh w r z
  let P := unitaryFinalPrimeWeight mesh w E z
  let Y := unitaryMarkMeshScale w mesh q A X r y
  let B := (unitaryBoxes q I (unitaryDivClass q A c) Y).filter (unitaryFree q)
  let T (x : UnitaryMarkChoice w) (J : UnitaryTuple q) : ℝ :=
    if ∃ a, (x a).val ∣ unitaryTupleNorm q J then 1 else 0
  have hscale (x : UnitaryMarkChoice w) (hx : x ∈ F) :
      unitaryMarkMeshScale w mesh q A X r x = Y := by
    apply unitary_mark_mesh_scale_eq
    intro a
    have ha := congrFun (Finset.mem_filter.mp hx).2 a
    change (r.base a (x a), r.cell a (x a)) = (r.base a (y a), r.cell a (y a)) at ha
    exact Prod.mk.inj ha
  change (∑ x ∈ F, P x * unitaryFinalCollision mesh w r q I A c X x) ≤ _
  calc
    _ = ∑ x ∈ F, P x * ((∑ J ∈ B, T x J) / (B.card : ℝ)) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [unitaryFinalCollision, unitaryMarkAverage, hscale x hx]
      rfl
    _ = (∑ J ∈ B, ∑ x ∈ F, P x * T x J) / (B.card : ℝ) := by
      simp_rw [← mul_div_assoc, Finset.mul_sum]
      rw [← Finset.sum_div, Finset.sum_comm]
    _ ≤ _ := by
      rw [← Finset.expect_eq_sum_div_card]
      by_cases hB : B.Nonempty
      · refine Finset.expect_le hB fun J hJ ↦ ?_
        have hm := unitary_tuple_norm_pos q J
        have ht := unitary_mark_final_collision_fibre mesh w r y hm hR hcell
        have hcard := final_background_card hm (hnorm J hJ)
        exact ht.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hR)
          (Nat.cast_nonneg _))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.expect_empty]
        exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
          (div_nonneg (mul_nonneg hD hL) (log_pos (by norm_num : (1 : ℝ) < 2)).le) hR)

/-- Apply the full-cell estimate to the actual A78 final box. Its outer
law is the product of the original window probabilities. Its inner
background law is the normalized squarefree box at left endpoints,
constant on each fibre. The norm bound is uniform over these boxes. -/
theorem unitary_mark_final_collision {L c₀ D : ℝ}
    (hr : ∀ a p, UnitaryMeshBlock g L ((1 - unitaryScaleBeta N) * log L) (slot a) (r.base a p) ∧
      p.val ∈ unitaryFinalCell E S mesh (r.base a p) (r.cell a p) ∧
      unitaryFinalCell E S mesh (r.base a p) (r.cell a p) ⊆ w.window a ∧
      UnitaryFinalContact g mesh L c₀ (slot a) (r.base a p) (r.cell a p))
    (hn : ∀ a, (w.window a).Nonempty) (hc₀ : 0 < c₀) (hD : 0 ≤ D) (hL : 1 ≤ L)
    (A : UnitaryTuple q) (c : UnitaryLabels q) (X : ι → ℝ)
    (hnorm : ∀ x : UnitaryMarkChoice w, ∀ J ∈ (unitaryBoxes q I (unitaryDivClass q A c)
        (unitaryMarkMeshScale w mesh q A X r x)).filter (unitaryFree q),
        (unitaryTupleNorm q J : ℝ) ≤ exp (D * L)) :
    (∑ x : UnitaryMarkChoice w, unitaryMarkProbability w x *
      unitaryFinalCollision mesh w r q I A c X x) ≤
        unitaryFinalCollisionBound (Fintype.card τ) (unitaryScaleBeta N) c₀ D L := by
  have hpart := unitary_mark_final_partition mesh w r (E := E) (fun a p ↦ (hr a p).2.1)
  have hsum := unitary_mark_probability_sum w hn
  let β := unitaryScaleBeta N
  let R := 2 / c₀ * (L ^ β / exp (L ^ β))
  let b := unitaryFinalCollisionBound (Fintype.card τ) β c₀ D L
  have hβ : 0 < β := (unitary_beta_range N).1
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hR : 0 ≤ R := by
    unfold R
    positivity
  have hcell (y : UnitaryMarkChoice w) (a : τ) :
      let U := unitaryFinalCell E S mesh (r.base a (y a)) (r.cell a (y a))
      U ⊆ w.window a ∧ (∑ p ∈ U, unitaryContactWeight U p) = 1 ∧
        ∀ p, 0 ≤ unitaryContactWeight U p ∧ unitaryContactWeight U p ≤ R := by
    obtain ⟨hq, _, hsub, _, hu, hcap, _⟩ := hr a (y a)
    have hq' : exp (L ^ β) ≤ r.base a (y a) :=
      unitary_mesh_lower hL' (mul_nonneg (sub_nonneg.mpr (unitary_beta_range N).2.le)
        (log_nonneg hL)) le_rfl hq
    have he : exp 1 ≤ exp (L ^ β) := exp_le_exp.mpr (one_le_rpow hL hβ.le)
    have hlog : log (r.base a (y a)) / r.base a (y a) ≤ L ^ β / exp (L ^ β) := by
      simpa only [log_exp] using log_div_self_antitoneOn he (he.trans hq') hq'
    exact ⟨hsub, hu.2.2.2.2.1, fun p ↦ ⟨(hu.2.2.2.2.2 p).1,
      (hcap p).trans (mul_le_mul_of_nonneg_left hlog (by positivity))⟩⟩
  have hmass := hpart (fun _ ↦ 1)
  simp only [mul_one, hsum] at hmass
  change (∑ x : UnitaryMarkChoice w, unitaryMarkProbability w x *
    unitaryFinalCollision mesh w r q I A c X x) ≤ b
  rw [hpart, ← mul_one b, hmass, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz ↦ ?_
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz
  rw [final_collision_fibre_mass mesh w r (E := E) y (fun a p ↦ (hr a p).2.1)
    (fun a ↦ ⟨(hcell y a).1, (hcell y a).2.1⟩), mul_one, mul_comm b]
  apply mul_le_mul_of_nonneg_left
    (final_collision_average mesh w r q I y A c X hR hD hL'.le (hcell y) (hnorm y))
  refine Finset.prod_nonneg fun a _ ↦ div_nonneg ?_ (unitary_mark_m_pos w a (hn a)).le
  exact Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _)

end Manin
