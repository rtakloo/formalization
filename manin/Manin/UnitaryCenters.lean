import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Instances.Real.Lemmas

/-! §33. Simultaneously shrink a finite family of open windows in the
coordinate a = 1 - u. Their closed translates under every geometric
round are disjoint, including translates of a window against itself. -/

namespace Manin

open Set Filter Topology

variable {ι : Type} [Fintype ι]

private theorem distinct_points (L H : ι → ℝ) (h : ∀ i, L i < H i) :
    ∃ a : ι → ℝ, Function.Injective a ∧ ∀ i, a i ∈ Ioo (L i) (H i) := by
  classical
  have aux (s : Finset ι) : ∃ a : ι → ℝ, InjOn a (s : Set ι) ∧ ∀ i ∈ s, a i ∈ Ioo (L i) (H i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨L, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨a, ha, hmem⟩ := ih
      obtain ⟨x, hx, hxa⟩ := (Ioo_infinite (h i)).exists_not_mem_finite (finite_range a)
      let b : ι → ℝ := Function.update a i x
      have he (j : ι) (hj : j ∈ s) : b j = a j :=
        Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) _ _
      have hb : b i = x := Function.update_self _ _ _
      refine ⟨b, ?_, ?_⟩
      · rw [Finset.coe_insert, injOn_insert (show i ∉ (s : Set ι) from hi)]
        refine ⟨fun j hj k hk hjk => ha hj hk ?_, ?_⟩
        · rwa [he j hj, he k hk] at hjk
        · rintro ⟨j, hj, hjx⟩
          rw [he j hj, hb] at hjx
          exact hxa ⟨j, hjx⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rwa [hb]
        · rw [he j hj]
          exact hmem j hj
  obtain ⟨a, ha, hm⟩ := aux Finset.univ
  exact ⟨a, fun i j => ha (Finset.mem_univ i) (Finset.mem_univ j),
    fun i => hm i (Finset.mem_univ i)⟩

private theorem phases (L H : ι → ℝ) (h : ∀ i, L i < H i) :
    ∃ a b : ι → ℝ, (∀ i, L i < a i ∧ a i < b i ∧ b i < H i) ∧
      ∀ i j, i ≠ j → b i < a j ∨ b j < a i := by
  obtain ⟨a, ha, hm⟩ := distinct_points L H h
  have aux (i : ι) : ∃ y ∈ Ioo (a i) (H i), ∀ j, a i < a j → y < a j := by
    have ht : ∀ᶠ y in 𝓝[>] (a i), ∀ j, a i < a j → y < a j := by
      refine eventually_all.mpr fun j => ?_
      by_cases hij : a i < a j
      · filter_upwards [Ioo_mem_nhdsGT hij] with y hy using fun _ => hy.2
      · exact Eventually.of_forall fun _ e => (hij e).elim
    exact ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (hm i).2)).and ht).exists
  choose b hb hgap using aux
  refine ⟨a, b, fun i => ⟨(hm i).1, (hb i).1, (hb i).2⟩, ?_⟩
  intro i j hij
  exact (lt_or_gt_of_ne (ha.ne hij)).imp (hgap i j) (hgap j i)

private theorem period_gap {r a b : ℝ} (hr : 1 < r) (hb : b < r) (ha : 1 < a)
    {n m : ℤ} (h : n < m) : b * r ^ n < a * r ^ m := by
  have hp : 0 < r := zero_lt_one.trans hr
  calc
    _ < r * r ^ n := mul_lt_mul_of_pos_right hb (zpow_pos hp _)
    _ = r ^ (n + 1) := by rw [zpow_add₀ hp.ne', zpow_one, mul_comm]
    _ ≤ r ^ m := zpow_le_zpow_right₀ hr.le (by omega)
    _ < _ := lt_mul_of_one_lt_left (zpow_pos hp _) ha

theorem unitary_centers {r : ℝ} (hr : 1 < r) (l h : ι → ℝ)
    (hl : ∀ i, 0 < l i) (hh : ∀ i, l i < h i) :
    ∃ a b : ι → ℝ, (∀ i, l i < a i ∧ a i < b i ∧ b i < h i) ∧
      ∀ (i j : ι) (k m : ℕ), (i,k) ≠ (j,m) →
        Disjoint (Icc (a i * r ^ k) (b i * r ^ k)) (Icc (a j * r ^ m) (b j * r ^ m)) := by
  choose n hn using fun i => exists_mem_Ico_zpow (hl i) hr
  have hr' := zero_lt_one.trans hr
  have hp (i : ι) := zpow_pos hr' (n i)
  let L := fun i => l i / r ^ n i
  let H := fun i => min r (h i / r ^ n i)
  have h₁ (i) : 1 ≤ L i := (one_le_div (hp i)).mpr (hn i).1
  have h₂ (i) : L i < H i := by
    refine lt_min ((div_lt_iff₀ (hp i)).mpr ?_) ((div_lt_div_iff_of_pos_right (hp i)).mpr (hh i))
    have hi := (hn i).2
    rw [zpow_add₀ hr'.ne', zpow_one, mul_comm] at hi
    exact hi
  obtain ⟨a, b, hab, hg⟩ := phases L H h₂
  have ha (i) := (h₁ i).trans_lt (hab i).1
  have hb (i) : b i < r := (hab i).2.2.trans_le (min_le_left _ _)
  refine ⟨fun i => a i * r ^ n i, fun i => b i * r ^ n i, ?_, ?_⟩
  · intro i
    exact ⟨(div_lt_iff₀ (hp i)).mp (hab i).1, mul_lt_mul_of_pos_right (hab i).2.1 (hp i),
      (lt_div_iff₀ (hp i)).mp ((hab i).2.2.trans_le (min_le_right _ _))⟩
  intro i j k m hne
  have he (x : ℝ) (v : ℤ) (t : ℕ) : x * r ^ v * r ^ t = x * r ^ (v + t) := by
    rw [zpow_add₀ hr'.ne', zpow_natCast, mul_assoc]
  simp only [he]
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_trichotomy (n i + k) (n j + m) with hlt | heq | hgt
  · exact not_le_of_gt (period_gap hr (hb i) (ha j) hlt) (hy.1.trans hx.2)
  · have hij : i ≠ j := by
      intro e
      subst j
      exact hne (Prod.ext rfl (show k = m by omega))
    rw [heq] at hx
    rcases hg i j hij with hgap | hgap
    · exact not_le_of_gt (mul_lt_mul_of_pos_right hgap (zpow_pos hr' _)) (hy.1.trans hx.2)
    · exact not_le_of_gt (mul_lt_mul_of_pos_right hgap (zpow_pos hr' _)) (hx.1.trans hy.2)
  · exact not_le_of_gt (period_gap hr (hb j) (ha i) hgt) (hx.1.trans hy.2)

end Manin
