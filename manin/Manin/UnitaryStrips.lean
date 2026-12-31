import Manin.UnitaryStrip
import Manin.UnitaryScalar

namespace Manin
open Filter Topology IsDedekindDomain NumberField
open scoped Classical nonZeroDivisors

variable {ι : Type} [Fintype ι] {K : ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
variable (q : ∀ i, (Ideal (𝓞 (K i)))⁰) (I : ι → Set ℝ)

open scoped symmDiff
variable {a b : ι → ℝ} {S : Finset ℕ}
variable (h : ∀ i, 2 ≤ Module.finrank ℚ (K i) → NarrowGRS (q i))
    (hp : ∀ i, 2 ≤ Module.finrank ℚ (K i) → 0 < fullZetaResidue (K i))
    (hi : ∀ i, UnitaryInterval (I i) (a i) (b i))
    (hs : ∀ i, UnitaryRaySupport (q i) S)

theorem unitary_strip_product {Ω : ι → Type} [∀ i, DecidableEq (Ω i)] (A B : ∀ i, Finset (Ω i))
    (e : (∀ i, Ω i) → Prop) (R : ι → ℝ)
    {d : ℝ}
    (hu : ∀ i, ((A i ∪ B i).card : ℝ) ≤ R i)
    (hsd : ∀ i, ((A i ∆ B i).card : ℝ) ≤ d * R i) :
    ((((Fintype.piFinset A).filter e ∆ (Fintype.piFinset B).filter e).card) : ℝ) ≤
      (Fintype.card ι : ℝ) * (d * ∏ i, R i) := by
  let W := fun i => Fintype.piFinset fun j => if j = i then A j ∆ B j else A j ∪ B j
  have hsub : (Fintype.piFinset A).filter e ∆ (Fintype.piFinset B).filter e ⊆
      Finset.univ.biUnion W := by
    intro x hx
    simp only [Finset.mem_symmDiff,Finset.mem_filter,Fintype.mem_piFinset] at hx
    have hw : (∀ j, x j ∈ A j ∪ B j) ∧ ∃ i, x i ∈ A i ∆ B i := by
      rcases hx with ⟨⟨ha,he⟩,hb⟩ | ⟨⟨hb,he⟩,ha⟩
      · have hn : ¬∀ j, x j ∈ B j := fun h' => hb ⟨h',he⟩
        obtain ⟨i,hi'⟩ := not_forall.mp hn
        exact ⟨fun j => Finset.mem_union_left _ (ha j),i,Finset.mem_symmDiff.mpr (.inl ⟨ha i,hi'⟩)⟩
      · have hn : ¬∀ j, x j ∈ A j := fun h' => ha ⟨h',he⟩
        obtain ⟨i,hi'⟩ := not_forall.mp hn
        exact ⟨fun j => Finset.mem_union_right _ (hb j),i,Finset.mem_symmDiff.mpr (.inr ⟨hb i,hi'⟩)⟩
    obtain ⟨hall,i,hi'⟩ := hw
    refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Fintype.mem_piFinset.mpr fun j => ?_⟩
    split
    · subst j; exact hi'
    · exact hall j
  apply (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)).trans
  rw [Nat.cast_sum,← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  dsimp only [W]
  rw [Fintype.card_piFinset,Nat.cast_prod]
  have he : d = ∏ j : ι, if j = i then d else 1 := by simp
  conv_rhs => lhs; rw [he]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun j _ => ?_
  by_cases hj : j = i
  · simpa only [if_pos hj] using hsd j
  · simpa only [if_neg hj,one_mul] using hu j

set_option maxHeartbeats 600000 in
include h hp hi hs in
theorem unitary_strip_relative :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, ∀ (c : UnitaryLabels q)
      (δ : ℝ) (Y : ι → ℝ), 0 ≤ δ → δ ≤ 1 → X ≤ Y → (∀ i, Y i ≤ (1+δ)*X i) →
      ((((unitaryBoxes q I c X).filter (unitaryFree q) ∆
        (unitaryBoxes q I c Y).filter (unitaryFree q)).card) : ℝ) /
        unitaryPopulation q I (unitaryFree q) c X ≤ C * δ + ε := by
  choose B hb he using fun i => unitary_ray_linear (h i)
  let R := fun i => 1 + 6 * B i + 4 * |unitaryRayDensity (q i)|
  have hr (i) : 0 < R i := by dsimp [R]; have := hb i; positivity
  let A := unitaryScalar q a b S / 2
  have ha : 0 < A := half_pos (unitary_scalar_pos q I hp hi S)
  let M := (Fintype.card ι : ℝ) * ∏ i, R i
  have hm : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => (hr i).le)
  let C := (M+1)/A
  have hc : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hc,fun ε hε => ?_⟩
  let η := ε / C
  have hη : 0 < η := div_pos hε hc
  have ht (i : ι) : Tendsto (fun X : ι → ℝ => X i) atTop atTop :=
    tendsto_atTop.2 fun y => (eventually_ge_atTop (fun _ : ι => y)).mono fun _ hy => hy i
  have hall := Filter.eventually_all.mpr fun i => (ht i).eventually (unitary_strip (h i) hη)
  filter_upwards [hall, unitary_scalar_lower q I h hp hi hs,
    eventually_ge_atTop (fun _ : ι => (1:ℝ))] with X hx hl hX
  intro c δ Y hd hd' hxy hy
  have hx' (i) := zero_lt_one.trans_le (hX i)
  have hv := unitary_volume_pos (X := X) hx'
  have hu (i) : ((unitaryRayBox (q i) (c i) (I i) (X i) ∪
      unitaryRayBox (q i) (c i) (I i) (Y i)).card : ℝ) ≤ R i * X i := by
    have bd (t : ℝ) (ht : 0 < t) :
        ((unitaryRayBox (q i) (c i) (I i) t).card : ℝ) ≤ B i * (2*t) :=
      (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans (he i _ (by positivity))
    apply (Nat.cast_le.mpr (Finset.card_union_le _ _)).trans
    rw [Nat.cast_add]
    apply (add_le_add (bd _ (hx' i)) (bd _ ((hx' i).trans_le (hxy i)))).trans
    have h2 := (hy i).trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hd') (hx' i).le)
    dsimp only [R]
    nlinarith [mul_le_mul_of_nonneg_left h2 (hb i).le, hx' i,
      mul_nonneg (abs_nonneg (unitaryRayDensity (q i))) (hx' i).le]
  rw [div_le_iff₀ ((mul_pos ha hv).trans (hl c))]
  refine (unitary_strip_product (fun i => unitaryRayBox (q i) (c i) (I i) (X i))
    (fun i => unitaryRayBox (q i) (c i) (I i) (Y i)) (unitaryFree q) (fun i => R i * X i)
    (d := δ+η) hu ?_).trans ?_
  · intro i
    apply (hx i (c i) (I i) (a i) (b i) δ (Y i) (hi i) hd hd' (hxy i) (hy i)).trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hx' i).le
    dsimp only [R]
    nlinarith [mul_nonneg hd (hb i).le,mul_nonneg hη.le (hb i).le,
      mul_nonneg hη.le (abs_nonneg (unitaryRayDensity (q i)))]
  · apply le_trans _ (mul_le_mul_of_nonneg_left (hl c).le (by positivity))
    rw [Finset.prod_mul_distrib]
    have hc' : C*A = M+1 := div_mul_cancel₀ _ ha.ne'
    have he' : C*η = ε := mul_div_cancel₀ _ hc.ne'
    change _ ≤ (C*δ+ε)*(A*unitaryVolume X)
    rw [← he',← mul_add, mul_mul_mul_comm, hc']
    unfold M unitaryVolume
    dsimp only [unitaryVolume] at hv
    nlinarith only [mul_nonneg (add_nonneg hd hη.le) hv.le]

end Manin
