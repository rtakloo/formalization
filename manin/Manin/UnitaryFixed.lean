import Manin.UnitaryGrid
import Manin.UnitaryScalePower

namespace Manin
open Real Filter Topology Asymptotics
open scoped Classical

variable {ι : Type} [Fintype ι] {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
    {F : Finset ℕ} {N : ℕ} {block : ι → ℕ}

structure UnitaryFixed (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (F : Finset ℕ) (N : ℕ) (block : ι → ℕ) where
  a : ι → ℝ
  b : ι → ℝ
  bounds : ∀ i, 1 - (unitaryBlockStart N (block i) + unitaryBlockWidth N) ≤ a i ∧
    a i < b i ∧ b i ≤ 1 - unitaryBlockStart N (block i)
  lower : ∀ i, 9/10 ≤ a i
  control : UnitarySlotControl E F a b (1+unitaryScaleBeta N/2)
  separate : ∀ L s : ℝ, 0 < L → 0 < s → ∀ (i j : ι) (k m : ℕ), (i,k) ≠ (j,m) →
    Disjoint (unitarySlot (unitarySplit E \ (F : Set ℕ)) L (a i) (b i)
      (s*(1+unitaryScaleBeta N/2)^k))
      (unitarySlot (unitarySplit E \ (F : Set ℕ)) L (a j) (b j)
      (s*(1+unitaryScaleBeta N/2)^m))

noncomputable def unitaryFixedSlot (w : UnitaryFixed E F N block) (L t : ℝ) (i : ι) :=
  unitarySlot (unitarySplit E \ (F : Set ℕ)) L (w.a i) (w.b i) t


theorem unitary_beta_range (N : ℕ) : 0 < unitaryScaleBeta N ∧ unitaryScaleBeta N < 1 := by
  rw [unitary_scale_beta]
  have hg := unitary_gamma_pos N
  have h := (unitary_block_bounds (N := N) (j := 0) (by omega)).2.2
  rw [(unitary_last_block N).2] at h
  constructor <;> linarith

/-- Index the slots by the finite family of factor, block and position triples.
The same position may occur in separate factors. Position numbers increase
in the u coordinate, and hence decrease in the a = 1-u coordinate. -/
theorem unitary_fixed_choice (ht : UnitaryChebotarev)
    (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (F : Finset ℕ)
    (N : ℕ) (block : ι → ℕ) (hb : ∀ i, block i ≤ N)
    {d : ℕ} (pos : ι → Fin d) :
    ∃ w : UnitaryFixed E F N block,
      ∀ i j, block i = block j → pos i < pos j → w.b j < w.a i := by
  choose l r hl hg _ using fun j => unitary_block_slots N j d
  let x := fun i => 1 - r (block i) (pos i)
  let y := fun i => 1 - l (block i) (pos i)
  have hx (i) : 9/10 ≤ x i := by
    dsimp [x]
    linarith only [(hl (block i) (pos i)).2.2,(unitary_block_bounds (hb i)).2.2]
  have hxy (i) : x i < y i := sub_lt_sub_left (hl _ _).2.1 _
  have hy (i) : y i ≤ 1 := sub_le_self _ ((unitary_block_bounds (hb i)).1.trans
    (hl (block i) (pos i)).1).le
  obtain ⟨a,b,ha,hc,hd⟩ := unitary_disjoint_control ht E F x y hx hxy hy
    (show 1 < 1+unitaryScaleBeta N/2 from lt_add_of_pos_right _ (half_pos (unitary_beta_range N).1))
  refine ⟨⟨a,b,?_,fun i => (hx i).trans (ha i).1.le,hc,hd⟩,?_⟩
  · intro i
    exact ⟨(sub_le_sub_left (hl _ _).2.2.le _).trans (ha i).1.le,(ha i).2.1,
      (ha i).2.2.le.trans (sub_le_sub_left (hl _ _).1.le _)⟩
  · intro i j hij hp
    change b j < a i
    refine (ha j).2.2.trans (lt_trans ?_ (ha i).1)
    dsimp only [x,y]
    rw [hij]
    exact sub_lt_sub_left (hg _ _ _ hp) _

def UnitaryFixedEstimates (w : UnitaryFixed E F N block) (u : ℝ → ℝ) (h : ℕ) : Prop :=
    let β := unitaryScaleBeta N
    let r := 1+β/2
    ∃ (m : ℝ → ℕ) (s : ℝ → ℝ), Tendsto s atTop atTop ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop,
        let W := fun k i => unitaryFixedSlot w L (s L*r^k) i
        (u L/r < s L ∧ s L ≤ u L ∧ s L*r^(m L) = (1-β)*log L ∧
          (m L : ℝ) ≤ log (log L) / log r) ∧
        (∀ (i j : ι) (k t : ℕ), (i,k) ≠ (j,t) → Disjoint (W k i) (W t j)) ∧
        (∀ k < m L, ∀ i, unitaryLeast (W k i) ∈ W k i ∧ L ^ β ≤ log (unitaryLeast (W k i))) ∧
        (∑ k ∈ Finset.range (m L), ∑ i, (unitaryMass (W k i))⁻¹) < ε ∧
        (∑ k ∈ Finset.range (m L), ∑ i, (unitaryLeast (W k i) : ℝ)⁻¹) < ε ∧
        ∀ (k : ℕ) (p : ℕ → ι → ℕ), (∀ j < m L, ∀ i, p j i ∈ W j i) →
          (∑ j ∈ Finset.Ico (k+h) (m L), ∑ i, log (p j i : ℝ)) <
            ε * (L * exp (-(s L*r^(k+1))))

theorem unitary_fixed_grid (w : UnitaryFixed E F N block)
    {u : ℝ → ℝ} (ht : Tendsto u atTop atTop) (ho : u =o[atTop] log)
    {h : ℕ} (hh : 1+unitaryScaleBeta N/2 < 0.9*(1+unitaryScaleBeta N/2)^h) :
    UnitaryFixedEstimates w u h := by
  unfold UnitaryFixedEstimates
  intro β r
  obtain ⟨hb,hu⟩ := unitary_beta_range N
  obtain ⟨m,s,hs,he⟩ := unitary_grid hb hu ht ho
  refine ⟨m,s,hs,fun ε hε => ?_⟩
  have hw := unitary_grid_slots hb w.control w.lower hh hs m
    (he.mono fun _ he' => he'.2.2.1) hε
  filter_upwards [he,hw,eventually_gt_atTop (0:ℝ),hs.eventually (eventually_gt_atTop 0)]
    with L hl hw' hL hS
  refine ⟨hl,w.separate L (s L) hL hS,?_,hw'.2⟩
  intro k hk i
  obtain ⟨hn,hm⟩ := hw'.1 k hk i
  refine ⟨?_,hm⟩
  unfold unitaryLeast
  split
  · exact Finset.min'_mem _ _
  · rename_i hno; exact (hno hn).elim


/-- Use one label for each factor and last contact, and for each
factor, ordinary block and position. The position bound is fixed
before L varies. -/
theorem unitary_marked_rounds (ht : UnitaryChebotarev)
    (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (F : Finset ℕ)
    (N : ℕ) (block : ι → ℕ) (hb : ∀ i, block i ≤ N)
    {d : ℕ} (pos : ι → Fin d) :
    ∃ w : UnitaryFixed E F N block,
      (∀ i j, block i = block j → pos i < pos j → w.b j < w.a i) ∧
      ∀ u : ℝ → ℝ, Tendsto u atTop atTop → u =o[atTop] log →
        ∀ h : ℕ, 1+unitaryScaleBeta N/2 < 0.9*(1+unitaryScaleBeta N/2)^h →
          UnitaryFixedEstimates w u h := by
  obtain ⟨w,hw⟩ := unitary_fixed_choice ht E F N block hb pos
  exact ⟨w,hw,fun _ hu ho _ hh => unitary_fixed_grid w hu ho hh⟩

end Manin
