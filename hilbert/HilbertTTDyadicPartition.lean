import HilbertTTBoxShapes

/-! §27, lines 6196–6215. Half-open signed dyadic rectangles,
grouped by the integer part of the logarithm of the stretch.
The summand may retain arbitrary support restrictions. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation Boxes Real
open scoped Classical nonZeroDivisors
set_option maxHeartbeats 1800000

theorem tt_series_partition {α ι E : Type} [NormedAddCommGroup E] [CompleteSpace E]
    (f : α → E) (hf : Summable f) (k : α → ℕ × ι)
    (s : ℕ → Finset ι) (p : ℕ → ι → Finset α)
    (hs : ∀ x, f x ≠ 0 → (k x).2 ∈ s (k x).1)
    (hp : ∀ n i x, f x ≠ 0 → (x ∈ p n i ↔ k x = (n,i))) :
    HasSum (fun n => ∑ i ∈ s n, ∑ x ∈ p n i, f x) (∑' x, f x) := by
  apply (hf.hasSum.tsum_fiberwise k).prod_fiberwise
  intro n
  have he (i : ι) : (∑' x : k ⁻¹' {(n,i)}, f x) = ∑ x ∈ p n i, f x := by
    rw [_root_.tsum_subtype]
    rw [tsum_eq_sum (s:=p n i)]
    · apply sum_congr rfl
      intro x hx
      by_cases h : f x = 0
      · simp [Set.indicator,h]
      · simp [Set.indicator,(hp n i x h).mp hx]
    · intro x hx
      by_cases h : f x = 0
      · simp [Set.indicator,h]
      · exact Set.indicator_of_not_mem (mt (hp n i x h).mpr hx : x ∉ k ⁻¹' {(n,i)}) f
  simp_rw [he]
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  apply sum_eq_zero
  intro x hx
  refine Classical.byContradiction fun h => ?_
  have h' := hs x h
  rw [(hp n i x h).mp hx] at h'
  exact hi h'

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "a₀" => arch IsTotallyReal.isReal
local notation "S" => ttShape V
local notation "d" => Fintype.card (InfinitePlace F)

def ttSignedIndex (x : F) : S :=
  (fun v => ⌊logb 2 |a₀ x v|⌋,fun v => decide (0 < a₀ x v))

def ttShapeStretch (T : ℝ) (i : S × S) : ℝ :=
  ttBoxStretch T (fun v => side (i.1.1 v)) (fun v => side (i.2.1 v))

def ttPartitionKey (T : ℝ) (p : F × F) : ℕ × (S × S) :=
  let i := (ttSignedIndex p.1,ttSignedIndex p.2)
  (⌊logb 2 (ttShapeStretch T i)⌋₊,i)

theorem tt_signed_index_iff (x : F) (hx : x ≠ 0) (i : S) :
    ttSignedIndex x = i ↔ ∀ v,
      (side (i.1 v) ≤ |a₀ x v| ∧ |a₀ x v| < 2*side (i.1 v)) ∧
      decide (0 < a₀ x v) = i.2 v := by
  have h2 : (1:ℝ) < 2 := by norm_num
  have h (v : V) : 0 < |a₀ x v| := abs_pos.mpr ((map_ne_zero (InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal v))).mpr hx)
  rw [Prod.ext_iff,funext_iff,funext_iff,← forall_and]
  apply forall_congr'
  intro v
  dsimp only [ttSignedIndex]
  rw [Int.floor_eq_iff,le_logb_iff_rpow_le h2 (h v),logb_lt_iff_lt_rpow h2 (h v),
    rpow_add (by norm_num : (0:ℝ)<2),rpow_one,mul_comm _ (2:ℝ)]
  rfl

theorem tt_partition_key_iff (T : ℝ) (p : F × F) (n : ℕ) (i : S × S) :
    ttPartitionKey T p = (n,i) ↔
      (ttSignedIndex p.1,ttSignedIndex p.2) = i ∧
      2^n ≤ ttShapeStretch T i ∧ ttShapeStretch T i < 2*2^n := by
  have h2 : (1:ℝ) < 2 := by norm_num
  have h : 1 ≤ ttShapeStretch T i := by
    unfold ttShapeStretch ttBoxStretch
    simpa using prod_le_prod (s:=univ) (f:=fun _ : V => (1:ℝ)) (g:=fun v => max 1 (max (side (i.1.1 v)) (side (i.2.1 v)) / T^(1/(d:ℝ)))) (fun _ _ => zero_le_one) (fun _ _ => le_max_left _ _)
  have hp := zero_lt_one.trans_le h
  dsimp only [ttPartitionKey]
  rw [Prod.mk.injEq,and_comm]
  apply and_congr_right
  intro he
  rw [he,Nat.floor_eq_iff (logb_nonneg h2 h),le_logb_iff_rpow_le h2 hp,
    logb_lt_iff_lt_rpow h2 hp,rpow_add (by norm_num : (0:ℝ)<2),rpow_one,
    rpow_natCast,mul_comm _ (2:ℝ)]

theorem tt_dyadic_partition (I : FractionalIdeal (𝓞 F)⁰ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∀ P : F × F → Prop,
    (∀ x, P x → x.1 ∈ groupOf I ∧ x.2 ∈ groupOf I ∧ x.1 ≠ 0 ∧ x.2 ≠ 0) →
    ∃ (s : ℕ → Finset (S × S)) (p : ℕ → S × S → Finset (F × F)),
      (∀ n, ((s n).card:ℝ) ≤ (2*(2*(C+((d:ℝ)+1)*logb 2 (2*T*2^n))+1))^(2*d)) ∧
      (∀ n i x, x ∈ p n i ↔ P x ∧ ttPartitionKey T x = (n,i)) ∧
      (∀ x, P x → (ttPartitionKey T x).2 ∈ s (ttPartitionKey T x).1) ∧
      ∀ {E : Type} [NormedAddCommGroup E] [CompleteSpace E] (f : F × F → E),
        Summable f → (∀ x, f x ≠ 0 → P x) →
        HasSum (fun n => ∑ i ∈ s n, ∑ x ∈ p n i, f x) (∑' x, f x) := by
  obtain ⟨C,hc,h⟩ := tt_box_shapes I
  refine ⟨C,hc,?_⟩
  intro T ht P hP
  choose s hs hh using fun n : ℕ => h T (2^n) ht (one_le_pow₀ (by norm_num))
  obtain ⟨_,_,hl⟩ := tt_lattice_symmetric I
  choose b hb _ using fun i : S => hl (fun v => 2*side (i.1 v))
    (fun v => mul_nonneg (by norm_num) (side_pos _).le)
  let p := fun (n : ℕ) (i : S × S) =>
    ((b i.1) ×ˢ (b i.2)).filter fun x => P x ∧ ttPartitionKey T x = (n,i)
  have hu (x : F) (hx : x ≠ 0) (v : V) :
      |a₀ x v| < 2*side ((ttSignedIndex x).1 v) :=
    (((tt_signed_index_iff x hx _).mp rfl v).1).2
  have hp (n : ℕ) (i : S × S) (x : F × F) :
      x ∈ p n i ↔ P x ∧ ttPartitionKey T x = (n,i) := by
    rw [show p n i = _ from rfl,mem_filter]
    refine and_iff_right_of_imp ?_
    rintro ⟨hx,he⟩
    obtain ⟨hz,hy,hz0,hy0⟩ := hP x hx
    obtain ⟨rfl,_⟩ := (tt_partition_key_iff T x n i).mp he
    exact mem_product.mpr ⟨(hb _ _).mpr ⟨hz,fun v => (hu _ hz0 v).le⟩,
      (hb _ _).mpr ⟨hy,fun v => (hu _ hy0 v).le⟩⟩
  have hm (x : F × F) (hx : P x) :
      (ttPartitionKey T x).2 ∈ s (ttPartitionKey T x).1 := by
    obtain ⟨hz,hy,hz0,hy0⟩ := hP x hx
    have he := (tt_partition_key_iff T x (ttPartitionKey T x).1
      (ttPartitionKey T x).2).mp rfl
    exact hh _ _ _ x.1 x.2 hz hy hz0 hy0 (hu _ hz0) (hu _ hy0) he.2.2.le
  refine ⟨s,p,hs,hp,hm,?_⟩
  intro E _ _ f hf hfp
  exact tt_series_partition f hf (ttPartitionKey T) s p
    (fun x hx => hm x (hfp x hx)) (fun n i x hx => by simp only [hp,hfp x hx,true_and])

theorem tt_inactive_signs (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) (v : V)
    (h : 0 < a₀ (x+y) v)
    (hi : ¬ ((ttSignedIndex x).2 v = true ∧ (ttSignedIndex y).2 v = true)) :
    (0 < a₀ x v ∧ a₀ y v < 0) ∨ (a₀ x v < 0 ∧ 0 < a₀ y v) := by
  have hn (z : F) (hz : z ≠ 0) : a₀ z v ≠ 0 :=
    (map_ne_zero (InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal v))).mpr hz
  have he : a₀ (x+y) v = a₀ x v + a₀ y v := by simp [arch]
  rw [he] at h
  simp only [ttSignedIndex,decide_eq_true_eq] at hi
  rcases lt_or_gt_of_ne (hn x hx) with h1|h1
  · exact Or.inr ⟨h1,by linarith⟩
  · exact Or.inl ⟨h1,lt_of_le_of_ne (le_of_not_gt fun h2 => hi ⟨h1,h2⟩) (hn y hy)⟩

end QuadraticTwists.Hilbert.Hecke
