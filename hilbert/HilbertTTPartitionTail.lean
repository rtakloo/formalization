import HilbertTTDyadicPartition
import HilbertTTDyadicTail

/-! §27, lines 6196–6206. Bound arbitrary finite subsums before
regrouping. The dyadic tail bound applies on the original pair space. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Oscillation Boxes Real
open scoped Classical nonZeroDivisors
set_option maxHeartbeats 1800000

theorem tt_summable_of_cover {α ι : Type}
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) (k : α → ℕ × ι)
    (s : ℕ → Finset ι) (p : ℕ → ι → Finset α)
    (h : ∀ x, f x ≠ 0 → (k x).2 ∈ s (k x).1 ∧ x ∈ p (k x).1 (k x).2)
    (hw : Summable (fun n => ∑ i ∈ s n, ∑ x ∈ p n i, f x)) :
    Summable f := by
  refine summable_of_sum_le hf (c:=∑' n, ∑ i ∈ s n, ∑ x ∈ p n i, f x) ?_
  intro u
  let v := u.filter (fun x => f x ≠ 0)
  let a := fun x => (k x).1
  let b := fun x => (k x).2
  have hu : ∑ x ∈ v, f x = ∑ x ∈ u, f x :=
    sum_subset (filter_subset _ _) (by
      intro x hx hnot
      exact Classical.byContradiction fun hn => hnot (mem_filter.mpr ⟨hx,hn⟩))
  rw [← hu,← sum_fiberwise_of_maps_to (g:=a) (t:=v.image a)
    (fun x hx => mem_image_of_mem _ hx)]
  refine le_trans ?_ (hw.sum_le_tsum (v.image a)
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hf _))
  apply sum_le_sum
  intro n _
  have hm (x) (hx : x ∈ v.filter (fun x => a x = n)) :
      b x ∈ s n ∧ x ∈ p n (b x) := by
    obtain ⟨hv,rfl⟩ := mem_filter.mp hx
    exact h x (mem_filter.mp hv).2
  rw [← sum_fiberwise_of_maps_to (g:=b) (t:=s n) (fun x hx => (hm x hx).1)]
  apply sum_le_sum
  intro i _
  apply sum_le_sum_of_subset_of_nonneg _ (fun x _ _ => hf x)
  intro x hx
  obtain ⟨hv,rfl⟩ := mem_filter.mp hx
  exact (hm x hv).2

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "V" => InfinitePlace F
local notation "S" => ttShape V
local notation "d" => Fintype.card (InfinitePlace F)

theorem tt_partition_tail (I : FractionalIdeal (𝓞 F)⁰ F) (B : ℝ) (hb : 0 < B) :
    ∃ M : ℝ, 0 < M ∧ ∀ K T : ℝ, 1 ≤ K → 1 ≤ T → T ≤ K^(2/3:ℝ) →
    ∀ P : F × F → Prop, (∀ x, P x →
      x.1 ∈ groupOf I ∧ x.2 ∈ groupOf I ∧ x.1 ≠ 0 ∧ x.2 ≠ 0) →
    ∃ (s : ℕ → Finset (S × S)) (p : ℕ → S × S → Finset (F × F)),
      (∀ n i x, x ∈ p n i ↔ P x ∧ ttPartitionKey T x = (n,i)) ∧
      (∀ x, P x → (ttPartitionKey T x).2 ∈ s (ttPartitionKey T x).1) ∧
      ∀ f : F × F → ℂ, (∀ x, f x ≠ 0 → P x) →
      (∀ n, ∀ i ∈ s n, (∑ x ∈ p n i, ‖f x‖)^4*K^2*((2:ℝ)^n)^2 ≤
        B^4*T^6*(T*2^n)^(1/8:ℝ)) →
      Summable (fun x => ‖f x‖) ∧ Summable f ∧
      HasSum (fun n => ∑ i ∈ s n, ∑ x ∈ p n i, f x) (∑' x, f x) ∧
      (∑' x, ‖f x‖) ≤ M*K ∧
      (∑' x, if K^6 < 2^(ttPartitionKey T x).1 then ‖f x‖ else 0) ≤ M/K := by
  obtain ⟨C,hc,hpart⟩ := tt_dyadic_partition I
  obtain ⟨M,hm,htail⟩ := tt_dyadic_tail (ι:=S × S) (κ:=F × F) d C B hc hb
  refine ⟨M,hm,?_⟩
  intro K T hk ht htk P hP
  obtain ⟨s,p,hs,hp,hk',hreg⟩ := hpart T ht P hP
  refine ⟨s,p,hp,hk',?_⟩
  intro f hf hcost
  obtain ⟨hw,hfull,hdiscard⟩ := htail K T s p (fun _ _ => f) hk ht htk hs hcost
  have hn (x) (hx : ‖f x‖ ≠ 0) : P x := hf x (fun he => hx (by simp [he]))
  have habs := tt_summable_of_cover (fun x => ‖f x‖) (fun _ => norm_nonneg _) (ttPartitionKey T)
    s p (fun x hx => ⟨hk' x (hn x hx),(hp _ _ _).mpr ⟨hn x hx,rfl⟩⟩) hw
  have hf' := Summable.of_norm habs
  refine ⟨habs,hf',hreg f hf' hf,?_,?_⟩
  · rw [← (hreg _ habs hn).tsum_eq]
    exact hfull
  let g := fun x : F × F => if K^6 < 2^(ttPartitionKey T x).1 then ‖f x‖ else 0
  have hg : Summable g := Summable.of_nonneg_of_le
    (fun x => by unfold g; split <;> positivity)
    (fun x => by unfold g; split; exact le_rfl; exact norm_nonneg _) habs
  have hg' (x) (hx : g x ≠ 0) : P x :=
    hf x (fun he => hx (by simp [g,he]))
  change (∑' x, g x) ≤ _
  rw [← (hreg g hg hg').tsum_eq]
  refine le_trans (le_of_eq (tsum_congr fun n => ?_)) hdiscard
  by_cases h : K^6 < 2^n
  · rw [if_pos h]
    refine sum_congr rfl fun i _ => sum_congr rfl fun x hx => ?_
    simp [g,((hp n i x).mp hx).2,h]
  · rw [if_neg h]
    refine sum_eq_zero fun i _ => sum_eq_zero fun x hx => ?_
    simp [g,((hp n i x).mp hx).2,h]

end QuadraticTwists.Hilbert.Hecke
