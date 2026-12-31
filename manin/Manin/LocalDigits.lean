import Mathlib.NumberTheory.NumberField.FinitePlaces
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.Ring

/-! Lemma 6.2. A principal reduction kernel and finite residue field
give finite sets of representatives of all precisions. -/
namespace Manin
open Set

theorem local_digit_cover {O k : Type*} [CommRing O] [CommRing k] [Finite k]
    {π : O} {r : O →+* k} (hr : Function.Surjective r)
    (hk : ∀ x, r x = 0 ↔ π ∣ x) (n : ℕ) :
    ∃ s : Set O, s.Finite ∧ ∀ x : O, ∃ a ∈ s, π ^ n ∣ x - a := by
  choose t ht using hr
  induction n with
  | zero =>
    exact ⟨{0},finite_singleton _,fun x => ⟨0,rfl,by rw [pow_zero]; exact one_dvd _⟩⟩
  | succ n ih =>
    obtain ⟨s,hs,he⟩ := ih
    let f : k × O → O := fun z => t z.1 + π * z.2
    refine ⟨f '' (univ ×ˢ s),(finite_univ.prod hs).image f,?_⟩
    intro x
    obtain ⟨y,hy⟩ := (hk (x - t (r x))).mp (by rw [map_sub,ht,sub_self])
    obtain ⟨a,ha,b,hb⟩ := he y
    refine ⟨f (r x,a),⟨(r x,a),⟨mem_univ _,ha⟩,rfl⟩,b,?_⟩
    change x - (t (r x) + π * a) = π ^ (n + 1) * b
    rw [sub_add_eq_sub_sub,hy,← mul_sub,hb,← mul_assoc,pow_succ']

theorem local_integer_compact {O k L : Type*} [CommRing O] [CommRing k] [Finite k]
    [NormedField L] [CompleteSpace L] {π : O} {r : O →+* k}
    (hr : Function.Surjective r) (hk : ∀ x, r x = 0 ↔ π ∣ x)
    (i : O →+* L) (hi : Set.range i = Metric.closedBall 0 1) (hπ : ‖i π‖ < 1) :
    IsCompact (Set.range i) := by
  rw [isCompact_iff_totallyBounded_isComplete]
  refine ⟨Metric.totallyBounded_iff.mpr ?_,by rw [hi]; exact Metric.isClosed_closedBall.isComplete⟩
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hπ
  obtain ⟨s,hs,he⟩ := local_digit_cover hr hk n
  refine ⟨i '' s,hs.image _,?_⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨a,ha,b,hb⟩ := he x
  refine mem_iUnion.mpr ⟨i a,mem_iUnion.mpr ⟨⟨a,ha,rfl⟩,?_⟩⟩
  have h1 : ‖i b‖ ≤ 1 := by
    have h : i b ∈ Metric.closedBall (0 : L) 1 := hi ▸ (show i b ∈ Set.range i from ⟨b,rfl⟩)
    rwa [Metric.mem_closedBall,dist_zero_right] at h
  rw [Metric.mem_ball,dist_eq_norm,← map_sub,hb,map_mul,map_pow,norm_mul,norm_pow]
  exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) h1).trans_lt hn

end Manin
