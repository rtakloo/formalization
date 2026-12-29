import HilbertRestrictedWindow

/-! §24. The finite test on the restricted product, with subgroup
indicators outside the finite set of modified factors. Multiplicative
support of the local values is finite even when one of them is zero. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Filter Topology Function
open scoped Classical
variable {ι : Type} {G : ι → Type} {A : ∀ i, Set (G i)} {s : Finset ι}
    {f : ∀ i, G i → ℂ}
local notation "P" => RestrictedProduct G A cofinite

theorem restricted_mulsupport (h : ∀ i ∉ s, f i = (A i).indicator (fun _ => 1))
    (x : P) : (mulSupport (fun i => f i (x i))).Finite := by
  have hx : {i | x i ∉ A i}.Finite := x.2
  refine (s.finite_toSet.union hx).subset ?_
  intro i hi
  by_contra hn
  have hs : i ∉ s := fun h => hn (Or.inl h)
  have ha : x i ∈ A i := by
    by_contra hm
    exact hn (Or.inr hm)
  exact hi (by dsimp only; rw [h i hs, Set.indicator_of_mem ha])

theorem restricted_finprod (h : ∀ i ∉ s, f i = (A i).indicator (fun _ => 1))
    (x : P) :
    (∏ᶠ i, f i (x i)) =
      (restrictedWindow A s).indicator (fun y : P => ∏ i ∈ s, f i (y i)) x := by
  by_cases hx : x ∈ restrictedWindow A s
  · rw [Set.indicator_of_mem hx]
    apply finprod_eq_prod_of_mulSupport_subset
    intro i hi
    by_contra hn
    exact hi (by dsimp only; rw [h i hn, Set.indicator_of_mem (hx i hn)])
  rw [Set.indicator_of_not_mem hx]
  change ¬∀ i, i ∉ s → x i ∈ A i at hx
  push_neg at hx
  obtain ⟨i,hi,hx⟩ := hx
  exact finprod_eq_zero _ i (by rw [h i hi,Set.indicator_of_not_mem hx])
    (restricted_mulsupport h x)

variable [∀ i, TopologicalSpace (G i)] [∀ i, T2Space (G i)]

theorem restricted_continuous (ho : ∀ i, IsOpen (A i)) (ha : ∀ i, IsCompact (A i))
    (h : ∀ i ∉ s, f i = (A i).indicator (fun _ => 1))
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : P => ∏ᶠ i, f i (x i)) := by
  simp_rw [restricted_finprod h]
  exact (restricted_window_clopen A s ho (fun i => (ha i).isClosed)).continuous_indicator
    (continuous_finset_prod s (fun i hi => (hf i hi).comp (restricted_eval A i)))

theorem restricted_support (ha : ∀ i, IsCompact (A i))
    (h : ∀ i ∉ s, f i = (A i).indicator (fun _ => 1))
    (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun x : P => ∏ᶠ i, f i (x i)) := by
  let B := fun i => if i ∈ s then tsupport (f i) else A i
  have hb (i : ι) : IsCompact (B i) := by
    by_cases hi : i ∈ s
    · rw [show B i = _ from if_pos hi]; exact hf i hi
    rw [show B i = _ from if_neg hi]; exact ha i
  have hc := restricted_box_compact A s B hb (fun i hi => by simp [B,hi])
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  intro x hx
  change (∏ᶠ i, f i (x i)) ≠ 0 at hx
  rw [restricted_finprod h] at hx
  have hw : x ∈ restrictedWindow A s := by
    by_contra hn
    exact hx (Set.indicator_of_not_mem hn _)
  rw [Set.indicator_of_mem hw] at hx
  intro i
  by_cases hi : i ∈ s
  · rw [show B i = _ from if_pos hi]
    exact subset_closure (show f i (x i) ≠ 0 from Finset.prod_ne_zero_iff.mp hx i hi)
  rw [show B i = _ from if_neg hi]
  exact hw i hi

end QuadraticTwists.Hilbert.Hecke
