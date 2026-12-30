import Manin.SliceSplit
import Manin.CylinderTests

/-! Proposition 6.1, Step 2. Average successively over distinct places. -/

namespace Manin
open MeasureTheory
open scoped Classical

variable {ι E D X : Type*} {Y : ι → Type*} [MeasurableSpace D]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [∀ v, TopologicalSpace (Y v)] [∀ v, CompactSpace (Y v)] [∀ v, MeasurableSpace (Y v)]
    [OpensMeasurableSpace (∀ v, Y v)]
    {ν : Measure D} [IsFiniteMeasure ν] {x : D → X} {y : D → (∀ v, Y v)}
    {eval : E → X → ℂ} {A : ∀ v, Y v → E → E} {P : Finset ι → E → Prop} {Φ : E}
    {B bad : Finset ι} {φ : (∀ v, Y v) → ℂ} {L : List ι}

theorem integrable_sliceProduct (hx : Measurable x) (hy : Measurable y) (hφ : Continuous φ)
    (hA : ∀ v ∈ L, IsLocallyConstant (A v))
    (he : ∀ a, Continuous (eval (sliceProduct A L a Φ))) :
    Integrable (fun d => eval (sliceProduct A L (y d) Φ) (x d) * φ (y d)) ν := by
  obtain ⟨n,U,a,hpart,hU,_,_,hc⟩ := exists_slice_cylinder_partition A L hA
  let T (j : Fin n) (d : D) :=
    eval (sliceProduct A L (a j) Φ) (x d) * (U j).indicator φ (y d)
  have hsum : (fun d => eval (sliceProduct A L (y d) Φ) (x d) * φ (y d)) =
      fun d => ∑ j, T j d := by
    funext d
    obtain ⟨j,hj,hu⟩ := hpart (y d)
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · simp only [T, Set.indicator_of_mem hj, hc _ j hj Φ]
    · intro k _ hk
      have hn : y d ∉ U k := fun h => hk (hu k h)
      simp [T, hn]
  rw [hsum]
  exact integrable_finset_sum _ fun j _ =>
    show Integrable (T j) ν from integrable_cylinder_product ν hx hy (he (a j))
      ((hU j).continuous_indicator hφ) ((hU j).continuous_indicator hφ).measurable

theorem integral_sliceProduct (hx : Measurable x) (hy : Measurable y)
    (hφ : Continuous φ) (hdep : DependsOn φ (↑B : Set ι)) (hΦ : P ∅ Φ)
    (hA : ∀ v ∉ bad, IsLocallyConstant (A v))
    (hp : ∀ v ∉ bad, ∀ S : Finset ι, v ∉ S → ∀ w, P S w → ∀ a : Y v,
      P (insert v S) (A v a w))
    (he : ∀ S w, P S w → Continuous (eval w))
    (hs : ∀ v ∉ bad, SliceSplit ν x y eval A P v)
    (hL : L.Nodup) (hd : Disjoint L.toFinset (B ∪ bad)) :
    (∫ r, eval Φ (x r) * φ (y r) ∂ν) =
      ∫ r, eval (sliceProduct A L (y r) Φ) (x r) * φ (y r) ∂ν := by
  have hprod (M : List ι) (hn : M.Nodup) (hm : Disjoint M.toFinset (B ∪ bad)) :
      ∀ a, P M.toFinset (sliceProduct A M a Φ) := by
    induction M with
    | nil => intro a; simpa [sliceProduct] using hΦ
    | cons v M ih =>
      obtain ⟨hv,hN⟩ := List.nodup_cons.mp hn
      rw [List.toFinset_cons, Finset.disjoint_insert_left] at hm
      intro a
      rw [List.toFinset_cons]
      exact hp v (fun h => hm.1 (Finset.mem_union_right _ h)) M.toFinset
        (by simpa using hv) _ (ih hN hm.2 a) (a v)
  have hint (M : List ι) (hn : M.Nodup) (hm : Disjoint M.toFinset (B ∪ bad)) :
      Integrable (fun r => eval (sliceProduct A M (y r) Φ) (x r) * φ (y r)) ν :=
    integrable_sliceProduct hx hy hφ
      (fun v hv => hA v (fun h => Finset.disjoint_left.mp hm (List.mem_toFinset.mpr hv)
        (Finset.mem_union_right _ h))) (fun a => he _ _ (hprod M hn hm a))
  induction L with
  | nil => rfl
  | cons v L ih =>
    have hi := hint (v :: L) hL hd
    obtain ⟨hv,hN⟩ := List.nodup_cons.mp hL
    rw [List.toFinset_cons, Finset.disjoint_insert_left] at hd
    exact (ih hN hd.2).trans (slice_integral_cons
      (hs v (fun h => hd.1 (Finset.mem_union_right _ h))) hdep
      (fun h => hd.1 (Finset.mem_union_left _ h)) (by simpa using hv)
      (hprod L hN hd.2) (hint L hN hd.2) hi)

end Manin
