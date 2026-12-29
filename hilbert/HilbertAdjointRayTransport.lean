import HilbertAdjointCarrierTwist

/-! §29, lines 6920–6958. A second family of independently computed
deleted values can be used on the signed image. Missing target rays
are charged only on the image, without changing the twist fiber bound. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F

theorem adjoint_ray_off_eq {E : Finset P} {s t : P → ℝ} {A B : ℂ}
    (hs : adjointRayValue E s A) (ht : adjointRayValue E t B)
    (he : ∀ w ∉ E, s w = t w) : A = B := by
  obtain ⟨a,β,L,ha,rest⟩ := hs
  apply adjoint_ray_value_unique E _ ht
  exact ⟨a,β,L,fun w hw => ⟨(ha w hw).1,(ha w hw).2.trans (he w hw)⟩,rest⟩

theorem adjoint_ray_transport {ι Λ : Type} {E : Finset P}
    {level : P → ℝ} {cuspidal : Λ → Prop} {central : Λ → ℝ → ℂ}
    {conduct : Λ → ℝ} {full : Λ → ℂ → ℂ} {H J : ℝ}
    {h : InfinitePlace F → ℕ} {Ω : Finset ι} {a b : ι → P → ℂˣ} {Z W : ι → ℂ}
    (t : ι → ι) (ht : Function.Involutive t)
    (src : adjointCarrierLift E level cuspidal central conduct full H J h Ω a Z)
    (agree : ∀ i ∈ Ω, ∀ w ∉ E, ‖(a i w:ℂ)‖ = 1 ∧ ‖(b (t i) w:ℂ)‖ = 1 ∧
      adjointTraceSq (a i w) = adjointTraceSq (b (t i) w))
    (reg : ∀ l, cuspidal l → (∀ u : ℝ, 0 < u → central l u = 1) →
      DifferentiableOn ℂ (full l) {z | 1 < z.re} ∧ ContinuousAt (full l) 1)
    (D : Finset ι) (ray : ∀ i ∈ Ω.image t \ D,
      adjointRayValue E (fun w => adjointTraceSq (b i w)) (W i)) :
    adjointCarrierLift E level cuspidal central conduct full
      (H + ((Ω.image t ∩ D).card:ℝ)) J h (Ω.image t) b W ∧
    (((Ω.image t \ D).filter (fun i => W i ≠ Z (t i))).card:ℝ) ≤ H := by
  obtain ⟨Χ,Y,X,lift,tw,β,hy,hx,fib,row⟩ := adjoint_carrier_involution t ht src agree
  have eq (i : ι) (hi : i ∈ Ω.image t \ D) (ni : i ∉ Y) : W i = Z (t i) := by
    have hm := (mem_sdiff.mp hi).1
    obtain ⟨cu,ce,bad,mat,fr,val,_⟩ := row i (mem_sdiff.mpr ⟨hm,ni⟩)
    obtain ⟨hd,hc⟩ := reg _ cu ce
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    apply adjoint_ray_value_unique E (ray _ hi)
    exact ⟨b (t j),β (t j),full (lift (t j)),
      fun w hw => ⟨(agree j hj w hw).2.1,rfl⟩,bad,mat,fr,hd,hc,val⟩
  constructor
  · refine ⟨Χ,Y ∪ (Ω.image t ∩ D),X,lift,tw,β,?_,hx,?_,?_⟩
    · exact le_trans (Nat.cast_le.mpr (card_union_le _ _)) (by
        rw [Nat.cast_add]
        exact add_le_add_right hy _)
    · intro i hi j hj
      exact fib i (sdiff_subset_sdiff (Subset.refl _) subset_union_left hi)
        j (sdiff_subset_sdiff (Subset.refl _) subset_union_left hj)
    · intro i hi
      obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
      have ni : i ∉ Y := fun h => hn (mem_union_left _ h)
      have nd : i ∉ D := fun h => hn (mem_union_right _ (mem_inter.mpr ⟨hm,h⟩))
      rw [eq i (mem_sdiff.mpr ⟨hm,nd⟩) ni]
      exact row i (mem_sdiff.mpr ⟨hm,ni⟩)
  · refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hy
    intro i hi
    obtain ⟨hm,hn⟩ := mem_filter.mp hi
    exact by_contra fun h => hn (eq i hm h)

end QuadraticTwists.Hilbert.Hecke
