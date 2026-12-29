import HilbertOmittedShell

/-! §25. Reduce a product over all finite places to the retained
coordinates and the indicator of the integral cylinder. The omitted
factors have finite multiplicative support for each adelic point. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Real Finset
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F

theorem omitted_product (T : Finset P) (a : ∀ w : P, pairAt w → ℂ)
    (h : ∀ w ∉ T, ∀ z, a w z = if integralPair w z then 1 else 0) (z : A × A) :
    (Function.mulSupport fun w => a w (localPair z w)).Finite ∧
    (∏ᶠ w, a w (localPair z w)) =
      Set.indicator (↑((cylinder T).prod (cylinder T)) : Set (A × A))
        (fun y => ∏ w ∈ T, a w (localPair y w)) z := by
  have hs : (Function.mulSupport fun w => a w (localPair z w)).Finite := by
    refine (T.finite_toSet.union (integral_cofinite z)).subset ?_
    intro w hw
    by_cases e : w ∈ T
    · exact Or.inl e
    exact Or.inr (fun g => hw ((h w e _).trans (if_pos g)))
  refine ⟨hs,?_⟩
  by_cases hc : z ∈ (↑((cylinder T).prod (cylinder T)) : Set (A × A))
  · rw [Set.indicator_of_mem hc]
    apply finprod_eq_prod_of_mulSupport_subset
    intro w hw
    exact Classical.byContradiction fun e => hw ((h w e _).trans
      (if_pos ((integral_outside z T).mp hc w e)))
  rw [Set.indicator_of_not_mem hc]
  have hh := mt (integral_outside z T).mpr hc
  push_neg at hh
  obtain ⟨w,he,hz⟩ := hh
  exact finprod_eq_zero _ w ((h w he _).trans (if_neg hz)) hs

variable [IsTotallyReal F] {S : Set (Ideal (𝓞 F))} {K : ℝ}
attribute [local instance] adelicMeas adelicBorel

theorem all_places_packet (μ : Measure A) (n : V → ℕ) (r : Places S K → ℕ)
    (E : Finset P) (t : LocalTests F) (x : Fˣ) (u : A × A → ℂ)
    (χ a : ∀ w : P, pairAt w → ℂ)
    (hχ : ∀ w, Continuous (χ w) ∧ ∀ z, ‖χ w z‖ = 1)
    (hc : ∀ w ∉ E, ∀ z, integralPair w z → χ w z = 1)
    (hg : ∀ q, a (goodPlace q) = fun z => χ (goodPlace q) z * shellTest (goodPlace q) x (r q) z)
    (hb : ∀ w ∉ univ.image (goodPlace (S:=S) (K:=K)),
      a w = if w ∈ E then fun z => χ w z * t.test w (projAt w (openRep w x z))
        else fun z => χ w z * shellTest w x 0 z)
    (hu : ∀ᵐ z ∂μ.prod μ, u z = (∏ᶠ w, a w (localPair z w)) *
      archPacket n (coords x) (fun j => (archCoord j (z.1.1 j),archCoord j (z.2.1 j)))) :
    testPacket μ n r E t x u := by
  let G := univ.image (goodPlace (S:=S) (K:=K))
  let H := (FinitePlace.mulSupport_finite x.ne_zero).toFinset
  let T := E ∪ G ∪ H
  have ht (w) (hw : w ∉ T) : w (x:F) = 1 := by
    by_contra hn
    exact hw (mem_union_right _ ((FinitePlace.mulSupport_finite x.ne_zero).mem_toFinset.mpr hn))
  have he : E ⊆ T := subset_union_left.trans subset_union_left
  have hg' : G ⊆ T := subset_union_right.trans subset_union_left
  have hout (w) (hw : w ∉ T) (z : pairAt w) :
      a w z = if integralPair w z then 1 else 0 := by
    have hwe : w ∉ E := fun h => hw (he h)
    rw [hb w (fun h => hw (hg' h)),if_neg hwe]
    rw [omitted_shell w x (ht w hw)]
    split
    · rename_i h; rw [hc w hwe z h,mul_one]
    exact mul_zero _
  refine ⟨T,χ,a,he,?_,ht,fun q => hg' (mem_image_of_mem _ (mem_univ q)),
    fun w _ => hχ w,hg,fun w hw => hb w (mem_sdiff.mp hw).2⟩
  filter_upwards [hu] with z hz
  rw [hz,(omitted_product T a hout z).2]
  by_cases h : z ∈ (↑((cylinder T).prod (cylinder T)) : Set (A × A))
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h,← prod_coe_sort]
    rfl
  rw [Set.indicator_of_not_mem h,Set.indicator_of_not_mem h,zero_mul]

end QuadraticTwists.Hilbert.Hecke
