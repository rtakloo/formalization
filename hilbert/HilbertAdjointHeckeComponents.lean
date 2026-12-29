import HilbertAdjointFiberInputs

/-! §29, v1 lines 6845–6854. The local components ν_v of a twisting
Hecke character. A character of the idèle classes that is trivial on the
ray idèles of some level (finite conductor) has local characters at all
finite places, is their product on idèles positive at the real places,
and is unramified outside the support of the level. This is the
local–global compatibility assumed for each twist in F369. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter
open scoped Classical
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

/-- The idèle with a prescribed unit at one finite place and 1 elsewhere. -/
theorem adjoint_local_idele {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (w : FinitePlace F) (u : (fieldAt w)ˣ) :
    ∃ x : (AdeleRing (𝓞 F) F)ˣ, (∀ v, mellinRealUnit v x = 1) ∧ mellinFiniteUnit w x = u ∧
      ∀ w' : FinitePlace F, w' ≠ w → mellinFiniteUnit w' x = 1 := by
  let T : Finset (FinitePlace F) := {w}
  let f : ∀ v : T, (fieldAt v.val)ˣ := fun v =>
    (mem_singleton.mp v.property : v.val = w).symm ▸ u
  obtain ⟨z,hz,ez⟩ := mixed_finite_lift T f
  let y : (AdeleRing (𝓞 F) F)ˣ := ⟨(1,z.val),(1,(z⁻¹).val),Prod.ext (one_mul _) z.val_inv,
    Prod.ext (one_mul _) z.inv_val⟩
  refine ⟨y,fun v => ?_,?_,fun w' hw' => ?_⟩
  · apply Units.ext
    change archCoord v 1 = 1
    exact map_one _
  · apply Units.ext
    exact ez ⟨w,mem_singleton_self _⟩
  · apply Units.ext
    exact hz w'.maximalIdeal (by
      rw [FinitePlace.mk_maximalIdeal]
      exact fun h => hw' (mem_singleton.mp h))

theorem adjoint_hecke_components {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    (χ : mellinClass F →* ℂˣ) (T : Finset (FinitePlace F)) (n : FinitePlace F → ℕ)
    (hn : ∀ w ∉ T, n w = 0)
    (fc : ∀ y : (AdeleRing (𝓞 F) F)ˣ, adjointRayIdele n y → χ (y : mellinClass F) = 1) :
    ∃ ν : ∀ w : FinitePlace F, (fieldAt w)ˣ →* ℂˣ,
      (∀ y : (AdeleRing (𝓞 F) F)ˣ, (∀ v, 0 < (mellinRealUnit v y).val) →
        χ (y : mellinClass F) = ∏ᶠ w, ν w (mellinFiniteUnit w y)) ∧
      (∀ (w : FinitePlace F) (u : (fieldAt w)ˣ) (x : (AdeleRing (𝓞 F) F)ˣ),
        (∀ v, 0 < (mellinRealUnit v x).val) → mellinFiniteUnit w x = u →
        (∀ w' : FinitePlace F, w' ≠ w → mellinFiniteUnit w' x = 1) →
        ν w u = χ (x : mellinClass F)) ∧
      ∀ w ∉ T, ∀ u : (fieldAt w)ˣ, ‖u.val‖ = 1 → ν w u = 1 := by
  let ψ : (AdeleRing (𝓞 F) F)ˣ →* ℂˣ := χ.comp
    (QuotientGroup.mk' (Units.map (algebraMap F (AdeleRing (𝓞 F) F)).toMonoidHom).range)
  have fc' (y : (AdeleRing (𝓞 F) F)ˣ) (h : adjointRayIdele n y) : ψ y = 1 := fc y h
  have finmul (w : FinitePlace F) (a b : (AdeleRing (𝓞 F) F)ˣ) :
      mellinFiniteUnit w (a * b) = mellinFiniteUnit w a * mellinFiniteUnit w b :=
    map_mul (Units.map (finiteAxisCoord w).toMonoidHom) a b
  have realmul (v : InfinitePlace F) (a b : (AdeleRing (𝓞 F) F)ˣ) :
      mellinRealUnit v (a * b) = mellinRealUnit v a * mellinRealUnit v b :=
    map_mul (Units.map (realAxisCoord v).toMonoidHom) a b
  have pos1 : (0:ℝ) < ((1 : ℝˣ) : ℝ) := by rw [Units.val_one]; exact zero_lt_one
  have same (x x' : (AdeleRing (𝓞 F) F)ˣ) (hx : ∀ v, 0 < (mellinRealUnit v x).val)
      (hx' : ∀ v, 0 < (mellinRealUnit v x').val)
      (h : ∀ w, mellinFiniteUnit w x = mellinFiniteUnit w x') : ψ x = ψ x' := by
    have hr : adjointRayIdele n (x⁻¹ * x') := by
      refine ⟨fun v => ?_,fun w => ?_⟩
      · rw [adjoint_real_div,Units.val_mul,Units.val_inv_eq_inv_val]
        exact mul_pos (inv_pos.mpr (hx v)) (hx' v)
      · rw [adjoint_finite_div,h w,inv_mul_cancel]
        exact adjoint_ray_one w _
    have h1 := fc' _ hr
    rw [map_mul,map_inv] at h1
    exact inv_mul_eq_one.mp h1
  choose ι hreal hself hoff using fun (w : FinitePlace F) (u : (fieldAt w)ˣ) =>
    adjoint_local_idele w u
  have ιpos (w : FinitePlace F) (u : (fieldAt w)ˣ) (v : InfinitePlace F) :
      0 < (mellinRealUnit v (ι w u)).val := by rw [hreal w u v]; exact pos1
  let ν : ∀ w : FinitePlace F, (fieldAt w)ˣ →* ℂˣ := fun w =>
    { toFun := fun u => ψ (ι w u)
      map_one' := by
        rw [← map_one ψ]
        refine same _ _ (ιpos w 1) (fun v => ?_) (fun w' => ?_)
        · have e : mellinRealUnit v (1 : (AdeleRing (𝓞 F) F)ˣ) = 1 :=
            map_one (Units.map (realAxisCoord v).toMonoidHom)
          rw [e]
          exact pos1
        · have e : mellinFiniteUnit w' (1 : (AdeleRing (𝓞 F) F)ˣ) = 1 :=
            map_one (Units.map (finiteAxisCoord w').toMonoidHom)
          rw [e]
          by_cases hw : w' = w
          · subst hw
            exact hself _ 1
          · exact hoff w 1 w' hw
      map_mul' := by
        intro a b
        rw [← map_mul ψ]
        refine same _ _ (ιpos w _) (fun v => ?_) (fun w' => ?_)
        · rw [realmul,hreal w a v,hreal w b v,mul_one]
          exact pos1
        · rw [finmul]
          by_cases hw : w' = w
          · subst hw
            rw [hself,hself,hself]
          · rw [hoff w _ w' hw,hoff w a w' hw,hoff w b w' hw,mul_one] }
  have unram (w : FinitePlace F) (hw : w ∉ T) (u : (fieldAt w)ˣ) (hu : ‖u.val‖ = 1) :
      ν w u = 1 := by
    refine fc' _ ⟨fun v => ιpos w u v,fun w' => ?_⟩
    by_cases h : w' = w
    · subst h
      rw [hself,hn w' hw]
      exact adjoint_ray_level_zero w' u hu
    · rw [hoff w u w' h]
      exact adjoint_ray_one w' _
  refine ⟨ν,?_,?_,unram⟩
  · intro y hy
    let S : Finset (FinitePlace F) := T ∪ (eventually_cofinite.mp (mellinFinite_norm y)).toFinset
    have hS (w : FinitePlace F) (hw : w ∉ S) : w ∉ T ∧ ‖(mellinFiniteUnit w y).val‖ = 1 := by
      refine ⟨fun h => hw (mem_union_left _ h),?_⟩
      by_contra hne
      exact hw (mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hne))
    have hsupp : Function.mulSupport (fun w => ν w (mellinFiniteUnit w y)) ⊆ (S : Set _) := by
      intro w hw
      by_contra hns
      exact hw (unram w (hS w hns).1 _ (hS w hns).2)
    rw [finprod_eq_prod_of_mulSupport_subset _ hsupp]
    let P : (AdeleRing (𝓞 F) F)ˣ := ∏ w ∈ S, ι w (mellinFiniteUnit w y)
    have hψP : ψ P = ∏ w ∈ S, ν w (mellinFiniteUnit w y) := map_prod ψ _ S
    have hfin (w : FinitePlace F) : mellinFiniteUnit w P =
        if w ∈ S then mellinFiniteUnit w y else 1 := by
      have e : mellinFiniteUnit w P = ∏ w' ∈ S, mellinFiniteUnit w (ι w' (mellinFiniteUnit w' y)) :=
        map_prod (Units.map (finiteAxisCoord w).toMonoidHom) _ S
      rw [e]
      split_ifs with hw
      · rw [prod_eq_single w (fun w' _ hne => hoff w' _ w (Ne.symm hne))
          (fun h => (h hw).elim),hself]
      · exact prod_eq_one fun w' hw' => hoff w' _ w (fun h => hw (h ▸ hw'))
    have hre (v : InfinitePlace F) : mellinRealUnit v P = 1 := by
      have e : mellinRealUnit v P = ∏ w' ∈ S, mellinRealUnit v (ι w' (mellinFiniteUnit w' y)) :=
        map_prod (Units.map (realAxisCoord v).toMonoidHom) _ S
      rw [e]
      exact prod_eq_one fun w' _ => hreal w' _ v
    have hr : adjointRayIdele n (P⁻¹ * y) := by
      refine ⟨fun v => ?_,fun w => ?_⟩
      · rw [adjoint_real_div,hre v,inv_one,one_mul]
        exact hy v
      · rw [adjoint_finite_div,hfin w]
        split_ifs with hw
        · rw [inv_mul_cancel]
          exact adjoint_ray_one w _
        · rw [inv_one,one_mul,hn w (hS w hw).1]
          exact adjoint_ray_level_zero w _ (hS w hw).2
    have h1 := fc' _ hr
    rw [map_mul,map_inv] at h1
    exact (inv_mul_eq_one.mp h1).symm.trans hψP
  · intro w u x hx hxu hoff'
    change ψ (ι w u) = ψ x
    refine same _ _ (ιpos w u) hx (fun w' => ?_)
    by_cases h : w' = w
    · subst h
      rw [hself,hxu]
    · rw [hoff w u w' h,hoff' w' h]

end QuadraticTwists.Hilbert.Hecke
