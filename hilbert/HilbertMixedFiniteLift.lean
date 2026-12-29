import HilbertMixedAdelePair

/-! §25. Lift a finite tuple of local units with all omitted coordinates one. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain HeightOneSpectrum Finset Filter
open scoped Classical
variable {F : Type} [Field F] [NumberField F]
local notation "Q" => HeightOneSpectrum (𝓞 F)

theorem mixed_finite_lift (T : Finset (FinitePlace F)) (y : ∀ w : T, (fieldAt w.val)ˣ) :
    ∃ x : (FiniteAdeleRing (𝓞 F) F)ˣ, (∀ v : Q, FinitePlace.mk v ∉ T → x.val v = 1) ∧
      ∀ w : T, x.val w.val.maximalIdeal = (y w).val := by
  let g : ∀ v : Q, (v.adicCompletion F)ˣ :=
    ∏ w : T, Pi.mulSingle (f := fun v : Q => (v.adicCompletion F)ˣ) w.val.maximalIdeal (y w)
  have ho (v : Q) (hv : FinitePlace.mk v ∉ T) : g v = 1 := by
    unfold g
    rw [prod_apply]
    refine prod_eq_one fun w _ => Pi.mulSingle_eq_of_ne ?_ _
    rintro rfl
    exact hv (by simp)
  have he : ∀ᶠ v in cofinite, g v = 1 := by
    apply eventually_cofinite.mpr
    refine (T.finite_toSet.image FinitePlace.maximalIdeal).subset ?_
    intro v hv
    exact ⟨FinitePlace.mk v,Classical.byContradiction fun h => hv (ho v h),FinitePlace.maximalIdeal_mk v⟩
  let x : FiniteAdeleRing (𝓞 F) F := ⟨fun v => (g v).val,by
    filter_upwards [he] with v hv
    rw [hv,Units.val_one]
    exact one_mem _⟩
  let u : FiniteAdeleRing (𝓞 F) F := ⟨fun v => ((g v)⁻¹).val,by
    filter_upwards [he] with v hv
    rw [hv,inv_one,Units.val_one]
    exact one_mem _⟩
  have hxu : x * u = 1 := by
    apply Subtype.ext
    funext v
    exact (g v).val_inv
  have hux : u * x = 1 := by rw [mul_comm,hxu]
  refine ⟨⟨x,u,hxu,hux⟩,fun v hv => congrArg Units.val (ho v hv),?_⟩
  intro w
  change (g w.val.maximalIdeal).val = _
  apply congrArg Units.val
  unfold g
  rw [prod_apply,prod_eq_single_of_mem w (mem_univ w),Pi.mulSingle_eq_same]
  exact fun u _ h => Pi.mulSingle_eq_of_ne (fun e => h (Subtype.ext
    (FinitePlace.maximalIdeal_injective e.symm))) _

end QuadraticTwists.Hilbert.Hecke
