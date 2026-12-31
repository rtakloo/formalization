import Manin.BigOrthant
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Proposition 11.1. The interior rays of the height-one section
escape in every coordinate. On the exterior a negative coordinate
alone excludes every translate of the fixed test support. -/
namespace Manin

open MeasureTheory Filter Set Topology

variable {n : ℕ} (ℓ : Fin (n+1) → ℝ) (hℓ : ∀ j, 0 < ℓ j) {t : Fin n → ℝ}

theorem big_ray_closed :
    IsClosed {v | ∀ j, 0 ≤ (bigOrthantChart ℓ hℓ).symm (v,1) j} := by
  rw [Set.setOf_forall]
  exact isClosed_iInter fun j => isClosed_le continuous_const
    ((continuous_apply j).comp
      ((bigOrthantChart ℓ hℓ).symm.continuous.comp (continuous_id.prodMk continuous_const)))

theorem big_ray_frontier (ν : Measure (Fin n → ℝ)) [ν.IsAddHaarMeasure] :
    ν (frontier {v | ∀ j, 0 ≤ (bigOrthantChart ℓ hℓ).symm (v,1) j}) = 0 := by
  suffices Convex ℝ {v | ∀ j, 0 ≤ (bigOrthantChart ℓ hℓ).symm (v,1) j} from
    this.addHaar_frontier ν
  intro u hu v hv a b ha hb hab j
  have heq : (a • u + b • v, (1 : ℝ)) = a • (u, (1 : ℝ)) + b • (v, (1 : ℝ)) := by
    exact Prod.ext rfl (by simpa using hab.symm)
  change 0 ≤ (bigOrthantChart ℓ hℓ).symm (a • u + b • v,1) j
  rw [heq,map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hu j)) (mul_nonneg hb (hv j))

/-- Normalize points near the slice by their positive height. This transfers
a slice neighborhood to a full neighborhood in the orthant, including n = 0. -/
theorem big_ray_positive (ht : t ∈ interior {v | ∀ j, 0 ≤ (bigOrthantChart ℓ hℓ).symm (v,1) j}) :
    ∀ j, 0 < (bigOrthantChart ℓ hℓ).symm (t,1) j := by
  let e := bigOrthantChart ℓ hℓ
  let u := e.symm (t,1)
  let p := fun w : Fin (n+1) → ℝ => (e w).2⁻¹ • (e w).1
  have hu : e u = (t,1) := e.apply_symm_apply _
  have hpos : 0 < (e u).2 := by simp [hu]
  have hp : ContinuousAt p u :=
    (e.continuous.snd.continuousAt.inv₀ hpos.ne').smul e.continuous.fst.continuousAt
  have hpt : p u = t := by simp [p,hu]
  have hs : ∀ᶠ w in 𝓝 u, p w ∈ {v | ∀ j, 0 ≤ e.symm (v,1) j} :=
    hp.preimage_mem_nhds (by rw [hpt]; exact mem_interior_iff_mem_nhds.mp ht)
  have hh : ∀ᶠ w in 𝓝 u, 0 < (e w).2 :=
    (e.continuous.snd.tendsto u).eventually (lt_mem_nhds hpos)
  have ho : {w : Fin (n+1) → ℝ | ∀ j, 0 ≤ w j} ∈ 𝓝 u := by
    filter_upwards [hs,hh] with w hw h j
    have he : (e w).2 • e.symm (p w,1) = w := by
      apply e.injective
      rw [map_smul,e.apply_symm_apply]
      exact Prod.ext (smul_inv_smul₀ h.ne' _) (by simp)
    calc
      0 ≤ ((e w).2 • e.symm (p w,1)) j := mul_nonneg h.le (hw j)
      _ = w j := congrFun he j
  intro j
  have hope : IsOpenMap (fun w : Fin (n+1) → ℝ => w j) := isOpenMap_eval j
  have hI : Ici (0 : ℝ) ∈ 𝓝 (u j) := by
    refine mem_of_superset (hope.image_mem_nhds ho) ?_
    rintro _ ⟨w,hw,rfl⟩
    exact hw j
  have hi := mem_interior_iff_mem_nhds.mpr hI
  rw [interior_Ici] at hi
  exact hi

theorem big_ray_tendsto (ht : t ∈ interior {v | ∀ j, 0 ≤ (bigOrthantChart ℓ hℓ).symm (v,1) j}) :
    Tendsto (fun L : ℝ => L • (bigOrthantChart ℓ hℓ).symm (t,1)) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  let w := (bigOrthantChart ℓ hℓ).symm (t,1)
  change ∀ᶠ L : ℝ in atTop, ∀ j, b j ≤ L * w j
  rw [eventually_all]
  intro j
  filter_upwards [eventually_ge_atTop (b j / w j)] with L hL
  exact (div_le_iff₀ (big_ray_positive ℓ hℓ ht j)).mp hL

variable {Y E : Type*} {r : Fin (n+1) → ℝ} {u : Y → Fin (n+1) → ℝ}
    {ψ : (Fin (n+1) → ℝ) → E}

theorem big_ray_outside [Zero E]
    (ht : t ∉ {v | ∀ j, 0 ≤ (bigOrthantChart ℓ hℓ).symm (v,1) j})
    (hr : ∀ y, r ≤ u y) (hc : HasCompactSupport ψ) :
    ∀ᶠ L : ℝ in atTop, ∀ y, ψ (u y - L • (bigOrthantChart ℓ hℓ).symm (t,1)) = 0 := by
  let w := (bigOrthantChart ℓ hℓ).symm (t,1)
  change ¬ ∀ j, 0 ≤ w j at ht
  push_neg at ht
  obtain ⟨j,hneg⟩ := ht
  obtain ⟨R,hR⟩ := (show IsCompact (tsupport ψ) from hc).exists_bound_of_continuousOn
    (continuous_apply j).continuousOn
  filter_upwards [eventually_gt_atTop ((R - r j) / -w j)] with L hL y
  by_contra hz
  have hm : u y - L • w ∈ tsupport ψ := subset_closure hz
  have hh : ‖(u y - L • w) j‖ ≤ R := hR _ hm
  rw [Real.norm_eq_abs,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hh
  have hL' := (div_lt_iff₀ (neg_pos.mpr hneg)).mp hL
  linarith only [hL',(abs_le.mp hh).2,hr y j]

theorem big_ray_ae [MeasurableSpace Y] {φ : Y → ℂ} {f : (Fin (n+1) → ℝ) → ℝ}
    (ν : Measure (Fin n → ℝ)) [ν.IsAddHaarMeasure] {μ : Measure Y} {c : ℂ}
    (hr : ∀ y, r ≤ u y) (hc : HasCompactSupport f)
    (ht : Tendsto (fun z => ∫ y, φ y * (f (u y - z) : ℂ) ∂μ) atTop (𝓝 c)) :
    ∀ᵐ t ∂ν, Tendsto (fun L : ℝ =>
      ∫ y, φ y * (f (u y - L • (bigOrthantChart ℓ hℓ).symm (t,1)) : ℂ) ∂μ) atTop
      (𝓝 ({v | ∀ j, 0 ≤ (bigOrthantChart ℓ hℓ).symm (v,1) j}.indicator (fun _ => c) t)) := by
  let S := {v | ∀ j, 0 ≤ (bigOrthantChart ℓ hℓ).symm (v,1) j}
  have hnull : ∀ᵐ t ∂ν, t ∉ frontier S := by
    rw [ae_iff]
    simpa [S] using big_ray_frontier ℓ hℓ ν
  filter_upwards [hnull] with v hv
  by_cases h : v ∈ S
  · rw [indicator_of_mem h]
    have hi : v ∈ interior S := by
      by_contra hn
      exact hv ⟨subset_closure h,hn⟩
    exact ht.comp (big_ray_tendsto ℓ hℓ hi)
  rw [indicator_of_not_mem h]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [big_ray_outside ℓ hℓ h hr hc] with L hL
  simp only [hL,Complex.ofReal_zero,mul_zero,integral_zero]

end Manin
