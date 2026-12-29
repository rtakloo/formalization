import HilbertAdjointClassQuotient
import HilbertHarmonicDeterminantCharacter

/-! §29, lines 6845–6855. Finite conductor from continuity. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField Finset Filter Topology IsDedekindDomain
open scoped Classical
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "A" => AdeleRing (𝓞 F) F
local notation "J" => Finset P × ℕ
local notation "I₀" => HeightOneSpectrum (𝓞 F)

def harmonicOpenLevel (j : J) (w : P) := if w ∈ j.1 then j.2 else 0

theorem harmonic_open_values (x : J → Aˣ)
    (real : ∀ j v, mellinRealUnit v (x j) = 1)
    (ray : ∀ j, adjointRayIdele (harmonicOpenLevel j) (x j)) :
    Tendsto (fun j => (x j).val) atTop (𝓝 1) := by
  have mem (j : J) (v : I₀) : (x j).val.2 v ∈ v.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    apply le_of_eq
    apply (adjoint_norm_one_iff v _).mp
    rw [← FinitePlace.maximalIdeal_mk v]
    exact ((ray j).2 (FinitePlace.mk v)).1
  have loc (v : I₀) : Tendsto (fun j => (x j).val.2 v) atTop (𝓝 1) := by
    rw [← FinitePlace.maximalIdeal_mk v]
    let w := FinitePlace.mk v
    have hq : 1 < (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ) := by
      exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
    have hs : Tendsto (fun j : J => j.2) atTop atTop :=
      tendsto_atTop.2 fun n => (eventually_ge_atTop ((∅,n) : J)).mono fun _ h => h.2
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (zero_le_one.trans hq.le))
        (inv_lt_one_of_one_lt₀ hq)).comp hs)
    filter_upwards [eventually_ge_atTop (({w},0) : J)] with j hj
    have h := ((ray j).2 w).2
    rw [harmonicOpenLevel,if_pos (hj.1 (mem_singleton_self _))] at h
    exact h
  let y := fun j (v : I₀) => (⟨(x j).val.2 v,mem j v⟩ : v.adicCompletionIntegers F)
  have hy : Tendsto y atTop (𝓝 1) := tendsto_pi_nhds.mpr fun v =>
    tendsto_subtype_rng.mpr (loc v)
  have arch (j) : (x j).val.1 = 1 := by
    funext v
    apply (archCoord v).injective
    change archCoord v ((x j).val.1 v) = archCoord v 1
    rw [map_one]
    exact congrArg Units.val (real j v)
  refine Tendsto.prodMk_nhds ?_ ?_
  · simpa only [arch] using (tendsto_const_nhds (x:=(1:InfiniteAdeleRing F)) (f:=atTop (α:=J)))
  exact (RestrictedProduct.isEmbedding_structureMap (R:=fun v : I₀ => v.adicCompletion F)
    («A»:=fun v => ↑(v.adicCompletionIntegers F)) (𝓕:=cofinite)).continuous.continuousAt.tendsto.comp hy

theorem harmonic_open_ray (χ : mellinClass F →* ℂˣ)
    (hc : Continuous χ) (hs : ∀ x, χ x ^ 2 = 1) :
    ∃ (T : Finset P) (n : P → ℕ), (∀ w ∉ T, n w = 0) ∧
      ∀ y : Aˣ, adjointRayIdele n y → χ (y : mellinClass F) = 1 := by
  let ψ : Aˣ →* ℂˣ := χ.comp
    (QuotientGroup.mk' (Units.map (algebraMap F A).toMonoidHom).range)
  have cp : Continuous ψ := hc.comp QuotientGroup.continuous_mk
  by_contra bad
  have fail (j : J) : ∃ y : Aˣ, (∀ v, mellinRealUnit v y = 1) ∧
      adjointRayIdele (harmonicOpenLevel j) y ∧ ψ y ≠ 1 := by
    by_contra! h
    refine bad ⟨j.1,harmonicOpenLevel j,fun w hw => if_neg hw,?_⟩
    intro y hy
    let u := fun v => mellinRealUnit v y
    let r := fun v => Units.mk0 (Real.sqrt (u v).val) (Real.sqrt_pos.mpr (hy.1 v)).ne'
    have sqr : r ^ 2 = u := by
      funext v
      apply Units.ext
      change ((r v)^2).val = _
      rw [Units.val_pow_eq_pow_val]
      exact Real.sq_sqrt (hy.1 v).le
    have hz : ψ (harmonicInfinity u) = 1 := by
      rw [← sqr,map_pow,map_pow]
      exact hs _
    have re (v) : mellinRealUnit v ((harmonicInfinity u)⁻¹ * y) = 1 := by
      rw [adjoint_real_div,harmonic_infinity_real]
      exact inv_mul_cancel _
    have hh := h ((harmonicInfinity u)⁻¹ * y) re (by
      refine ⟨fun v => by rw [re,Units.val_one]; exact zero_lt_one,?_⟩
      intro w
      rw [adjoint_finite_div,harmonic_infinity_finite,inv_one,one_mul]
      exact hy.2 w)
    rw [map_mul,map_inv,hz,inv_one,one_mul] at hh
    exact hh
  choose x real ray ne using fail
  have real' (j v) : mellinRealUnit v (x j)⁻¹ = 1 := by
    unfold mellinRealUnit at real ⊢
    rw [map_inv,real,inv_one]
  have ray' (j) : adjointRayIdele (harmonicOpenLevel j) (x j)⁻¹ :=
    (adjointRayIdeles (harmonicOpenLevel j)).inv_mem (ray j)
  have ht : Tendsto x atTop (𝓝 1) := by
    apply Units.isEmbedding_embedProduct.tendsto_nhds_iff.mpr
    exact (harmonic_open_values x real ray).prodMk_nhds
      (MulOpposite.continuous_op.continuousAt.tendsto.comp
        (harmonic_open_values (fun j => (x j)⁻¹) real' ray'))
  have ct : Tendsto (fun j => (ψ (x j)).val) atTop (𝓝 1) := by
    have hh := (Units.continuous_val.comp cp).continuousAt.tendsto.comp ht
    simpa only [Function.comp_def,map_one,Units.val_one] using hh
  have minus (j) : (ψ (x j)).val = -1 := by
    have hsq : ψ (x j) ^ 2 = 1 := hs _
    have he := congrArg Units.val hsq
    rw [Units.val_pow_eq_pow_val,Units.val_one] at he
    exact (sq_eq_one_iff.mp he).resolve_left (fun h => ne j (Units.ext h))
  have hm : Tendsto (fun j => (ψ (x j)).val) atTop (𝓝 (-1)) := by
    simp only [minus]
    exact tendsto_const_nhds
  have := tendsto_nhds_unique ct hm
  norm_num at this

end QuadraticTwists.Hilbert.Hecke
