import HilbertCoefficientWW

/-! §24, Hexagon 2612.06160v1, lines 5495–5530. The input from the
operator argument of Knightly–Li, Proposition 4.1, is annihilation on
the orthogonal complement. The identification of convolution on compact
indicators and continuity for the modified test remain separate inputs.
The proof below never pulls an ambient almost-everywhere equality back
to an axis. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace ENNReal

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]

/-- A different exceptional set of first coordinates is allowed for each
compact window. A single rectangle near a putative nonzero value suffices. -/
theorem compact_window_zero (D : Y × Y → ℂ) (hc : Continuous D)
    (hw : ∀ s : Set Y, IsCompact s → ∀ᵐ x ∂ν, (∫ y in s, D (x,y) ∂ν) = 0)
    (z : Y × Y) : D z = 0 := by
  rcases z with ⟨a,b⟩
  by_contra h
  have hd : 0 < ‖D (a,b)‖ := norm_pos_iff.mpr h
  have hn : {z | ‖D z - D (a,b)‖ < ‖D (a,b)‖ / 2} ∈ 𝓝 (a,b) := by
    apply (isOpen_lt (hc.sub continuous_const).norm continuous_const).mem_nhds
    simp [hd]
  obtain ⟨u,hu,v,hv,huv⟩ := mem_nhds_prod_iff.mp hn
  obtain ⟨s,hs,hb,hsv⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hv)
  obtain ⟨x,hx,he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (Measure.measure_pos_of_mem_nhds ν hu).ne' (ae_restrict_of_ae (hw s hs))
  have hμ : 0 < ν.real s := ENNReal.toReal_pos
    (Measure.measure_pos_of_mem_nhds ν (mem_interior_iff_mem_nhds.mp hb)).ne'
    hs.measure_lt_top.ne
  have hint : IntegrableOn (fun y => D (x,y)) s ν :=
    ContinuousOn.integrableOn_compact hs
      (hc.comp (continuous_const.prodMk continuous_id)).continuousOn
  haveI : IsFiniteMeasure (ν.restrict s) := ⟨by
    simpa using (hs.measure_lt_top (μ := ν))⟩
  have hh := norm_setIntegral_le_of_norm_le_const (f := fun y => D (x,y) - D (a,b))
    (hs.measure_lt_top (μ := ν)) (C := ‖D (a,b)‖ / 2)
    (fun y hy => le_of_lt (huv (show (x,y) ∈ u ×ˢ v from ⟨hx, interior_subset (hsv hy)⟩)))
  rw [integral_sub hint (integrable_const _), he, zero_sub, norm_neg, setIntegral_const,
    norm_smul, Real.norm_of_nonneg hμ.le] at hh
  nlinarith [mul_pos hμ hd]

variable {β X : Type} [Fintype β] [NormedAddCommGroup X] [InnerProductSpace ℂ X]

/-- Orthogonal projection followed by the restriction of convolution.
The basis spans the full invariant space, including zero multipliers. -/
theorem invariant_projection {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ι : X →ₗᵢ[ℂ] H) (basis : OrthonormalBasis β ℂ X)
    (R : H →ₗ[ℂ] H) (op : X →ₗ[ℂ] X)
    (action : ∀ v, R (ι v) = ι (op v))
    (kill : ∀ w, (∀ v, ⟪ι v, w⟫_ℂ = 0) → R w = 0)
    (f : H) : R f = ι (op (∑ j, ⟪ι (basis j), f⟫_ℂ • basis j)) := by
  let p := ∑ j, ⟪ι (basis j), f⟫_ℂ • basis j
  have hor : ∀ j, ⟪ι (basis j), f - ι p⟫_ℂ = 0 := by
    intro j
    rw [inner_sub_right, ι.inner_map_map, basis.orthonormal.inner_right_fintype
      (fun k => ⟪ι (basis k), f⟫_ℂ) j, sub_self]
  have h := kill (f - ι p) (by
    intro v
    rw [← basis.sum_repr v, map_sum, sum_inner]
    simp only [map_smul, inner_smul_left, hor, mul_zero, Finset.sum_const_zero])
  rw [map_sub, action, sub_eq_zero] at h
  exact h

omit [LocallyCompactSpace Y] [ν.IsOpenPosMeasure] in
/-- A compact indicator pairs against the conjugate of the continuous
representative in the second variable. -/
theorem window_coefficient (ι : X →ₗᵢ[ℂ] Lp ℂ 2 ν) (evalAt : Y → X →ₗ[ℂ] ℂ)
    (rep : ∀ v, ∀ᵐ y ∂ν, ι v y = evalAt y v) (v : X)
    {s : Set Y} (hs : IsCompact s) :
    ⟪ι v, indicatorConstLp 2 hs.measurableSet (hs.measure_lt_top (μ := ν)).ne (1 : ℂ)⟫_ℂ =
      ∫ y in s, conj (evalAt y v) ∂ν := by
  rw [← inner_conj_symm, L2.inner_indicatorConstLp_one, integral_conj]
  exact congrArg _ (integral_congr_ae (ae_restrict_of_ae (rep v)))

/-- Pointwise spectral expansion from the action of the operator on compact
indicators. The integral representation is required only almost everywhere
in the first coordinate for each indicator separately. -/
theorem kernel_expansion (ι : X →ₗᵢ[ℂ] Lp ℂ 2 ν)
    (basis : OrthonormalBasis β ℂ X)
    (R : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ν) (op : X →ₗ[ℂ] X)
    (action : ∀ v, R (ι v) = ι (op v))
    (kill : ∀ w, (∀ v, ⟪ι v, w⟫_ℂ = 0) → R w = 0)
    (evalAt : Y → X →ₗ[ℂ] ℂ)
    (rep : ∀ v, ∀ᵐ y ∂ν, ι v y = evalAt y v)
    (evalCont : ∀ v, Continuous (fun y => evalAt y v))
    (kernel : Y × Y → ℂ) (cont : Continuous kernel)
    (conv : ∀ (s : Set Y) (hs : IsCompact s), ∀ᵐ x ∂ν,
      R (indicatorConstLp 2 hs.measurableSet (hs.measure_lt_top (μ := ν)).ne (1 : ℂ)) x =
        ∫ y in s, kernel (x,y) ∂ν)
    (z : Y × Y) :
    kernel z = ∑ j, evalAt z.1 (op (basis j)) * conj (evalAt z.2 (basis j)) := by
  let L := fun z : Y × Y => ∑ j, evalAt z.1 (op (basis j)) * conj (evalAt z.2 (basis j))
  have hL : Continuous L := continuous_finset_sum _ fun j _ =>
    ((evalCont (op (basis j))).comp continuous_fst).mul (Complex.continuous_conj.comp ((evalCont (basis j)).comp continuous_snd))
  apply sub_eq_zero.mp
  refine compact_window_zero (ν := ν) (fun p => kernel p - L p) (cont.sub hL) ?_ z
  intro s hs
  let f := indicatorConstLp 2 hs.measurableSet (hs.measure_lt_top (μ := ν)).ne (1 : ℂ)
  let p := ∑ j, ⟪ι (basis j), f⟫_ℂ • basis j
  filter_upwards [conv s hs, rep (op p)] with x hx hp
  have hk : IntegrableOn (fun y => kernel (x,y)) s ν :=
    ContinuousOn.integrableOn_compact hs
      (cont.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hl : IntegrableOn (fun y => L (x,y)) s ν :=
    ContinuousOn.integrableOn_compact hs
      (hL.comp (continuous_const.prodMk continuous_id)).continuousOn
  rw [integral_sub hk hl, sub_eq_zero, ← hx, invariant_projection ι basis R op action kill f, hp]
  unfold p L
  rw [map_sum, map_sum, integral_finset_sum]
  · refine Finset.sum_congr rfl ?_
    intro j _
    simp only [map_smul, smul_eq_mul, integral_const_mul]
    unfold f
    rw [mul_comm, window_coefficient ι evalAt rep (basis j) hs]
  · intro j _
    exact ContinuousOn.integrableOn_compact hs
      ((continuous_const (y := evalAt x (op (basis j)))).mul (Complex.continuous_conj.comp (evalCont (basis j)))).continuousOn

end QuadraticTwists.Hilbert.Hecke
