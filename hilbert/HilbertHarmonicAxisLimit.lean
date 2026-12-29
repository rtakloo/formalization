import HilbertWhittakerBaire

/-! §29, lines 6751–6757. Passage from a common partial Kirillov norm
identity on approximations and their differences to the actual axis.
The coefficient may be complex, and may vanish. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Filter
open scoped Topology InnerProductSpace
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}

/-- A nonzero coefficient and the difference identity suffice for convergence
in L². The pointwise limit identifies the resulting class uniquely. -/
theorem harmonic_axis_lp_limit
    (g : ℕ → Lp ℂ 2 μ) (g₀ : Lp ℂ 2 μ) (W : ℕ → Lp ℂ 2 ν) (W₀ : Y → ℂ)
    (C : ℂ) (hC : C ≠ 0) (hg : Tendsto g atTop (𝓝 g₀))
    (hW : ∀ᵐ y ∂ν, Tendsto (fun n => W n y) atTop (𝓝 (W₀ y)))
    (diff : ∀ m n, (↑(‖g m - g n‖^2) : ℂ) = C * ↑(‖W m - W n‖^2)) :
    ∃ u : Lp ℂ 2 ν, Tendsto W atTop (𝓝 u) ∧ ⇑u =ᵐ[ν] W₀ := by
  have cauchy : CauchySeq W := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hpos : 0 < ‖C‖ * ε^2 := mul_pos (norm_pos_iff.mpr hC) (pow_pos hε _)
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hg.cauchySeq _
      (Real.sqrt_pos.mpr hpos)
    refine ⟨N,fun m hm n hn => ?_⟩
    have lt := pow_lt_pow_left₀ (hN m hm n hn) dist_nonneg (by decide : (2:ℕ) ≠ 0)
    have eq := congrArg (fun z : ℂ => ‖z‖) (diff m n)
    simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at eq
    rw [Real.sq_sqrt hpos.le,dist_eq_norm,eq] at lt
    rw [dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) hε.le]
    exact lt_of_mul_lt_mul_left lt (norm_nonneg _)
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete cauchy
  obtain ⟨s,hs,ha⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  refine ⟨u,hu,?_⟩
  filter_upwards [ha,hW] with y hy hw
  exact tendsto_nhds_unique hy (hw.comp hs.tendsto_atTop)

/-- Compute the Hilbert norm on any chosen representative. -/
theorem harmonic_axis_lp_integral (u : Lp ℂ 2 ν) (f : Y → ℂ) (hf : ⇑u =ᵐ[ν] f) :
    (↑(‖u‖^2) : ℂ) = ↑(∫ y, ‖f y‖^2 ∂ν) := by
  calc
    _ = ⟪u,u⟫_ℂ := by
      rw [Complex.ofReal_pow]
      exact (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) u).symm
    _ = _ := by
      rw [L2.inner_def,← integral_complex_ofReal]
      refine integral_congr_ae ?_
      filter_upwards [hf] with y hy
      rw [hy,Complex.ofReal_pow]
      exact inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (f y)

/-- No integrability assumption on the limiting axis is needed. In the
zero-coefficient case only the global norm is forced to vanish. -/
theorem harmonic_axis_norm_limit
    (g : ℕ → Lp ℂ 2 μ) (g₀ : Lp ℂ 2 μ) (W : ℕ → Lp ℂ 2 ν) (W₀ : Y → ℂ)
    (C : ℂ) (hg : Tendsto g atTop (𝓝 g₀))
    (hW : ∀ᵐ y ∂ν, Tendsto (fun n => W n y) atTop (𝓝 (W₀ y)))
    (law : ∀ n, (↑(‖g n‖^2) : ℂ) = C * ↑(‖W n‖^2))
    (diff : ∀ m n, (↑(‖g m - g n‖^2) : ℂ) = C * ↑(‖W m - W n‖^2)) :
    (↑(‖g₀‖^2) : ℂ) = C * ↑(∫ y, ‖W₀ y‖^2 ∂ν) := by
  have left : Tendsto (fun n => (↑(‖g n‖^2) : ℂ)) atTop (𝓝 (↑(‖g₀‖^2) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (hg.norm.pow 2)
  by_cases hC : C = 0
  · subst C
    rw [zero_mul]
    exact tendsto_nhds_unique_of_eventuallyEq left tendsto_const_nhds
      (Eventually.of_forall fun n => (law n).trans (zero_mul _))
  obtain ⟨u,hu,ha⟩ := harmonic_axis_lp_limit g g₀ W W₀ C hC hg hW diff
  have right : Tendsto (fun n => (↑(‖W n‖^2) : ℂ)) atTop (𝓝 (↑(‖u‖^2) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (hu.norm.pow 2)
  rw [← harmonic_axis_lp_integral u W₀ ha]
  exact tendsto_nhds_unique_of_eventuallyEq left (tendsto_const_nhds.mul right)
    (Eventually.of_forall law)

/-- Version for actual global and axis functions. All identities on
approximants are integrals of the supplied pointwise representatives. -/
theorem harmonic_axis_integral_limit
    (g : ℕ → X → ℂ) (g₀ : X → ℂ) (W : ℕ → Y → ℂ) (W₀ : Y → ℂ)
    (C : ℂ) (mg : ∀ n, MemLp (g n) 2 μ) (mg₀ : MemLp g₀ 2 μ)
    (mW : ∀ n, MemLp (W n) 2 ν)
    (hg : Tendsto (fun n => (mg n).toLp (g n)) atTop (𝓝 (mg₀.toLp g₀)))
    (hW : ∀ᵐ y ∂ν, Tendsto (fun n => W n y) atTop (𝓝 (W₀ y)))
    (law : ∀ n, (↑(∫ x, ‖g n x‖^2 ∂μ) : ℂ) = C * ↑(∫ y, ‖W n y‖^2 ∂ν))
    (diff : ∀ m n, (↑(∫ x, ‖g m x - g n x‖^2 ∂μ) : ℂ) =
      C * ↑(∫ y, ‖W m y - W n y‖^2 ∂ν)) :
    (↑(∫ x, ‖g₀ x‖^2 ∂μ) : ℂ) = C * ↑(∫ y, ‖W₀ y‖^2 ∂ν) := by
  rw [← harmonic_axis_lp_integral _ _ mg₀.coeFn_toLp]
  refine harmonic_axis_norm_limit _ _ (fun n => (mW n).toLp (W n)) W₀ C hg ?_ ?_ ?_
  · have rep : ∀ᵐ y ∂ν, ∀ n, (mW n).toLp (W n) y = W n y :=
      ae_all_iff.mpr fun n => (mW n).coeFn_toLp
    filter_upwards [rep,hW] with y hy ht
    exact ht.congr' (Eventually.of_forall fun n => (hy n).symm)
  · intro n
    rw [harmonic_axis_lp_integral _ _ (mg n).coeFn_toLp,
      harmonic_axis_lp_integral _ _ (mW n).coeFn_toLp]
    exact law n
  intro m n
  rw [← MemLp.toLp_sub (mg m) (mg n),← MemLp.toLp_sub (mW m) (mW n),
    harmonic_axis_lp_integral _ _ ((mg m).sub (mg n)).coeFn_toLp,
    harmonic_axis_lp_integral _ _ ((mW m).sub (mW n)).coeFn_toLp]
  exact diff m n

end QuadraticTwists.Hilbert.Hecke
