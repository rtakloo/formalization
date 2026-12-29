import HilbertKirillovAverages

/-! §23. Simultaneously realize compact real Kirillov multipliers.
Only the action on a specified vector is required when moving the
twisted projection line back to the unit-shell line. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
local notation "μv" => localHaar w.maximalIdeal
attribute [local instance] localMeas localBorel localProper hHaar
variable (D : TestDual) (ψ : fieldAt w → ℂ) (P : KirillovAction w D ψ)

structure RealizedMask (f : K → ℂ) (M : FamilyOp D) : Prop where
  common : twoSidedAverage D M
  symmetric : ∀ σ, (M σ).IsSymmetric
  vector : ∀ σ (u v : D.X σ), (∀ᵐ x ∂P.ν, f x * P.W σ u x = P.W σ v x) → M σ u = v

theorem realize_kernel (hψ : BallConductor (F:=F) w ψ 0) (f : K → ℂ)
    (hr : ∀ x, conj (f x) = f x)
    (g : K → ℂ) (hg : Continuous g) (hc : HasCompactSupport g)
    (he : ∀ x, (∫ y, g y * ψ (x*y) ∂μv) = f x) :
    RealizedMask w D ψ P f (unipotentAverage w D ψ P g hg hc) := by
  have h := unipotent_coefficient w D ψ P g hg hc hψ f he
  refine ⟨unipotent_average w D ψ P g hg hc,?_,?_⟩
  · intro σ a b
    rw [← inner_conj_symm,h,h,← integral_conj]
    apply integral_congr_ae
    filter_upwards with x
    simp only [map_mul,hr,starRingEnd_self_apply]
    ring
  intro σ u v hv
  apply ext_inner_left ℂ
  intro a
  rw [h,P.iso]
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  rw [← hx]
  ring

theorem realize_mask (hψ : BallConductor (F:=F) w ψ 0) (f : K → ℂ)
    (hf : IsLocallyConstant f) (hs : ∀ x, f x ≠ 0 → ‖x‖ ≤ 1)
    (hr : ∀ x, conj (f x) = f x) :
    ∃ M, RealizedMask w D ψ P f M := by
  obtain ⟨g,hg,hc,he⟩ := mask_inversion w hψ f hf hs
  exact ⟨_,realize_kernel w D ψ P hψ f hr g hg hc he⟩

theorem unit_indicator_lc : IsLocallyConstant ((unitShell w).indicator (fun _ => (1:ℂ))) := by
  have ha := IsUltrametricDist.isOpen_sphere (0:K) (one_ne_zero : (1:ℝ) ≠ 0)
  have he : unitShell w = Metric.sphere (0:K) 1 := by
    ext x
    simp [unitShell,Metric.mem_sphere,dist_zero_right]
  rw [he,IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hx : x ∈ Metric.sphere (0:K) 1
  · filter_upwards [ha.mem_nhds hx] with y hy
    rw [Set.indicator_of_mem hx,Set.indicator_of_mem hy]
  filter_upwards [Metric.isClosed_sphere.isOpen_compl.mem_nhds
    (show x ∈ (Metric.sphere (0:K) 1)ᶜ from hx)] with y hy
  rw [Set.indicator_of_not_mem hx,Set.indicator_of_not_mem (show y ∉ Metric.sphere (0:K) 1 from hy)]

def unitIndicator (x : K) := (unitShell w).indicator (fun _ => (1:ℂ)) x

/-- Additive probability density on the ball of radius qʳ. -/
def ballDensity (r : ℕ) : K → ℂ :=
  (Metric.closedBall (0:K) (q^r)).indicator (fun _ => (↑(q^r):ℂ)⁻¹)

theorem ball_density_regular (r : ℕ) :
    Continuous (ballDensity w r) ∧ HasCompactSupport (ballDensity w r) := by
  have hq : 0 < q := by
    exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have hb : IsClopen (Metric.closedBall (0:K) (q^r)) :=
    ⟨Metric.isClosed_closedBall,IsUltrametricDist.isOpen_closedBall _ (pow_pos hq r).ne'⟩
  exact ⟨hb.continuous_indicator continuous_const,HasCompactSupport.intro
    (isCompact_closedBall (0:K) (q^r)) (fun _ hy => Set.indicator_of_not_mem hy _)⟩

theorem ball_density_transform (hψ : BallConductor (F:=F) w ψ 0) (r : ℕ) (x : K) :
    (∫ y, ballDensity w r y * ψ (x*y) ∂μv) = if ‖x‖ ≤ (q^r)⁻¹ then 1 else 0 := by
  have hq : 0 < q := by
    exact_mod_cast zero_lt_one.trans (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have hn : (↑(q^r):ℂ) ≠ 0 := by exact_mod_cast (pow_pos hq r).ne'
  simp only [ballDensity,← Set.indicator_mul_left _ _ (fun y => ψ (x*y))]
  rw [integral_indicator Metric.isClosed_closedBall.measurableSet,integral_const_mul,
    inverse_ball w hψ]
  split
  · exact inv_mul_cancel₀ hn
  exact mul_zero _

theorem ball_difference (hψ : BallConductor (F:=F) w ψ 0) (x : K) :
    (∫ y, (ballDensity w 0 - ballDensity w 1) y * ψ (x*y) ∂μv) = unitIndicator w x := by
  have hi (r) : Integrable (fun y => ballDensity w r y * ψ (x*y)) μv :=
    ((ball_density_regular w r).1.mul ((conductor_character w hψ).1.comp
      (continuous_const.mul continuous_id'))).integrable_of_hasCompactSupport
        ((ball_density_regular w r).2.mul_right)
  simp only [Pi.sub_apply,sub_mul]
  rw [integral_sub (hi 0) (hi 1),ball_density_transform w ψ hψ,ball_density_transform w ψ hψ,
    pow_zero,inv_one,pow_one,unitIndicator,shell_diff]
  have hq : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  simp only [Set.indicator,Set.mem_diff,Metric.mem_closedBall,dist_zero_right]
  by_cases hx : ‖x‖ ≤ q⁻¹
  · simp [hx,hx.trans hq.le]
  simp [hx]

theorem unit_average (hψ : BallConductor (F:=F) w ψ 0) :
    ∃ U, RealizedMask w D ψ P (unitIndicator w) U ∧
      ∀ σ v, U σ v =
        (∫ y in Metric.closedBall (0:K) 1, D.ρ σ (P.N y) v ∂μv) -
        (↑q:ℂ)⁻¹ • ∫ y in Metric.closedBall (0:K) q, D.ρ σ (P.N y) v ∂μv := by
  have hr (x) : conj (unitIndicator w x) = unitIndicator w x := by
    by_cases hx : x ∈ unitShell w <;> simp [unitIndicator,hx]
  have hg := (ball_density_regular w 0).1.sub (ball_density_regular w 1).1
  have hc : HasCompactSupport (ballDensity w 0 - ballDensity w 1) := by
    rw [sub_eq_add_neg]
    exact (ball_density_regular w 0).2.add (ball_density_regular w 1).2.neg'
  refine ⟨_,realize_kernel w D ψ P hψ _ hr _ hg hc (ball_difference w ψ hψ),?_⟩
  intro σ v
  have hi (r) := unipotent_integrable w D ψ P _ (ball_density_regular w r).1
    (ball_density_regular w r).2 σ v
  change (∫ y, (ballDensity w 0 - ballDensity w 1) y • D.ρ σ (P.N y) v ∂μv) = _
  simp only [Pi.sub_apply,sub_smul]
  rw [integral_sub (hi 0) (hi 1)]
  simp only [ballDensity,← Set.indicator_smul_apply_left _ _ (fun y => D.ρ σ (P.N y) v),
    integral_indicator Metric.isClosed_closedBall.measurableSet,
    integral_smul,pow_zero,pow_one,Complex.ofReal_one,inv_one,one_smul]

theorem realize_unit (hψ : BallConductor (F:=F) w ψ 0) :
    ∃ U, RealizedMask w D ψ P (unitIndicator w) U := by
  obtain ⟨U,hu,_⟩ := unit_average w D ψ P hψ
  exact ⟨U,hu⟩

theorem realize_twist (hψ : BallConductor (F:=F) w ψ 0)
    (χ : K → ℂ) (hc : IsLocallyConstant ((unitShell w).indicator χ))
    (hr : ∀ x ∈ unitShell w, conj (χ x) = χ x)
    (h : ∀ σ, D.X σ) (hh : ∀ σ, ∀ᵐ x ∂P.ν, P.W σ (h σ) x = unitIndicator w x)
    (twist : D.Ω → D.Ω) (V : ∀ σ, D.X σ ≃ₗᵢ[ℂ] D.X (twist σ))
    (hw : ∀ σ v, ∀ᵐ x ∂P.ν, P.W (twist σ) (V σ v) x = χ x * P.W σ v x) :
    ∃ M : FamilyOp D, twoSidedAverage D M ∧ (∀ σ, (M σ).IsSymmetric) ∧
      ∀ σ, M σ ((V σ).symm (h (twist σ))) = h σ := by
  have hs (x) (hx : (unitShell w).indicator χ x ≠ 0) : ‖x‖ ≤ 1 := by
    have h' : x ∈ unitShell w := by
      by_contra hn
      exact hx (Set.indicator_of_not_mem hn _)
    exact (show ‖x‖ = 1 from h').le
  have he (x) : conj ((unitShell w).indicator χ x) = (unitShell w).indicator χ x := by
    by_cases hx : x ∈ unitShell w
    · rw [Set.indicator_of_mem hx,hr x hx]
    rw [Set.indicator_of_not_mem hx,map_zero]
  obtain ⟨M,hM⟩ := realize_mask w D ψ P hψ _ hc hs he
  refine ⟨M,hM.common,hM.symmetric,fun σ => hM.vector _ _ _ ?_⟩
  filter_upwards [hw σ ((V σ).symm (h (twist σ))),hh σ,hh (twist σ)] with x hv h0 h1
  rw [LinearIsometryEquiv.apply_symm_apply,h1] at hv
  rw [h0]
  by_cases hx : x ∈ unitShell w
  · rw [Set.indicator_of_mem hx,hv]
  simp [unitIndicator,hx]

/-- The identity M P_{V⁻¹h′} M = P_h in the convention that the
inner product is linear in its second argument. The algebraic identity
holds even without requiring the vectors to have norm one. -/
theorem twist_projection {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (M : X →ₗ[ℂ] X) (hs : M.IsSymmetric) (u h : X) (hm : M u = h) (v : X) :
    M (inner (𝕜:=ℂ) u (M v) • u) = inner (𝕜:=ℂ) h v • h := by
  rw [map_smul,← hs u,hm]

theorem realize_twist_projection (hψ : BallConductor (F:=F) w ψ 0)
    (χ : K → ℂ) (hc : IsLocallyConstant ((unitShell w).indicator χ))
    (hr : ∀ x ∈ unitShell w, conj (χ x) = χ x)
    (h : ∀ σ, D.X σ) (hh : ∀ σ, ∀ᵐ x ∂P.ν, P.W σ (h σ) x = unitIndicator w x)
    (twist : D.Ω → D.Ω) (V : ∀ σ, D.X σ ≃ₗᵢ[ℂ] D.X (twist σ))
    (hw : ∀ σ v, ∀ᵐ x ∂P.ν, P.W (twist σ) (V σ v) x = χ x * P.W σ v x) :
    ∃ M : FamilyOp D, twoSidedAverage D M ∧ (∀ σ, (M σ).IsSymmetric) ∧
      ∀ σ v, M σ ((V σ).symm (inner (𝕜:=ℂ) (h (twist σ)) (V σ (M σ v)) • h (twist σ))) =
        inner (𝕜:=ℂ) (h σ) v • h σ := by
  obtain ⟨M,ht,hs,hm⟩ := realize_twist w D ψ P hψ χ hc hr h hh twist V hw
  refine ⟨M,ht,hs,fun σ v => ?_⟩
  have e := (V σ).symm.inner_map_map (h (twist σ)) (V σ (M σ v))
  rw [LinearIsometryEquiv.symm_apply_apply] at e
  rw [map_smul,← e]
  exact twist_projection (M σ) (hs σ) _ _ (hm σ) v

end QuadraticTwists.Hilbert.Hecke
