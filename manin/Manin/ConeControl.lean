import Manin.Slice
import Manin.SlabLimits

/-!
# Compact control from (1.6)

In §4, p. 31 of arXiv:2612.37749v1, both the limiting slice and the scaled
multiheights must stay in one compact set. We work on the continuous dual
of a finite-dimensional real normed space, with no polyhedral hypothesis
beyond the supplied translated-cone inclusion.
-/

namespace Manin

open MeasureTheory Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The bound for the whole dual cone, including functionals vanishing at a.
The latter must be zero, so normalization by their value is unnecessary. -/
theorem norm_le_of_nonneg_on_ball {a : E} {r : ℝ} (hr : 0 < r) {t : E →L[ℝ] ℝ}
    (ht : ∀ y ∈ Metric.closedBall a r, 0 ≤ t y) : ‖t‖ ≤ t a / r := by
  have hta := ht a (Metric.mem_closedBall_self hr.le)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg hta hr.le) fun x hx => ?_
  have hplus := ht (a + r • x) (by
    simp [Metric.mem_closedBall, dist_eq_norm, norm_smul, hx, abs_of_pos hr])
  have hminus := ht (a - r • x) (by
    simp [Metric.mem_closedBall, dist_eq_norm, norm_smul, hx, abs_of_pos hr])
  rw [map_add, map_smul, smul_eq_mul] at hplus
  rw [map_sub, map_smul, smul_eq_mul] at hminus
  rw [Real.norm_eq_abs, abs_le, neg_le, le_div_iff₀ hr, le_div_iff₀ hr]
  constructor <;> linarith

variable {P A : Type*} [MeasurableSpace A] [MeasurableSpace (E →L[ℝ] ℝ)]

/-- Equation (1.6), the second assertion of Lemma 1.3. -/
def TranslatedConeSupport (D : CountingData P A (E →L[ℝ] ℝ)) (C : Set E) : Prop :=
  ∃ t₀ : E →L[ℝ] ℝ, ∀ x y, y ∈ C → 0 ≤ (D.multiheight x - t₀) y

/-- Last step of Lemma 1.3. A common translate follows from the separate
lower bounds for finitely many effective generators. We allow closure of
their nonnegative span. The positive functional and bounds remain inputs. -/
theorem translatedConeSupport_of_generator_bounds
    {D : CountingData P A (E →L[ℝ] ℝ)} {C : Set E} {S : Finset E}
    (hgen : C ⊆ closure {y | ∃ c : E → ℝ, (∀ g ∈ S, 0 ≤ c g) ∧ y = ∑ g ∈ S, c g • g})
    (hpos : ∃ p : E →L[ℝ] ℝ, ∀ g ∈ S, 0 < p g)
    (hlow : ∀ g ∈ S, ∃ L : ℝ, ∀ x, L ≤ D.multiheight x g) :
    TranslatedConeSupport D C := by
  obtain ⟨p, hp⟩ := hpos
  have common : ∀ᶠ m : ℝ in atTop, ∀ g ∈ S, ∀ x, (-m) * p g ≤ D.multiheight x g := by
    rw [eventually_all_finset]
    intro g hg
    obtain ⟨L, hL⟩ := hlow g hg
    filter_upwards [eventually_ge_atTop (-L / p g)] with m hm x
    rw [neg_mul]
    exact (neg_le.mp ((div_le_iff₀ (hp g hg)).mp hm)).trans (hL x)
  obtain ⟨m, hm⟩ := common.exists
  refine ⟨(-m) • p, fun x y hy => ?_⟩
  let t := D.multiheight x - (-m) • p
  have ht : ∀ g ∈ S, 0 ≤ t g := by
    intro g hg
    simpa only [t, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, sub_nonneg] using hm g hg x
  refine closure_minimal ?_ (isClosed_le continuous_const t.continuous) (hgen hy)
  rintro z ⟨c, hc, rfl⟩
  change 0 ≤ t (∑ g ∈ S, c g • g)
  rw [map_sum]
  refine Finset.sum_nonneg fun g hg => ?_
  rw [map_smul, smul_eq_mul]
  exact mul_nonneg (hc g hg) (ht g hg)

/-- The anticanonical height agrees with the chosen vector of logarithmic heights. -/
def LogHeightPairing (D : CountingData P A (E →L[ℝ] ℝ)) (a : E) : Prop :=
  ∀ x, D.multiheight x a = Real.log (D.height x)

/-- Support of the measure in (2), without asserting its normalization. -/
def SliceSupport (D : CountingData P A (E →L[ℝ] ℝ)) (C : Set E) (a : E) : Prop :=
  ∀ᵐ v ∂D.sigma, v ∈ dualSlice C a

/-- The same compact set works for every B ≥ 2 and almost every slice point.
We allow either sign of the displacement t₀(a). -/
theorem compactControl_of_translatedCone [FiniteDimensional ℝ E]
    {D : CountingData P A (E →L[ℝ] ℝ)} {C : Set E} {a : E}
    (ha : a ∈ interior C) (hcone : TranslatedConeSupport D C) (hh : LogHeightPairing D a)
    (hσ : SliceSupport D C a) : CompactControl D := by
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp ha)
  obtain ⟨t₀, ht⟩ := hcone
  let M := ‖t₀‖ + |t₀ a| / r
  have hM : 0 ≤ M := by unfold M; positivity
  let R := (Real.log 2)⁻¹ * M + 1 / r
  refine ⟨dualSlice C a ∪ Metric.closedBall 0 R,
    (isCompact_dualSlice ha).union (isCompact_closedBall _ _),
    hσ.mono (fun _ hv => Or.inl hv), ?_⟩
  intro B hB x hx
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_le_log (by norm_num) hB
  have hpos := h₂.trans_le hlog
  have hheight := Real.log_le_log (D.height_pos x) ((D.mem_window B x).mp hx)
  have hnorm := norm_le_of_nonneg_on_ball hr (t := D.multiheight x - t₀)
    (fun y hy => ht x y (hball hy))
  rw [ContinuousLinearMap.sub_apply, hh x] at hnorm
  have hgrowth : ‖D.multiheight x‖ ≤ M + Real.log B / r := by
    calc
      _ ≤ ‖D.multiheight x - t₀‖ + ‖t₀‖ := by
        simpa only [sub_add_cancel] using norm_add_le (D.multiheight x - t₀) t₀
      _ ≤ (Real.log B + |t₀ a|) / r + ‖t₀‖ := by
        refine add_le_add (hnorm.trans (div_le_div_of_nonneg_right ?_ hr.le)) le_rfl
        rw [sub_eq_add_neg]
        exact add_le_add hheight (neg_le_abs _)
      _ = _ := by unfold M; ring
  right
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (norm_smul_le (Real.log B)⁻¹ (D.multiheight x)).trans ?_
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  refine (mul_le_mul_of_nonneg_left hgrowth (inv_pos.mpr hpos).le).trans ?_
  rw [mul_add, ← mul_div_assoc, inv_mul_cancel₀ hpos.ne']
  exact add_le_add (mul_le_mul_of_nonneg_right (inv_anti₀ h₂ hlog) hM) le_rfl

end Manin
