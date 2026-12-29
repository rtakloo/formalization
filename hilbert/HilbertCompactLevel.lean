import HilbertLevelAverage

/-! §23. One compact-open indicator works simultaneously for every
representation. Positive volume is used for normalization and the
projection statement, not for the identity of the defining integrals. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory LinearMap
variable (D : TestDual)

def normalizedLevelTest (K : Set D.G) : D.G → ℂ :=
  K.indicator (fun _ => ((D.μ.real K)⁻¹:ℝ))

theorem compact_level_smooth (K : Set D.G) (ho : IsOpen K) (hc : IsCompact K) :
    SmoothTest D (normalizedLevelTest D K) := by
  unfold normalizedLevelTest
  refine ⟨?_,HasCompactSupport.of_support_subset_isCompact hc Set.support_indicator_subset⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  by_cases hg : g ∈ K
  · filter_upwards [ho.mem_nhds hg] with y hy
    rw [Set.indicator_of_mem hy,Set.indicator_of_mem hg]
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hg] with y hy
  rw [Set.indicator_of_not_mem hy,Set.indicator_of_not_mem hg]

theorem compact_level_action (K : Set D.G) (hc : IsCompact K) (σ : D.Ω) (v : D.X σ) :
    (∫ g, normalizedLevelTest D K g • D.ρ σ g v ∂D.μ) =
      (D.μ.real K)⁻¹ • ∫ g in K, D.ρ σ g v ∂D.μ := by
  unfold normalizedLevelTest
  rw [← Set.indicator_smul_left K (fun _ => (((D.μ.real K)⁻¹:ℝ):ℂ))
    (fun g => D.ρ σ g v),integral_indicator hc.measurableSet,integral_smul,Complex.coe_smul]

theorem compact_level_test (K : Set D.G) (ho : IsOpen K) (hc : IsCompact K)
    (E : FamilyOp D)
    (he : ∀ σ v, E σ v = (D.μ.real K)⁻¹ • ∫ g in K, D.ρ σ g v ∂D.μ) :
    E ∈ testSpace D :=
  ⟨normalizedLevelTest D K,compact_level_smooth D K ho hc,
    fun σ v => (he σ v).trans (compact_level_action D K hc σ v).symm⟩

theorem level_average_test (L : Subgroup D.G)
    (ho : IsOpen (L : Set D.G)) (hc : IsCompact (L : Set D.G))
    (hv : 0 < D.μ.real L) :
    ∃ (f : D.G → ℂ) (hf : SmoothTest D f), (∫ g, f g ∂D.μ) = 1 ∧
      ∀ σ, let A := testAction D.μ (D.ρ σ) f (smooth_integrable D hf σ)
           A = levelAverage D L hc σ ∧ range A = invariantSpace D L σ ∧
           A.IsSymmetric ∧ IsIdempotentElem A := by
  refine ⟨normalizedLevelTest D L,compact_level_smooth D _ ho hc,?_,?_⟩
  · rw [normalizedLevelTest,integral_indicator_const _ hc.measurableSet,Complex.real_smul,
      ← Complex.ofReal_mul,mul_inv_cancel₀ hv.ne',Complex.ofReal_one]
  intro σ A
  have e : A = levelAverage D L hc σ := by
    ext v
    exact compact_level_action D _ hc σ v
  rw [e]
  refine ⟨rfl,level_range D L hc hv σ,level_symmetric D L hc hv σ,?_⟩
  unfold IsIdempotentElem
  ext v
  exact level_id D L hc hv σ _ (level_mem D L hc σ v)

end QuadraticTwists.Hilbert.Hecke
