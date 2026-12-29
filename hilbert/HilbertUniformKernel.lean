import HilbertDisjointWindows
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! §24, Hexagon v1, lines 5495–5530. From an integrable compact-pair
majorant on the group obtain local uniform absolute convergence, continuity,
and the pointwise spectral identity for right convolution. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [OpensMeasurableSpace G] {μ : Measure G} {f : G → ℂ}

omit [IsTopologicalGroup G] in
/-- The singleton pair (1,1) gives integrability of the original test. -/
theorem PairMajorant.integrable (h : PairMajorant μ f) (hf : Continuous f) : Integrable f μ := by
  obtain ⟨M,hM,hm⟩ := h {(1,1)} isCompact_singleton
  exact hM.mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun g => by simpa using hm (1,1) rfl g)

variable [LocallyCompactSpace G] [T2Space G] [MeasurableMul G]
    (Γ : Subgroup G) [DiscreteTopology Γ] [Countable Γ]
    [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

theorem period_absolute (h : PairMajorant μ f) (x y : G) :
    Summable (fun γ : Γ => ‖f (x⁻¹ * (γ • y))‖) := by
  obtain ⟨b,hb,hbound⟩ := window_majorant Γ h (C := {(x,y)}) isCompact_singleton
  exact .of_nonneg_of_le (fun _ => norm_nonneg _) (fun γ => hbound γ (x,y) rfl) hb

theorem period_uniform_absolute (h : PairMajorant μ f) :
    TendstoLocallyUniformly
      (fun t : Finset Γ => fun z : G × G => ∑ γ ∈ t, ‖f (z.1⁻¹ * (γ • z.2))‖)
      (fun z => ∑' γ : Γ, ‖f (z.1⁻¹ * (γ • z.2))‖) atTop := by
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro C hc
  obtain ⟨b,hb,hbound⟩ := window_majorant Γ h hc
  exact tendstoUniformlyOn_tsum (f := fun γ : Γ => fun z : G × G =>
    ‖f (z.1⁻¹ * (γ • z.2))‖) hb (fun γ z hz => by simpa using hbound γ z hz)

theorem period_uniform (h : PairMajorant μ f) :
    TendstoLocallyUniformly
      (fun t : Finset Γ => fun z : G × G => ∑ γ ∈ t, f (z.1⁻¹ * (γ • z.2)))
      (fun z => ∑' γ : Γ, f (z.1⁻¹ * (γ • z.2))) atTop := by
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro C hc
  obtain ⟨b,hb,hbound⟩ := window_majorant Γ h hc
  exact tendstoUniformlyOn_tsum (f := fun γ : Γ => fun z : G × G =>
    f (z.1⁻¹ * (γ • z.2))) hb hbound

theorem period_continuous (h : PairMajorant μ f) (hf : Continuous f) :
    Continuous (fun z : G × G => ∑' γ : Γ, f (z.1⁻¹ * (γ • z.2))) := by
  apply (period_uniform Γ h).continuous
  apply Eventually.of_forall
  intro t
  refine continuous_finset_sum _ fun γ _ => ?_
  exact hf.comp (continuous_fst.inv.mul (continuous_const.mul continuous_snd))

variable {Γ} {D : Set G} {Y : Type} {q : G → Y} [TopologicalSpace Y]
    [MeasurableSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [FirstCountableTopology Y] [OpensMeasurableSpace Y]
    {ν : Measure Y} [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]

/-- No summability, continuity of the geometric series, or compact-window
kernel formula is assumed here. The test and its group bound remain inputs. -/
theorem majorized_expansion
    {β X : Type} [Fintype β] [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    (hd : IsFundamentalDomain Γ D μ)
    (hq : MeasurePreserving q (μ.restrict D) ν)
    (sur : Function.Surjective q) (cq : Continuous q) (oq : IsOpenMap q)
    (fiber : ∀ x y, q x = q y ↔ ∃ γ : Γ, x = γ • y)
    (h : PairMajorant μ f) (hf : Continuous f)
    (R : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 2 ν)
    (right : ∀ (s : Set Y) (hs : IsCompact s), ∀ᵐ x ∂μ.restrict D,
      R (indicatorConstLp 2 hs.measurableSet (hs.measure_lt_top (μ := ν)).ne (1 : ℂ)) (q x) =
        ∫ g, f g * s.indicator (fun _ => (1 : ℂ)) (q (x * g)) ∂μ)
    (emb : X →ₗᵢ[ℂ] Lp ℂ 2 ν) (basis : OrthonormalBasis β ℂ X) (op : X →ₗ[ℂ] X)
    (action : ∀ v, R (emb v) = emb (op v))
    (kill : ∀ w, (∀ v, ⟪emb v, w⟫_ℂ = 0) → R w = 0)
    (evalAt : Y → X →ₗ[ℂ] ℂ)
    (rep : ∀ v, ∀ᵐ y ∂ν, emb v y = evalAt y v)
    (evalCont : ∀ v, Continuous (fun y => evalAt y v))
    (x y : G) :
    HasSum (fun γ : Γ => f (x⁻¹ * (γ • y)))
      (∑ j, evalAt (q x) (op (basis j)) * conj (evalAt (q y) (basis j))) := by
  exact group_expansion hd hq sur cq oq fiber (h.integrable hf) (period_continuous Γ h hf)
    R right emb basis op action kill evalAt rep evalCont x y (period_absolute Γ h x y).of_norm

end QuadraticTwists.Hilbert.Hecke
