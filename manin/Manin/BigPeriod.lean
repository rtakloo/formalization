import Manin.BigMean
import Manin.BigFixed
import Manin.NilUnfold
import Manin.NilSupport

/-! Proposition 11.2. Descend the continuous periodization of a unit
bump to the quotient. Its mean is exactly one for the quotient measure
obtained from the chosen fundamental domain. -/

namespace Manin

open MeasureTheory Filter Topology Set

variable {K X : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {Γ : Subgroup K} [Countable Γ] [DiscreteTopology Γ] [MeasurableSMul Γ K]
    {dg : Measure K} [IsFiniteMeasureOnCompacts dg] [SMulInvariantMeasure Γ K dg]
    {S : Set K} {x : K → X} {π : Measure X}
    (hΓ : IsClosed (Γ : Set K)) (hx : IsQuotientMap x)
    (hfib : ∀ g g', x g = x g' → ∃ γ : Γ, γ • g = g')
    (hd : IsFundamentalDomain Γ S dg) (hπ : π = (dg.restrict S).map x)

include hΓ hx hfib hd hπ

theorem big_period_quotient {ψ : K → ℝ} (hc : Continuous ψ) (hk : HasCompactSupport ψ)
    (hi : (∫ k, ψ k ∂dg) = 1) :
    ∃ F : X → ℝ, Continuous F ∧ (∫ z, F z ∂π) = 1 ∧
      ∀ g, F (x g) = periodize Γ ψ g := by
  obtain ⟨F,hF,he⟩ := exists_nil_periodization Γ hΓ hk hc hx hfib
  have h := nil_periodization_integral hd hx.continuous.measurable hπ
    (hc.integrable_of_hasCompactSupport hk) hF.aestronglyMeasurable he
  exact ⟨F,hF,h.2.symm.trans hi,he⟩

variable {ι : Type*} {Y : ι → Type*} [∀ v, MeasurableSpace (Y v)]
    [∀ v, TopologicalSpace (Y v)] {m : ∀ v, Measure (Y v)}
    {y : K → (∀ v, Y v)} {H : K → ℝ}

theorem big_period_of_mean (hm : BigLocalMean m dg π x y H)
    (v : ι) {f : Y v → ℝ} (hf : Continuous f) :
    BigPeriodLimit dg Γ H (fun B => dg.real {g | H g ≤ B})
      (fun g => f (y g v)) (∫ z, f z ∂m v) := by
  intro ψ hc hk _ hi
  obtain ⟨F,hF,h1,he⟩ := big_period_quotient hΓ hx hfib hd hπ hc hk hi
  have h := hm v f hf F hF
  rw [h1,one_mul] at h
  refine h.congr' (Eventually.of_forall fun B => ?_)
  simp only [ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,
    smul_eq_mul,he,measureReal_def,div_eq_mul_inv,mul_comm]

theorem big_rational_of_mean [T2Space K] [MeasurableMul K] [dg.IsMulLeftInvariant]
    [dg.IsOpenPosMeasure] {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {orbit : K → A} {W : ℝ → Finset Γ} {a L : ℝ} {b : ℕ}
    (hm : BigLocalMean m dg π x y H)
    (v : ι) [CompactSpace (Y v)] [T2Space (Y v)] [OpensMeasurableSpace (Y v)]
    [IsProbabilityMeasure (m v)] [Measure.OuterRegular (m v)]
    (hH : ∀ g, 0 < H g)
    (hr : LocalMetricRatios (fun g (_ : Unit) => Real.log (H g)) (fun g _ => orbit g))
    {act : K × Y v → Y v} (ha : Continuous act)
    (he : ∀ g k, y (g*k) v = act (k,y g v))
    (hw : ∀ B γ, γ ∈ W B ↔ H γ ≤ B)
    (hL : 0 < L)
    (hV : Tendsto (fun B => dg.real {g | H g ≤ B} / bigScale a b B) atTop (𝓝 L))
    {Z : Set (Y v)} (hZ : IsClosed Z) (hz : m v Z = 0)
    (keep : Γ → Prop) [DecidablePred keep] (hdel : ∀ γ : Γ, ¬ keep γ → y γ v ∈ Z) :
    Tendsto (fun B => (((W B).filter keep).card : ℝ) / dg.real {g | H g ≤ B})
      atTop (𝓝 1) := by
  refine big_fixed_remove (Γ := Γ) (W := W) (ξ := fun g => y g v)
    (V := fun B => dg.real {g | H g ≤ B}) dg (m v) hH hr ha he hw hL hV ?_
    hZ hz keep hdel
  exact fun _ hf _ => big_period_of_mean hΓ hx hfib hd hπ hm v hf

end Manin
