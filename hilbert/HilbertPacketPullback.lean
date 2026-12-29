import HilbertGeometricSplit
import HilbertUnfoldedMatrix
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Pull back the entire orbital cylinder, including its supporting set.
The fundamental domain is never negated or assumed symmetric. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Real Finset
open scoped Classical
variable {F U : Type} [Field F] [NumberField F] [IsTotallyReal F] [MeasurableSpace U]
local notation "V" => InfinitePlace F
local notation "P" => FinitePlace F
variable {S : Set (Ideal (𝓞 F))} {K : ℝ}
  (Y : FinitePlace F → Type) [∀ w, MeasureSpace (Y w)]

theorem packet_pullback {μ : Measure U} {n : V → ℕ} {r : Places S K → ℕ}
    {E : Finset P} {d : P → ℝ} {x : Fˣ} {u : U → ℂ}
    (h : localPacket Y μ n r E d x u)
    {R : U → U} (hR : MeasurePreserving R μ μ) :
    localPacket Y μ n r E d x (u ∘ R) := by
  obtain ⟨T,a,s,p,hs,hp,hu,ht,hq,hg,hb⟩ := h
  refine ⟨T,a,R ⁻¹' s,p ∘ R,hR.measurable hs,hp.comp (hR.restrict_preimage hs),
    ?_,ht,hq,hg,hb⟩
  filter_upwards [hR.quasiMeasurePreserving.ae hu] with z hz
  exact hz.trans (Set.indicator_comp_right R).symm

local notation "A" => AdeleRing (𝓞 F) F
attribute [local instance] adelicMeas adelicBorel
omit [IsTotallyReal F] in
theorem plane_reflect (μ : Measure A) [SFinite μ] [μ.IsAddHaarMeasure] [μ.Regular] :
    MeasurePreserving (reflectPlane (F:=F)) (μ.prod μ) (μ.prod μ) := by
  letI := adelic_local F
  exact (Measure.measurePreserving_neg μ).prod (MeasurePreserving.id μ)

end QuadraticTwists.Hilbert.Hecke
