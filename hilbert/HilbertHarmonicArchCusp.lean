import HilbertHarmonicConstantNAK
import HilbertHarmonicConstantTranslate
import HilbertHarmonicDilationGrowth
import HilbertHarmonicConstantHol
import HilbertHarmonicLatticePacking
import HilbertTTCuspSummand

/-! §24, v1 lines 5514–5515. Cuspidality of the holomorphic vectors
smooth at finite places. A compact set of additive representatives
suffices for the growth estimate, even for an unbounded domain. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Set
open scoped Classical
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar adelicMeas adelicBorel fieldMeas addA
  axisAction axisConst axisMeas axisInv finitePGLHaar_isHaar
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "A" => AdeleRing (𝓞 F) F
local notation "ι" => algebraMap F A
local notation "G" => TraceGroup F
local notation "Λ" => MonoidHom.range (diagonalPGL F)
local notation "q" => leftProjection Λ
local notation "m" => finitePGLHaar F

variable (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    {S : Set (AdeleRing (𝓞 F) F)} (hs : IsAddFundamentalDomain F S ξ)
    (vol : (ξ.restrict S).real Set.univ = 1)

include hs vol in
theorem harmonic_average_growth (φ : TraceQuotient F → ℂ) (j : InfinitePlace F)
    (growth : ∀ K : Set G, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 1 ≤ u →
      ∀ k ∈ K, ‖φ (q (k * harmonicDilation j u))‖ ≤ C*u)
    {B : Set G} (hB : IsCompact B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 1 ≤ u → ∀ g ∈ B,
      ‖ttConstantTerm ξ φ S (g * harmonicDilation j u)‖ ≤ C*u := by
  letI : T2Space A := by
    unfold AdeleRing InfiniteAdeleRing IsDedekindDomain.FiniteAdeleRing
    infer_instance
  letI : IsFiniteMeasure (ξ.restrict S) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,volume_one_iff.mp vol]
    exact ENNReal.one_lt_top⟩
  have he (a : F) (x y : A) : a +ᵥ (x+y) = (a +ᵥ x)+y := (add_assoc (ι a) x y).symm
  obtain ⟨J,hJ,hcover⟩ := periodic_cover hs vol he
  have hu : Continuous (axisUnipotent (F:=F)) := axisFinite_cont.prodMk axisReal_cont
  let p := fun y : A × G => axisUnipotent y.1 * y.2
  have hp : Continuous p := (hu.comp continuous_fst).mul continuous_snd
  obtain ⟨C,hC,h⟩ := growth _ ((hJ.prod hB).image hp)
  refine ⟨C,hC,fun u hu g hg => ?_⟩
  have hbound (x : A) :
      ‖φ (q (axisUnipotent x * (g * harmonicDilation j u)))‖ ≤ C*u := by
    obtain ⟨a,ha⟩ := hcover x
    have e : q (axisUnipotent (a +ᵥ x) * (g * harmonicDilation j u)) =
        q (axisUnipotent x * (g * harmonicDilation j u)) := tt_fourier_period _ a x
    rw [← e,← mul_assoc]
    exact h u hu _ ⟨(a +ᵥ x,g),⟨ha,hg⟩,rfl⟩
  have h' := norm_integral_le_of_norm_le_const (μ:=ξ.restrict S)
    (f:=fun x => φ (q (axisUnipotent x * (g * harmonicDilation j u))))
    (Eventually.of_forall hbound)
  simpa only [vol,mul_one,one_mul,ttConstantTerm] using h'


variable (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
    (n : InfinitePlace F → ℕ)
local notation "Ω" => traceVolume (finitePGLHaar F) ν
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "V" => harmonicFiniteSmooth ν n
local notation "Cusp" => harmonicCuspSpace (finitePGLHaar F) ν ξ S

/- A linear bound suffices at a single place of weight at least two.
The signed decomposition in harmonic_constant_reduce applies also to
base points in the negative determinant component. -/
include hs vol in
theorem harmonic_growth_cusp (φ : TraceQuotient F → ℂ) (hc : Continuous φ)
    (hp : harmonicArchPoint n φ) (j : InfinitePlace F) (hj : 1 < n j+1)
    (growth : ∀ K : Set G, IsCompact K → ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 1 ≤ u →
      ∀ k ∈ K, ‖φ (q (k * harmonicDilation j u))‖ ≤ C*u)
    (g : G) : ttConstantTerm ξ φ S g = 0 := by
  refine harmonic_constant_reduce ξ hs vol n φ hc hp j
    (harmonic_constant_horizontal ξ hs φ j) ?_ g
  intro b _
  obtain ⟨C,_,hb⟩ := harmonic_average_growth ξ hs vol φ j growth
    (B:={b}) isCompact_singleton
  refine ⟨1,hj,C,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
  rw [pow_one]
  exact hb u hu b (mem_singleton _)

include hs vol in
theorem harmonic_realization_cusp (j : InfinitePlace F) (hj : 1 < n j+1)
    (z : V) (g : G) : ttConstantTerm ξ (harmonicRealization ν n z) S g = 0 :=
  harmonic_growth_cusp ξ hs vol n _ (harmonicRealization ν n z).continuous
    (harmonic_realization_point ν n z) j hj
    (fun _ hk => harmonic_realization_growth ν n z j hk) g

include hs vol in
theorem harmonic_smooth_cusp (j : InfinitePlace F) (hj : 1 < n j+1) :
    V ≤ Cusp := by
  intro z hz
  let v : V := ⟨z,hz⟩
  apply Submodule.le_topologicalClosure
  exact Submodule.subset_span ⟨harmonicRealization ν n v,
    (harmonicRealization ν n v).continuous,harmonic_realization_ae ν n v,
    harmonic_realization_cusp ξ hs vol ν n j hj v⟩

/- Any continuous representative at nonzero finite level has zero
constant term, independently of the choice of representative. -/
include hs vol in
theorem harmonic_arch_level_cusp (j : InfinitePlace F) (hj : 1 < n j+1)
    (N : Ideal (𝓞 F)) (hn : N ≠ 0) (z : H) (hz : z ∈ KLFixed ν (harmonicArchSpace ν n) N)
    (φ : TraceQuotient F → ℂ) (hc : Continuous φ) (ha : ⇑z =ᵐ[Ω] φ)
    (g : G) : ttConstantTerm ξ φ S g = 0 := by
  let v : V := ⟨z,harmonic_level_incl ν n N hn hz⟩
  have e : φ = ⇑(harmonicRealization ν n v) := Measure.eq_of_ae_eq
    (ha.symm.trans (harmonic_realization_ae ν n v)) hc (harmonicRealization ν n v).continuous
  rw [e]
  exact harmonic_realization_cusp ξ hs vol ν n j hj v g

include hs vol in
theorem harmonic_cusp_level_eq (j : InfinitePlace F) (hj : 1 < n j+1)
    (N : Ideal (𝓞 F)) (hn : N ≠ 0) :
    KLFixed ν (harmonicArchSpace ν n ⊓ Cusp) N =
      KLFixed ν (harmonicArchSpace ν n) N := by
  apply le_antisymm
  · intro z hz
    exact ⟨hz.1.1,hz.2⟩
  intro z hz
  exact ⟨⟨hz.1,harmonic_smooth_cusp ξ hs vol ν n j hj
    (harmonic_level_incl ν n N hn hz)⟩,hz.2⟩

/- The range and orthogonal kernel conclusions for the holomorphic
cuspidal subspace, with no assumption recognizing the cusp condition. -/
include hs vol in
theorem harmonic_kl_cusp (ev : ∀ j, Even (n j+1)) :
    KLOperatorLaw ν (harmonicArchSpace ν n ⊓ Cusp) n ev := by
  intro hn N hN f hf hc bi kl
  let j : InfinitePlace F := Classical.arbitrary _
  have eq := harmonic_cusp_level_eq ξ hs vol ν n j (lt_trans (by decide) (hn j)) N hN
  rw [eq]
  exact harmonic_kl_weight ν (harmonicArchSpace ν n) n ev (fun _ h => h)
    hn N hN f hf hc bi kl

end QuadraticTwists.Hilbert.Hecke
