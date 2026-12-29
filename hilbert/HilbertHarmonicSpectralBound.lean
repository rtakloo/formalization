import HilbertHarmonicBlockIdentification
import HilbertHarmonicSliceMoment

/-! §24, lines 5487–5493. Detect the Satake parameter on a nonzero block projection. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical InnerProductSpace ComplexConjugate
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] adelicMeas adelicBorel fieldMeas addA axisAction axisConst axisMeas axisInv
variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
    (w : FinitePlace F) (ν : InfinitePlace F → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
    (n : InfinitePlace F → ℕ) (N : Ideal (𝓞 F))
local notation "m" => finitePGLHaar F
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)
local notation "R" => traceRight (finitePGLHaar F) ν
local notation "V" => KLFixed ν (harmonicArchSpace ν n) N
local notation "M" => harmonicUnitSpace w ν
local notation "G" => LocalPGL (fieldAt w)
local notation "J" => (fun g => ((ttFiniteInsert w g,1) : TraceGroup F))
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
variable (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    {s : Set (AdeleRing (𝓞 F) F)} (hs : IsAddFundamentalDomain F s ξ)
    (vol : (ξ.restrict s).real Set.univ = 1)
    (j : InfinitePlace F) (hj : 1 < n j+1)
    (B : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) ν)))
    (spec : HarmonicSpectrum (traceRight (finitePGLHaar F) ν)
      (harmonicCuspSpace (finitePGLHaar F) ν ξ s) B)

include hs vol hj spec in
theorem harmonic_spectral_eigen (z : H) (hz : z ∈ V) (fz : z ∈ M) (nz : z ≠ 0)
    (c : ℂ) (eig : harmonicDegreeOne w ν z = c • z) :
    ∃ i, ∃ u ∈ B i, u ∈ V ∧ u ∈ M ∧ u ≠ 0 ∧ harmonicDegreeOne w ν u = c • u := by
  obtain ⟨i,y,hy,hzy⟩ : ∃ i, ∃ y ∈ B i, ⟪z,y⟫_ℂ ≠ 0 := by
    by_contra! h
    exact nz (spec.total z (harmonic_arch_cusp ν n ξ hs vol j hj hz.1) h)
  have hm : ∀ g v, R g (R g⁻¹ v) = v := by
    intro g v
    rw [← traceRight_mul,mul_inv_cancel,traceRight_one]
  obtain ⟨p,hp,ho,comm⟩ := harmonic_spectral_projection R _ B hm spec i
  refine ⟨i,p z,hp z,⟨harmonic_arch_intertwine ν n p (fun a v => (comm (1,a) v).symm) z hz.1,?_⟩,?_,?_,?_⟩
  · intro k hk
    rw [← comm,hz.2 k hk]
  · intro k hk
    rw [← comm,fz k hk]
  · intro e
    have h := ho z y hy
    rw [e,sub_zero] at h
    exact hzy h
  letI : IsFiniteMeasureOnCompacts (sphericalHaar w) := sphericalHaar_finite w
  letI : T2Space (ProjectiveAt w) := (pglAtHomeo w).isEmbedding.t2Space
  have hi : IntegrableOn (fun g => R (J (pglAtHomeo w g)) z)
      (sphericalSet w 1) (sphericalHaar w) :=
    ((traceRight_continuous m ν z).comp
      (((tt_good_insert_continuous w).comp (pglAtHomeo w).continuous).prodMk
        continuous_const)).continuousOn.integrableOn_compact (spherical_set_compact w 1)
  refine Eq.trans ?_ ((p.integral_comp_comm hi).trans
    ((congrArg p eig).trans (map_smul p c z)))
  unfold harmonicDegreeOne
  apply integral_congr_ae
  filter_upwards with g
  exact (comm _ _).symm

include hs vol hj spec in
theorem harmonic_spectral_bound
    (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (D : MixedFamily w L)
    (slices : ∀ i, (∃ u ∈ B i, u ∈ harmonicArchSpace ν n ∧ u ≠ 0) →
      ∃ σ, harmonicHasSlice w L m ν (B i) σ) :
    harmonicLevelBound w ν n N ⊤ := by
  intro z hz _ fz nz c eig
  obtain ⟨i,u,hu,lev,fu,nu,eu⟩ :=
    harmonic_spectral_eigen w ν n N ξ hs vol j hj B spec z hz fz nz c eig
  obtain ⟨σ,sl⟩ := slices i ⟨u,hu,lev.1,nu⟩
  have hσ := harmonic_slice_unramified w ν L D σ (B i) ⟨spec.closed i,spec.inv i⟩
    (fun Y sub ne red => spec.irr i Y sub ne red.1 red.2) sl ⟨u,hu,fu,nu⟩
  obtain ⟨v,hv,fv,nv,ev⟩ := harmonic_slice_new_eigen w ν L D σ (B i) sl hσ
  have all := (harmonic_cartan_occurrence w ν L D σ hσ (B i) v hv nv fv ev).2
    (spec.closed i) (spec.inv i) (spec.irr i) u hu fu
  have eq := smul_left_injective ℂ nu (eu.symm.trans all)
  obtain ⟨a,b,hn,hm,hb⟩ := D.unram σ hσ
  let β := Units.mk0 a (left_ne_zero_of_mul_eq_one hm)
  have hh : (β:ℂ)⁻¹ = b := inv_eq_of_mul_eq_one_right hm
  rw [← hh] at hb
  have hq : 0 < q := by exact_mod_cast zero_lt_one.trans (one_lt_absNorm w.maximalIdeal)
  have hr := Real.sqrt_pos.mpr hq
  rw [eq,tt_mixed_match w L D σ hσ β hn hb,← ww_unitary_trace β hn,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,mul_div_cancel_left₀ _ hr.ne']
  refine (norm_add_le _ _).trans ?_
  have hβ : ‖(β:ℂ)‖ = 1 := hn
  rw [norm_inv,hβ,inv_one]
  norm_num

end QuadraticTwists.Hilbert.Hecke
