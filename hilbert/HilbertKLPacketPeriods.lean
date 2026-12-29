import HilbertKLPacketKernel

/-! §§24–25, lines 5487–5540 and 5669–5678. Before inserting any
period formula, evaluate the torus-first mixed integral on its fixed
domains. Only surviving packet lines require torus integrability. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset
open scoped ComplexConjugate Classical ENNReal
variable {ι F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "V" => InfinitePlace F
attribute [local instance] adelicMeas adelicBorel fieldMeas localMeas localBorel
  localProper hHaar

attribute [local instance] addA axisAction axisConst axisMeas axisInv
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 9000000 in
theorem kl_packet_mixed_periods (v : V)
    (n : V → ℕ) (hn : ∀ j, 3 ≤ n j)
    (even : ∀ j, Even (n j + 1))
    {K : ℝ}
    {S : Set (Ideal (𝓞 F))} (bad : Finset (FinitePlace F))
    (bad_eq : ∀ w : FinitePlace F, w ∈ bad ↔ w.maximalIdeal.asIdeal ∈ S)
    (μ : Measure U) [μ.IsAddHaarMeasure] [μ.Regular]
    (s : Set U)
    (axis : IsAddFundamentalDomain F s μ)
    (vol : (μ.restrict s).real Set.univ = 1)
    (l : Finset ι)
    [MeasurableSpace (mellinClass F)] (dm : Measure (mellinClass F)) [SFinite dm]
    (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
    (hc : ∀ w, BallConductor (F:=F) w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (data : ∀ w ∈ bad, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (component : ∀ w (hw : w ∈ bad), ι → (data w hw).D.Ω)
    (α : ι → FinitePlace F → ℂˣ)
    (unitary : ∀ i ∈ l, ∀ w ∉ bad, ‖(α i w : ℂ)‖ = 1)
    {η : InfinitePlace F → Measure RealPGL} [∀ j, (η j).IsHaarMeasure]
    (kl : ∀ j, Integrable (realTestPGL (n j) (even j)) (η j))
    {levels : TraceLevels bad τ data component l}
    (hMass : ∀ w : bad, (data w.val w.property).D.μ ((levels.family w).levels 0) = 1)
    {P : PacketModel bad τ data component l (fun _ => 0)
      (fun i (q : Places S K) => 2 * (α i (goodPlace q) : ℂ).re) η n
      (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))}
    (powers : P.AllPowers)
    (regular : P.ρ = traceRight (finitePGLHaar F) η)
    (support : levels.wwLevel.FullSupport)
    {cusp : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))}
    (law : KLOperatorLaw η cusp n even)
    (low : ∀ i u, P.fixedVector levels i u ∈ cusp)
    (exhaust : KLFixed η cusp (wwLevelIdeal bad levels.R) ≤ P.fixedSpan levels)
    (dim : FiniteDimensional ℂ ↥(KLFixed η cusp (wwLevelIdeal bad levels.R)))
    (reps : ContinuousReps (KLFixed η cusp (wwLevelIdeal bad levels.R)))
    (hbad : ∀ w ∉ bad, localExponent (differentIdeal ℤ (𝓞 F)) w = 0)
    (ψ : U → ℂ)
    (hpψ : ∀ b : F, ψ (algebraMap F U b) = 1)
    (productψ : ∀ y, ψ y = (∏ᶠ w, τ w (y.2 w.maximalIdeal)) * ∏ j, charOne (archCoord j (y.1 j))) :
    let vec := P.shellIn levels regular (fun w => (bad_eq w).mp) low
    let evalAt := evaluation (KLFixed η cusp (wwLevelIdeal bad levels.R)) reps
    let φ := fun i y => evalAt y (vec i)
    let A := fun i => ∏ w ∈ bad, if hw : w ∈ bad then (data w hw).B.A (component w hw i) else 1
    ∀ I : Ideal (𝓞 F), 1 ≤ (Ideal.absNorm I : ℝ) → (Ideal.absNorm I : ℝ) ≤ K →
    (∀ w ∈ bad, ¬ w.maximalIdeal.asIdeal ∣ I) →
    let lam := fun i => wwEulerCoeff bad (fun w => (α i w : ℂ)) I
    let active := l.filter (fun i => (A i : ℂ) * lam i ≠ 0)
    let kern := packetSeries (wwGroupTest bad τ data (heckeExponents (S:=S) (K:=K) I) n even)
    let T := fun i y => φ i (mellinPoint (F:=F) y)
    let W := fun i b => conj (ψ b) * φ i (traceAxis bad τ data b)
    let TW := spectralAxisTW bad kern τ data ψ
    (∀ i ∈ active, Integrable (T i) dm) →
    (∀ z : mellinClass F × U, TW z =
      ∑ i ∈ active, (A i : ℂ) * lam i * (T i z.1 * conj (W i z.2))) ∧
    Integrable TW (dm.prod (μ.restrict s)) ∧
    (∫ z, TW z ∂dm.prod (μ.restrict s)) =
      ∑ i ∈ active, (A i : ℂ) * lam i *
        ((∫ y, T i y ∂dm) * conj (∫ b in s, W i b ∂μ)) := by
  intro vec ev φ A I hl hu cop lam active kern T W TW it
  letI : IsFiniteMeasure (μ.restrict s) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,volume_one_iff.mp vol]
    exact ENNReal.one_lt_top⟩
  have iw (i : ι) (_ : i ∈ active) : Integrable (W i) (μ.restrict s) :=
    twisted_axis_integrable v bad τ data hc hbad ψ hpψ productψ μ s axis vol (φ i)
      (evaluation_cont (KLFixed η cusp (wwLevelIdeal bad levels.R)) reps (vec i))
  obtain ⟨acted,hact,hk⟩ := kl_acted_kernel (P:=P) (A:=levels) I hn even kl hMass bad_eq
    powers regular support law low exhaust dim reps
  have he (i : ι) (hi : i ∈ l) : acted i = ((A i : ℂ) * lam i) • vec i := by
    let sat := fun j : Places S K => 2 * (α i (goodPlace j) : ℂ).re
    have eq (q : Places S K) : (goodPlace q).maximalIdeal.asIdeal = q.val :=
      congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal (FinitePlace.maximalIdeal_mk (goodPrime q))
    have hq (q : Places S K) : goodPlace q ∉ bad :=
      fun e => q.property.2.2.1 (eq q ▸ (bad_eq _).mp e)
    let a := fun w => (α i w : ℂ)
    have hlam : (Primes.basis (heckeExponents I) sat : ℂ) = lam i := by
      refine hecke_basis_ideal (wwEulerCoeff bad a) (wwEulerCoeff_one bad a)
        (wwEulerCoeff_mul bad a) sat (fun q => a (goodPlace q))
        (fun q => (α i (goodPlace q)).ne_zero)
        (fun q => ww_unitary_trace _ (unitary i hi _ (hq q)))
        ?_ I hl hu (fun w hw => cop w ((bad_eq w).mpr hw))
      intro q r
      have H := wwEulerCoeff_pow bad a (goodPlace q) r
      rw [eq] at H
      exact H.trans (if_neg (hq q))
    rw [← hlam]
    apply Subtype.ext
    exact (hact ⟨i,hi⟩).trans
      (kl_acted_tensor (P:=P) (A:=levels) I even bad_eq powers regular low ⟨i,hi⟩)
  have pt (z : mellinClass F × U) : TW z =
      ∑ i ∈ active, (A i : ℂ) * lam i * (T i z.1 * conj (W i z.2)) := by
    unfold TW spectralAxisTW kern
    rw [hk,mul_sum]
    trans ∑ i ∈ l, (A i : ℂ) * lam i * (T i z.1 * conj (W i z.2))
    · refine sum_congr rfl fun i hi => ?_
      rw [he i hi,map_smul,smul_eq_mul]
      unfold T W φ ev vec
      rw [map_mul,starRingEnd_self_apply]
      ring
    · symm
      refine sum_subset (filter_subset _ _) fun i hi h => ?_
      have hz : (A i : ℂ) * lam i = 0 := by
        by_contra hn
        exact h (mem_filter.mpr ⟨hi,hn⟩)
      rw [hz,zero_mul]
  exact ⟨pt,spectralIntegral dm (μ.restrict s) active (fun i => (A i : ℂ)) lam T W TW
    it iw (Filter.Eventually.of_forall pt)⟩

end QuadraticTwists.Hilbert.Hecke
