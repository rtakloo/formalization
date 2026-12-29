import HilbertMixedCentralEstimate
import HilbertGoodMellinShell
import HilbertWWSatakeTable

/-! §§24–25, v1 lines 5500–5550 and 5669–5766. Compare the spherical
Whittaker function to the conductor-zero table at one representative of
each valuation. Right invariance recovers all angular arguments. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Multiplicative
open scoped Classical ComplexConjugate ENNReal
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F]
attribute [local instance] localMeas localBorel localProper
section
variable (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)
local notation "v₀" => (Valued.v : Valuation K ℤₘ₀)

def MixedSphericalTable (W : LocalPGL K → ℂ) (α : ℂˣ) : Prop :=
  (∀ g, ∀ k ∈ unitAt w, W (g*k) = W g) ∧
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X)
    (h : X) (T : NewvectorTable X h 0),
    T.q = q ∧ T.b = ((2 * (α:ℂ).re : ℝ) : ℂ) * (Real.sqrt q:ℂ)⁻¹ ∧
    ∀ i : ℤ, ∃ y ∈ ttLayer v₀ i, ∃ u : T.ι,
      W (shiftAt w (y:K) y.ne_zero) = T.kir (T.W 0) i u

theorem mixed_shift_same (W : LocalPGL K → ℂ)
    (right : ∀ g, ∀ k ∈ unitAt w, W (g*k) = W g)
    (i : ℤ) (x y : Kˣ) (hx : x ∈ ttLayer v₀ i) (hy : y ∈ ttLayer v₀ i) :
    W (shiftAt w (x:K) x.ne_zero) = W (shiftAt w (y:K) y.ne_zero) := by
  let a := x / y
  have ha : ‖(a:K)‖ = 1 := by
    have hv : Valued.v (a:K) = ttVal ((0:ℕ):ℤ) := by
      unfold a
      rw [Units.val_div_eq_div_val]
      rw [map_div₀,show Valued.v (x:K) = Valued.v (y:K) from Eq.trans hx (Eq.symm hy),
        div_self ((Valuation.ne_zero_iff _).mpr y.ne_zero)]
      simp [ttVal]
    simpa using (tt_norm_val w _ 0).mpr hv
  have hk : localClass (mellinUnit a) ∈ unitAt w := by
    refine ⟨mellinUnit a,⟨?_,?_⟩,rfl⟩
    · change ∀ i j, ‖(!![(a:K),0;0,1] : LocalMat K) i j‖ ≤ 1
      intro i j
      fin_cases i <;> fin_cases j <;> simp [ha]
    change ‖(!![(a:K),0;0,1] : LocalMat K).det‖ = 1
    simp [Matrix.det_fin_two,ha]
  change W (localClass (mellinUnit x)) = W (localClass (mellinUnit y))
  rw [← right (localClass (mellinUnit y)) _ hk,← map_mul,← mellinUnit_mul,
    show y * a = x by rw [mul_comm,show a = x / y from rfl,div_mul_cancel]]

theorem mixed_spherical_mellin (W : LocalPGL K → ℂ) (α : ℂˣ) (ha : ‖(α:ℂ)‖ = 1)
    (ν : Measure Kˣ) [ν.IsHaarMeasure] (mass : ν (Units.val ⁻¹' unitShell w) = 1)
    (table : MixedSphericalTable w W α) :
    (∀ k ∈ unitAt w, W k = 1) ∧
    ∀ z : ℂ, 0 < z.re → goodMellin w W (ν.map Units.val) (z-1/2) = goodEuler w α (α:ℂ)⁻¹ z := by
  obtain ⟨right,X,ng,ip,h,T,hq,hb,matchVal⟩ := table
  have value (i : ℤ) (x : Kˣ) (hx : x ∈ ttLayer v₀ i) :
      W (shiftAt w (x:K) x.ne_zero) = T.a i := by
    obtain ⟨y,hy,u,hu⟩ := matchVal i
    rw [mixed_shift_same w W right i x y hx hy,hu,T.values,Nat.cast_zero,sub_zero]
  constructor
  · intro k hk
    have e : W 1 = 1 := by
      have hv := value 0 1 (by change Valued.v (1:K) = ttVal 0; simp [ttVal])
      change W (localClass (mellinUnit (1:Kˣ))) = T.a 0 at hv
      rwa [mixed_mellin_one,map_one,T.zero] at hv
    simpa only [one_mul,e] using right 1 k hk
  intro z hz
  obtain ⟨_,_,u,_⟩ := matchVal 0
  rw [← ww_unitary_trace α ha] at hb
  have pos := (adjoint_spherical_vector w T u α ha hq hb ν mass).1
  refine (good_mellin_shell w W α ha ν mass (fun i hi x hx =>
    (value i x hx).trans (T.neg i hi)) ?_ z hz).2
  intro n x hx
  exact (value n x hx).trans ((adjoint_newvector_layer w T u n x hx).symm.trans (pos n x hx))

end
local notation "U" => AdeleRing (𝓞 F) F
local notation "V" => InfinitePlace F


variable [IsTotallyReal F] [Countable F]
attribute [local instance] mixedIdeleMeas mixedIdeleBorel
attribute [local instance] adelicMeas adelicBorel fieldMeas localMeas localBorel
  localProper hHaar

attribute [local instance] addA axisAction axisConst axisMeas axisInv
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right

attribute [local instance] mixedUnitBorel mixedUnitCountable mixedTorusAction mixedTorusVAdd mixedPlaneAction
open Oscillation

def MixedShellInputs (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ)
    (dm : Measure (mellinClass F)) (μ : Measure U) (s : Set U)
    (E : Finset (FinitePlace F))
    (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (σ : ∀ w (hw : w ∈ E), (L w hw).D.Ω)
    (n : V → ℕ) (α : FinitePlace F → ℂˣ)
    (φ : TraceQuotient F → ℂ) (Lfin : ℂ → ℂ) : Prop :=
  let ψ := mixedDomainChar (F:=F) mixedTraceChar
  let ν₀ := fun w : {w : FinitePlace F // w ∉ E} => (ν w.val).map Units.val
  let a := fun w : {w : FinitePlace F // w ∉ E} => (α w.val : ℂ)
  ∃ (W : ∀ w : FinitePlace F, LocalPGL (fieldAt w) → ℂ) (R : V → RealPGL → ℂ)
    (B C : ℝ) (bands : ℕ → Set (mellinClass F)) (M D : ℝ),
    (∀ w (hw : w ∈ E) y (hy : y ≠ 0), W w (shiftAt w y hy) =
      whittakerAt w (L w hw) (σ w hw) ((L w hw).h (σ w hw)) y) ∧
    (∀ v y hy, R v (mellinDiag y hy) = lowestWhittaker ((n v+1)/2) y) ∧
    (∀ w ∉ E, MixedSphericalTable w (W w) (α w)) ∧
    (∀ z : ℂ, B < z.re →
      HasProd (fun w : {w : FinitePlace F // w ∉ E} => goodEuler w.val (a w) (a w)⁻¹ z) (Lfin z)) ∧
    Differentiable ℂ (mellinPeriod dm φ) ∧ Differentiable ℂ Lfin ∧
    (∀ r : ℂ, (∀ g : TraceGroup F, whittakerAxis ψ μ s φ g =
        r * ((∏ᶠ w, W w (g.1 w)) * ∏ v, R v (g.2 v))) →
      ∀ z : ℂ, C < z.re →
        mellinPeriod dm φ (z - 1/2) = r * mellinProduct E mixedTraceChar L W R ν₀ (z - 1/2)) ∧
    (∃ r : ℂ, ∀ g : TraceGroup F, whittakerAxis ψ μ s φ g =
        r * ((∏ᶠ w, W w (g.1 w)) * ∏ v, R v (g.2 v))) ∧
    AEStronglyMeasurable (fun y => φ (mellinPoint (F:=F) y)) dm ∧
    (⋃ k, bands k) = Set.univ ∧ (∀ k, MeasurableSet (bands k)) ∧
    0 ≤ D ∧ (∀ k, dm (bands k) ≤ ENNReal.ofReal M) ∧
    ∀ k, ∀ y ∈ bands k, ‖φ (mellinPoint (F:=F) y)‖ ≤ D * (1/2 : ℝ)^k


omit [Countable F] in
theorem mixed_shell_to_central (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ)
    [∀ w, (ν w).IsHaarMeasure] (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (dm : Measure (mellinClass F)) (μ : Measure U) (s : Set U)
    (E : Finset (FinitePlace F))
    (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (σ : ∀ w (hw : w ∈ E), (L w hw).D.Ω)
    (n : V → ℕ) (α : FinitePlace F → ℂˣ)
    (φ : TraceQuotient F → ℂ) (Lfin : ℂ → ℂ)
    (ha : ∀ w ∉ E, ‖(α w : ℂ)‖ = 1)
    (inputs : MixedShellInputs ν dm μ s E L σ n α φ Lfin) :
    MixedCentralInputs ν dm μ s E L σ n α φ Lfin := by
  obtain ⟨W,R,B,C,bands,M,D,shell,profile,tables,prod,rest⟩ := inputs
  have good (w) (hw : w ∉ E) :=
    mixed_spherical_mellin w (W w) (α w) (ha w hw) (ν w) (mass w) (tables w hw)
  exact ⟨W,R,max B 0,C,bands,M,D,shell,profile,
    fun w z hz => (good w.val w.property).2 z (lt_of_le_of_lt (le_max_right _ _) hz),
    fun z hz => prod z (lt_of_le_of_lt (le_max_left _ _) hz),
    fun w hw => (good w hw).1,rest⟩

set_option maxHeartbeats 9000000 in
theorem mixed_shell_estimate {ι : Type} (v : V)
    (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) (ρ : Measure ℝˣ)
    [∀ w, (ν w).IsHaarMeasure] [ρ.IsHaarMeasure]
    (ξ : Measure Uˣ) [ξ.IsHaarMeasure]
    (h : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (hm : ξ (mixedIdeleStd F) = (∏ _v : V, ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)))
    (hr : ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (u : Set Uˣ) (hu : IsAddFundamentalDomain (Additive Fˣ) u ξ)
    (μ : Measure U) [μ.IsAddHaarMeasure] [μ.Regular]
    (s : Set U)
    (axis : IsAddFundamentalDomain F s μ)
    (ha : μ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
    (bad : Finset (FinitePlace F))
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ bad)
    (data : ∀ w ∈ bad, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (family : ∀ w hw, MixedFamily w (data w hw)) {ε : ℝ} (hε : 0 < ε) :
    let S := mixedPrimeSet bad
    let bad_eq := fun w => (mixed_prime_mem bad w).symm
    let τ := mixedTraceChar (F:=F)
    let ψ := mixedDomainChar τ
    let dm := (ξ.restrict u).map (fun y : Uˣ => (y : mellinClass F))
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n : V → ℕ) (_hn : ∀ j, 3 ≤ n j) (even : ∀ j, Even (n j + 1))
      (K : ℝ) (_hK : (∏ j, mixedWeights n j) = K) (l : Finset ι)
    (component : ∀ w (hw : w ∈ bad), ι → (data w hw).D.Ω)
    (α : ι → FinitePlace F → ℂˣ)
    (_unitary : ∀ i ∈ l, ∀ w ∉ bad, ‖(α i w : ℂ)‖ = 1)
    {η : InfinitePlace F → Measure RealPGL} [∀ j, (η j).IsHaarMeasure]
    (_kl : ∀ j, Integrable (realTestPGL (n j) (even j)) (η j))
    {levels : TraceLevels bad τ data component l}
    (_hMass : ∀ w : bad, (data w.val w.property).D.μ ((levels.family w).levels 0) = 1)
    {P : PacketModel bad τ data component l (fun _ => 0)
      (fun i (q : Places S K) => 2 * (α i (goodPlace q) : ℂ).re) η n
      (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))}
    (_powers : P.AllPowers)
    (regular : P.ρ = traceRight (finitePGLHaar F) η)
    (_support : levels.wwLevel.FullSupport)
    {cusp : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))}
    (_law : KLOperatorLaw η cusp n even)
    (low : ∀ i u, P.fixedVector levels i u ∈ cusp)
    (_exhaust : KLFixed η cusp (wwLevelIdeal bad levels.R) ≤ P.fixedSpan levels)
    (_dim : FiniteDimensional ℂ ↥(KLFixed η cusp (wwLevelIdeal bad levels.R)))
    (reps : ContinuousReps (KLFixed η cusp (wwLevelIdeal bad levels.R))),
    let vec := P.shellIn levels regular (fun w => (bad_eq w).mp) low
    let evalAt := evaluation (KLFixed η cusp (wwLevelIdeal bad levels.R)) reps
    let φ := fun i y => evalAt y (vec i)
    let A := fun i => ∏ w ∈ bad, if hw : w ∈ bad then (data w hw).B.A (component w hw i) else 1
    ∀ I : Ideal (𝓞 F), 1 ≤ (Ideal.absNorm I : ℝ) → (Ideal.absNorm I : ℝ) ≤ K →
    (∀ w ∈ bad, ¬ w.maximalIdeal.asIdeal ∣ I) →
    let lam := fun i => wwEulerCoeff bad (fun w => (α i w : ℂ)) I
    let active := l.filter (fun i => (A i : ℂ) * lam i ≠ 0)

    let W := fun i => ∫ b in s, conj (ψ b) * φ i (traceAxis bad τ data b) ∂μ
    let coeff := fun i => W i / (spectralExp F : ℂ)
    ∀ Lfin : ι → ℂ → ℂ,
    (∀ i ∈ active, MixedShellInputs ν dm μ s bad data (fun w hw => component w hw i)
      n (α i) (φ i) (Lfin i)) →
    let Z := spectralSum bad n l coeff (fun i => (A i : ℂ)) (fun i => lam i * Lfin i (1/2))
    Z = mixedTraceIntegral ξ μ bad data u s n K I / (mixedDen bad n : ℂ) ∧
    ‖Z -
      mixedBPlus n (mixedBProduct bad τ data false) (mixedBProduct bad τ data true) *
        (↑((Ideal.absNorm I:ℝ)^(-(1:ℝ)/2)) : ℂ)‖ ≤
      C * K^(-3/2+ε) * (Ideal.absNorm I:ℝ)^(5/2+ε) := by
  intro S bad_eq τ ψ dm

  obtain ⟨C,hC,bound⟩ := mixed_central_estimate (ι:=ι) v ν ρ ξ h hm hr u hu μ s axis ha
    bad cover data family hε
  refine ⟨C,hC,?_⟩
  intro n hn even K hK l component α unitary η hη kl levels hMass P powers regular support
    cusp law low exhaust dim reps vec ev φ A I hl hI cop lam active W coeff Lfin inputs Z

  refine bound n hn even K hK l component α unitary kl (levels:=levels) hMass (P:=P)
    powers regular support law low exhaust dim reps I hl hI cop Lfin ?_
  intro i hi
  exact mixed_shell_to_central ν h dm μ s bad data (fun w hw => component w hw i)
    n (α i) (φ i) (Lfin i) (unitary i (mem_filter.mp hi).1) (inputs i hi)

end QuadraticTwists.Hilbert.Hecke
