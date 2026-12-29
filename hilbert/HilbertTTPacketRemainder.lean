import HilbertTTKernelSplit
import HilbertTTRegularCylinder
import HilbertProductExpansion

/-! §26, lines 5843–5864. Apply the compact-pair majorant of §24
to both triangular subseries before integrating. This gives pointwise
absolute convergence on all pairs of idèles, without any preliminary
unfolding of either axis. It does not justify integrating the separate
triangular terms over an unbounded domain. In the paired trace limit
the regular term has the calibrated normalization of §27. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 200000
theorem tt_product_absolute {H ι : Type} [Fintype ι]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [LocallyCompactSpace H]
    {μ : Measure H} [μ.IsHaarMeasure] {η : ι → Measure RealPGL}
    [∀ j, (η j).IsHaarMeasure] (Γ : Subgroup (H × (ι → RealPGL)))
    [DiscreteTopology Γ] [Countable Γ] {f : H → ℂ}
    (hf : Continuous f) (hs : HasCompactSupport f)
    (n : ι → ℕ) (hn : ∀ j, 3 ≤ n j) (even : ∀ j, Even (n j+1))
    (kl : ∀ j, Integrable (realTestPGL (n j) (even j)) (η j))
    (x y : H × (ι → RealPGL)) :
    Summable (fun γ : Γ => productTest f n even (x⁻¹ * (γ.val * y))) := by
  letI : ∀ j, SigmaFinite (η j) := fun j => radial_sigma (hn j) (even j) (kl j)
  letI : (Measure.pi η).IsMulLeftInvariant := Measure.pi.isMulLeftInvariant η
  letI : MeasurableMul (ι → RealPGL) := inferInstance
  letI : (μ.prod (Measure.pi η)).IsMulLeftInvariant := Measure.prod.instIsMulLeftInvariant
  have h := product_majorant (μ := μ) (ν := η) hf hs n hn even kl
  exact (period_absolute Γ h x y).of_norm

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "U" => (AdeleRing (𝓞 F) F)ˣ
local notation "Y" => mellinClass F
local notation "J" => ((Fˣ × F) ⊕ (Fˣ × Fˣ))
local notation "B" => {t : F // t ≠ 0 ∧ t ≠ 1}
local notation "G" => (Additive Fˣ × Additive Fˣ)
variable (E : Finset (FinitePlace F)) (τ : ∀ w : FinitePlace F, fieldAt w → ℂ)
  (L : ∀ w ∈ E, TracePlace w (τ w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
  (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]

section Absolute
variable (S : Set (Ideal (𝓞 F))) (K : ℝ) (I : Ideal (𝓞 F))
  (n : InfinitePlace F → ℕ) (hn : ∀ j, 3 ≤ n j) (even : ∀ j, Even (n j+1))
  (kl : ∀ j, Integrable (realTestPGL (n j) (even j)) (η j))
local notation "rI" => heckeExponents (S:=S) (K:=K) I
local notation "Φ" => wwGroupTest E τ L rI n even
local notation "Ψ" => eulerTest n rI E (originalTests E τ L)
local notation "T₀" => ttPacketSummand E τ L S K I n even

include hn kl in
theorem tt_packet_absolute (p : U × U) : Summable (T₀ p) := by
  obtain ⟨hf,hs⟩ := finite_pgl_regular rI E (originalTests E τ L)
  have ht := tt_product_absolute (μ := finitePGLHaar F) (η := η) (diagonalPGL F).range
    hf hs n hn even kl (mellinRepresentative p.1) (mellinRepresentative p.2)
  exact ht.comp_injective (diagonalEquiv F).injective

omit [Countable F] in
theorem tt_singular_subseries (p : U × U) (hs : Summable (T₀ p)) (w : Bool) :
    Summable fun j : J => Ψ (ttShift p (ttTriangular w j)) := by
  have h : Function.Injective (ttSingIndex (F:=F) w) := by
    cases w <;> intro i j he <;> simpa [ttSingIndex] using he
  have hi := (ttChartEquiv.summable_iff.mpr hs).comp_injective h
  apply (ttTriEquiv w).summable_iff.mp
  refine hi.congr fun j => ?_
  obtain ⟨c,hc⟩ := tt_tri_chart w j
  exact tt_packet_chart E τ L S K I n even p _ _ c hc

include hn kl in
theorem tt_pointwise_split (p : U × U) :
    (∀ w : Bool, Summable fun j : J => Ψ (ttShift p (ttTriangular w j))) ∧
    (Summable fun r : B × G => ttDomainRegular Ψ r.1 (r.2 +ᵥ p)) ∧
    spectralAxisTT (packetSeries Φ) ((p.1 : Y),(p.2 : Y)) =
      ttPeriodRegular Ψ p + (ttPeriodSingular Ψ false p + ttPeriodSingular Ψ true p) := by
  have ht := tt_packet_absolute E τ L η S K I n hn even kl p
  have hs := tt_singular_subseries E τ L S K I n even p ht
  have hr : Summable fun r : B × G => ttDomainRegular Ψ r.1 (r.2 +ᵥ p) := by
    apply ttRegEquiv.summable_iff.mp
    refine ((ttChartEquiv.summable_iff.mpr ht).comp_injective Sum.inl_injective).congr ?_
    rintro ⟨t,a,b⟩
    exact (tt_packet_chart E τ L S K I n even p _ _ _ (tt_reg_chart t a b)).trans
      (tt_shift_regular Ψ p t a b)
  exact ⟨hs,hr,(tt_kernel_split E τ L S K I n even p hr hs).2⟩

end Absolute

variable (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) (ρ : Measure ℝˣ)
    [∀ w, (ν w).IsHaarMeasure] [ρ.IsHaarMeasure]
    (μ : Measure (AdeleRing (𝓞 F) F)ˣ) [μ.IsHaarMeasure]
    (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (hm : μ (mixedIdeleStd F) = (∏ _v : InfinitePlace F, ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)))
    (hρ : ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (v : InfinitePlace F)
    (compact : IsCompact {y : mellinClass F | mellinClassNorm (F:=F) y = 1})
    (u : Set (AdeleRing (𝓞 F) F)ˣ) (hu : IsAddFundamentalDomain (Additive Fˣ) u μ)
    (X : ℝ) (m : (Ideal (𝓞 F))⁰) (hx : (Ideal.absNorm m.val:ℝ) ≤ X)
    (cop : ∀ w ∈ E, ¬ w.maximalIdeal.asIdeal ∣ m.val)
    (h : InfinitePlace F → ℕ) (hh : ∀ j, 2 ≤ h j)
    (even : ∀ j, Even (2*h j-1+1))
    (kl : ∀ j, Integrable (realTestPGL (2*h j-1) (even j)) (η j))
local notation "n₀" => (fun j : V => 2*h j-1)
local notation "r₀" => heckeExponents (S:=mixedPrimeSet E) (K:=X) m.val
local notation "Φ" => wwGroupTest E τ L r₀ n₀ even
local notation "Ψ" => eulerTest n₀ r₀ E (originalTests E τ L)
local notation "R₀" => ttRegularRemainder E (mixedPrimeSet E) ρ (originalTests E τ L) ν
    (absDiscWW F) (zetaWW E) h m.val
local notation "d₀" => (Complex.ofReal (spectralDen E n₀ * spectralGamma h ^ 2))

include mass hm hρ v compact hu hx cop hh kl

theorem tt_packet_remainder {β : Type}
    (l : Finset β) (a c lam : β → ℂ)
    (φ : β → TraceQuotient F → ℂ)
    (hk : ∀ x y, packetSeries Φ x y = ∑ i ∈ l, c i * lam i * (φ i x * conj (φ i y)))
    (hc : ∀ i ∈ l, Continuous (φ i))
    (decay : ∀ i ∈ l, ∃ D : ℝ, 0 ≤ D ∧ ∀ y : Y,
      let t := mellinClassNorm (F:=F) y
      ‖φ i (mellinPoint (F:=F) y)‖ * max t t⁻¹ ≤ D)
    (C : β → ℂ) (hC : ∀ i ∈ l, conj (C i) = C i) :
    let dm := (μ.restrict u).map (fun y : U => (y : Y))
    let ω := fun T => ((μ.prod μ).restrict (u ×ˢ u)).restrict (ttWindowLift (F:=F) T)
    let g := fun p => ttPeriodSingular Ψ false p + ttPeriodSingular Ψ true p
    (∀ i ∈ l, (∫ y, φ i (mellinPoint (F:=F) y) ∂dm) = a i * (spectralGamma h : ℂ) * C i) →
    (∀ T, Integrable g (ω T)) ∧
    Tendsto (fun T => (∫ p, g p ∂ω T) / d₀)
      atTop (𝓝 (spectralSum E n₀ l a c (fun i => lam i * C i ^ 2) - R₀)) := by
  intro dm ω g hT
  have hn : ∀ j, 3 ≤ n₀ j := fun j => by have := hh j; dsimp; omega
  have he : (fun j => (n₀ j + 1)/2) = h := by
    funext j
    have := hh j
    dsimp
    omega
  obtain ⟨hi,hs,_,hr⟩ := tt_regdef_sum ν ρ μ mass hm E (originalTests E τ L) hρ X m hx cop h hh
  have ht := tt_paired_packet_limit E τ L (mixedPrimeSet E) X m.val n₀ even v compact μ u hu
    hi hs hn l a c lam φ hk hc decay C hC
  dsimp only at ht
  rw [he,hr] at ht
  refine ht hT (fun _ => Eventually.of_forall fun p => ?_)
  exact (tt_pointwise_split E τ L η (mixedPrimeSet E) X m.val n₀ hn even kl p).1


/-- With the §24 packet realization, the line coefficients come from
the exceptional local tests and the good Hecke basis. The central
period and its two-end decay are still required on these lines. -/
theorem tt_space_remainder {ι β H : Type} [Fintype β]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {xParam : ι → Places (mixedPrimeSet E) X → ℝ}
    {A : TraceLevels E τ L component l}
    (vol : ∀ w : E, (L w.val w.property).D.μ ((A.family w).levels 0) = 1)
    {emb : H →ₗᵢ[ℂ] Lp ℂ 2 (traceVolume (finitePGLHaar F) η)}
    {M : PacketModel E τ L component l r₀ xParam η n₀
      (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))}
    (Q : PacketSpace M A emb)
    (basis : OrthonormalBasis β ℂ H) (op : H →ₗ[ℂ] H)
    (right : TraceConvolution (finitePGLHaar F) η
      (finitePGLTest r₀ E (originalTests E τ L)) n₀ even (M.operator even kl))
    (action : ∀ y, M.operator even kl (emb y) = emb (op y))
    (kill : ∀ w, (∀ y, ⟪emb y,w⟫_ℂ = 0) → M.operator even kl w = 0)
    (evalAt : TraceQuotient F → H →ₗ[ℂ] ℂ)
    (rep : ∀ y, ∀ᵐ z ∂traceVolume (finitePGLHaar F) η, emb y z = evalAt z y)
    (evalCont : ∀ y, Continuous (fun z => evalAt z y))
    (a C : ι → ℂ) (hC : ∀ i ∈ l, conj (C i) = C i) :
    let bad := fun w => (mixed_prime_mem E w).symm
    let line := (Q.toTraceTensor even kl op vol bad action).line
    let φ := fun i z => evalAt z (line i)
    let c := fun i => ((∏ w ∈ E, if hw : w ∈ E then (L w hw).B.A (component w hw i) else 1 : ℝ) : ℂ)
    let lam := fun i => (Primes.basis r₀ (xParam i) : ℂ)
    let dm := (μ.restrict u).map (fun y : U => (y : Y))
    let ω := fun T => ((μ.prod μ).restrict (u ×ˢ u)).restrict (ttWindowLift (F:=F) T)
    let g := fun p => ttPeriodSingular Ψ false p + ttPeriodSingular Ψ true p
    (∀ i ∈ l, ∃ D : ℝ, 0 ≤ D ∧ ∀ y : Y,
      let t := mellinClassNorm (F:=F) y
      ‖φ i (mellinPoint (F:=F) y)‖ * max t t⁻¹ ≤ D) →
    (∀ i ∈ l, (∫ y, φ i (mellinPoint (F:=F) y) ∂dm) = a i * (spectralGamma h : ℂ) * C i) →
    (∀ T, Integrable g (ω T)) ∧
    Tendsto (fun T => (∫ p, g p ∂ω T) / d₀)
      atTop (𝓝 (spectralSum E n₀ l a c (fun i => lam i * C i ^ 2) - R₀)) := by
  intro bad line φ c lam dm ω g decay hT
  have hn : ∀ j, 3 ≤ n₀ j := fun j => by have := hh j; dsimp; omega
  exact tt_packet_remainder E τ L η ν ρ μ mass hm hρ v compact u hu X m hx cop h hh even kl
    l a c lam φ (packetSeries_expansion m.val hn even kl vol bad Q basis op right action kill
      evalAt rep evalCont) (fun i _ => evalCont (line i)) decay C hC hT

end QuadraticTwists.Hilbert.Hecke
