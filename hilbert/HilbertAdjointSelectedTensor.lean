import HilbertAdjointArchResidue
import HilbertTTCommonPacket

/-!
# §29, TeX lines 6731–6748. Local factors on the selected Whittaker tensor

Use the Whittaker data of the common packet at the original bad set
and each enlargement. The local diagonal functions at good places
agree even if the chosen tables or angular labels differ. Compare
the Kirillov integrals of these functions directly with the completed
comparison of WW-F551. The global cuspidal norm theorem of
Michel–Venkatesh (2.2)–(2.5), Lemma 2.2.3 remains separate.
-/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Finset Multiplicative
open scoped Classical
attribute [local instance] localMeas localBorel localProper mixedUnitBorel mixedUnitCountable
  adelicMeas adelicBorel finiteGroupTop
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
variable {F : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
local notation "dF" => localExponent (differentIdeal ℤ (𝓞 F))
local notation "A" => AdeleRing (𝓞 F) F
local notation "ψ" => mixedDomainChar (F:=F) mixedTraceChar

section Local
variable (w : FinitePlace F)
local notation "K" => fieldAt w
local notation "v₀" => (Valued.v : Valuation K ℤₘ₀)

theorem adjoint_selected_good (W : LocalPGL K → ℂ) (α : ℂˣ)
    (ha : ‖(α:ℂ)‖ = 1) (table : MixedSphericalTable w W α)
    (ν : Measure Kˣ) [ν.IsHaarMeasure] (mass : ν (Units.val ⁻¹' unitShell w) = 1) :
    ∃ G : AdjointGoodData w, G.α = α := by
  obtain ⟨_,X,ng,ip,h,T,hq,hb,values⟩ := table
  obtain ⟨_,_,u,_⟩ := values 0
  rw [← ww_unitary_trace α ha,← hq] at hb
  exact ⟨⟨X,h,T,u,α,ha,hq,hb,ν,mass⟩,rfl⟩

theorem adjoint_selected_diagonal (W : LocalPGL K → ℂ) (G : AdjointGoodData w)
    (table : MixedSphericalTable w W G.α) (x : Kˣ) :
    W (shiftAt w x.val x.ne_zero) = adjointNewvector w G.T G.u x := by
  obtain ⟨right,X,ng,ip,h,T,hq,hb,values⟩ := table
  obtain ⟨i,hi⟩ := tt_layer_cover v₀ x
  obtain ⟨y,hy,u,hu⟩ := values i
  rw [mixed_shift_same w W right i x y hi hy,hu,T.values,Nat.cast_zero,sub_zero,
    adjoint_newvector_layer w G.T G.u i x hi]
  by_cases hneg : i < 0
  · rw [T.neg _ hneg,G.T.neg _ hneg]
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hneg)
  have hp : (1:ℝ) < Ideal.absNorm w.maximalIdeal.asIdeal := by
    exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  rw [← ww_unitary_trace G.α G.ha,← hq] at hb
  have hm := mul_inv_cancel₀ G.α.ne_zero
  rw [mixed_unram_value T rfl (by rw [hq]; exact hp) _ _ hm hb n,
    mixed_unram_value G.T rfl (by rw [G.hq]; exact hp) _ _ hm G.hb n,hq,G.hq]

def adjointSelectedRatio (W : LocalPGL K → ℂ) (a : ℂ) (μ : Measure Kˣ) : ℂ :=
  (↑(∫ y, ‖W (shiftAt w y.val y.ne_zero)‖^2 ∂μ) : ℂ) /
    ((adjointZetaOne w : ℂ) * a / (adjointZetaTwo w : ℂ))

end Local

variable (S E : Finset (FinitePlace F))
    (L : ∀ w ∈ E, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (σ : ∀ w (hw : w ∈ E), (L w hw).D.Ω)
    (g : ∀ w : FinitePlace F, w ∉ S → AdjointGoodData w)

def adjointSelectedValue (a : P → ℂ) (w : P) : ℂ :=
  if w ∈ S then a w else (adjointNormLocal S g (fun _ => 1) w : ℂ)

theorem adjoint_selected_place (sub : S ⊆ E)
    (W : ∀ w : P, LocalPGL (fieldAt w) → ℂ)
    (sh : ∀ w (hw : w ∈ E) y (hy : y ≠ 0), W w (shiftAt w y hy) =
      whittakerAt w (L w hw) (σ w hw) ((L w hw).h (σ w hw)) y)
    (tab : ∀ w, ∀ hw : w ∉ E, MixedSphericalTable w (W w) (g w (fun h => hw (sub h))).α)
    (a : P → ℂ) (μ : ∀ w : P, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]
    (δ : ∀ w : P, (fieldAt w)ˣ) (w : P) :
    adjointSelectedRatio w (W w) (adjointSelectedValue S g a w) (μ w) =
      adjointMVFinite E mixedTraceChar dF (fun w => L w.val w.property)
        (fun w => σ w.val w.property) (adjointNormLocal S g (fun _ => 1))
        (fun v hv => g v (fun h => hv (sub h))) μ δ w /
          (if w ∈ S then a w else 1) := by
  unfold adjointSelectedRatio adjointSelectedValue adjointMVFinite
  by_cases hw : w ∈ E
  · rw [dif_pos hw]
    simp only [sh w hw,Complex.ofReal_div,Complex.ofReal_mul]
    by_cases h : w ∈ S
    · simp only [if_pos h,adjointNormLocal,Complex.ofReal_one,mul_one]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    simp [h]
  have hs : w ∉ S := fun h => hw (sub h)
  rw [dif_neg hw,if_neg hs,if_neg hs,div_one,adjoint_norm_local_value S g _ w hs]
  simp only [adjoint_selected_diagonal w _ _ (tab w hw)]
  rw [integral_mul_left_eq_self (μ:=μ w) (fun y => ‖adjointNewvector w (g w hs).T (g w hs).u y‖^2)]
  simp only [adjointZetaOne,adjointZetaTwo,adjointQ,Complex.ofReal_inv,Complex.ofReal_sub,
    Complex.ofReal_one,Complex.ofReal_pow]

variable [IsTotallyReal F]
    (ξ : Measure (AdeleRing (𝓞 F) F)) (s : Set (AdeleRing (𝓞 F) F))
    (φ : TraceQuotient F → ℂ) (h : InfinitePlace F → ℕ)
    (α : FinitePlace F → ℂˣ) (Lfin : ℂ → ℂ)

theorem adjoint_selected_base (data : TTSelectedWhittaker E L σ α ξ s φ h Lfin)
    (ν : ∀ w : P, Measure (fieldAt w)ˣ) [∀ w, (ν w).IsHaarMeasure]
    (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1) :
    ∃ G : ∀ w : P, w ∉ E → AdjointGoodData w, ∀ w hw, (G w hw).α = α w := by
  obtain ⟨_,_,ha,_,_,W,_,_,_,table,_⟩ := data
  choose G hG using fun w hw =>
    adjoint_selected_good w (W w) (α w) (ha w hw) (table w hw) (ν w) (mass w)
  exact ⟨G,hG⟩

/-- A selected Whittaker tensor at any enlargement. The tensor scalar
is determined by the shifted evaluation used by the common packet.
At all places away from the enlarged set the original tables suffice. -/
theorem adjoint_selected_tensor (sub : S ⊆ E)
    (ha : ∀ w (hw : w ∉ E), (g w (fun h => hw (sub h))).α = α w)
    (data : TTSelectedWhittaker E L σ α ξ s φ h Lfin) :
    ∃ (W : ∀ w : P, LocalPGL (fieldAt w) → ℂ) (R : V → RealPGL → ℂ),
      (∀ p : TraceGroup F, whittakerAxis ψ ξ s φ p =
        ttLineCoefficient E L ξ s φ * ((∏ᶠ w, W w (p.1 w)) * ∏ v, R v (p.2 v))) ∧
      (∀ v y hy, R v (mellinDiag y hy) = lowestWhittaker (h v) y) ∧
      (∀ w (hw : w ∈ E) y (hy : y ≠ 0), W w (shiftAt w y hy) =
        whittakerAt w (L w hw) (σ w hw) ((L w hw).h (σ w hw)) y) ∧
      (∀ w, ∀ hw : w ∉ E, MixedSphericalTable w (W w) (g w (fun h => hw (sub h))).α) ∧
      (∀ (a : P → ℂ) (μ : ∀ w : P, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]
        (δ : ∀ w : P, (fieldAt w)ˣ) (w : P),
        adjointSelectedRatio w (W w) (adjointSelectedValue S g a w) (μ w) =
          adjointMVFinite E mixedTraceChar dF (fun w => L w.val w.property)
            (fun w => σ w.val w.property) (adjointNormLocal S g (fun _ => 1))
            (fun v hv => g v (fun h => hv (sub h))) μ δ w /
              (if w ∈ S then a w else 1)) := by
  obtain ⟨_,_,_,_,_,W,R,sh,prof,table,ρ,fac⟩ := data
  have tab (w : P) (hw : w ∉ E) : MixedSphericalTable w (W w) (g w (fun h => hw (sub h))).α :=
    by rw [ha w hw]; exact table w hw
  have good (w : P) (hw : w ∉ E) : ∀ k ∈ unitAt w, W w k = 1 := by
    let G := g w (fun h => hw (sub h))
    exact (mixed_spherical_mellin w _ G.α G.ha G.ν G.mass (tab w hw)).1
  have e : ρ = ttLineCoefficient E L ξ s φ :=
    whittaker_scalar E mixedTraceChar L σ W good sh ψ ξ s φ R ρ fac h
      (fun v => by simpa only [mellinDiag_one] using prof v 1 one_ne_zero)
  rw [e] at fac
  exact ⟨W,R,fac,prof,sh,tab,fun a μ _ δ =>
    adjoint_selected_place S E L σ g sub W sh tab a μ δ⟩

open scoped InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupHausdorff finiteGroupCompact finiteGroupCountable
  finitePGLHaar_isHaar diagonal_discrete diagonal_countable trace_product_right
  traceQuotientHausdorff traceQuotientOpens traceVolume_finite traceVolume_openPos

variable [Countable F]

/-- Normalization on the original Haar domain, for the continuously
evaluated shell vector used in tt_common_packet. -/
theorem adjoint_selected_packet_unit {ι : Type}
    {component : ∀ w (hw : w ∈ E), ι → (L w hw).D.Ω} {l : Finset ι}
    {D : Set (Ideal (𝓞 F))} {K : ℝ} {r : Places D K → ℕ} {x : ι → Places D K → ℝ}
    {η : V → Measure RealPGL} [∀ j, (η j).IsHaarMeasure]
    {n : V → ℕ}
    (M : PacketModel E mixedTraceChar L component l r x η n (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (B : TraceLevels E mixedTraceChar L component l)
    (he : M.ρ = traceRight (finitePGLHaar F) η)
    (bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ D)
    {Z : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))}
    (low : ∀ i u, M.fixedVector B i u ∈ Z)
    (reps : ContinuousReps (KLFixed η Z (wwLevelIdeal E B.R))) (i : ι) (hi : i ∈ l) :
    let v := M.shellIn B he bad low i
    let p := fun z => evaluation (KLFixed η Z (wwLevelIdeal E B.R)) reps z v
    (∫ z in leftDomain (diagonalPGL F).range,
      ‖p (leftProjection (diagonalPGL F).range z)‖^2
        ∂(finitePGLHaar F).prod (Measure.pi η)) = 1 := by
  intro v p
  have hv : ⟪v.val,v.val⟫_ℂ = 1 := by
    unfold v
    rw [M.shellIn_val B he bad low i hi,M.vector_pair]
    exact prod_eq_one fun w _ => by
      rw [inner_self_eq_norm_sq_to_K,(L w.val w.property).H.unit]
      simp
  have hn : (∫ z, ‖p z‖^2 ∂traceVolume (finitePGLHaar F) η) = 1 := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal,Complex.ofReal_one,← hv,MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [evaluation_ae _ reps v] with z hz
    change v.val z = p z at hz
    rw [inner_self_eq_norm_sq_to_K,hz]
    simp
  have hc : Continuous p := evaluation_cont _ reps v
  have hproj := leftVolume_preserving (diagonalPGL F).range
    ((finitePGLHaar F).prod (Measure.pi η))
  have hmap := integral_map (μ:=((finitePGLHaar F).prod (Measure.pi η)).restrict (leftDomain (diagonalPGL F).range)) hproj.measurable.aemeasurable
    (hc.norm.pow 2).aestronglyMeasurable
  rw [hproj.map_eq] at hmap
  exact hmap.symm.trans hn

open Real
local notation "Γ" => MonoidHom.range (diagonalPGL F)
local notation "H" => TraceGroup F

/-- A single family of actual factors suffices for every enlargement.
The same base unramified parameters, incomplete adjoint value and
exceptional adjoint values are retained. The incomplete standard L-function
may vary with the enlargement. The global norm law remains external. -/
theorem adjoint_selected_comparison {ι : Type} (p : Finset ι) (U : Finset P)
    (N : ∀ w ∈ U, TracePlace w (mixedTraceChar w) (dF w))
    (c : ι → ∀ w hw, (N w hw).D.Ω)
    (G : ι → ∀ w : P, w ∉ S → AdjointGoodData w)
    (Φ : ι → Finset P → TraceQuotient F → ℂ)
    (n : V → ℕ) (D : ι → Finset P → ℂ → ℂ) (β : ι → P → ℂˣ)
    (matchα : ∀ i ∈ p, ∀ w hw, (G i w hw).α = β i w)
    (sel : ∀ T : Finset P, S ⊆ T → ∀ ht : T ⊆ U, ∀ i ∈ p,
      TTSelectedWhittaker T (fun w hw => N w (ht hw)) (fun w hw => c i w (ht hw))
        (β i) ξ s (Φ i T) (fun v => (n v+1)/2) (D i T))
    (η₀ η₁ : Measure H) [η₀.IsHaarMeasure] [η₁.IsHaarMeasure]
    (unit : ∀ T, S ⊆ T → T ⊆ U → ∀ i ∈ p,
      (∫ z in leftDomain Γ, ‖Φ i T (leftProjection Γ z)‖^2 ∂η₀) = 1)
    (κ : ℝ) (v₀ : V)
    (m : V → Measure ℝˣ) [∀ v, (m v).IsHaarMeasure]
    (hm : ∀ v, m v (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (μ : ∀ w : P, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]
    (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) = differentScale dF w) :
    let ρ := fun i T => if ht : T ⊆ U then
      ttLineCoefficient T (fun w hw => N w (ht hw)) ξ s (Φ i T) else 0
    ∃ (W : Finset P → ι → ∀ w : P, LocalPGL (fieldAt w) → ℂ)
      (R : Finset P → ι → V → RealPGL → ℂ),
    (∀ T, S ⊆ T → ∀ ht : T ⊆ U, ∀ i ∈ p,
      (∀ z : H, whittakerAxis ψ ξ s (Φ i T) z =
        ρ i T * ((∏ᶠ w, W T i w (z.1 w)) * ∏ v, R T i v (z.2 v))) ∧
      (∀ v y hy, R T i v (mellinDiag y hy) = lowestWhittaker ((n v+1)/2) y) ∧
      (∀ w (hw : w ∈ T) y (hy : y ≠ 0), W T i w (shiftAt w y hy) =
        whittakerAt w (N w (ht hw)) (c i w (ht hw)) ((N w (ht hw)).h (c i w (ht hw))) y) ∧
      (∀ w ∉ T, MixedSphericalTable w (W T i w) (β i w))) ∧
    ∀ (J : ι → ℂ) (A₀ : ι → P → ℂ),
    (∀ T, S ⊆ T → T ⊆ U → ∀ i ∈ p,
      (↑(∫ z in leftDomain Γ, ‖Φ i T (leftProjection Γ z)‖^2 ∂η₁) : ℂ) =
        2 * adjointCompleteZeta F 2 * ↑(Real.sqrt (absDiscWW F)) / ↑κ *
        ((J i * ∏ w ∈ S, A₀ i w) * adjointGammaFactor (fun v => n v + 1) 1) *
        (∏ v, (↑(∫ y : ℝˣ, ‖(if v = v₀ then ρ i T else 1) *
            R T i v (mellinDiag y.val y.ne_zero)‖^2 ∂m v) : ℂ) /
          ((Complex.Gammaℝ 1 / Complex.Gammaℝ 2) *
          (Complex.Gammaℝ (1+1) * Complex.Gammaℂ (1+↑(n v+1:ℕ)-1)))) *
        (∏' w, adjointSelectedRatio w (W T i w) (adjointSelectedValue S (G i) (A₀ i) w) (μ w))) ↔
    (∀ T : Finset P, ∀ h : S ⊆ T, ∀ ht : T ⊆ U, ∀ i ∈ p,
      (∀ w ∈ S, A₀ i w ≠ 0) ∧ ((J i).re : ℂ) = J i ∧
      1 = adjointMVConstant η₀ η₁ (adjointCompleteTwo F) κ * ‖ρ i T‖^2 *
      ((J i).re * (∏ v, adjointRealAtOne (n v))) *
      (∏ v, (∫ y : ℝˣ, ‖lowestWhittaker ((n v+1)/2) y.val‖^2 ∂mixedRealUnitsMeasure) /
        (π * adjointRealAtOne (n v))) *
      (∏' w, adjointFiniteRatio T mixedTraceChar dF (fun w => N w.val (ht w.property))
        (fun w => c i w.val (ht w.property)) (adjointNormLocal S (G i) (fun _ => 1))
        adjointZetaOne adjointZetaTwo (fun v hv => G i v (fun h' => hv (h h'))) w).re) := by
  intro ρ
  choose! W R fac prof sh tab eq using fun (T : Finset P) (hs : S ⊆ T) (ht : T ⊆ U)
      (i : ι) (hi : i ∈ p) =>
    adjoint_selected_tensor S T (fun w hw => N w (ht hw)) (fun w hw => c i w (ht hw))
      (G i) ξ s (Φ i T) (fun v => (n v+1)/2) (β i) (D i T)
      hs (fun w hw => matchα i hi w _)
      (sel T hs ht i hi)
  refine ⟨W,R,?_,?_⟩
  · intro T hs ht i hi
    refine ⟨?_,prof T hs ht i hi,sh T hs ht i hi,?_⟩
    · intro z
      rw [fac T hs ht i hi z]
      simp only [ρ,dif_pos ht]
    intro w hw
    rw [← matchα i hi w (fun h => hw (hs h))]
    exact tab T hs ht i hi w hw
  intro J A₀
  rw [← adjoint_complete_comparison η₀ η₁ p (leftDomain Γ)
    (fun i T z => Φ i T (leftProjection Γ z)) κ v₀ n m hm S U mixedTraceChar dF N c A₀ G ρ J μ
    (fun _ => 1) hμ unit]
  refine forall_congr' fun T => forall_congr' fun hs => forall_congr' fun ht =>
    forall_congr' fun i => forall_congr' fun hi => ?_
  simp only [prof T hs ht i hi,eq T hs ht i hi (A₀ i) μ (fun _ => 1)]

end QuadraticTwists.Hilbert.Hecke
