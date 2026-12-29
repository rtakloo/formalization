import HilbertAdjointJointRows
import HilbertAdjointSelectedTensor
import HilbertHarmonicCapMass
import HilbertHarmonicIndexedTwist

/-! §29, lines 6810–6834. Use only the fixed base conductor cutoff.
The ambient packet and its WW constants precede the choice of event.
Keep the actual norm tables on the event and construct tables off it
from the base shell. Only traces in the WW window need to agree. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset Oscillation
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst axisMeas axisInv hHaar
attribute [local instance] trace_product_haar
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000
variable {F ι : Type} [Field F] [NumberField F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F

def adjointBaseWW (E : Finset P) (K B W : ℝ) (p : Finset ι) (m : ι → ℝ)
    (α : ι → P → ℂˣ) : Prop :=
  ∀ Ω : Finset ι, Ω ⊆ p →
  ∀ g : ι → ∀ w : P, w ∉ E → AdjointGoodData w,
  (∀ i ∈ Ω, ∀ q : Places (mixedPrimeSet E) K,
    (adjointNormParam E (g i) (goodPlace q) : ℂ).re = (α i (goodPlace q):ℂ).re) →
  ∃ G : ι → ∀ w : P, w ∉ E → AdjointGoodData w,
    (∀ i ∈ Ω, G i = g i) ∧
    (∀ i ∈ p, (if i ∈ Ω then m i else 0) ≤ m i) ∧
    WW (mixedPrimeSet E) K B W p m (fun i => harmonicTraceCoeff E (adjointNormParam E (G i)))

theorem adjoint_base_extend (E : Finset P) (K B W : ℝ) (p : Finset ι) (m : ι → ℝ)
    (α : ι → P → ℂˣ) (pos : ∀ i ∈ p, 0 ≤ m i)
    (unit : ∀ i ∈ p, ∀ w ∉ E, ‖(α i w:ℂ)‖ = 1)
    (tab : ∀ i ∈ p, ∀ w ∉ E, ∃ A, MixedSphericalTable w A (α i w))
    (trace : WW (mixedPrimeSet E) K B W p m (fun i => harmonicTraceCoeff E (α i))) :
    adjointBaseWW E K B W p m α := by
  intro Ω _ g matchT
  have ext (i : ι) (hi : i ∈ p) (w : P) (hw : w ∉ E) :
      ∃ G : AdjointGoodData w, G.α = α i w := by
    obtain ⟨A,hA⟩ := tab i hi w hw
    exact adjoint_selected_good w A (α i w) (unit i hi w hw) hA (g i w hw).ν (g i w hw).mass
  choose G hG using ext
  let H := fun i => if hi : i ∈ p ∧ i ∉ Ω then G i hi.1 else g i
  have keep (i) (hi : i ∈ Ω) : H i = g i := by simp [H,hi]
  refine ⟨H,keep,fun i hi => by split <;> first | exact le_rfl | exact pos i hi,?_⟩
  intro a ha hb hc
  have hm : a ∈ awayIdeals (mixedPrimeSet E) K := by
    refine (awayIdeals_mem a).mpr ⟨?_,hb,hc⟩
    intro hz
    norm_num [hz] at ha
  have eq (i) (hi : i ∈ p) :
      harmonicTraceCoeff E (adjointNormParam E (H i)) a = harmonicTraceCoeff E (α i) a := by
    let sat := fun q : Places (mixedPrimeSet E) K => 2 * (α i (goodPlace q):ℂ).re
    have hunit (w) (hw : w ∉ E) : ‖(adjointNormParam E (H i) w : ℂ)‖ = 1 := by
      simp only [adjointNormParam,dif_pos hw]
      exact (H i w hw).ha
    unfold harmonicTraceCoeff
    rw [adjoint_packet_coeff E sat (α i) (unit i hi) (fun _ => rfl) hm,
      adjoint_packet_coeff E sat _ hunit _ hm]
    intro q
    unfold sat
    by_cases h : i ∈ Ω
    · rw [keep i h,matchT i h q]
    have hq : goodPlace q ∉ E := fun h' => q.property.2.2.1
      ⟨_,h',congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal
        (FinitePlace.maximalIdeal_mk (goodPrime q))⟩
    simp only [H,dif_pos (show i ∈ p ∧ i ∉ Ω from ⟨hi,h⟩),adjointNormParam,dif_pos hq,hG]
  rw [sum_congr rfl (fun i hi => congrArg (m i * ·) (eq i hi))]
  exact trace a ha hb hc


variable [IsTotallyReal F] [Countable F]
variable (E : Finset (FinitePlace F))
    (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (v : InfinitePlace F)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
    (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (ha : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
    (N : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
      (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (D : ∀ w, MixedFamily w (N w))
    (x : ∀ w, ι → (N w).D.Ω)

include v cover axis ha in
theorem adjoint_base_cut (r c : P → ℕ) (U : ∀ w, SpectralTest (N w).D (N w).h)
    (hu : ∀ w y, (U w).A y = if ((D w).label y).1 ≤ max 2 (c w+2*r w) then 1 else 0)
    (h : V → ℕ) (hh : ∀ j, 2 ≤ h j)
    (α : ι → P → ℂˣ) (Lfin : ι → ℂ → ℂ) (ρ : ι → Finset P → ℂ) (adm : ι → Prop) :
    let T := fun w (_ : w ∈ E) => { N w with B := U w }
    let K := ∏ j, 2 * (h j:ℝ)
    let m := adjointWeightedMass (fun j => 2*h j-1) ρ E
    harmonicCapShell E T η ξ s h hh (fun w _ => x w) α Lfin
      (fun i A => ‖ρ i A‖^2) adm →
    ∃ p : Finset ι,
      (∀ i, i ∈ p ↔ adm i ∧ ∀ w ∈ E, ((D w).label (x w i)).1 ≤ max 2 (c w+2*r w)) ∧
      adjointBaseWW E K (∏ w ∈ E, familyIntegral E mixedTraceChar T w)
        (ttWWCost E T (1/4)) p m α := by
  intro T K m shell
  let DT : ∀ w hw, MixedFamily w (T w hw) := fun w _ =>
    ⟨(D w).label,(D w).x,(D w).family,(D w).unram⟩
  let b := fun i A => ‖ρ i A‖^2
  obtain ⟨_,S,pkt,mem⟩ := harmonic_cap_shell E T η v cover ξ s axis ha DT h hh
    (fun w _ => x w) α Lfin b adm shell
  have tr := harmonic_packet_ww E T η v cover ξ s axis ha h hh
    (fun w _ => x w) α Lfin b S pkt
  let ok := fun i => ∀ w ∈ E, ((D w).label (x w i)).1 ≤ max 2 (c w+2*r w)
  let a := fun i => ∏ w ∈ E, if hw : w ∈ E then (T w hw).B.A (x w i) else 1
  have eq (i) : a i = if ok i then 1 else 0 := by
    by_cases e : ok i
    · rw [if_pos e]
      refine prod_eq_one fun w hw => ?_
      rw [dif_pos hw]
      exact (hu w _).trans (if_pos (e w hw))
    rw [if_neg e]
    unfold ok at e
    push_neg at e
    obtain ⟨w,hw,he⟩ := e
    apply prod_eq_zero hw
    rw [dif_pos hw]
    exact (hu w _).trans (if_neg (not_le.mpr he))
  have active (i) (hi : ok i) (w : E) : (T w.val w.property).B.A (x w.val i) ≠ 0 := by
    change (U w.val).A _ ≠ 0
    rw [hu,if_pos (hi _ w.property)]
    exact one_ne_zero
  let p := S.filter ok
  have spec (i) : i ∈ p ↔ adm i ∧ ok i := by
    rw [show p = S.filter ok from rfl,mem_filter]
    exact and_congr_left fun hi => (mem i (active i hi)).1
  refine ⟨p,spec,?_⟩
  have u (i) (hi : i ∈ p) := (mem i (active i (mem_filter.mp hi).2)).2 (mem_filter.mp hi).1
  refine adjoint_base_extend E K _ _ p m α ?_ (fun i hi => (u i hi).2.2.2) ?_ ?_
  · intro i _
    unfold m adjointWeightedMass
    rw [adjoint_packet_mass E _ _ (ρ i E) rfl]
    exact div_nonneg (sq_nonneg _) (spectralDen_pos E _ (fun j => (tt_row_weight (hh j)).1)).le
  · obtain ⟨p₀,hs,_,_,_,_,_,_,_,_,_,_,_,reps,data,_⟩ := pkt
    intro i hi w hw
    have hi' : i ∈ p₀ := by
      have hiS := mem_filter.mp hi
      have hne : a i ≠ 0 := by rw [eq,if_pos hiS.2]; exact one_ne_zero
      exact (mem_filter.mp (hs.symm ▸ (show i ∈ S.filter (fun j => a j ≠ 0) from
        mem_filter.mpr ⟨hiS.1,hne⟩))).1
    obtain ⟨_,_,_,_,_,W,_,_,_,tab,_⟩ := data i hi'
    exact ⟨W w,tab w hw⟩
  · intro I hI hK hc
    have e : ∑ i ∈ p, m i * harmonicTraceCoeff E (α i) I =
        ∑ i ∈ S, m i * a i * harmonicTraceCoeff E (α i) I := by
      rw [show p = S.filter ok from rfl,sum_filter]
      refine sum_congr rfl fun i _ => ?_
      rw [eq]
      split <;> simp
    rw [e]
    exact tr I hI hK hc

/- One pair of constants works for all the prescribed events with
these conductor caps and for all enlargements in the norm inputs.
Only the base shell with the common squared coefficients is used. -/
include v cover axis ha in
theorem adjoint_base_majorant (r c₀ : P → ℕ)
    (h : ℕ → V → ℕ) (hh : ∀ k j, 2 ≤ h k j)
    (α : ℕ → ι → P → ℂˣ) (Lfin : ℕ → ι → ℂ → ℂ)
    (ρ : ℕ → ι → Finset P → ℂ) (adm : ℕ → ι → Prop)
    (models : ∀ B : ∀ w ∈ E, SpectralTest (N w).D (N w).h,
      let T := fun w hw => { N w with B := B w hw }
      ∀ᶠ k in atTop, harmonicCapShell E T η ξ s (h k) (hh k)
        (fun w _ => x w) (α k) (Lfin k) (fun i U => ‖ρ k i U‖^2)
        (fun i => adm k i ∧ ∀ w ∉ E, ((D w).label (x w i)).1 = 0)) :
    ∃ B W : ℝ, ∀ᶠ k in atTop,
      let K := ∏ j, 2 * (h k j:ℝ)
      let m := adjointWeightedMass (fun j => 2*h k j-1) (ρ k) E
      ∃ p : Finset ι, adjointBaseWW E K B W p m (α k) ∧
      ∀ (l : P → ℕ) (sg : P → Bool) (old : P → Option Bool) (lev : P → Option ℕ)
        (twist : ∀ w, (N w).D.Ω → (N w).D.Ω)
        (δ : ℕ → ℝ), (∀ n, 0 ≤ δ n) → Tendsto δ atTop (𝓝 0) →
      (∀ w n, localTestConclusion (N w).D (D w).label (N w).h
        (twist w) (r w) (c₀ w) (harmonicJointRule E l sg old lev w) (δ n)) →
      ∀ (A Z : ι → ℂ → ℂ) (tw : ι → ι) (s₀ Y Ω : ℕ → Finset ι),
      harmonicIndexedPacket E l sg old lev adm
        (fun w i => (D w).label (x w i)) (fun w i => (D w).label (twist w (x w i)))
        A Z tw s₀ Y Ω → Ω k ⊆ p := by
  choose U hu using fun w : P => harmonic_packet_cutoff w (N w) (D w)
    (mixed_trace_exact w) (r w) (c₀ w)
  let T := fun w (_ : w ∈ E) => { N w with B := U w }
  refine ⟨∏ w ∈ E, familyIntegral E mixedTraceChar T w, ttWWCost E T (1/4),?_⟩
  filter_upwards [models (fun w _ => U w)] with k shell
  intro K m
  obtain ⟨p,spec,ww⟩ := adjoint_base_cut E η v cover ξ s axis ha N D x r c₀ U hu
    (h k) (hh k) (α k) (Lfin k) (ρ k)
    (fun i => adm k i ∧ ∀ w ∉ E, ((D w).label (x w i)).1 = 0) shell
  refine ⟨p,ww,?_⟩
  intro l sg old lev twist δ he ht tests A Z tw s₀ Y Ω packet i hi
  obtain ⟨ok,localLaw⟩ := (packet.2.1 k i).mp hi
  refine (spec i).mpr ⟨⟨ok,?_⟩,?_⟩
  · intro w hw
    simpa only [harmonicJointRule,if_neg hw] using localLaw w
  intro w _
  obtain ⟨_,_,sub,_⟩ := harmonic_local_limits w (N w) (D w) (mixed_trace_exact w)
    (twist w) (r w) (c₀ w) (harmonicJointRule E l sg old lev w) δ he ht (tests w)
  exact sub (show harmonicJointRule E l sg old lev w
    (twistPair (D w).label (twist w) (x w i)) from localLaw w)

omit [IsTotallyReal F] [Countable F] in
theorem adjoint_base_joint {Λ Χ : Type} (level : P → ℝ)
    (cuspidal : Λ → Prop) (central : Λ → ℝ → ℂ)
    (conduct : Λ → ℝ) (full : Λ → ℂ → ℂ)
    (c : ℝ) (q : V → ℝ) (H J B W R : ℝ)
    (h : V → ℕ) (Ω : Finset ι) (ρ : ι → Finset P → ℂ) (α : ι → P → ℂˣ) :
    let n := fun v => 2*h v-1
    let k := fun v => 2*h v
    let K := ∏ v, 2*(h v:ℝ)
    let U := adjointCutoff E R
    ∀ p : Finset ι, adjointBaseWW E K B W p (adjointWeightedMass n ρ E) α →
    Ω ⊆ p →
    ∀ (τ : ∀ w : P, fieldAt w → ℂ) (d : P → ℕ)
      (L : ∀ w ∈ U, TracePlace w (τ w) (d w))
      (σ : ι → ∀ w hw, (L w hw).D.Ω)
      (g : ι → ∀ w : P, w ∉ E → AdjointGoodData w)
      (Z : ι → ℂ) (Y : Finset ι) (X : Finset Χ) (lift : ι → Λ) (tw : Χ → ι → ι)
      (β : ι → P × Fin 3 → ℂ),
    let a := fun i => adjointNormParam E (g i)
    (∀ i ∈ Ω, ∀ t : Places (mixedPrimeSet E) K,
      (a i (goodPlace t):ℂ).re = (α i (goodPlace t):ℂ).re) →
    (∀ i ∈ Ω, adjointJointBase E c q n (ρ i) (Z i) ∧
      adjointJointEdges E U τ d L (σ i) (g i) (ρ i)) →
    (Y.card:ℝ) ≤ H → (X.card:ℝ) ≤ J →
    (∀ i ∈ Ω \ Y, ∀ j ∈ Ω \ Y, lift i = lift j → ∃ χ ∈ X, tw χ i = j) →
    (∀ i ∈ Ω \ Y, cuspidal (lift i) ∧ (∀ t : ℝ, 0 < t → central (lift i) t = 1) ∧
      (∀ j, j.1 ∈ E → ‖β i j‖ ≤ 1) ∧ adjointTripleMatch E (a i) (β i) ∧
      adjointFullRay (β i) (full (lift i)) ∧
      Z i = full (lift i) 1 * adjointDeletion E (β i) 1 ∧
      ∃ (T : Finset P) (A : P → ℝ) (ε : ℂ) (M u : ℝ),
      E ⊆ T ∧ (∀ w ∈ T, adjointWDRealization (A w) (if w ∈ E then level w else 0)) ∧
      let N₀ := ((NumberField.discr F).natAbs:ℝ)^3 * adjointFiniteCost T A
      conduct (lift i) = N₀ * (∏ v, adjointArchCost 3 (k v)) ∧
      ‖ε‖ = 1 ∧ 1 ≤ N₀ ∧ (∀ s : ℂ, s.re = -1 → full (lift i) s = ε * (N₀:ℂ)^(1/2 - s) *
        (∏ v, adjointGammaQuotient (k v) s) * full (lift i) (1-s)) ∧
      0 ≤ u ∧ ∀ z : ℂ, -1 < z.re → z.re < 2 → ‖full (lift i) z‖ ≤ M * Real.exp (u * ‖z‖^2)) →
    adjointJointInput E level cuspidal central conduct full c q H J B W R h Ω ρ := by
  intro n k K U p base sub τ d L σ g Z Y X lift tw β a matchT norm hY hX fib data
  obtain ⟨G,eq,major,ww⟩ := base Ω sub g matchT
  refine ⟨τ,d,L,σ,G,Z,p,adjointWeightedMass n ρ E,Χ,Y,X,lift,tw,β,
    ?_,sub,major,ww,hY,hX,fib,?_⟩
  · intro i hi
    rw [eq i hi]
    exact norm i hi
  intro i hi
  simp only [eq i (mem_sdiff.mp hi).1]
  exact data i hi

end QuadraticTwists.Hilbert.Hecke
