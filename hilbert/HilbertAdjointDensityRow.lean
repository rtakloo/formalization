import HilbertAdjointDensityFamily
import HilbertAdjointPacketRow

/-! Manuscript v1.tex §29, lines 6897–6926. Use the universal GL₃
density estimate of Thorner–Zaman, Theorem 1.2 and (1.4), with the
normalization and inputs of HilbertAdjointDensityFamily. The finite
deleted factors are padded by zero parameters up to degree three. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField IsDedekindDomain MeasureTheory Finset Oscillation Real Filter
open scoped ComplexConjugate Classical nonZeroDivisors ENNReal
variable {F : Type} [Field F] [NumberField F]

def adjointDeletion (E : Finset (FinitePlace F)) (β : FinitePlace F × Fin 3 → ℂ) (s : ℂ) :=
  ∏ j ∈ E ×ˢ (univ : Finset (Fin 3)), (1-β j*adjointPrimePower j.1 s)

theorem adjoint_deletion_control (E : Finset (FinitePlace F)) (β : FinitePlace F × Fin 3 → ℂ)
    (hb : ∀ j, j.1 ∈ E → ‖β j‖ ≤ 1) :
    Differentiable ℂ (adjointDeletion E β) ∧
    ∀ s : ℂ, 0 < s.re → adjointDeletion E β s ≠ 0 ∧
      ‖adjointDeletion E β s‖ ≤ (2:ℝ)^(E.card*3) := by
  constructor
  · unfold adjointDeletion
    apply Differentiable.finset_prod
    intro j _
    have hp : Differentiable ℂ (adjointPrimePower j.1) := by
      have hn : (Ideal.absNorm j.1.maximalIdeal.asIdeal : ℂ) ≠ 0 := by
        exact_mod_cast (zero_lt_one.trans
          (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm j.1.maximalIdeal)).ne'
      exact differentiable_id.neg.const_cpow (.inl hn)
    exact (differentiable_const _).sub (hp.const_mul _)
  intro s hs
  have lt (j : FinitePlace F × Fin 3) (hj : j.1 ∈ E) :
      ‖β j * adjointPrimePower j.1 s‖ < 1 := by
    have hq : 1 < (Ideal.absNorm j.1.maximalIdeal.asIdeal:ℝ) := by
      exact_mod_cast NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm j.1.maximalIdeal
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hb _ hj)).trans_lt ?_
    unfold adjointPrimePower
    rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hq),Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos hs)
  unfold adjointDeletion
  constructor
  · refine prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun h => ?_
    have t := lt j (mem_product.mp hj).1
    rw [← h,norm_one] at t
    exact lt_irrefl _ t
  rw [norm_prod]
  refine le_trans (prod_le_prod (fun _ _ => norm_nonneg _) (g:=fun _ => (2:ℝ)) ?_) ?_
  swap
  · simp
  intro j hj
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]
  change 1 + ‖β j * adjointPrimePower j.1 s‖ ≤ (2:ℝ)
  linarith [lt j (mem_product.mp hj).1]

variable {κ ι Λ : Type} [IsTotallyReal F] [Countable F]
local notation "U" => AdeleRing (𝓞 F) F
local notation "V" => InfinitePlace F
attribute [local instance] adelicMeas adelicBorel fieldMeas planeAction localMeas localBorel
  axisIntMeas axisIntBorel localProper hHaar pairSigma pairInv

attribute [local instance] addA addAA rationalInv rationalConst rationalMeas axisAction axisConst axisMeas axisInv
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right
set_option synthInstance.maxHeartbeats 200000

set_option maxHeartbeats 9000000 in
theorem adjoint_density_packet (v : V)
    (n : V → ℕ) (hn : ∀ j, 3 ≤ n j)
    (even : ∀ j, Even (n j + 1))
    {K : ℝ} (weight : ∏ j, ((n j:ℝ)+1) = K)
    (bad : Finset (FinitePlace F))
    (level : FinitePlace F → ℝ) (B₀ G : ℝ)
    (hk : 3 ≤ K) (hk' : (2:ℝ)^(bad.card*3) ≤ K)
    (hcap : ((NumberField.discr F).natAbs:ℝ)^3 *
      adjointFiniteCost bad (fun w => 4 * level w) *
      (((3:ℝ)+1)^3)^Fintype.card V ≤ K)
    (family : ℝ → Finset Λ) (unitaryCuspidalGL3 : Λ → Prop)
    (central : Λ → ℝ → ℂ) (conduct : Λ → ℝ) (full : Λ → ℂ → ℂ)
    (zeros : Λ → ℝ → ℝ → Multiset ℂ)
    (univLaw : ∀ Q u, u ∈ family Q ↔ unitaryCuspidalGL3 u ∧
      (∀ t : ℝ, 0 < t → central u t = 1) ∧ conduct u ≤ Q)
    (zeroLaw : ∀ u, unitaryCuspidalGL3 u → ∀ σ T : ℝ, ∀ z : ℂ,
      z ∈ zeros u σ T ↔ full u z = 0 ∧ σ < z.re ∧ |z.im| ≤ T)
    (tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((zeros u σ T).card:ℝ)) ≤
        B₀ * (Q*T^(Module.finrank ℚ F))^(adjointTZPower * (1-σ)))
    (J₀ : ℝ) (count : ∀ Y : ℝ, 1 ≤ Y → ((awayIdeals (F:=F) ∅ Y).card:ℝ) ≤ J₀ * Y)
    (l : Finset κ)
    (data : ∀ w ∈ bad, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (component : ∀ w (hw : w ∈ bad), κ → (data w hw).D.Ω)
    {sat : κ → Places (mixedPrimeSet bad) K → ℝ}
    {η : InfinitePlace F → Measure RealPGL} [∀ j, (η j).IsHaarMeasure]
    (kl : ∀ j, Integrable (realTestPGL (n j) (even j)) (η j))
    {levels : TraceLevels bad mixedTraceChar data component l}
    (hMass : ∀ w : bad, (data w.val w.property).D.μ ((levels.family w).levels 0) = 1)
    {P : PacketModel bad mixedTraceChar data component l (fun _ => 0) sat η n
      (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))}
    (powers : P.AllPowers)
    (hb : ∀ i : l, ∀ j, ‖klGoodAction (P.good i j) 1‖ ≤ 2)
    (regular : P.ρ = traceRight (finitePGLHaar F) η)
    (support : levels.wwLevel.FullSupport)
    {cusp : Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η))}
    (law : KLOperatorLaw η cusp n even)
    (low : ∀ i u, P.fixedVector levels i u ∈ cusp)
    (exhaust : KLFixed η cusp (wwLevelIdeal bad levels.R) ≤ P.fixedSpan levels)
    (dim : FiniteDimensional ℂ ↥(KLFixed η cusp (wwLevelIdeal bad levels.R)))
    (reps : ContinuousReps (KLFixed η cusp (wwLevelIdeal bad levels.R)))
    (hbad : ∀ w ∉ bad, localExponent (differentIdeal ℤ (𝓞 F)) w = 0)
    (cond : ∀ w (hw : w ∈ bad), (data w hw).D.Ω → ℕ)
    (bound : FinitePlace F → ℕ)
    (cut : ∀ w (hw : w ∈ bad) σ, (data w hw).B.A σ =
      if cond w hw σ ≤ bound w then 1 else 0) :
    ∃ (μ : Measure U) (s : Set U),
    μ.IsAddHaarMeasure ∧ μ.Regular ∧ IsAddFundamentalDomain F s μ ∧ μ s = 1 ∧
    let ψ : U → ℂ := mixedDomainChar mixedTraceChar
    let vec := P.shellIn levels regular (fun w => (mixed_prime_mem bad w).mpr) low
    let point := traceAxis bad mixedTraceChar data
    let evalAt := evaluation (KLFixed η cusp (wwLevelIdeal bad levels.R)) reps
    let t := traceTests bad mixedTraceChar data
    let E := Real.exp (-2*Real.pi*Fintype.card V)
    let phase := fun x => conj (ψ x)
    let ev := fun x => phase x • evalAt (point x)
    let W := fun i x => ev x (vec i)
    let L := coverIdeal bad t.fixed
    let d := fun w => coverCost w (t.fixed w).indices (t.fixed w).B
    let C := ∏ w ∈ bad, max 1 (d w)
    let ν := μ.restrict s
    let ρ := fun i => (∫ x, W i x ∂ν) / (E : ℂ)


    let Z := Real.sqrt (absDiscWW F) * ∏ j, projMass (n j)
    let B := ∏ w ∈ bad, familyIntegral bad mixedTraceChar data w
    let cost := wwCost (Fintype.card V) (C * divisorCost F (1/8)) (Ideal.absNorm L) (1/8)

    ∀ (Ω : Finset ι) (j : ι → κ), Set.InjOn j Ω → (∀ i ∈ Ω, j i ∈ l) →
    (∀ i ∈ Ω, ∀ w (hw : w ∈ bad), cond w hw (component w hw (j i)) ≤ bound w) →
    ∀ (b : ι → Finset (FinitePlace F) → ℝ), (∀ i ∈ Ω, b i bad = ‖ρ (j i)‖^2) →
    ∀ α : ι → FinitePlace F → ℂˣ, (∀ i ∈ Ω, ∀ w ∉ bad, ‖(α i w : ℂ)‖ = 1) →
    (∀ i ∈ Ω, ∀ q, sat (j i) q = 2 * (α i (goodPlace q) : ℂ).re) →
    ∀ (c H J R : ℝ) (W₀ : ι → ℝ),
    (∀ i ∈ Ω, adjointMass (b i) Z bad * W₀ i = c / (∏ v, (n v:ℝ))) →
    ∀ (Χ : Type) (D : Finset ι) (X : Finset Χ) (lift : ι → Λ) (tw : Χ → ι → ι),
    (D.card:ℝ) ≤ H → (X.card:ℝ) ≤ J →
    (∀ i ∈ Ω \ D, ∀ j ∈ Ω \ D, lift i = lift j → ∃ χ ∈ X, tw χ i = j) →
    (∀ i ∈ Ω \ D, unitaryCuspidalGL3 (lift i) ∧
      (∀ t : ℝ, 0 < t → central (lift i) t = 1) ∧
      ∃ (T : Finset (FinitePlace F)) (A : FinitePlace F → ℝ), bad ⊆ T ∧
        (∀ w ∈ T, adjointWDRealization (A w) (if w ∈ bad then level w else 0)) ∧
        conduct (lift i) = ((NumberField.discr F).natAbs:ℝ)^3 *
          adjointFiniteCost T A * ∏ v, adjointArchCost 3 (n v + 1)) →
    ∀ β : ι → FinitePlace F × Fin 3 → ℂ,
    let Lstar := fun i z => full (lift i) z * adjointDeletion bad (β i) z
    (∀ i ∈ Ω \ D, (∀ j, j.1 ∈ bad → ‖β i j‖ ≤ 1) ∧
      Differentiable ℂ (full (lift i)) ∧
      (∀ z : ℂ, 7/8 ≤ z.re → z.re ≤ 2 → |z.im| ≤ 2*log K^2 → ‖full (lift i) z‖ ≤ K^G) ∧
      (∀ z : ℂ, 1 < z.re → HasProd (fun w : {w : FinitePlace F // w ∉ bad} =>
        adjointEulerFactor w.val (α i w.val) z) (Lstar i z)) ∧
      (W₀ i:ℂ) * adjointZetaDen bad 0 = Lstar i 1) →
    (∃ (g : ∀ i ∈ Ω, ∀ w ∈ adjointCutoff bad R \ bad, AdjointGoodData w),
    (∀ i hi w hw, α i w = (g i hi w hw).α) ∧
    (∀ i (hi : i ∈ Ω), ∀ T, bad ⊆ T → T ⊆ adjointCutoff bad R →
      ∀ w (h : w ∈ adjointCutoff bad R \ bad), w ∉ T →
      ∃ (scale : ℝ) (τ : fieldAt w → ℂ) (n : ℕ) (L : TracePlace w τ n) (σ : L.D.Ω),
      (1 = scale * b i T * (∫ y, ‖adjointNewvector w (g i hi w h).T (g i hi w h).u y‖^2
        ∂(g i hi w h).ν)) ∧
      (1 = scale * b i (insert w T) * (∫ y, ‖whittakerAt w L σ (L.h σ) y‖^2 ∂L.P.ν)))) →

    adjointAnalyticRow bad c |B + cost * J₀^2| H J 2 adjointTZPower B₀ (G+1) R K (Module.finrank ℚ F)
      (fun v => n v + 1) Ω b Z := by
  obtain ⟨μ,s,hμ,hr,hdom,hvol,hrow⟩ := adjoint_packet_row (ι:=ι) (P:=P) (levels:=levels)
    v n hn even weight bad J₀ count l data component kl hMass powers hb regular support
    law low exhaust dim reps hbad cond bound cut
  refine ⟨μ,s,hμ,hr,hdom,hvol,?_⟩
  intro ψ vec point evalAt t E phase ev W L d C ν ρ Z B cost Ω j inj sub cover b hcoeff α ha hα
    c H J R W₀ hw Χ D X lift tw hD hX fiber members β Lstar analytic loc
  refine hrow Ω j inj sub cover b hcoeff α ha hα c H J 2 adjointTZPower B₀
    (G+1) R (Module.finrank ℚ F) W₀ hw ?_ loc
  let uSet := (Ω \ D).image lift
  have su : uSet ⊆ family (K^(2+1:ℝ)) := by
    intro u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    obtain ⟨hc,ht,T,A,hT,hA,eq⟩ := members i hi
    refine (univLaw _ _).mpr ⟨hc,ht,eq.le.trans ?_⟩
    refine (adjoint_analytic_cap bad T hT A level hA _ _ (by positivity) (by norm_num)
      (fun v => n v + 1) (fun v => Nat.succ_pos (n v))).trans ?_
    simp only [Nat.cast_add,Nat.cast_one,weight]
    rw [show (2+1:ℝ) = (↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact (mul_le_mul_of_nonneg_right hcap (sq_nonneg K)).trans_eq (by ring)
  refine ⟨Λ,Χ,D,uSet,X,lift,tw,(fun u a t => (zeros u a t).card),Lstar,?_⟩
  intro δ T σ S
  have hδ : δ < 1/8 := (adjoint_eta_bound 2 adjointTZPower (Module.finrank ℚ F)
    (by norm_num) (by unfold adjointTZPower; positivity)).2
  have left (z : ℂ) (hz : z ∈ S) : 7/8 ≤ z.re := by linarith [hz.1]
  refine ⟨hD,hX,(fun _ hi => mem_image_of_mem lift hi),fiber,?_,
    adjoint_density_image _ family zeros B₀ tz K hk uSet su,?_⟩
  · intro i hi z hz he u t hu ht
    have hpos : 0 < z.re := by linarith [left z hz]
    have hne := ((adjoint_deletion_control bad _ (analytic i hi).1).2 z hpos).1
    have hzero := (mul_eq_zero.mp he).resolve_right hne
    exact Multiset.card_pos_iff_exists_mem.mpr
      ⟨z,(zeroLaw _ (members i hi).1 u t z).mpr ⟨hzero,hu,ht⟩⟩
  intro i hi
  obtain ⟨hβ,hd,hpoly,hp,hv⟩ := analytic i hi
  obtain ⟨hd',hb'⟩ := adjoint_deletion_control bad _ hβ
  refine ⟨hp,(hd.mul hd').differentiableOn,?_,hv⟩
  intro z hz
  unfold Lstar
  rw [norm_mul,Real.rpow_add (by linarith : 0 < K),Real.rpow_one]
  exact mul_le_mul (hpoly _ (left z hz) hz.2.1 hz.2.2)
    ((hb' z (by linarith [left z hz])).2.trans hk') (norm_nonneg _)
    (Real.rpow_nonneg (by linarith) _)

end QuadraticTwists.Hilbert.Hecke
