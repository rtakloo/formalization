import HilbertHarmonicIndexedRay
import HilbertHarmonicCarrierUniform
import HilbertHarmonicRationalAction

/-! §30, lines 7047–7060. The same determinant action used in local
Plancherel inversion transports the positivity condition in the
compatibility test. Use one reference pattern for the ambient count. -/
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
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

theorem harmonic_pattern_regular (D : TestDual) (a b : D.Ω)
    (U : D.X a ≃ₗᵢ[ℂ] D.X b) (χ : D.G → ℂ) (hl : IsLocallyConstant χ)
    (law : ∀ x y, χ (x*y⁻¹) = χ x * conj (χ y))
    (inter : ∀ x v, D.ρ b x (U v) = χ x • U (D.ρ a x v))
    (ha : harmonicWeakRegular D a) : harmonicWeakRegular D b := by
  intro f hf pos v
  obtain ⟨u,rfl⟩ := U.surjective v
  have sm : SmoothTest D (fun x => χ x * f x) := ⟨hl.mul hf.1,hf.2.mul_left⟩
  let A : D.X a →L[ℂ] D.X b := U.toContinuousLinearEquiv.toContinuousLinearMap
  have comm : A (∫ x, (χ x * f x) • D.ρ a x u ∂D.μ) =
      ∫ x, f x • D.ρ b x (U u) ∂D.μ := by
    rw [← ContinuousLinearMap.integral_comp_comm A (smooth_integrable D sm a u)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show U ((χ x * f x) • D.ρ a x u) = f x • D.ρ b x (U u)
    rw [map_smul,inter,smul_smul,mul_comm]
  rw [← comm]
  change 0 ≤ (inner (𝕜:=ℂ) (U u) (U _)).re
  rw [U.inner_map_map]
  apply ha _ sm
  intro g hg
  have sg : SmoothTest D (fun x => χ x * g x) := ⟨hl.mul hg.1,hg.2.mul_left⟩
  refine (pos _ sg).trans_eq (congrArg Complex.re ?_)
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [map_mul,law]
  ring

section Local
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    {τ : fieldAt w → ℂ} {d : ℕ} (L : TracePlace w τ d)

theorem harmonic_pattern_twist (a b : L.D.Ω)
    (U : L.D.X a ≃ₗᵢ[ℂ] L.D.X b)
    (inter : ∀ (m : InvertibleAt w) y, L.D.ρ b (L.H.e (projAt w m)) (U y) =
      twistUnramified w m.val.det • U (L.D.ρ a (L.H.e (projAt w m)) y))
    (ha : harmonicWeakRegular L.D a) : harmonicWeakRegular L.D b := by
  obtain ⟨χ,hl,h1,hχ⟩ := twist_determinant w L (twistUnramified w)
    (twist_unramified_square w) (twist_unramified_local w)
  have mul (x y) : χ (x*y) = χ x * χ y := by
    obtain ⟨m,rfl⟩ := harmonic_action_surj w L x
    obtain ⟨n,rfl⟩ := harmonic_action_surj w L y
    rw [← L.H.mul,hχ,hχ,hχ,Matrix.det_mul,map_mul]
  refine harmonic_pattern_regular L.D a b U χ hl ?_ ?_ ha
  · intro x y
    have inv : χ y⁻¹ = conj (χ y) := by
      have sq : χ y ^ 2 = 1 := by
        obtain ⟨m,rfl⟩ := harmonic_action_surj w L y
        rw [hχ]
        exact twist_unramified_square w _ m.property
      have eq := mul y⁻¹ y
      rw [inv_mul_cancel,h1] at eq
      rcases sq_eq_one_iff.mp sq with h|h
      · simpa [h] using eq.symm
      · rw [h] at eq ⊢
        rw [mul_neg_one] at eq
        simp only [map_neg,map_one]
        exact neg_eq_iff_eq_neg.mp eq.symm
    rw [mul,inv]
  intro x v
  obtain ⟨m,rfl⟩ := harmonic_action_surj w L x
  rw [hχ,inter]
end Local


section Distribution
open Finset
variable {S ι : Type} [Fintype S]

theorem harmonic_pattern_constant (b : (S → ℤˣ) → ℝ)
    (flip : ∀ p e, b (Function.update e p (-e p)) = b e) (e : S → ℤˣ) :
    b e = b 1 := by
  have aux (T : Finset S) : b (fun p => if p ∈ T then e p else 1) = b 1 := by
    induction T using Finset.induction_on with
    | empty => simp [Pi.one_def]
    | @insert p T hp ih =>
      let f := fun j => if j ∈ T then e j else 1
      have up : (fun j => if j ∈ insert p T then e j else 1) = Function.update f p (e p) := by
        funext j
        by_cases hj : j = p
        · subst j; simp
        simp [Function.update_of_ne hj,f,hj]
      rw [up]
      have one : f p = 1 := if_neg hp
      rcases Int.units_eq_one_or (e p) with h|h
      · rw [h,← one,Function.update_eq_self]
        exact ih
      rw [h,← one,flip]
      exact ih
  simpa using aux univ

theorem harmonic_pattern_distribution (s : ℕ → Finset ι) (label : ℕ → ι → S → ℤˣ)
    (r : ℕ → ℝ) (hr : ∀ k, 0 < r k) (b : (S → ℤˣ) → ℝ)
    (flip : ∀ p e, b (Function.update e p (-e p)) = b e)
    (cnt : ∀ e, 0 < b e ∧ Tendsto (fun k => r k * (patternRow s label e k).card)
      atTop (𝓝 (b e))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ T : Finset (S → ℤˣ),
      |(((s k).filter fun i => label k i ∈ T).card:ℝ) / (s k).card -
        (T.card:ℝ) / Fintype.card (S → ℤˣ)| < ε := by
  have each (T : Finset (S → ℤˣ)) :
      Tendsto (fun k => r k * ((s k).filter fun i => label k i ∈ T).card)
        atTop (𝓝 ((T.card:ℝ) * b 1)) := by
    have parts (k) : ((s k).filter fun i => label k i ∈ T).card =
        ∑ e ∈ T, (patternRow s label e k).card := by
      rw [card_eq_sum_card_fiberwise (t:=T) (f:=label k)
        (s:=(s k).filter fun i => label k i ∈ T) (fun i hi => (mem_filter.mp hi).2)]
      apply sum_congr rfl
      intro e he
      congr 1
      ext i
      simp only [patternRow,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ he⟩,h.2⟩⟩
    simp_rw [parts,Nat.cast_sum,mul_sum]
    rw [← nsmul_eq_mul,← sum_const]
    exact tendsto_finset_sum T fun e _ => by
      rw [← harmonic_pattern_constant b flip e]
      exact (cnt e).2
  have all : Tendsto (fun k => r k * (s k).card) atTop
      (𝓝 ((Fintype.card (S → ℤˣ):ℝ) * b 1)) := by simpa using each univ
  intro ε hε
  apply eventually_all.mpr
  intro T
  have hb := (cnt 1).1
  have ht := (each T).div all (by positivity)
  rw [mul_div_mul_right _ _ hb.ne'] at ht
  have ht' : Tendsto (fun k => (((s k).filter fun i => label k i ∈ T).card:ℝ) / (s k).card)
      atTop (𝓝 ((T.card:ℝ) / Fintype.card (S → ℤˣ))) :=
    ht.congr' (Eventually.of_forall fun k => mul_div_mul_left _ _ (hr k).ne')
  simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp ht' ε hε
end Distribution
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
open QuadraticTwists.Moments Finset
variable {ι : Type}

omit [IsTotallyReal F] [Countable F] in
theorem harmonic_pattern_witness {S : Type} (E : Finset P) (l : P → ℕ)
    (N : ∀ u : P, TracePlace u (mixedTraceChar u) (localExponent (differentIdeal ℤ (𝓞 F)) u))
    (D : ∀ u, MixedFamily u (N u))
    (w : S → P) (inj : Function.Injective w)
    (inside : ∀ p, w p ∈ E) (level : ∀ p, l (w p) = 1)
    (σ : P → ℤˣ) (twist : ∀ u, (N u).D.Ω → (N u).D.Ω)
    (act : ∀ p : S, ℤˣ → (N (w p)).D.Ω → (N (w p)).D.Ω)
    (St : ∀ p : S, (N (w p)).D.Ω)
    (one : ∀ p z, act p 1 z = z) (mul : ∀ p a b z, act p a (act p b z) = act p (a*b) z)
    (stein : ∀ p e z, twistSignLabel e ((D (w p)).label z) ↔ z = act p (-e) (St p))
    (unram : ∀ p, twist (w p) = act p (σ (w p)))
    (U : ∀ p z, (N (w p)).D.X z ≃ₗᵢ[ℂ] (N (w p)).D.X (act p (-1) z))
    (inter : ∀ p z (m : InvertibleAt (w p)) y,
      (N (w p)).D.ρ (act p (-1) z) ((N (w p)).H.e (projAt (w p) m)) (U p z y) =
        twistUnramified (w p) m.val.det • U p z ((N (w p)).D.ρ z ((N (w p)).H.e (projAt (w p) m)) y))
    (e₀ : S → ℤˣ) (compat : ∀ u ∈ E, ∃ x, harmonicWeakRegular (N u).D x ∧
      harmonicJointRule E l (squarefreeSigns w σ e₀) (fun _ => none) (fun _ => none) u
        (twistPair (D u).label (twist u) x))
    (e : S → ℤˣ) (u : P) (hu : u ∈ E) :
    ∃ x, harmonicWeakRegular (N u).D x ∧
      harmonicJointRule E l (squarefreeSigns w σ e) (fun _ => none) (fun _ => none) u
        (twistPair (D u).label (twist u) x) := by
  obtain ⟨x,hx,rule⟩ := compat u hu
  by_cases h : u ∈ Set.range w
  · obtain ⟨p,rfl⟩ := h
    have test (t : S → ℤˣ) (y) :
        harmonicJointRule E l (squarefreeSigns w σ t) (fun _ => none) (fun _ => none) (w p)
          (twistPair (D (w p)).label (twist (w p)) y) ↔ y = act p (-(σ (w p) * t p)) (St p) := by
      rw [unram]
      change y ∈ {z | harmonicJointRule E l (squarefreeSigns w σ t) (fun _ => none)
        (fun _ => none) (w p) (twistPair (D (w p)).label (act p (σ (w p))) z)} ↔ _
      rw [squarefree_local_set (w p) (N (w p)) (D (w p)) (act p) (St p)
        (one p) (mul p) (stein p) E (inside p) l (level p) (σ (w p)) (t p) _
        (by rw [squarefreeSigns,inj.extend_apply]),
        twist_sign_set_eq _ _ _ _ _ (one p) (mul p) (stein p)]
      exact stein p _ _
    have eq := (test e₀ x).mp rule
    have alt : e p = e₀ p ∨ e p = -e₀ p := by
      rcases Int.units_eq_one_or (e p) with h|h <;>
        rcases Int.units_eq_one_or (e₀ p) with g|g <;> simp [h,g]
    rcases alt with h|h
    · exact ⟨x,hx,(test e x).mpr (by rw [h,eq])⟩
    refine ⟨_,harmonic_pattern_twist (w p) (N (w p)) _ _ (U p x) (inter p x) hx,
      (test e _).mpr ?_⟩
    simp only [eq,mul,h,mul_neg,neg_one_mul]
  refine ⟨x,hx,?_⟩
  simpa only [harmonicJointRule,harmonicPrescribe,squarefreeSigns,
    Function.extend_apply' _ _ _ h] using rule
variable (E : Finset (FinitePlace F))
  (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (v : InfinitePlace F)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
local notation "I" => Ideal (𝓞 F)
local notation "S₀" => mixedPrimeSet E
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst axisMeas axisInv hHaar
variable (ξ : Measure (AdeleRing (𝓞 F) F)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 F) F)) (axis : IsAddFundamentalDomain F s ξ)
    (ha : ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹)
attribute [local instance] trace_product_haar
variable (N : ∀ w : FinitePlace F, TracePlace w (mixedTraceChar w)
    (localExponent (differentIdeal ℤ (𝓞 F)) w))
    (D : ∀ w, MixedFamily w (N w))
    (h : ℕ → InfinitePlace F → ℕ) (hh : ∀ k j, 2 ≤ h k j)
    (α : ℕ → ι → FinitePlace F → ℂˣ)
    (adm : ℕ → ι → Prop)

variable (l r : FinitePlace F → ℕ) (x : ∀ w, ι → (N w).D.Ω)
    (tw : ι → ι) (s₀ : ℕ → Finset ι) (L₀ : ℕ → ι → ℂ → ℂ)
local notation "carrier" => fun k => Finset.image tw (s₀ k)
local notation "η₀" => Measure.prod (finitePGLHaar F) (Measure.pi η)
local notation "dF" => localExponent (differentIdeal ℤ (𝓞 F))
local notation "wt" => fun k j => 2*h k j-1
variable (η₁ : Measure (TraceGroup F)) [η₁.IsHaarMeasure] (κ : ℝ)
local notation "C₀" => adjointMVConstant η₀ η₁ (adjointCompleteTwo F) κ
variable (W : ℕ → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (block : ℕ → ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
    (m : InfinitePlace F → Measure ℝˣ) [∀ j, (m j).IsHaarMeasure]
    (μ : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]
variable {M : ℕ} {d₀ : ℤ}
local notation "S" => patternPrimes M d₀

/- The indexing input is obtained by specializing the final clause
of harmonic_rational_index_action to empty optional prescriptions.
Only one compatible pattern and one ambient lift family are used. -/
include v cover axis ha in
set_option maxHeartbeats 5000000 in
theorem harmonic_pattern_count
    (hN : 1 < ∏ p ∈ patternPrimes M d₀, p)
    (w : S → P) (inj : Function.Injective w)
    (inside : ∀ p, w p ∈ E) (level : ∀ p, l (w p) = 1)
    (σ : P → ℤˣ) (twist : ∀ u, (N u).D.Ω → (N u).D.Ω)
    (act : ∀ p : S, ℤˣ → (N (w p)).D.Ω → (N (w p)).D.Ω)
    (St : ∀ p : S, (N (w p)).D.Ω)
    (one : ∀ p z, act p 1 z = z) (mul : ∀ p a b z, act p a (act p b z) = act p (a*b) z)
    (stein : ∀ p e z, twistSignLabel e ((D (w p)).label z) ↔ z = act p (-e) (St p))
    (unram : ∀ p, twist (w p) = act p (σ (w p)))
    (unused : ∀ p z, ((D (w p)).label z).1 ≠ 0 → (D (w p)).x z = 0)
    (U : ∀ p z, (N (w p)).D.X z ≃ₗᵢ[ℂ] (N (w p)).D.X (act p (-1) z))
    (inter : ∀ p z (m : InvertibleAt (w p)) y,
      (N (w p)).D.ρ (act p (-1) z) ((N (w p)).H.e (projAt (w p) m)) (U p z y) =
        twistUnramified (w p) m.val.det • U p z ((N (w p)).D.ρ z ((N (w p)).H.e (projAt (w p) m)) y))
    (δ : ℕ → ℝ) (he : ∀ n, 0 ≤ δ n) (ht : Tendsto δ atTop (𝓝 0))
    (localTests : ∀ e : ℤˣ, ∀ u n, localTestConclusion (N u).D (D u).label (N u).h
      (twist u) (r u) (l u)
      (harmonicJointRule E l (squarefreeSigns w σ (fun _ => e)) (fun _ => none) (fun _ => none) u) (δ n))
    (norm : ∀ u ∉ E, (N u).D.μ ((D u).family.levels 0) = 1)
    (e₀ : S → ℤˣ) (compat : ∀ u ∈ E, ∃ x, harmonicWeakRegular (N u).D x ∧
      harmonicJointRule E l (squarefreeSigns w σ e₀) (fun _ => none) (fun _ => none) u
        (twistPair (D u).label (twist u) x))
    (A Z : ι → ℂ → ℂ) (inv : Function.Involutive tw)
    (base : ∀ k i, i ∈ s₀ k ↔ adm k i ∧ ∀ u, ((D u).label (x u i)).1 = l u)
    (away : ∀ k, ∀ i ∈ s₀ k, ∀ u ∈ E, u ∉ Set.range w →
      ((D u).label (twist u (x u i))).2 = squarefreeBool (σ u))
    (indexed : ∀ sg, ∃ Y Ω, harmonicIndexedPacket E l sg
      (fun _ => none) (fun _ => none) adm
      (fun u i => (D u).label (x u i)) (fun u i => (D u).label (twist u (x u i)))
      A Z tw s₀ Y Ω)
    (hK : Tendsto (fun k => ∏ j, 2 * (h k j:ℝ)) atTop atTop)
    (mv : ∀ U : Finset P, (U = E ∨ ∃ t, U = adjointCutoff E t) → ∀ k i, i ∈ carrier k → ∀ a B L φ z R,
      harmonicRayPacket η ξ s N h α x W block a B U k L i φ z R →
      harmonicIndexedRay E ξ s N h α η₁ κ m μ B U k i φ z R)
    (count : Tendsto (fun y : ℝ => ((awayIdeals (F:=F) ∅ y).card:ℝ) / y) atTop (𝓝 κ))
    (L₁ : ℝ → ℕ → ι → ℂ → ℂ)
    (sep : ∀ k i j, j ≠ i → ∀ y ∈ block k i, ∀ z ∈ block k j, ⟪y,z⟫_ℂ = 0)
    (raw : ∀ B, ∀ᶠ k in atTop, harmonicBaseRaw E η ξ N x h α W block D hh adm L₀ B k)
    (enlarged : ∀ᶠ R in atTop, ∀ B, ∀ᶠ k in atTop,
      harmonicBaseRaw (adjointCutoff E R) η ξ N x h α W block D hh adm (L₁ R) B k)
    (hm : ∀ j, m j (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) = differentScale dF w)
    {Λ : Type} (cost : P → ℝ) (cuspidal : Λ → Prop) (central : Λ → ℝ → ℂ)
    (conduct : Λ → ℝ) (full : Λ → ℂ → ℂ) (family : ℝ → Finset Λ)
    (univLaw : ∀ Q u, u ∈ family Q ↔ cuspidal u ∧
      (∀ t : ℝ, 0 < t → central u t = 1) ∧ conduct u ≤ Q)
    (analytic : ∀ u, cuspidal u → Differentiable ℂ (full u) ∧
      ∃ a : ℕ → ℂ, a 1 = 1 ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (full u s))
    (B : ℝ) (hB : 0 ≤ B)
    (tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        B * (Q*T^(Module.finrank ℚ F))^(adjointTZPower * (1-σ)))
    (H₀ J₀ : ℝ) (lifts : ∀ᶠ k in atTop, ∃ j, adjointCarrierLift E cost cuspidal central conduct
      full H₀ J₀ (h k) (carrier k) (α k) j) :
    let K := fun k => ∏ j, 2 * (h k j:ℝ)
    let lab := fun (_ : ℕ) i p => squarefreeUnit ((D (w p)).label (x (w p) i)).2
    let root := fun k => (∏ j, (-1:ℤˣ)^(h k j)) * ∏ u ∈ E, σ u
    let scale := fun k => adjointFieldConstant C₀ (fun _ : V => Real.pi) / ∏ j, (2*(h k j:ℝ)-1)
    let b := fun e => ∏ u ∈ E, (N u).pl.real {z |
      harmonicJointRule E l (squarefreeSigns w σ e) (fun _ => none) (fun _ => none) u
        (twistPair (D u).label (twist u) z)}
    (∀ e, 0 < b e ∧ Tendsto (fun k => scale k * (patternRow s₀ lab e k).card) atTop (𝓝 (b e))) ∧
    Tendsto (fun k => (((s₀ k).filter fun i => root k * ∏ p, lab k i p = 1).card:ℝ) /
      (s₀ k).card) atTop (𝓝 (1/2)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ T : Finset (S → ℤˣ),
      |(((s₀ k).filter fun i => lab k i ∈ T).card:ℝ) / (s₀ k).card -
        (T.card:ℝ) / Fintype.card (S → ℤˣ)| < ε) ∧
    ((∀ᶠ k in atTop, ∀ i ∈ carrier k, Differentiable ℂ (Z i) ∧
      ∃ a₁ a₂ : P → ℂ, harmonicFullRay a₁ a₂ (Z i) ∧
      (∀ w ∉ E, ‖(α k i w:ℂ)‖ = 1 ∧ a₁ w + a₂ w = (α k i w:ℂ)+(α k i w:ℂ)⁻¹ ∧ a₁ w * a₂ w = 1) ∧
      (∀ w ∈ E, ‖a₁ w‖ ≤ 1 ∧ ‖a₂ w‖ ≤ 1)) →
    ∀ H : ℕ → ℝ, Tendsto H atTop atTop →
    1/8 ≤ liminf (fun k =>
      ((harmonicFullEvent K H s₀ (fun _ i => A i (1/2)) k).card:ℝ) / (s₀ k).card) atTop) := by
  intro K lab root scale b
  have tests : ∀ e u n, localTestConclusion (N u).D (D u).label (N u).h
      (twist u) (r u) (l u)
      (harmonicJointRule E l (squarefreeSigns w σ e) (fun _ => none) (fun _ => none) u)
      (δ n) := by
    intro e u n
    have eq : ∃ q : ℤˣ, squarefreeSigns w σ e u = squarefreeSigns w σ (fun _ => q) u := by
      by_cases hu : u ∈ Set.range w
      · obtain ⟨p,rfl⟩ := hu
        exact ⟨e p,by simp only [squarefreeSigns,inj.extend_apply]⟩
      exact ⟨1,by simp only [squarefreeSigns,Function.extend_apply' _ _ _ hu]⟩
    obtain ⟨q,hq⟩ := eq
    have heq : harmonicJointRule E l (squarefreeSigns w σ e) (fun _ => none) (fun _ => none) u =
        harmonicJointRule E l (squarefreeSigns w σ (fun _ => q)) (fun _ => none) (fun _ => none) u := by
      funext z
      simp only [harmonicJointRule,harmonicPrescribe,hq]
    rw [heq]
    exact localTests q u n
  choose Y Ω packet using fun e : S → ℤˣ => indexed (squarefreeSigns w σ e)
  have good := harmonic_pattern_witness E l N D w inj inside level σ twist act St one mul
    stein unram U inter e₀ compat
  have bound := adjoint_carrier_patterns E N D l r l w inj σ twist δ he ht tests adm x A Z
    tw s₀ Y Ω base away packet
  obtain ⟨J,agree,a,B',φ,z,R,small,big,law₀,law₁⟩ :=
    harmonic_indexed_rays E η v cover ξ s axis ha N D h hh α adm l r x tw s₀ L₀
      η₁ κ W block m μ bound L₁ sep raw enlarged cost cuspidal central conduct full
      (fun u hu _ => ⟨(analytic u hu).1.differentiableOn,(analytic u hu).1.continuous.continuousAt⟩)
      H₀ J₀
  have smallMV := (law₀ (small.mono fun k sk i hi =>
    mv E (Or.inl rfl) k i hi a B' (L₀ k) _ _ _ (sk i hi))).2
  have bigMV := law₁ (big.mono fun t h' => h'.mono fun k sk i hi =>
    mv _ (Or.inr ⟨t,rfl⟩) k i hi a B' (L₁ t k) _ _ _ (sk i hi))
  obtain ⟨_,hc,_,_,⟨d,C,G,f,hf,models,rows,_⟩,_⟩ :=
    harmonic_carrier_uniform E η v cover ξ s axis ha N D h hh α adm l (squarefreeSigns w σ e₀)
      (fun _ => none) (fun _ => none) twist r l δ he ht (tests e₀) norm compat x A Z tw s₀
      (Y e₀) (Ω e₀) (packet e₀) L₀ hK η₁ κ W block m μ (fun _ => inv.injective.injOn)
      bound count L₁ J sep raw enlarged hm hμ smallMV bigMV cost cuspidal central conduct full
      family univLaw analytic B hB tz H₀ J₀ (by
        filter_upwards [agree,lifts] with k hag hl
        obtain ⟨p,hp⟩ := hl
        exact (hag p hp).1)
  obtain ⟨cnt,half,hit⟩ := harmonic_squarefree_union E η v cover ξ s axis ha N D h hh α adm
    hN l w inj inside level σ twist act St one mul stein unram unused U inter r l δ he ht tests
    norm good x A Z tw inv s₀ Y Ω base away packet d L₁ models hK C₀ (fun _ => Real.pi) hc
    (fun _ => Real.pi_pos) C G f hf rows
  have hs (k) : 0 < scale k := by
    refine div_pos (adjoint_field_constant_pos _ _ hc (fun _ => Real.pi_pos))
      (prod_pos fun j _ => ?_)
    have hj : (2:ℝ) ≤ h k j := by exact_mod_cast hh k j
    linarith
  have flip (p : S) := squarefree_product_flip E l w inj σ N D twist p (inside p)
    (level p) (act p) (St p) (one p) (mul p) (stein p) (unram p) (unused p) (U p) (inter p)
  refine ⟨cnt,half,?_,?_⟩
  · simpa only [Fintype.card_fun] using harmonic_pattern_distribution s₀ lab scale hs b flip cnt
  intro rays
  obtain ⟨ν,ρ,μ',_,hν,hρ,hμ',_,mass,hr,hm',_⟩ := mixed_haar_exists F
  obtain ⟨u,_,hu⟩ := (mixed_axis_domains F).1
  letI := hν
  letI := hρ
  letI := hμ'
  apply hit ν ρ μ' mass hm' hr u (hu μ')
  intro e
  filter_upwards [rays] with k hk
  intro _ i hi
  have hj := ((packet e).2.2.1 k (tw i)).mpr (by rw [inv i]; exact hi)
  exact hk i (mem_image.mpr ⟨tw i,((packet e).2.2.2.2.1 k).1 hj,inv i⟩)

end QuadraticTwists.Hilbert.Hecke
