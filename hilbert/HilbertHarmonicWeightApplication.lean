import HilbertHarmonicMainLocal
import HilbertHarmonicLocalEpsilon
import HilbertHarmonicQuadraticRows
import HilbertHarmonicUnramifiedReciprocity

/-! §29, lines 6791–6799. On the very packet giving the joint count
and local laws, allow independent shell occurrences at each cutoff.
Take the maximum over events before the weight limsup. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Hilbert.Density
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
variable {F ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 40000000
set_option synthInstance.maxHeartbeats 500000

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst
  axisMeas axisInv hHaar trace_product_haar projMeas projBorel


attribute [local instance] localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
local notation "P" => FinitePlace F
local notation "m₀" => finitePGLHaar F

variable (E : Finset (FinitePlace F)) (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (Y₀ : ∀ w : FinitePlace F, HarmonicKirillovData w)
local notation "L" => (fun w => harmonicKirillovPlace w (Y₀ w))
variable (x : ∀ w, ι → (harmonicKirillovPlace w (Y₀ w)).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (D : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y₀ w)))
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
local notation "adm" => (fun k i => harmonicArchAdmission η (Q i) (H k))
local notation "n₀" => (fun k j => 2*H k j-1)
local notation "α₀" => (fun (_ : ℕ) i w => harmonicClassAlpha w (L w) (D w) (x w i))
local notation "a₁" => (fun i w => harmonicClassFirst w (L w) (D w) (x w i))
local notation "a₂" => (fun i w => harmonicClassSecond w (L w) (D w) (x w i))
local notation "Y" => AdeleRing (𝓞 F) F

set_option quotPrecheck false
local notation "q₀" => (fun w : FinitePlace F => Ideal.absNorm w.maximalIdeal.asIdeal)
local notation "Δ" => (NumberField.discr F : ℝ)
local notation "k₀" => (fun k j => 2 * H k j)

local notation "Xχ" => (mellinClass F →* ℂˣ)

local notation "μ₁" => (fun (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) (w : FinitePlace F) =>
  differentScale (localExponent (differentIdeal ℤ (𝓞 F))) w • ν w)
local notation "inc" => (fun (G : ι → ℂ → ℂ) T (_ : ℕ) i => harmonicIncomplete T (a₁ i) (a₂ i) (G i))

local notation "I₂" => Set.Icc (-2:ℝ) 2
set_option maxRecDepth 5000


/- At twisting level zero one only needs the original inertia and the
Frobenius scalar for the overlap. Elsewhere use finite reciprocity data. -/
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

def harmonicWeightParameter (χ : mellinClass F →* ℂˣ) (hs : ∀ u, χ u ^ 2 = 1)
    (r : P → ℕ) (w : P) (A B : ℝ) (D D₁ : ℂ → ℂ) (ex overlap : Prop) : Prop :=
  if r w = 0 then
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (ρ : G →* Matˣ) (N : Mat)
      (J : ℕ → Subgroup G) (l : ℕ),
      IsNilpotent N ∧ A = harmonicTraceConductor ρ N J l ∧
      adjointWDConductor (harmonicWDStandard ρ) (Matrix.toLin' N) J l ≤ B ∧
      (∀ i, (ρ i).val.det = 1) ∧
      (ex →
      let σ := fun i : J 0 => (ρ i.val).val
      ∃ (g : Matˣ)
        (hi : ∀ i, ∃ j, (g⁻¹).val * σ i * g.val = σ j)
        (back : (g⁻¹).val * N * g.val = (Ideal.absNorm w.maximalIdeal.asIdeal : ℂ) • N),
        (N = 0 → ∃ (S : Matˣ) (d : Fin 2 → ℂ),
          S.val * g.val * (S⁻¹).val = Matrix.diagonal d ∧ ∀ i, ‖d i‖ = 1) ∧
        (∀ z : ℂ, D z = LinearMap.det
          ((LinearMap.id : Module.End ℂ ↥(adjointInertialTraceFree σ N)) - z •
            adjointFrobeniusOn g (adjointInertialTraceFree σ N)
              (adjoint_frobenius_trace_free σ N g hi ⟨_,back⟩))) ∧
        (overlap → ∃ π₁ : (fieldAt w)ˣ,
          ‖π₁.val‖ = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
          let t := harmonicWDScalar (harmonicRecValue χ w π₁) (hs _) g
          let U := adjointInertialTraceFree σ N
          ∃ ht : ∀ x ∈ U, t.val * x * (t⁻¹).val ∈ U,
            ∀ z : ℂ, D₁ z = LinearMap.det
              ((LinearMap.id : Module.End ℂ ↥U) - z • adjointFrobeniusOn t U ht)))
  else harmonicReciprocalWD χ hs w A B D D₁ ex overlap

/-- Test with the signs of all the errors at once. The masses on the
original row need agree with the pulled-back masses only there. -/
theorem harmonic_weight_error (s : Finset ι) (tw : ι → ι) (ht : Function.Involutive tw)
    (r : ℝ) (m d : ι → ℝ) (same : ∀ i ∈ s, m (tw i) = d i)
    (ε : ℝ) (tests : ∀ u : ι → ℂ, (∀ i ∈ s.image tw, ‖u i‖ ≤ 1) →
      ‖(r:ℂ) * ∑ i ∈ s.image tw, u i - ∑ i ∈ s.image tw, u i * (m i:ℂ)‖ < ε) :
    (∑ i ∈ s, |r - d i|) < ε ∧ adjointEventError s r d < ε := by
  let u := fun i => if 0 ≤ r - m i then (1:ℂ) else -1
  have h := tests u (by
    intro i _
    unfold u
    split <;> simp)
  have eq : (r:ℂ) * ∑ i ∈ s.image tw, u i - ∑ i ∈ s.image tw, u i * (m i:ℂ) =
      ((∑ i ∈ s, |r - d i| : ℝ) : ℂ) := by
    rw [mul_sum,← sum_sub_distrib,sum_image ht.injective.injOn,Complex.ofReal_sum]
    refine sum_congr rfl fun i hi => ?_
    unfold u
    rw [same i hi]
    by_cases h0 : 0 ≤ r - d i
    · rw [if_pos h0,abs_of_nonneg h0,Complex.ofReal_sub,mul_one,one_mul]
    rw [if_neg h0,abs_of_neg (lt_of_not_ge h0),Complex.ofReal_neg,Complex.ofReal_sub]
    ring
  rw [eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun _ _ => abs_nonneg _)] at h
  exact ⟨h,((adjoint_weighted_test s r d _ le_rfl).1).trans_lt h⟩

/-- The starting weight may depend on the fixed cutoff. The eventual
bounds give boundedness before taking the real limsup. -/
theorem harmonic_weight_limit (f : ℝ → ℕ → ℝ) (pos : ∀ R n, 0 ≤ f R n)
    (small : ∀ ε : ℝ, 0 < ε → ∀ᶠ R in atTop, ∀ᶠ n in atTop, f R n < ε) :
    Tendsto (fun R => limsup (f R) atTop) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [small (ε/2) (half_pos he)] with R hR
  have bound : f R ≤ᶠ[atTop] fun _ => ε/2 := hR.mono fun _ h => h.le
  have fixed : Tendsto (fun _ : ℕ => ε/2) atTop (𝓝 (ε/2)) := tendsto_const_nhds
  have lo : 0 ≤ limsup (f R) atTop := by
    apply le_limsup_of_le (fixed.isBoundedUnder_le.mono_le bound)
    intro a ha
    obtain ⟨n,hn⟩ := ha.exists
    exact (pos R n).trans hn
  have hi := (limsup_le_limsup bound
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall (pos R))).isCoboundedUnder_le
    fixed.isBoundedUnder_le).trans_eq fixed.limsup_eq
  rw [Real.dist_eq,sub_zero,abs_of_nonneg lo]
  exact hi.trans_lt (half_lt_self he)

/-- The same twist, lifts, Rankin factors and spectrum give both the
count normalization and uniform comparison for all actual occurrences. -/
theorem harmonic_weight_application
    (hh₀ : ∀ k j, 2 ≤ H k j)
    (hK : Tendsto (fun n => ∏ j, 2*(H n j:ℝ)) atTop atTop)
    (t : ∀ w, (L w).D.Ω → (L w).D.Ω)
    (r : P → ℕ) (hr : ∀ w ∉ E, r w = 0)
    (χ : mellinClass F →* ℂˣ) (hs : ∀ u, χ u ^ 2 = 1)
    (fc : ∀ y : Yˣ, adjointRayIdele r y → χ (y : mellinClass F) = 1)
    (V : ∀ v i, (L v).D.X i ≃ₗᵢ[ℂ] (L v).D.X (t v i))
    (inter : ∀ v a (m : InvertibleAt v) (y : Yˣ),
      (∀ j, 0 < (mellinRealUnit j y).val) → (mellinFiniteUnit v y).val = m.val.det →
      (∀ j : P, j ≠ v → mellinFiniteUnit j y = 1) →
      ∀ z, (L v).D.ρ (t v a) ((L v).H.e (projAt v m)) (V v a z) =
        (χ (y : mellinClass F)).val • V v a ((L v).D.ρ a ((L v).H.e (projAt v m)) z))
    (sep : ∀ v i b, ∀ T : (L v).D.X i ≃ₗᵢ[ℂ] (L v).D.X b,
      (∀ g z, (L v).D.ρ b g (T z) = T ((L v).D.ρ i g z)) → i = b)
    (exh : ∀ w, harmonicExhaustiveTemperedDual w (L w))
    (fell : ∀ w i, harmonicFell (L w).D i)
    (irr : ∀ w i, harmonicHilbertIrred (L w).D i)
    (bls : ∀ w i, ((D w).label (t w i)).1 ≤ max ((D w).label i).1 (2*r w))
    (N : Ideal (𝓞 F)) (hN : N ≠ 0) (support : ∀ w : P, w.maximalIdeal.asIdeal ∣ N → w ∈ E)
    (γ : P → Bool) (e : P → Option Bool) (d : P → Option ℕ)
    (external : ∀ w ∈ E, harmonicEpsilonPair w (L w) (D w) χ (localExponent N w)
      (γ w) (e w) (d w))
    (ν : ∀ w : FinitePlace F, Measure (fieldAt w)ˣ) [∀ w, (ν w).IsHaarMeasure]
    (v : InfinitePlace F)
    (cover : ∀ w : FinitePlace F, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 F) → w ∈ E)
    (η₁ : Measure (TraceGroup F)) [η₁.IsHaarMeasure] :
    let ν₀ := fun w => harmonicShellReference w (ν w)
    (∀ w, (ν₀ w).IsHaarMeasure) ∧ (∀ w, ν₀ w (Units.val ⁻¹' unitShell w) = 1) ∧
    ∃ (ξ : Measure (AdeleRing (𝓞 F) F)) (s : Set (AdeleRing (𝓞 F) F)),
    ξ.IsAddHaarMeasure ∧ ξ.Regular ∧ IsAddFundamentalDomain F s ξ ∧
    ξ (stdBox F) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 F)):ℝ))⁻¹ ∧
    ∀ (_spec : HarmonicSpectrum (traceRight m₀ η) (harmonicCuspSpace m₀ η ξ s) Q)
    (_ram : ∀ k i, adm k i → {w | ((D w).label (x w i)).1 ≠ 0}.Finite)
    (_prod : ∀ T : Finset P, E ⊆ T → ∀ k i, adm k i →
      (∀ w ∉ T, ((D w).label (x w i)).1 = 0) → harmonicProductDisk T η Y₀ x H D Q k i)
    (_principal : ∀ w ∉ E, ∀ β : ℂˣ,
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ) →
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ)⁻¹ →
      ∀ W : Submodule ℂ (LocalPGL (fieldAt w) → ℂ), W ≠ ⊥ →
      (∀ f ∈ W, harmonicSmoothInduced w β f) →
      (∀ g : LocalPGL (fieldAt w), ∀ f ∈ W, (fun x => f (x*g)) ∈ W) →
      ∀ f, harmonicSmoothInduced w β f → f ∈ W)
    (_ind : ∀ w ∉ E, harmonicUnitaryInductionCriterion w (harmonicKirillovPlace w (Y₀ w)))
    (_bern : ∀ w : P, harmonicBernsteinBound w)

    (_dim : ∀ k, ∀ J : Ideal (𝓞 F), J ≠ 0 → FiniteDimensional ℂ
      (KLFixed η (harmonicArchSpace η (n₀ k)) J))
    (_model : ∀ k j, harmonicDiskModel (η j) (n₀ k j)),
    let c := localExponent N
    let K := fun n => ∏ j, 2*(H n j:ℝ)
    let phase := fun k => (∏ j, (-1:ℝ)^(H k j)) * (∏ w ∈ E, labelSign (γ w))
    let _positive := fun k => phase k = 1
    ∃ (ρ : ℕ → Finset ι) (tw : ι → ι) (f₀ : TraceQuotient F → ℂ)
      (U : Lp ℂ 2 (traceVolume m₀ η) ≃ₗᵢ[ℂ] Lp ℂ 2 (traceVolume m₀ η)),
      (∀ k i, i ∈ ρ k ↔ harmonicOriginal E c γ e d adm
        (fun w i => (D w).label (x w i)) (fun w i => (D w).label (t w (x w i))) k i) ∧
      Function.Involutive tw ∧ Function.Involutive U ∧ Continuous f₀ ∧
      (∀ i z, U z ∈ Q (tw i) ↔ z ∈ Q i) ∧
      (∀ z, ∀ᵐ y ∂traceVolume m₀ η, U z y = f₀ y * z y) ∧
      (∀ y : Yˣ, f₀ (leftProjection (diagonalPGL F).range (mellinRepresentative y)) =
        (χ (y : mellinClass F)).val) ∧
      (∀ k i, adm k i ↔ adm k (tw i)) ∧
      (∀ k i, adm k i → ∀ w, x w (tw i) = t w (x w i)) ∧
      (∀ k i, i ∈ ρ k ↔ harmonicSelected E c γ e d adm
        (fun w i => (D w).label (x w i)) (fun w i => (D w).label (t w (x w i))) k (tw i)) ∧
      (∀ k, ∀ i ∈ ρ k,
        let B := fun w => (D w).label (x w (tw i))
        0 < harmonicStandardConductor Δ q₀ B ∧
        harmonicStandardRoot (k₀ k) B = (phase k : ℂ) ∧
        ∀ G : ℂ → ℂ, harmonicStandardFE Δ q₀ (k₀ k) B G →
          phase k = -1 → G (1/2) = 0) ∧
      ∀ (G : ι → ℂ → ℂ),
      (∀ k, ∀ i ∈ ρ k, harmonicStandardFE Δ q₀ (k₀ k)
        (fun w => (D w).label (x w (tw i))) (G (tw i))) →
      ((∀ k, phase k = -1 → ∀ i ∈ ρ k, G (tw i) (1/2) = 0) ∧
      ∀ (_mult : ∀ k, ∀ i ∈ ρ k, ∀ j ∈ ρ k, (∀ w, x w i = x w j) → i = j),
      ∀ (K₀ : Xχ → Type) [∀ e, Field (K₀ e)] [∀ e, NumberField (K₀ e)]
        [∀ a, Algebra F (K₀ a)],
      ∃ (T : ∀ a, Finset (FinitePlace (K₀ a))) (modulus : ∀ a, FinitePlace (K₀ a) → ℕ),
      (∀ a, ∀ u ∉ T a, modulus a u = 0) ∧
      (∀ a u, u ∈ T a ↔ ∃ v ∈ E,
        u.maximalIdeal.asIdeal ∣ v.maximalIdeal.asIdeal.map (algebraMap (𝓞 F) (𝓞 (K₀ a)))) ∧
      (∀ a u, modulus a u = 2 * localExponent N (harmonicBelow F (K₀ a) u)) ∧

      ∃ (X : Finset Xχ) (B : ℕ), 1 ∈ X ∧
      ∀ {Λ : Type}
    (_analytic : ∀ k i, adm k i →
      Differentiable ℂ (G i) ∧ ∃ c d, harmonicFullRay c d (G i) ∧
        ∀ w, harmonicNewRoots w (L w) (D w) (x w i) (c w) (d w))
    (cusp : Λ → Prop) (central : Λ → ℝ → ℂ) (cond : Λ → ℝ)
    (family : ℝ → Finset Λ) (full : Λ → ℂ → ℂ) (A : ℝ) (_ha : 0 ≤ A)
    (_series : ∀ Q u, u ∈ family Q → Differentiable ℂ (full u) ∧
      ∃ a : ℕ → ℂ, a 1 = 1 ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum a s (full u s))
    (_tz : ∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
        A * (Q*T^(Module.finrank ℚ F))^(adjointTZPower * (1-σ)))
    (_criterion : ∀ B u, u ∈ family B ↔ cusp u ∧
      (∀ t : ℝ, 0 < t → central u t = 1) ∧ cond u ≤ B)
    (pol : ℕ → ι → P → ℂ → ℂ) (other : ℕ → ι → ℂ → ℂ)
    (places : ℕ → ι → Finset P) (cost : ℕ → ι → P → ℝ)
    (lifts : ℕ → ι → Λ)
    (β : Λ → P × Fin 3 → ℂ)
    (ω : ℕ → ι → Xχ)
    (_same : ∀ᶠ j in atTop, ∀ i ∈ ρ j, ∀ h ∈ ρ j, ω j i = ω j h)
    (_satake : ∀ᶠ j in atTop, ∀ i ∈ ρ j, cusp (lifts j i) → ∀ w ∉ E,
      (Matrix.diagonal (fun l => β (lifts j i) (w,l))).charpoly =
        (Matrix.diagonal (harmonicSatakeThree (α₀ j i w))).charpoly)
    (_ramakrishnan : ∀ᶠ j in atTop, ∀ i ∈ ρ j, ∀ h ∈ ρ j, cusp (lifts j i) → cusp (lifts j h) →
      (∀ᶠ w in cofinite, (harmonicEigen w (L w) (D w) (x w i))^2 =
        (harmonicEigen w (L w) (D w) (x w h))^2) →
      ∃ ψ, harmonicContinuousWitness Y₀ x (ω j) ψ i h)
    (_inductionData : ∀ᶠ j in atTop, let lift := lifts j
      ∃ (induces : ∀ a, (mellinClass (K₀ a) →* ℂˣ) → ι → Prop)
        (arch : ∀ a, (InfinitePlace F → Bool) → InfiniteAdeleRing (K₀ a) → ℂˣ),
      (∀ a θ i h, i ∈ ρ j → h ∈ ρ j → ¬ cusp (lift i) → ¬ cusp (lift h) →
        induces a θ i → induces a θ h → i = h) ∧
    (∀ i ∈ ρ j, ¬ cusp (lift i) → ∃ a : Xχ, a ≠ 1 ∧ harmonicContinuousWitness Y₀ x (ω j) a i i ∧
      ∃ (sign : InfinitePlace F → Bool) (θ : mellinClass (K₀ a) →* ℂˣ)
        (ν : ∀ w : FinitePlace (K₀ a), (fieldAt w)ˣ →* ℂˣ),
      induces a θ i ∧
      (∀ y : (AdeleRing (𝓞 (K₀ a)) (K₀ a))ˣ,
        θ (y : mellinClass (K₀ a)) = arch a sign y.val.1 * ∏ᶠ w, ν w (mellinFiniteUnit w y)) ∧
      (∀ w, ∀ᶠ z in 𝓝 (1 : (fieldAt w)ˣ), ν w z = 1) ∧
      ∀ w, harmonicInducingFormula (harmonicBelow F (K₀ a) w) w (ν w)
        ((D (harmonicBelow F (K₀ a) w)).label (x (harmonicBelow F (K₀ a) w) i)).1))
    (_bad : ∀ᶠ j in atTop, ∀ i ∈ ρ j, cusp (lifts j i) → ∀ w ∈ E, ∀ z : ℂ,
      pol j i w z = Polynomial.eval z (Matrix.diagonal (fun l => β (lifts j i) (w,l))).charpoly.reverse)
    (_euler : ∀ u, cusp u → adjointFullRay (β u) (full u))
    (_parameters : ∀ᶠ k in atTop, ∀ i ∈ ρ k,
      E ⊆ places k i ∧
      (∀ w ∈ places k i, harmonicWeightParameter χ hs r w (cost k i w)
        (if w ∈ E then (c w : ℝ) else 0) (pol k i w) (pol k (tw i) w) (w ∈ E) (tw i ∈ ρ k)) ∧
      (¬ cusp (lifts k i) → Differentiable ℂ (other k i) ∧
        ∃ β' : P × Fin 3 → ℂ, adjointFullRay β' (other k i) ∧
          (∀ w ∉ E, (Matrix.diagonal (fun l => β' (w,l))).charpoly =
            (Matrix.diagonal (harmonicSatakeThree (α₀ k i w))).charpoly) ∧
          ∀ w ∈ E, ∀ z : ℂ, pol k i w z =
            Polynomial.eval z (Matrix.diagonal (fun l => β' (w,l))).charpoly.reverse))
    (_lifts : ∀ᶠ j in atTop, ∀ i ∈ ρ j, let u := lifts j i
      cusp u → (∀ y : ℝ, 0 < y → central u y = 1) ∧
        ∃ (param : InfinitePlace F → Fin 3 → ℝ) (ε : ℂ) (bound b : ℝ),
        let k := k₀ j
        let N := ((Int.natAbs (NumberField.discr F):ℝ)^3) * adjointFiniteCost (places j i) (cost j i)
        (∀ v, param v = ![1,(k v:ℝ)-1,(k v:ℝ)]) ∧
        cond u = N * (∏ v, ∏ j, (3 + |param v j|)) ∧ ‖ε‖ = 1 ∧ 0 ≤ b ∧
        (∀ z : ℂ, -1 < z.re → z.re < 2 → ‖full u z‖ ≤ bound * Real.exp (b * ‖z‖^2)) ∧
        ∀ z : ℂ, z.re = -1 → z ≠ -1 →
          (N:ℂ)^(z/2) * adjointGammaFactor k z * full u z =
            ε * ((N:ℂ)^((1-z)/2) * adjointGammaFactor k (1-z) * full u (1-z)))
    (R : ℕ → ι → ℂ → ℂ)
    (_rankin : ∀ᶠ k in atTop, ∀ i ∈ ρ k,
      (∃ mr : MeromorphicAt (R k (tw i)) 1, mr.order = ((-1:ℤ) : WithTop ℤ)) ∧
      (∀ᶠ z in 𝓝[{z : ℂ | 1 < z.re}] 1,
        R k (tw i) z = adjointCompleteZeta F z *
          (adjointGammaFactor (fun v => 2*H k v) z *
            (if cusp (lifts k i) then full (lifts k i) else other k i) z))),
    (∀ᶠ k in atTop, ∀ i ∈ ρ k,
      harmonicSingleMV E η ξ s H α₀ η₁ Q k (tw i) (pol k i) (R k (tw i)) ν₀) →
    (∀ᶠ j in atTop, adjointImageLift (Χ:=Xχ) E 6 (5 * Module.finrank ℚ F) B X.card 0
      family full (K j) (ρ j) tw (α₀ j)) ∧
    let c₁ := adjointFieldConstant
      (adjointMVConstant (Measure.prod (finitePGLHaar F) (Measure.pi η)) η₁
        (adjointCompleteTwo F) (idealClassResidue F)) (fun _ : InfinitePlace F => Real.pi)
    let b := ∏ v ∈ E, (L v).pl.real {x | (harmonicJointRule E c γ e d) v (twistPair (D v).label (t v) x)}
    let scal := fun n => c₁ / (∏ u, ((↑(2*H n u:ℕ):ℝ)-1))
    0 < c₁ ∧ 0 < b ∧ Tendsto (fun n => scal n * (ρ n).card) atTop (𝓝 b) ∧
    let W := fun k => harmonicLevelSum η (n₀ k)
    let occ := harmonicCoefficientAt η ξ s L x H α₀ W (fun _ => Q)
    let actual := fun a : ℝ → ℕ → ι → ℂ =>
      ∀ᶠ cut in atTop, ∀ᶠ n in atTop, ∀ i ∈ ρ n, occ n (tw i) (adjointCutoff E cut) (a cut n i)
    (∃ a, actual a) ∧
    ∀ a, actual a →
      let dR := fun cut n i => adjointMass (fun _ => ‖a cut n i‖^2)
        (harmonicScale (H n)) (adjointCutoff E cut)
      Tendsto (fun cut => limsup (fun n => ∑ i ∈ ρ n, |scal n - dR cut n i|) atTop)
        atTop (𝓝 0) ∧
      Tendsto (fun cut => limsup (fun n => adjointEventError (ρ n) (scal n) (dR cut n)) atTop)
        atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ cut in atTop, ∀ᶠ n in atTop, ∀ S ⊆ ρ n,
        |scal n * S.card - ∑ i ∈ S, dR cut n i| < ε) := by
  have compat := harmonic_local_epsilon E Y₀ D t r hr χ hs fc V inter sep exh fell irr bls
    N γ e d external
  intro ν₀
  obtain ⟨hν,mass,ξ,s,hξ,reg,axis,box,build⟩ :=
    harmonic_main_local E η Y₀ x H D Q hh₀ hK t r hr χ hs fc V inter sep exh fell irr bls
      N hN support γ e d compat ν v cover η₁
  refine ⟨hν,mass,ξ,s,hξ,reg,axis,box,?_⟩
  intro spec ram prod principal ind bern dim model c K phase positive
  obtain ⟨ρ,tw,f₀,U,original,ht,iu,cont,mem,mul,diag,hw,classes,selected,negative,est⟩ :=
    build spec ram prod principal ind bern dim model
  refine ⟨ρ,tw,f₀,U,original,ht,iu,cont,mem,mul,diag,hw,classes,selected,negative,?_⟩
  intro G fe
  obtain ⟨vanish,nextStep⟩ := est G fe
  refine ⟨vanish,?_⟩
  intro mult K₀ fld nf alg
  obtain ⟨T,modulus,supp,placesEq,depth,X,B,one,finish⟩ := nextStep mult K₀
  refine ⟨T,modulus,supp,placesEq,depth,X,B,one,?_⟩
  intro Λ analytic cusp central cond family full A ha series tz criterion pol₀ other places cost
    lifts β ω same satake ramakrishnan inductionData bad₀ euler params₀ regular R rankin norm₀
  have reciprocal (w : P) (a b : ℝ) (p q : ℂ → ℂ) (ex overlap : Prop)
      (hw : harmonicWeightParameter χ hs r w a b p q ex overlap) :
      harmonicReciprocalWD χ hs w a b p q ex overlap := by
    unfold harmonicWeightParameter at hw
    split at hw
    · rename_i hzero
      obtain ⟨G,gr,fg,τ,M,J,l,nil,cost',cap,det,step⟩ := hw
      exact (harmonic_unramified_reciprocal_wd χ hs E r hr fc w hzero a b p q ex overlap
        G τ M J l nil cost' cap det step).2.1
    exact hw
  obtain ⟨pol,_,bad,parameters,imageNorm⟩ :=
    harmonic_quadratic_rows E η Y₀ x H D Q ξ s η₁ ν₀ χ hs N ρ tw ht cusp
      pol₀ other places cost lifts β bad₀ (params₀.mono fun k hk i hi =>
        ⟨(hk i hi).1,fun w hw => reciprocal w _ _ _ _ _ _ ((hk i hi).2.1 w hw),(hk i hi).2.2⟩)
      R norm₀
  obtain ⟨rows,_⟩ :=
    harmonic_rankin_factorization E η Y₀ x H D Q hh₀ t r hr χ hs fc V inter
      N hN support γ e d ρ tw original classes ht cusp central cond family full criterion
      (fun q u hu => (series q u hu).1) pol other places cost lifts β satake bad euler
      parameters (regular.mono fun j hj i hi ci => (hj i hi ci).1) R rankin
  have endpoints : harmonicCombinedEndpoints E η Y₀ x H D Q ξ s η₁ ν₀ ρ tw G pol R :=
    harmonic_joint_endpoints E η Y₀ x H D Q ξ s η₁ ν v hh₀ G t r hr χ hs fc V inter
      N hN support γ e d ρ tw original classes ht cusp central cond family full criterion
      (fun q u hu => (series q u hu).1) pol other places cost lifts β satake bad euler
      parameters (regular.mono fun j hj i hi ci => (hj i hi ci).1) R rows imageNorm
  obtain ⟨lift,_,pos,hb,counts,_⟩ :=
    finish (Λ:=Λ) analytic cusp central cond family full A ha series tz criterion
      pol other places cost lifts β ω same satake ramakrishnan inductionData bad euler parameters
      regular R rows imageNorm
  refine ⟨lift,?_⟩
  intro c₁ b scal
  refine ⟨pos,hb,counts,?_⟩
  intro W occ actual
  letI := hξ
  letI := reg
  letI := mixed_real_units_haar
  letI : ∀ w, (ν₀ w).IsHaarMeasure := hν
  let ρ₀ := mixedRealUnitsMeasure
  have hρ₀ : ρ₀ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2) :=
    mixed_real_unit_window_mass
  have data := harmonic_character_relative E Y₀ D t r hr χ hs fc V inter sep exh fell irr bls
  have hl (w : P) (h : w ∉ E) : c w = 0 := by
    by_contra hn
    exact h (support w ((Associates.count_ne_zero_iff_dvd hN w.maximalIdeal.irreducible).mp hn))
  have le (k i) (hi : adm k i) (w) (h : w ∉ E) :
      ((D w).label (x w (tw i))).1 ≤ ((D w).label (x w i)).1 := by
    rw [classes k i hi w]
    simpa [hr w h] using bls w (x w i)
  have hu (k i) (hi : adm k i) (w) (h : w ∉ E) :
      ((D w).label (x w (tw i))).1 = ((D w).label (x w i)).1 := by
    apply le_antisymm (le k i hi w h)
    simpa only [ht i] using le k (tw i) ((hw k i).mp hi) w h
  let δ := localExponent (differentIdeal ℤ (𝓞 F))
  let μ := μ₁ ν₀
  haveI : ∀ w, (μ w).IsHaarMeasure := fun w =>
    Measure.IsHaarMeasure.smul (ν₀ w) (different_range δ w).1
      (lt_of_le_of_lt (different_range δ w).2 ENNReal.one_lt_top).ne
  have hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) = differentScale δ w := by
    intro w
    simp only [μ,Measure.smul_apply,smul_eq_mul,δ]
    rw [show ν₀ w (Units.val ⁻¹' unitShell w) = 1 from mass w,mul_one]
  have tensor (T : Finset P) (sub : E ⊆ T) (k i) (hi : adm k i)
      (off : ∀ w ∉ T, ((D w).label (x w i)).1 = 0) :=
    harmonic_product_disk T η Y₀ x H D Q k i (prod T sub k i hi off)
  have slices := (harmonic_block_slices E η Y₀ x H D Q ram tensor).1
  have disks (T : Finset P) (sub : E ⊆ T) : ∀ᶠ k in atTop,
      harmonicDiskTensors T η Y₀ x H D Q k :=
    Eventually.of_forall fun k =>
      (harmonic_block_disk_realization T η Y₀ x H D Q k spec.orth (tensor T sub k)).1
  obtain ⟨sepBlock,_,base,large⟩ := harmonic_disk_shell E η Y₀ x H D Q v hh₀ ξ s axis box G
    spec (fun k i hi w => slices w i k hi) analytic principal ind (fun w _ => exh w)
    irr bern dim model disks
  have hp := fun k i hi w => congrArg (D w).label (classes k i hi w)
  obtain ⟨bound,_,_⟩ := harmonic_indexed_carrier L D x E t r c γ e d adm ρ tw
    data hl ht hw hp hu original
  let L₁ := fun cut => inc G (adjointCutoff E cut)
  have paired := (harmonic_indexed_pair E η v cover ξ s axis box L D H hh₀ α₀ adm c r x
    tw ρ (inc G E) η₁ W (fun _ => Q) (fun _ => ρ₀) μ sepBlock bound L₁ base large
    (fun k i => harmonicScalarExtension (pol k i))
    (fun k i z => harmonicCompletedGerm F z * harmonicRankinQuotient (R k i) (harmonicCompletedGerm F) z)
    (fun _ _ => 0) endpoints.1 endpoints.2.1 endpoints.2.2).1
  obtain ⟨_,_,B₀,L₂,signed⟩ :=
    harmonic_shell_endpoints (Χ:=Xχ) H hh₀ L D x E r c adm ρ tw bound η v cover ξ s axis box
      α₀ W (fun _ => Q) η₁ (fun _ => ρ₀) μ (fun _ => hρ₀) hμ
      (inc G E) sepBlock L₁ base large 6 (5 * Module.finrank ℚ F) B X.card 0 family full lift paired
  obtain ⟨a,sel,_,eq⟩ := harmonic_coefficient_selection η ξ s L x H α₀ W (fun _ => Q) sepBlock
  have ready := signed id tendsto_id (fun n i U => ‖a n i U‖^2)
    (fun n i _ U z => eq n i U z)
  let m := fun n i U => adjointMass (fun V => ‖a n i V‖^2) (harmonicScale (H n)) U
  have tests := (adjoint_signed_endpoints (Χ:=Xχ) E 6 (5 * Module.finrank ℚ F) (by norm_num)
    B₀ L₂ c₁ B X.card 0 pos.le family full A ha series tz K hK k₀
    (fun n => (ρ n).image tw) m ready).2.1
  refine ⟨⟨fun cut n i => a n (tw i) (adjointCutoff E cut),?_⟩,?_⟩
  · filter_upwards [paired] with cut hcut
    filter_upwards [hcut] with n hn
    intro i hi
    obtain ⟨a',_,_,_,_,_,_,_,_,ψ,_⟩ := hn (tw i) (mem_image_of_mem tw hi)
    exact sel n (tw i) _ ⟨a' n (tw i) _,ψ.1⟩
  intro z hz dR
  have small (ε : ℝ) (he : 0 < ε) : ∀ᶠ cut in atTop, ∀ᶠ n in atTop,
      (∑ i ∈ ρ n, |scal n - dR cut n i|) < ε ∧ adjointEventError (ρ n) (scal n) (dR cut n) < ε := by
    filter_upwards [tests ε he,hz] with cut hcut hocc
    filter_upwards [hcut,hocc] with n hn ho
    apply harmonic_weight_error (ρ n) tw ht (scal n) (fun i => m n i (adjointCutoff E cut)) _ _ _ hn
    intro i hi
    exact congrArg (fun t : ℝ => t /
      (harmonicScale (H n) * ∏ w ∈ adjointCutoff E cut, adjointZetaOne w))
      (eq n (tw i) _ _ (ho i hi))
  refine ⟨harmonic_weight_limit _ (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) ?_,
    harmonic_weight_limit _ ?_ ?_,?_⟩
  · exact fun ε he => (small ε he).mono fun _ h => h.mono fun _ hj => hj.1
  · intro cut n
    simpa using adjoint_event_le (ρ n) ∅ (scal n) (dR cut n) (empty_subset _)
  · exact fun ε he => (small ε he).mono fun _ h => h.mono fun _ hj => hj.2
  intro ε he
  filter_upwards [small ε he] with cut h
  filter_upwards [h] with n hn
  intro S hS
  exact (adjoint_event_le (ρ n) S _ _ hS).trans_lt hn.2

end QuadraticTwists.Hilbert.Hecke
