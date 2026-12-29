import HilbertHarmonicUnsignedDistribution
import HilbertHarmonicPositiveSubsequence
import HilbertHarmonicPatternEligibility

/-! Main theorem, lines 5057–5069. Apply the positive subsequence estimate to
one rational pattern, starting at weight four. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset QuadraticTwists.Moments
open QuadraticTwists.Hilbert.Density
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
variable {ι : Type}

attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
  localMeas localBorel localProper mixedUnitBorel mixedUnitCountable mixedIdeleMeas mixedIdeleBorel
  mixedTorusAction mixedTorusVAdd ttDomainAction
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 500000

attribute [local instance] adelicMeas adelicBorel ttAfMeas ttAfBorel
open Oscillation
attribute [local instance] trace_product_right mixedPlaneAction fieldMeas addA axisAction axisConst
  axisMeas axisInv hHaar trace_product_haar projMeas projBorel

local notation "P" => FinitePlace ℚ
variable (N : ℕ) (D : ℤ) (hN : Squarefree N) (hD : rationalFundamental D)
local notation "S" => patternPrimes N D
local notation "E" => harmonicRatSupport N D
local notation "ι₀" => (fun p : ↥S => harmonicRatPlace (Subtype.val p))
local notation "l" => (fun v : P => N.factorization (harmonicRatNorm v))

include hN in
theorem harmonic_rational_quarter {Λ Χ : Type}
    (M : ∀ v : P, TracePlace v (mixedTraceChar v) (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (A : ∀ v, MixedFamily v (M v)) (t : ∀ v, (M v).D.Ω → (M v).D.Ω)
    (r : P → ℕ) (data : ∀ v, harmonicRelativeInput v (M v) (A v) (t v) (r v))
    (ψ : ∀ v : P, fieldAt v →*₀ ℂ)
    (sq : ∀ v (x : (fieldAt v)ˣ), ψ v x.val ^ 2 = 1)
    (V : ∀ v i, (M v).D.X i ≃ₗᵢ[ℂ] (M v).D.X (t v i))
    (act : ∀ v i g z, (M v).D.ρ (t v i) (originalEquiv v (M v) g) (V v i z) =
      harmonicLocalDet ((ψ v).toMonoidHom.comp (Units.coeHom _)) (sq v) g •
        V v i ((M v).D.ρ i (originalEquiv v (M v) g) z))
    (un : ∀ v (hd : ¬ (harmonicRatNorm v:ℤ) ∣ D),
      ψ v = harmonicRatUnram v (harmonic_rat_unit D hD v hd).unit)
    (ram : ∀ p (hp : p ∈ D.natAbs.primeFactors),
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      ∀ x, ψ (harmonicRatPlace p) x = harmonicPadicChar hD hp ((harmonic_completion (p:=p)).choose x))
    (H : ℕ → InfinitePlace ℚ → ℕ) (hh₀ : ∀ k j, 2 ≤ H k j)
    (x : ∀ v, ι → (M v).D.Ω)
    (adm : ℕ → ι → Prop) (s₀ : ℕ → Finset ι) (tw : ι → ι)
    (ht : Function.Involutive tw) (hw : ∀ k i, adm k i ↔ adm k (tw i))
    (hp : ∀ k i, adm k i → ∀ v, (A v).label (x v (tw i)) = (A v).label (t v (x v i)))
    (hu : ∀ k i, adm k i → ∀ v ∉ E, ((A v).label (x v (tw i))).1 = ((A v).label (x v i)).1)
    (original : ∀ k i, i ∈ s₀ k ↔ adm k i ∧ ∀ v, ((A v).label (x v i)).1 = l v)
    (norm : ∀ v ∉ E, (M v).D.μ ((A v).family.levels 0) = 1)
    (H_eq : ∀ n j, H n j = n+2)
    (hK : Tendsto (fun (n : ℕ) => ∏ j : InfinitePlace ℚ, 2*(H n j:ℝ)) atTop atTop)
  (η : InfinitePlace ℚ → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    (ν : ∀ w : FinitePlace ℚ, Measure (fieldAt w)ˣ) (ρ₀ : Measure ℝˣ)
    [∀ w, (ν w).IsHaarMeasure] [ρ₀.IsHaarMeasure]
    (μ₀ : Measure (AdeleRing (𝓞 ℚ) ℚ)ˣ) [μ₀.IsHaarMeasure]
    (mass : ∀ w, ν w (Units.val ⁻¹' unitShell w) = 1)
    (hm : μ₀ (mixedIdeleStd ℚ) = (∏ _v : InfinitePlace ℚ, ρ₀ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)))
    (hρ₀ : ρ₀ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (v : InfinitePlace ℚ)
    (u : Set (AdeleRing (𝓞 ℚ) ℚ)ˣ) (hu₀ : IsAddFundamentalDomain (Additive ℚˣ) u μ₀)

    (cover : ∀ w : FinitePlace ℚ, w.maximalIdeal.asIdeal ∣ differentIdeal ℤ (𝓞 ℚ) → w ∈ E)
    (ξ : Measure (AdeleRing (𝓞 ℚ) ℚ)) [ξ.IsAddHaarMeasure] [ξ.Regular]
    (s : Set (AdeleRing (𝓞 ℚ) ℚ)) (axis : IsAddFundamentalDomain ℚ s ξ)
    (ha₀ : ξ (stdBox ℚ) = ENNReal.ofReal (Real.sqrt (Ideal.absNorm (differentIdeal ℤ (𝓞 ℚ)):ℝ))⁻¹)
    (α₀ : ℕ → ι → FinitePlace ℚ → ℂˣ)
    (W : ℕ → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) η)))
    (block : ℕ → ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) η)))

    (η₁ : Measure (TraceGroup ℚ)) [η₁.IsHaarMeasure]
    (m : InfinitePlace ℚ → Measure ℝˣ) [∀ j, (m j).IsHaarMeasure]
    (μ : ∀ w : FinitePlace ℚ, Measure (fieldAt w)ˣ) [∀ w, (μ w).IsHaarMeasure]
    (hm₁ : ∀ j, m j (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2))
    (hμ : ∀ w, μ w (Units.val ⁻¹' unitShell w) =
      differentScale (localExponent (differentIdeal ℤ (𝓞 ℚ))) w)
    (L₀ : ℕ → ι → ℂ → ℂ)
    (sepBlock : ∀ k i j, j ≠ i → ∀ y ∈ block k i, ∀ z ∈ block k j, ⟪y,z⟫_ℂ = 0)
    (L₁ : ℝ → ℕ → ι → ℂ → ℂ)
    (base : ∀ B, ∀ᶠ k in atTop, harmonicBaseRaw E η ξ M x H α₀ W block A hh₀ adm L₀ B k)
    (large : ∀ᶠ R in atTop, ∀ B, ∀ᶠ k in atTop,
      harmonicBaseRaw (adjointCutoff E R) η ξ M x H α₀ W block A hh₀ adm (L₁ R) B k)
    (h : ℕ → ℝ) (hh : Tendsto h atTop atTop)
    (Z Y : ℕ → ι → ℂ)
    (χ : ℤˣ) (hχ : (χ:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p))
    (e : ↥S → ℤˣ)
    (estimates :
      let lab := fun (_ : ℕ) i p => squarefreeUnit ((A (ι₀ p)).label (x (ι₀ p) i)).2
      let ρ := patternRow s₀ lab e
      ∃ (C : ℝ) (d : ℕ) (HD HX HU : ℝ) (family : ℝ → Finset Λ)
        (full : Λ → ℂ → ℂ) (a : ℝ), 0 ≤ C ∧ 0 ≤ a ∧
      (∀ Q u, u ∈ family Q → Differentiable ℂ (full u) ∧
        ∃ f : ℕ → ℂ, f 1 = 1 ∧ ∀ s : ℂ, 1 < s.re → LSeriesHasSum f s (full u s)) ∧
      (∀ Q T σ : ℝ, 1 ≤ Q → 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
        (∑ u ∈ family Q, ((adjointZeros (full u) σ T).card:ℝ)) ≤
          a * (Q*T^(Module.finrank ℚ ℚ))^(adjointTZPower * (1-σ))) ∧
      ∀ᶠ j in atTop, adjointImageLift (Χ:=Χ) E C d HD HX HU family full
        (∏ u, 2*(H j u:ℝ)) (ρ j) tw (α₀ j))
    (central :
      let lab := fun (_ : ℕ) i p => squarefreeUnit ((A (ι₀ p)).label (x (ι₀ p) i)).2
      let ρ := patternRow s₀ lab e
      ∀ n, ∀ i ∈ ρ n, Z n (tw i) = Y n i)
    (fullRay :
      let lab := fun (_ : ℕ) i p => squarefreeUnit ((A (ι₀ p)).label (x (ι₀ p) i)).2
      let ρ := patternRow s₀ lab e
      ∀ᶠ k in atTop, ∀ i ∈ (ρ k).image tw, ∃ (M : ℂ → ℂ) (a d : FinitePlace ℚ → ℂ),
      Differentiable ℂ M ∧ harmonicFullRay a d M ∧ Z k i = M (1/2) ∧
      (∀ w ∉ E, a w + d w = (α₀ k i w:ℂ)+(α₀ k i w:ℂ)⁻¹ ∧ a w * d w = 1) ∧
      (∀ w ∈ E, ‖a w‖ ≤ 1 ∧ ‖d w‖ ≤ 1))
    (onePair :
      let lab := fun (_ : ℕ) i p => squarefreeUnit ((A (ι₀ p)).label (x (ι₀ p) i)).2
      let ρ := patternRow s₀ lab e
      ∀ᶠ cut in atTop, ∀ᶠ j in atTop, ∀ i ∈ (ρ j).image tw,
      ∃ (a : ℕ → ι → Finset (FinitePlace ℚ) → ℂ) (B : ∀ w, SpectralTest (M w).D (M w).h)
        (φ ψ : TraceQuotient ℚ → ℂ)
        (Z₁ Z₂ : ∀ w : FinitePlace ℚ, LocalPGL (fieldAt w) → ℂ)
        (R₁ R₂ : InfinitePlace ℚ → RealPGL → ℂ),
        harmonicRayPacket η ξ s M H α₀ x W block a B E j (L₀ j) i φ Z₁ R₁ ∧
        harmonicRayPacket η ξ s M H α₀ x W block a B (adjointCutoff E cut) j (L₁ cut j) i ψ Z₂ R₂ ∧
        adjointImageModel E ξ s M H α₀ η₁ m μ j i B cut φ ψ Z₁ Z₂ R₁ R₂)
    :
    let lab := fun (_ : ℕ) i p => squarefreeUnit ((A (ι₀ p)).label (x (ι₀ p) i)).2
    let K := fun n => ∏ u, 2*(H n u:ℝ)
    ∀ f : ℕ → ℕ, StrictMono f →
      (∀ j, patternRoot χ (f j + 1) * ∏ p, e p = 1) →
      1/4 ≤ liminf (fun j => ((harmonicFullEvent K h (patternRow s₀ lab e) Y (f j)).card : ℝ) /
        (patternRow s₀ lab e (f j)).card) atTop := by
  intro lab K f hf positive
  letI : NeZero D.natAbs := ⟨by rcases hD with h|⟨d,rfl,h,_⟩ <;> omega⟩
  obtain ⟨σ,hb,hu',phase⟩ := harmonic_pattern_phases N D hN hD
  have localInputs := data
  choose χ₀ sq₀ sep cont exh fell irr bls maps using localInputs
  have tr (v i m z) : (M v).D.ρ (t v i) ((M v).H.e (projAt v m)) (V v i z) =
      ψ v m.val.det • V v i ((M v).D.ρ i ((M v).H.e (projAt v m)) z) := by
    have eq : originalEquiv v (M v) (pglAtHomeo v (projAt v m)) = (M v).H.e (projAt v m) := by
      change (M v).H.e ((pglAtHomeo v).symm (pglAtHomeo v _)) = _
      rw [Homeomorph.symm_apply_apply]
    have h := act v i (pglAtHomeo v (projAt v m)) z
    rw [eq] at h
    exact h
  have indexing := harmonic_pattern_row N D hN hD σ hb hu' M A t irr V
    (fun v hd i m z => by rw [tr,un _ hd])
    (fun p hp i m z => by rw [tr,ram p hp]) x adm s₀ original
  have level (p : ↥S) : l (ι₀ p) = 1 := harmonic_rat_level N D hN _ p.property
  have small (v : P) : l v ≤ 1 := by
    by_cases h : harmonicRatNorm v ∣ N
    · exact (Nat.factorization_eq_one_of_squarefree hN (harmonic_rat_prime v) h).le
    exact (Nat.factorization_eq_zero_of_not_dvd h).le.trans (Nat.zero_le _)
  let b := fun v => squarefreeBool (Function.extend ι₀ e (fun _ => 1) v)
  have good (v) (hv : l v = 0) : b v = true := by
    have ne : v ∉ Set.range ι₀ := by
      rintro ⟨p,rfl⟩
      exact zero_ne_one (hv.symm.trans (level p))
    unfold b
    rw [Function.extend_apply' _ _ _ ne]
    decide
  have pos := harmonic_joint_positive hD M A t r data ψ sq
    V act un ram E l small b good (fun _ => none) (fun _ => none)
    (by simp) (by simp)
  have he : (fun v => (harmonicImageLabel D v (l v) (b v)).2) = squarefreeSigns ι₀ σ e :=
    funext (phase e).1
  dsimp only at pos
  rw [he] at pos
  obtain ⟨C,d,HD,HX,HU,family,full,a,hc,ha,analytic,tz,lifts⟩ := estimates
  have eligible := harmonic_pattern_eligibility N D hN hD σ hb hu' s₀ lab
  have rootEq : χ = ∏ w ∈ E, σ w := Units.ext (hχ.trans eligible.1.symm)
  have ok : ∀ᶠ n in atTop, (∏ j, (-1:ℝ)^(H (f n) j)) *
      (∏ w ∈ E, labelSign (squarefreeSigns ι₀ σ e w)) = 1 := by
    filter_upwards with n
    have sign := positive n
    rw [rootEq] at sign
    simp only [H_eq]
    exact (eligible.2.2.1 (f n+1) e).mpr sign
  have result := harmonic_positive_subsequence (Χ:=Χ) H hh₀ M A x E t r l (squarefreeSigns ι₀ σ e)
    (fun _ => none) (fun _ => none) adm (patternRow s₀ lab e) tw data
    (harmonic_rat_outside N D hN hD) ht hw hp hu (indexing e)
    (fun w _ => (pos.1 w).1) norm h hK hh Z Y central η ν ρ₀ μ₀ mass hm hρ₀ v u hu₀
    cover ξ s axis ha₀ α₀ W block η₁ m μ hm₁ hμ L₀ sepBlock L₁ base large fullRay
    C d hc HD HX HU family full a ha analytic tz lifts onePair f hf ok
  exact result.2.2.2.2.2.2.2.2

end QuadraticTwists.Hilbert.Hecke
