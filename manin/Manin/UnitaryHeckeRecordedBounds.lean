import Manin.UnitaryHeckeCuspApplication
import Manin.UnitaryContactHeckeGrouping

/-! A183. arXiv:2612.37749v1, §§31–32, lines 7220–7243, 7251–7269,
7299–7358, 7470–7493 and 7531–7545. The original contact law induces the
double-coset weights. A finite family of fixed backgrounds controls the
chart constants before the prime, depth, record and test are chosen.
The raw archimedean measure is divided by the state covolume when counting
lifts. The same covolume enters the Sobolev coefficient through its square root. -/

namespace Manin

open MeasureTheory NumberField Module
open scoped InnerProductSpace

variable {I ι ρ X : Type} [Fintype I]

variable {U V K : Type} [Group U] [Group V] [Group K]
  [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace K]

variable [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U] [BorelSpace U]
  [MeasurableMul V]
  [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K]
  [MeasurableMul₂ K]

variable {J : Type} [MeasurableSpace X] [MeasurableSpace J]
  {μ : Measure X} [IsProbabilityMeasure μ]

variable {W Z : Type} [Group W] [MeasurableSpace W] [MeasurableSpace Z]
  [Countable Z] [MeasurableSingletonClass Z]

variable {A C : Type} [Fintype A] [DecidableEq A] [Fintype C]

/-- Independent split, representation and spectral data at the active factor.
The regularity and positivity inputs are for individual class operators. -/
structure UnitaryHeckeRecordedPrime (factors : I → UnitaryHeckeSpectralFactor ι)
    (D : UnitaryHeckeDerivatives X ρ) (smooth : Submodule ℝ (X → ℝ))
    (P : I → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (ν : I → Measure J) (i : I)
    (q : ℕ) (classOf : C → A) (ξ : C → ℝ)
    (op : A → (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (μ : Measure X) (μU : Measure U) (μV : Measure V) (μK : Measure K)
    (H G E₀ E F : Type) [Group H] [Group G]
    [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [IsProbabilityMeasure μU] [IsProbabilityMeasure μV] [IsProbabilityMeasure μK]
    [μU.IsHaarMeasure] [μV.IsMulLeftInvariant] [μK.IsHaarMeasure]
    (cover : G →* H) (c : A → UnitaryHeckeSplitLocal U V K H G cover q) where
  hξ : ∀ z, 0 ≤ ξ z
  htotal : ∑ z, ξ z = 1
  hint : ∀ g ∈ smooth, ∀ r, Integrable (fun x ↦ op r g x ^ 2) μ
  hT : ∀ g ∈ smooth, ∀ r, op r g ∈ smooth
  hDT : ∀ j g, g ∈ smooth → ∀ r, D.D j (op r g) = op r (D.D j g)
  hpositive : ∀ r f, 0 ≤ f → 0 ≤ op r f
  hone : ∀ r, op r 1 = 1
  hP : ∀ g ∈ smooth, P i g ∈ smooth
  hproj : ∀ g ∈ smooth, P i (P i g) = P i g
  hDP : ∀ j g, g ∈ smooth → D.D j (P i g) = P i (D.D j g)
  hcontract : ∀ g ∈ smooth, BddAbove (Set.range fun y ↦ |g y|) →
    ∀ y, |P i g y| ≤ sSup (Set.range fun z ↦ |g z|)
  R₀ : H →* E₀ ≃ₗᵢ[ℝ] E₀
  R : G →* E ≃ₗᵢ[ℝ] E
  L : E₀ →ₗᵢ[ℝ] E
  classVector : (X → ℝ) → E₀
  hisometry : ∀ g ∈ smooth, ‖classVector g‖ = unitaryHeckeL2 μ g
  hfix : ∀ g ∈ smooth, ∀ r, ∀ j,
    R₀ ((c r).k j) (classVector g) = classVector g
  hmeas : ∀ g ∈ smooth, ∀ r,
    Measurable (unitaryHeckeDoubleCoefficient
      ((c r).toHaar (μU := μU) (μV := μV) (μK := μK)).presentation R₀ (classVector g))
  hadjoint : ∀ g ∈ smooth, ∀ r, unitaryHeckeL2 μ (op r g) ^ 2 =
    ∫ z, unitaryHeckeDoubleCoefficient
      ((c r).toHaar (μU := μU) (μV := μV) (μK := μK)).presentation R₀ (classVector g) z
      ∂(μK.prod μK)
  hact : ∀ g ∈ smooth, ∀ r, ∀ u,
    R ((c r).conj u) (L (classVector g)) = L (R₀ (cover ((c r).conj u)) (classVector g))
  pairs : A → (X → ℝ) → U → UnitaryHeckeSlicePair ι J F
  hcenter : ∀ g ∈ smooth, P i g = 0 → ∀ r,
    ∀ᵐ u ∂μU, (c r).conj u ∉ (c r).integralElements →
      UnitaryHeckeCenteredDisintegration (ν i) (pairs r g u)
        ⟪R ((c r).conj u) (L (classVector g)), L (classVector g)⟫_ℝ
  hcoeff : ∀ g ∈ smooth, P i g = 0 → ∀ r,
    ∀ᵐ u ∂μU, (c r).conj u ∉ (c r).integralElements →
      UnitaryHeckeCutoffCoefficient (ν i) (factors i) (pairs r g u) q
  hconv : ∀ g ∈ smooth, P i g = 0 → ∀ r,
    ∀ᵐ u ∂μU, (c r).conj u ∉ (c r).integralElements →
      UnitaryHeckeCutoffConvergence (ν i) (factors i) (pairs r g u)
  henergy : ∀ g ∈ smooth, P i g = 0 → ∀ r,
    ∀ᵐ u ∂μU, (c r).conj u ∉ (c r).integralElements →
      let p := pairs r g u
      let S := ∑ j ∈ D.indices (factors i).order, unitaryHeckeL2 μ (D.D j g)
      UnitaryHeckeAveragedEnergy (ν i) (factors i) p p.left S ∧
        UnitaryHeckeAveragedEnergy (ν i) (factors i) p p.right S

/-- The representative of a retained record, with its normalized counting
chart and its size bound at the actual frame. -/
structure UnitaryHeckeRecordedChart (k : Type*) [Field k] [NumberField k]
    (τ : Type*) [Fintype τ] (Γ : Subgroup W) (rep : Γ → Matrix τ τ k)
    (D : UnitaryHeckeDerivatives X ρ) (smooth : Submodule ℝ (X → ℝ))
    (ℓ₀ : ℕ) (B B₁ : ℝ) (Ω : Set W) (μ : Measure X) (dg : Measure W)
    (Z : Type) [MeasurableSpace Z] [Countable Z] [MeasurableSingletonClass Z]
    (covolume : ℝ) (point : W → X) (frameSize : W → ℝ) (limit : ℝ) (x : X) where
  g : W
  π : W → X
  e : X × Z → W
  hπeq : ∀ u, π u = point (u * g)
  hx : point g = x
  hsize : frameSize g ≤ limit
  hframe : 0 ≤ frameSize g
  hπ : Measurable π
  he : Measurable e
  hchart : dg.restrict Ω = ENNReal.ofReal covolume • ((μ.prod Measure.count).map e).restrict Ω
  hpoint : ∀ x z, e (x, z) ∈ Ω → π (e (x, z)) = x
  hinj : ∀ x, Set.InjOn (fun z ↦ e (x, z)) {z | e (x, z) ∈ Ω}
  hquot : ∀ u ∈ Ω, ∀ v ∈ Ω, π u = π v → g⁻¹ * (u⁻¹ * v) * g ∈ Γ
  hhouse : ∀ u ∈ Ω, ∀ v ∈ Ω, ∀ γ : Γ, (γ : W) = g⁻¹ * (u⁻¹ * v) * g →
    ∀ j l, house (rep γ j l) ≤ B₁ * frameSize g ^ 2
  hsobolev : ∀ f ∈ smooth, |f (π 1)| ≤ B * ∑ j ∈ D.indices ℓ₀,
    unitaryHeckeL2 (dg.restrict Ω) (fun u ↦ D.D j f (π u))

omit [IsProbabilityMeasure μ] [Countable Z] [MeasurableSingletonClass Z] in
private theorem normalized_chart_aux {π : W → X} {dg : Measure W} {Ω : Set W}
    {e : X × Z → W} {c : ℝ} (hc : 0 < c)
    (hchart : dg.restrict Ω = ENNReal.ofReal c • ((μ.prod Measure.count).map e).restrict Ω)
    (D : UnitaryHeckeDerivatives X ρ) (smooth : Submodule ℝ (X → ℝ)) (ℓ₀ : ℕ) (B : ℝ)
    (hsobolev : ∀ f ∈ smooth, |f (π 1)| ≤ B * ∑ j ∈ D.indices ℓ₀,
      unitaryHeckeL2 (dg.restrict Ω) (fun u ↦ D.D j f (π u))) :
    let η := ((ENNReal.ofReal c)⁻¹ • dg).restrict Ω
    η = ((μ.prod Measure.count).map e).restrict Ω ∧
      ∀ f ∈ smooth, |f (π 1)| ≤ B * Real.sqrt c * ∑ j ∈ D.indices ℓ₀,
        unitaryHeckeL2 η (fun u ↦ D.D j f (π u)) := by
  intro η
  have hη : η = ((μ.prod Measure.count).map e).restrict Ω := by
    rw [show η = ((ENNReal.ofReal c)⁻¹ • dg).restrict Ω from rfl, Measure.restrict_smul,
      hchart, smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hc)
        ENNReal.ofReal_ne_top, one_smul]
  refine ⟨hη, fun f hf ↦ (hsobolev f hf).trans_eq ?_⟩
  rw [mul_assoc, hchart, hη]
  apply congrArg (B * ·)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [unitaryHeckeL2, integral_smul_measure, ENNReal.toReal_ofReal hc.le,
    smul_eq_mul, Real.sqrt_mul hc.le]
  rfl

omit [MeasurableSpace X] in
private theorem mixture_aux (classOf : C → A) (ξ : C → ℝ)
    (op : A → (X → ℝ) →ₗ[ℝ] (X → ℝ)) (D : UnitaryHeckeDerivatives X ρ)
    (smooth : Submodule ℝ (X → ℝ))
    (hw : ∀ a, 0 ≤ unitaryContactDoubleWeight classOf ξ a)
    (hsum : ∑ a, unitaryContactDoubleWeight classOf ξ a = 1)
    (hT : ∀ g ∈ smooth, ∀ r, op r g ∈ smooth)
    (hDT : ∀ j g, g ∈ smooth → ∀ r, D.D j (op r g) = op r (D.D j g))
    (hpositive : ∀ r f, 0 ≤ f → 0 ≤ op r f) (hone : ∀ r, op r 1 = 1) :
    let T := unitaryContactHeckeMixture classOf ξ op
    (∀ g ∈ smooth, ∀ y, T g y = ∑ a, unitaryContactDoubleWeight classOf ξ a * op a g y) ∧
    (∀ g ∈ smooth, T g ∈ smooth) ∧
    (∀ j g, g ∈ smooth → D.D j (T g) = T (D.D j g)) ∧
    (∀ f, 0 ≤ f → 0 ≤ T f) ∧ T 1 = 1 := by
  intro T
  simp only [T, unitaryContactHeckeMixture, LinearMap.sum_apply, LinearMap.smul_apply]
  refine ⟨fun g _ y ↦ ?_, fun g hg ↦ smooth.sum_mem fun a _ ↦ smooth.smul_mem _ (hT g hg a),
    fun j g hg ↦ ?_, fun f hf y ↦ ?_, ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  · simp only [map_sum, map_smul, hDT j g hg]
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun a _ ↦ mul_nonneg (hw a) (hpositive a f hf y)
  · simp only [hone, ← Finset.sum_smul, hsum, one_smul]

omit [MeasurableSpace X] in
private theorem cnorm_nonneg_aux (D : UnitaryHeckeDerivatives X ρ) (n : ℕ) (f : X → ℝ) :
    0 ≤ unitaryHeckeCNorm D n f :=
  Finset.sum_nonneg fun _ _ ↦ Real.sSup_nonneg (by rintro _ ⟨y, rfl⟩; exact abs_nonneg _)

/-- The supremum uses the actual retained records over all eligible primes. -/
noncomputable def unitaryHeckeRecordedSup {J₀ : Type} {R : J₀ → Type}
    (keep : ∀ p, R p → Prop) (x : ∀ p, R p → X) (T : J₀ → (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (f : X → ℝ) : ℝ :=
  sSup {v | v = 0 ∨ ∃ p r, keep p r ∧ v = T p f (x p r)}

omit [MeasurableSpace X] in
/-- The empty retained family contributes zero. -/
theorem unitary_hecke_recorded_sup_empty {J₀ : Type} {R : J₀ → Type}
    (keep : ∀ p, R p → Prop) (x : ∀ p, R p → X) (T : J₀ → (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (f : X → ℝ) (h : ∀ p r, ¬keep p r) :
    unitaryHeckeRecordedSup keep x T f = 0 := by
  simp [unitaryHeckeRecordedSup, h, csSup_singleton]

omit [MeasurableSpace X] in
/-- Zero and each retained value lie below the same finite supremum. -/
theorem unitary_hecke_recorded_sup {J₀ : Type} {R : J₀ → Type}
    (keep : ∀ p, R p → Prop) (x : ∀ p, R p → X) (T : J₀ → (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (f : X → ℝ) {b : ℝ} (hb : 0 ≤ b) (h : ∀ p r, keep p r → T p f (x p r) ≤ b) :
    0 ≤ unitaryHeckeRecordedSup keep x T f ∧
      (∀ p r, keep p r → T p f (x p r) ≤ unitaryHeckeRecordedSup keep x T f) ∧
      unitaryHeckeRecordedSup keep x T f ≤ b := by
  let S := {v | v = 0 ∨ ∃ p r, keep p r ∧ v = T p f (x p r)}
  have hbound : ∀ v ∈ S, v ≤ b := by
    rintro _ (rfl | ⟨p, r, hr, rfl⟩)
    · exact hb
    · exact h p r hr
  have hbdd : BddAbove S := ⟨b, hbound⟩
  exact ⟨le_csSup hbdd (Or.inl rfl),
    fun p r hr ↦ le_csSup hbdd (Or.inr ⟨p, r, hr, rfl⟩),
    csSup_le ⟨0, Or.inl rfl⟩ hbound⟩

/-- Both powers of the frame bound and the radius are taken at the original
depth. The prime estimate is uniform for all q above Q. -/
private theorem recorded_scales (m b q : ℕ) {c₀ Q dmax d : ℝ}
    (hc₀ : 0 < c₀) (hQ : 0 < Q) (hq : Q ≤ q) (hd : 1 ≤ d) (hdmax : d ≤ dmax) :
    1 ≤ Real.exp (c₀ * dmax) ^ (m + 1) ∧
      0 < 2 * Real.exp (-d) ∧ 2 * Real.exp (-d) ≤ 1 ∧
      (Real.exp (c₀ * dmax) ^ (m + 1)) ^ b * (q : ℝ) ^ (-(1 : ℝ) / 16) ≤
        Real.exp (c₀ * (m + 1 : ℝ) * b * dmax) * Q ^ (-(1 : ℝ) / 16) := by
  have hd' : 0 < dmax := zero_lt_one.trans_le (hd.trans hdmax)
  refine ⟨one_le_pow₀ (Real.one_le_exp (by positivity)), by positivity, ?_, ?_⟩
  · rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]).trans
      (Real.exp_le_exp.mpr hd)
  · rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one]
    rw [show (b : ℝ) * ((m + 1 : ℝ) * (c₀ * dmax)) =
        c₀ * (m + 1 : ℝ) * b * dmax by ring]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hQ hq (by norm_num))
      (Real.exp_nonneg _)

/-- Uniform cusp and smooth bounds on retained representatives, with the
same mixture and the same constant for both tests. The constants depend
only on the fixed backgrounds, chart, derivative and bump data. -/
theorem unitary_hecke_recorded_bounds {S : Type} [Fintype S]
    (k : Type*) [Field k] [NumberField k] (τ : Type*) [Fintype τ]
    (Γ : S → Subgroup W) (rep : ∀ s, Γ s → Matrix τ τ k)
    (hrep : ∀ s, Function.Injective (rep s)) (dg : S → Measure W)
    (covolume : S → ℝ) (hcovolume : ∀ s, 0 < covolume s) (point : S → W → X)
    {N : ℕ} (hN : 0 < N) {B₁ : ℝ} (hB₁ : 1 ≤ B₁)
    (hclear : ∀ s, ∀ γ : Γ s, ∀ j l, ∃ y : 𝓞 k,
      algebraMap (𝓞 k) k y = (N : k) * rep s γ j l)
    (factors : I → UnitaryHeckeSpectralFactor ι) (D : UnitaryHeckeDerivatives X ρ)
    (smooth : Submodule ℝ (X → ℝ)) (P : I → (X → ℝ) →ₗ[ℝ] (X → ℝ))
    (ℓ₀ : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hD : ∀ j f, f ∈ smooth → D.D j f ∈ smooth)
    (hmeasSmooth : ∀ f ∈ smooth, Measurable f)
    (hsquare : ∀ f ∈ smooth, Integrable (fun y ↦ f y ^ 2) μ)
    (hnest : ∀ n m, n ≤ m → D.indices n ⊆ D.indices m)
    (ν : I → Measure J) (Ω : Set W) (hΩ : MeasurableSet Ω)
    (δ : Measure W) [IsProbabilityMeasure δ] (hsupp : ∀ᵐ u ∂δ, u ∈ Ω)
    (act : W → X → X) (minimum : I → X → ℝ)
    (hactMeas : Measurable fun p : W × X ↦ act p.1 p.2)
    (hpres : ∀ᵐ u ∂δ, MeasurePreserving (act u) μ μ)
    (hmin : ∀ i, Measurable (minimum i))
    {a₀ C c₃ L₀ : ℝ} (ha₀ : 0 < a₀) (hc₃ : 0 < c₃)
    (hvol : ∀ i s, 0 < s → s ≤ 1 → μ.real {y | minimum i y < s} ≤ C * s ^ a₀)
    (hdist : ∀ i, ∀ u ∈ Ω, ∀ y, minimum i (act u y) ≤ c₃ * minimum i y)
    (hbump : ∀ i r, 0 < r → r ≤ 1 →
      unitaryHeckeBump δ act (minimum i) (c₃ * r) ∈ smooth)
    (hbound : ∀ i r, 0 < r → r ≤ 1 →
      ∀ j ∈ D.indices (unitaryHeckeOrbitOrder factors + ℓ₀), ∀ y,
        |D.D j (unitaryHeckeBump δ act (minimum i) (c₃ * r)) y| ≤ L₀)
    (hconst : ∀ i r, 0 < r → r ≤ 1 →
      ∃ b : ℝ, P i (unitaryHeckeBump δ act (minimum i) (c₃ * r)) = fun _ ↦ b)
    (hmean : ∀ i, ∀ f ∈ smooth, (∫ y, P i f y ∂μ) = ∫ y, f y ∂μ)
    (frameSize : W → ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ {J₀ : Type} (q : J₀ → ℕ) (Q : ℝ), 0 < Q →
      (∀ p, Q ≤ (q p : ℝ)) → ∀ (m : ℕ) (dmax : ℝ) (i : I)
        {U V K H G E₀ E F : J₀ → Type}
        [∀ p, Group (U p)] [∀ p, Group (V p)] [∀ p, Group (K p)]
        [∀ p, Group (H p)] [∀ p, Group (G p)]
        [∀ p, MeasurableSpace (U p)] [∀ p, MeasurableSpace (V p)] [∀ p, MeasurableSpace (K p)]
        (μU : ∀ p, Measure (U p)) (μV : ∀ p, Measure (V p)) (μK : ∀ p, Measure (K p))
        [∀ p, IsProbabilityMeasure (μU p)] [∀ p, IsProbabilityMeasure (μV p)]
        [∀ p, IsProbabilityMeasure (μK p)]
        [∀ p, TopologicalSpace (U p)] [∀ p, IsTopologicalGroup (U p)]
        [∀ p, CompactSpace (U p)] [∀ p, BorelSpace (U p)]
        [∀ p, (μU p).IsHaarMeasure] [∀ p, MeasurableMul (V p)] [∀ p, (μV p).IsMulLeftInvariant]
        [∀ p, TopologicalSpace (K p)] [∀ p, IsTopologicalGroup (K p)]
        [∀ p, CompactSpace (K p)] [∀ p, BorelSpace (K p)]
        [∀ p, MeasurableMul₂ (K p)] [∀ p, (μK p).IsHaarMeasure]
        [∀ p, NormedAddCommGroup (F p)] [∀ p, InnerProductSpace ℝ (F p)]
        [∀ p, NormedAddCommGroup (E₀ p)] [∀ p, InnerProductSpace ℝ (E₀ p)]
        [∀ p, NormedAddCommGroup (E p)] [∀ p, InnerProductSpace ℝ (E p)]
        {A C R : J₀ → Type} [∀ p, Fintype (A p)] [∀ p, DecidableEq (A p)]
        [∀ p, Fintype (C p)] (classOf : ∀ p, C p → A p) (ξ : ∀ p, C p → ℝ)
        (op : ∀ p, A p → (X → ℝ) →ₗ[ℝ] (X → ℝ))
        (cover : ∀ p, G p →* H p)
        (localData : ∀ p, A p → UnitaryHeckeSplitLocal (U p) (V p) (K p)
          (H p) (G p) (cover p) (q p))
        (_data : ∀ p, UnitaryHeckeRecordedPrime factors D smooth P ν i (q p)
          (classOf p) (ξ p) (op p) μ (μU p) (μV p) (μK p) (H p) (G p) (E₀ p) (E p) (F p)
          (cover p) (localData p))
        (keep : ∀ p, R p → Prop) (x : ∀ p, R p → X) (state : ∀ p, R p → S)
        (_chart : ∀ p r, keep p r → UnitaryHeckeRecordedChart k τ
          (Γ (state p r)) (rep (state p r)) D smooth ℓ₀ B B₁ Ω μ (dg (state p r)) Z
          (covolume (state p r)) (point (state p r)) frameSize
          (Real.exp (c₀ * dmax) ^ (m + 1)) (x p r))
        (d : ℝ), 1 ≤ d → d ≤ dmax →
      let b := finrank ℚ k * Fintype.card τ ^ 2
      let c := c₀ * (m + 1 : ℝ) * b
      let error := Real.exp (c * dmax) * Q ^ (-(1 : ℝ) / 16)
      let T := fun p ↦ unitaryContactHeckeMixture (classOf p) (ξ p) (op p)
      let cusp := {y | minimum i y < 2 * Real.exp (-d)}.indicator (1 : X → ℝ)
      (0 ≤ unitaryHeckeRecordedSup keep x T cusp ∧
        (∀ p r, keep p r → T p cusp (x p r) ≤ unitaryHeckeRecordedSup keep x T cusp) ∧
        unitaryHeckeRecordedSup keep x T cusp ≤ K₀ * (Real.exp (-a₀ * d) + error)) ∧
      ∀ φ ∈ smooth, 0 ≤ φ → (∃ b : ℝ, P i φ = fun _ ↦ b) →
        (∀ j ∈ D.indices (unitaryHeckeOrbitOrder factors + ℓ₀),
          BddAbove (Set.range fun y ↦ |D.D j φ y|)) →
        0 ≤ unitaryHeckeRecordedSup keep x T φ ∧
        (∀ p r, keep p r → T p φ (x p r) ≤ unitaryHeckeRecordedSup keep x T φ) ∧
        unitaryHeckeRecordedSup keep x T φ ≤ (∫ y, φ y ∂μ) +
          K₀ * error * unitaryHeckeCNorm D (unitaryHeckeOrbitOrder factors + ℓ₀) φ := by
  let normalized := fun s ↦ (ENNReal.ofReal (covolume s))⁻¹ • dg s
  let B' := fun s ↦ B * Real.sqrt (covolume s)
  have hB' : ∀ s, 0 ≤ B' s := fun s ↦ mul_nonneg hB (Real.sqrt_nonneg _)
  choose M _hM hchart using fun s ↦ unitary_hecke_chart_application_uniform
    (dg := normalized s) (Z := Z) k τ (Γ s) (rep s) (hrep s) hN hB₁ (hclear s)
    factors D smooth P ℓ₀ (hB' s) hD hmeasSmooth hsquare hnest ν
  choose M' _hM' hcusp using fun s ↦ unitary_hecke_cusp_application_uniform
    (dg := normalized s) (Z := Z) k τ (Γ s) (rep s) (hrep s) hN hB₁ (hclear s)
    factors D smooth P ℓ₀ (hB' s) hD hmeasSmooth hsquare hnest ν Ω hΩ δ hsupp act minimum
    hactMeas hpres hmin ha₀ hc₃ hvol hdist hbump hbound hconst hmean
  let coeff := fun (s : S) (t : ℝ) ↦
    2 * (B' s * Real.sqrt t) * unitaryHeckeOrbitConstant factors * (D.indices ℓ₀).card
  let bump := ((D.indices (unitaryHeckeOrbitOrder factors + ℓ₀)).card : ℝ) * L₀
  let volume := max C 1 * c₃ ^ a₀ * (2 : ℝ) ^ a₀
  obtain ⟨K₁, hK₁⟩ := Finite.exists_le fun s ↦
    max volume (max (coeff s (M s)) (coeff s (M' s) * bump))
  let K₀ := max 1 K₁
  have hK : 1 ≤ K₀ := le_max_left _ _
  have hKpos := zero_lt_one.trans_le hK
  refine ⟨K₀, hK, ?_⟩
  intro J₀ q Q hQ hq m dmax i U V K H G E₀ E F _ _ _ _ _ _ _ _ μU μV μK
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    A C' R _ _ _ classOf ξ op cover localData data keep x state chart
    d hd hdmax b c error T cusp
  have herror : 0 < error := by
    unfold error
    positivity
  have heval (p : J₀) (r : R p) (hr : keep p r) :
      T p cusp (x p r) ≤ K₀ * (Real.exp (-a₀ * d) + error) ∧
      ∀ φ ∈ smooth, (∃ b : ℝ, P i φ = fun _ ↦ b) →
        (∀ j ∈ D.indices (unitaryHeckeOrbitOrder factors + ℓ₀),
          BddAbove (Set.range fun y ↦ |D.D j φ y|)) →
        T p φ (x p r) ≤ (∫ y, φ y ∂μ) +
          K₀ * error * unitaryHeckeCNorm D (unitaryHeckeOrbitOrder factors + ℓ₀) φ := by
    let s := state p r
    let u := data p
    let v := chart p r hr
    have hx : v.π 1 = x p r := by rw [v.hπeq, one_mul, v.hx]
    obtain ⟨hchart', hsobolev⟩ := normalized_chart_aux (hcovolume s) v.hchart D smooth ℓ₀ B
      v.hsobolev
    let w := unitaryContactDoubleWeight (classOf p) (ξ p)
    obtain ⟨hw, hsum, _⟩ := unitary_contact_double_weights (classOf p) (ξ p) u.hξ u.htotal
    obtain ⟨hmix, hT, hDT, hpositive, hone⟩ := mixture_aux (classOf p) (ξ p) (op p) D smooth
      hw hsum u.hT u.hDT u.hpositive u.hone
    obtain ⟨hR, hrpos, hrle, hscale⟩ := recorded_scales m b (q p) hc₀ hQ (hq p) hd hdmax
    have hqpos : 0 < q p := by exact_mod_cast (hQ.trans_le (hq p))
    have hhouse : ∀ a ∈ Ω, ∀ z ∈ Ω, ∀ γ : Γ s, (γ : W) = v.g⁻¹ * (a⁻¹ * z) * v.g →
        ∀ j l, house (rep s γ j l) ≤ B₁ * (Real.exp (c₀ * dmax) ^ (m + 1)) ^ 2 := by
      intro a ha z hz γ he j l
      exact (v.hhouse a ha z hz γ he j l).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ v.hframe v.hsize 2)
          (zero_le_one.trans hB₁))
    have hK₁' := (hK₁ s).trans (le_max_right 1 K₁)
    have hvolK : volume ≤ K₀ := (le_max_left _ _).trans hK₁'
    have hcoeffK : coeff s (M s) ≤ K₀ :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hK₁')
    have hbumpK : coeff s (M' s) * bump ≤ K₀ :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hK₁')
    have hscale' : 0 ≤ (Real.exp (c₀ * dmax) ^ (m + 1)) ^ b *
        (q p : ℝ) ^ (-(1 : ℝ) / 16) := by positivity
    constructor
    · have h := hcusp s (A := A p) (μU := μU p) (μV := μV p) (μK := μK p)
        i u.hP u.hproj u.hDP u.hcontract (q p) hqpos
        (T p) Finset.univ w (op p) (fun a _ ↦ hw a) hsum hmix (fun g hg a _ ↦ u.hint g hg a)
        hT hDT u.R₀ u.R (cover p) u.L u.classVector u.hisometry (localData p)
        (fun g hg a _ ↦ u.hfix g hg a) (fun g hg a _ ↦ u.hmeas g hg a)
        (fun g hg a _ ↦ u.hadjoint g hg a) (fun g hg a _ ↦ u.hact g hg a)
        u.pairs (fun g hg hp a _ ↦ u.hcenter g hg hp a) (fun g hg hp a _ ↦ u.hcoeff g hg hp a)
        (fun g hg hp a _ ↦ u.hconv g hg hp a) (fun g hg hp a _ ↦ u.henergy g hg hp a)
        _ hR v.g v.π v.e v.hπ v.he hchart' v.hpoint v.hinj v.hquot hhouse hsobolev
        hpositive hone _ hrpos hrle
      rw [← hx]
      refine h.trans ?_
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.exp_nonneg _),
        Real.rpow_def_of_pos (Real.exp_pos (-d)), Real.log_exp, mul_add]
      have heq : -d * a₀ = -a₀ * d := by ring
      rw [heq, ← mul_assoc (max C 1 * c₃ ^ a₀)]
      refine add_le_add (mul_le_mul_of_nonneg_right hvolK (Real.exp_nonneg _)) ?_
      calc
        _ = coeff s (M' s) * bump * ((Real.exp (c₀ * dmax) ^ (m + 1)) ^ b *
              (q p : ℝ) ^ (-(1 : ℝ) / 16)) := by unfold coeff bump b; ring
        _ ≤ K₀ * error := (mul_le_mul_of_nonneg_right hbumpK hscale').trans
          (mul_le_mul_of_nonneg_left hscale hKpos.le)
    · intro φ hφ hconstφ hbounded
      have h := (hchart s (A := A p) (μU := μU p) (μV := μV p) (μK := μK p)
        i u.hP u.hproj u.hDP u.hcontract (q p) hqpos
        (T p) Finset.univ w (op p) (fun a _ ↦ hw a) hsum hmix (fun g hg a _ ↦ u.hint g hg a)
        hT hDT u.R₀ u.R (cover p) u.L u.classVector u.hisometry (localData p)
        (fun g hg a _ ↦ u.hfix g hg a) (fun g hg a _ ↦ u.hmeas g hg a)
        (fun g hg a _ ↦ u.hadjoint g hg a) (fun g hg a _ ↦ u.hact g hg a)
        u.pairs (fun g hg hp a _ ↦ u.hcenter g hg hp a) (fun g hg hp a _ ↦ u.hcoeff g hg hp a)
        (fun g hg hp a _ ↦ u.hconv g hg hp a) (fun g hg hp a _ ↦ u.henergy g hg hp a)
        _ hR Ω v.g v.π v.e hΩ v.hπ v.he hchart' v.hpoint v.hinj v.hquot hhouse
        hsobolev).2 φ hφ hbounded
      rw [unitary_hecke_constant_main_term (P i) (T p) (v.π 1) φ hconstφ (hmean i φ hφ)
        hone, hx] at h
      refine (sub_le_iff_le_add'.mp ((le_abs_self _).trans h)).trans ?_
      refine add_le_add le_rfl ?_
      apply mul_le_mul_of_nonneg_right _ (cnorm_nonneg_aux D _ φ)
      change coeff s (M s) * (Real.exp (c₀ * dmax) ^ (m + 1)) ^ b *
        (q p : ℝ) ^ (-(1 : ℝ) / 16) ≤ K₀ * error
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_right hcoeffK hscale').trans
        (mul_le_mul_of_nonneg_left hscale hKpos.le)
  refine ⟨unitary_hecke_recorded_sup keep x T cusp (by positivity)
    (fun p r hr ↦ (heval p r hr).1), ?_⟩
  intro φ hφ hpos hconstφ hbounded
  have hnorm := cnorm_nonneg_aux D (unitaryHeckeOrbitOrder factors + ℓ₀) φ
  have hmeanφ : 0 ≤ ∫ y, φ y ∂μ := integral_nonneg hpos
  exact unitary_hecke_recorded_sup keep x T φ (by positivity)
    (fun p r hr ↦ (heval p r hr).2 φ hφ hconstφ hbounded)

end Manin
