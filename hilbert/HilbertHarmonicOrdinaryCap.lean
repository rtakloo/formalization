import HilbertHarmonicCapMass
import HilbertAdjointWeightedTransfer
import HilbertHarmonicCompatibleMass
import HilbertHarmonicIndexedTwist
import HilbertHarmonicFamilyUnion
import HilbertHarmonicFamilySize

/-! §29, lines 6978–6986. Work along arbitrary mixed signs. First
recover the ordinary size from the whole event. Then restrict to
signed indices without imposing any condition on the opposite sign.
The event and the original family are fixed before the cutoff. -/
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
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
open QuadraticTwists.Moments Finset
variable {ι : Type}

omit [Countable F] in
theorem harmonic_ordinary_mixed (E : Finset P) (c : ℝ) (q : V → ℝ)
    (hc : 0 < c) (hq : ∀ v, 0 < q v) (C D : ℝ)
    (h : ℕ → V → ℕ) (hh : ∀ j v, 2 ≤ h j v)
    (hK : Tendsto (fun j => ∏ v, 2 * (h j v:ℝ)) atTop atTop)
    (f : ℝ → ℝ) (hf : Tendsto f atTop (𝓝 0))
    (Ω Y : ℕ → Finset ι) (cards : ∀ j, (Y j).card = (Ω j).card)
    (a : ℕ → ι → Finset P → ℂ) (b : ℝ) (hb : 0 < b)
    (rows : ∀ᶠ R in atTop, ∀ᶠ j in atTop,
      let K := ∏ v, 2 * (h j v:ℝ)
      adjointWeightedNormRow E c q C D R K (f K) (fun v => 2*h j v-1) (Ω j) (a j))
    (mass : ∀ᶠ R in atTop, Tendsto (fun j => ∑ i ∈ Ω j,
      adjointMass (fun T => ‖a j i T‖^2) (harmonicScale (h j)) (adjointCutoff E R))
        atTop (𝓝 b)) :
    let K := fun j => ∏ v, 2 * (h j v:ℝ)
    let A := adjointFieldConstant c q
    Tendsto (fun j => A / (∏ v, (2*(h j v:ℝ)-1)) * (Y j).card) atTop (𝓝 b) ∧
    (∀ᶠ j in atTop, b * (3/4)^(Fintype.card V) / (2*A) * K j ≤ (Y j).card ∧
      ((Y j).card:ℝ) ≤ 2*b/A * K j) ∧
    ∀ (sign : ℕ → Prop) (U W : ℕ → Finset ι), (∀ j, U j ⊆ Ω j) →
    (∀ j, (W j).card = (U j).card) →
    (∀ φ : ℕ → ℕ, StrictMono φ → (∀ j, sign (φ j)) → ∀ᶠ R in atTop,
      Lower (fun j => ∑ i ∈ U (φ j), adjointMass (fun T => ‖a (φ j) i T‖^2)
        (harmonicScale (h (φ j))) (adjointCutoff E R)) (b/4)) →
    ∀ p : ℝ, p < 1/4 → ∀ᶠ j in atTop, sign j →
      p < ((W j).card:ℝ) / (Y j).card := by
  intro K A
  let n := fun j v => 2*h j v-1
  let m := fun R j => adjointWeightedMass (n j) (a j) (adjointCutoff E R)
  have size := (adjoint_weighted_transfer E c q hc hq C D K hK f hf n Ω a rows).2.2
    Ω (fun _ => Subset.refl _) b hb mass
    (mass.mono fun _ hlim p hp => hlim.eventually_const_lt (by linarith : p < b))
  have lim : Tendsto (fun j => A / (∏ v, (2*(h j v:ℝ)-1)) * (Y j).card) atTop (𝓝 b) := by
    refine size.1.congr fun j => ?_
    rw [cards j]
    have eq (v : V) : (n j v:ℝ) = 2*(h j v:ℝ)-1 := by
      unfold n
      rw [Nat.cast_sub (by have := hh j v; omega)]
      norm_num
    simp only [eq,A]
  refine ⟨lim,?_,?_⟩
  · have bound := family_size_of_scaled_limit (adjoint_field_constant_pos c q hc hq).le hb
      K (fun j v => 2*h j v) (fun j => (Y j).card)
      (Eventually.of_forall fun j => ⟨fun v => by dsimp; have := hh j v; omega,by simp [K]⟩)
      (by simpa [A] using lim)
    exact bound.2
  intro sign U W sub events hit p hp
  apply eventually_imp_of_subsequences
  intro φ hφ hs
  have ht := hφ.tendsto_atTop
  have lo := (adjoint_weighted_transfer E c q hc hq C D (K ∘ φ) (hK.comp ht)
    f hf (n ∘ φ) (Ω ∘ φ) (a ∘ φ) (rows.mono fun _ r => ht.eventually r)).2.2
    (U ∘ φ) (fun j => sub (φ j)) b hb (mass.mono fun _ t => t.comp ht) (hit φ hφ hs)
  have bb : IsBoundedUnder (· ≥ ·) atTop
      (fun j => ((U (φ j)).card:ℝ) / (Ω (φ j)).card) := isBoundedUnder_of ⟨0,fun _ => by positivity⟩
  filter_upwards [eventually_lt_of_lt_liminf (hp.trans_le lo.2.2) bb] with j hj
  rw [events,cards]
  exact hj

/-- This includes nonmonotone indices tending to infinity, and is
applicable with the active signs in harmonic_union_quarter. -/
theorem harmonic_cap_signed_limit (Y U : ℕ → Finset ι) (sub : ∀ k, U k ⊆ Y k)
    (sign : ℕ → Prop)
    (low : ∀ p : ℝ, p < 1/4 → ∀ᶠ k in atTop, sign k → p < ((U k).card:ℝ) / (Y k).card)
    (φ : ℕ → ℕ) (ht : Tendsto φ atTop atTop) (hs : ∀ᶠ k in atTop, sign (φ k)) :
    1/4 ≤ liminf (fun k => ((U (φ k)).card:ℝ) / (Y (φ k)).card) atTop := by
  have ub (k) : ((U (φ k)).card:ℝ) / (Y (φ k)).card ≤ 1 := by
    by_cases h : (Y (φ k)).card = 0
    · simp [h]
    rw [div_le_iff₀ (by positivity : 0 < ((Y (φ k)).card:ℝ)),one_mul]
    exact_mod_cast card_le_card (sub (φ k))
  apply (le_liminf_iff (isBoundedUnder_of_eventually_le
    (Eventually.of_forall ub)).isCoboundedUnder_ge
    (isBoundedUnder_of_eventually_ge (Eventually.of_forall
      (fun k => by positivity : ∀ k, 0 ≤ ((U (φ k)).card:ℝ) / (Y (φ k)).card)))).mpr
  intro p hp
  filter_upwards [ht.eventually (low p hp),hs] with k h h'
  exact h h'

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
/- One packet after twisting and one system of squared Whittaker
coefficients. Models are required eventually at each fixed test and
cutoff. The size assertion precedes all signed event assumptions. -/
include v cover axis ha in
theorem harmonic_ordinary_cap
    (l : P → ℕ) (sg : P → Bool) (old : P → Option Bool) (lev : P → Option ℕ)
    (twist : ∀ w, (N w).D.Ω → (N w).D.Ω)
    (r c₀ : P → ℕ) (δ : ℕ → ℝ) (he : ∀ n, 0 ≤ δ n) (ht : Tendsto δ atTop (𝓝 0))
    (tests : ∀ w n, localTestConclusion (N w).D (D w).label (N w).h
      (twist w) (r w) (c₀ w) (harmonicJointRule E l sg old lev w) (δ n))
    (norm : ∀ w ∉ E, (N w).D.μ ((D w).family.levels 0) = 1)
    (compat : ∀ w ∈ E, ∃ x, harmonicWeakRegular (N w).D x ∧
      harmonicJointRule E l sg old lev w (twistPair (D w).label (twist w) x))
    (x : ∀ w, ι → (N w).D.Ω)
    (A Z : ι → ℂ → ℂ) (tw : ι → ι) (s₀ Y Ω : ℕ → Finset ι)
    (packet : harmonicIndexedPacket E l sg old lev adm
      (fun w i => (D w).label (x w i)) (fun w i => (D w).label (twist w (x w i)))
      A Z tw s₀ Y Ω)
    (a : ℕ → ι → Finset P → ℂ)
    (L : ℝ → ℕ → ι → ℂ → ℂ)
    (models : ∀ᶠ R in atTop, ∀ B : ∀ w ∈ adjointCutoff E R, SpectralTest (N w).D (N w).h,
      let T := fun w hw => { N w with B := B w hw }
      ∀ᶠ k in atTop, harmonicCapShell (adjointCutoff E R) T η ξ s (h k) (hh k)
        (fun w _ => x w) (α k) (L R k) (fun i U => ‖a k i U‖^2)
        (fun i => adm k i ∧ ∀ w ∉ adjointCutoff E R, ((D w).label (x w i)).1 = 0))
    (hK : Tendsto (fun k => ∏ j, 2 * (h k j:ℝ)) atTop atTop)
    (c : ℝ) (q : V → ℝ) (hc : 0 < c) (hq : ∀ j, 0 < q j)
    (C G : ℝ) (f : ℝ → ℝ) (hf : Tendsto f atTop (𝓝 0))
    (rows : ∀ᶠ R in atTop, ∀ᶠ k in atTop,
      let K := ∏ j, 2 * (h k j:ℝ)
      adjointWeightedNormRow E c q C G R K (f K) (fun j => 2*h k j-1) (Ω k) (a k)) :
    let K := fun k => ∏ j, 2 * (h k j:ℝ)
    let B := adjointFieldConstant c q
    let b := ∏ w ∈ E, (N w).pl.real {z | harmonicJointRule E l sg old lev w
      (twistPair (D w).label (twist w) z)}
    let sign := fun k => (∏ j, (-1:ℝ)^(h k j)) * (∏ w ∈ E, labelSign (sg w)) = 1
    0 < b ∧
    Tendsto (fun k => B / (∏ j, (2*(h k j:ℝ)-1)) * (Y k).card) atTop (𝓝 b) ∧
    (∀ᶠ k in atTop, b * (3/4)^(Fintype.card V) / (2*B) * K k ≤ (Y k).card ∧
      ((Y k).card:ℝ) ≤ 2*b/B * K k) ∧
    ∀ (ν : ∀ w : P, Measure (fieldAt w)ˣ) (ρ : Measure ℝˣ)
      [∀ w, (ν w).IsHaarMeasure] [ρ.IsHaarMeasure]
      (μ : Measure (AdeleRing (𝓞 F) F)ˣ) [μ.IsHaarMeasure],
    (∀ w, ν w (Units.val ⁻¹' unitShell w) = 1) →
    μ (mixedIdeleStd F) = (∏ _v : V, ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2)) →
    ρ (Units.val ⁻¹' Set.Ioo (1:ℝ) 2) = ENNReal.ofReal (Real.log 2) →
    ∀ u : Set (AdeleRing (𝓞 F) F)ˣ, IsAddFundamentalDomain (Additive Fˣ) u μ →
    (∀ᶠ k in atTop, sign k → ∀ i ∈ Ω k, Differentiable ℂ (Z i) ∧
      ∃ a₁ a₂ : P → ℂ, harmonicFullRay a₁ a₂ (Z i) ∧
      (∀ w ∉ E, ‖(α k i w:ℂ)‖ = 1 ∧ a₁ w + a₂ w = (α k i w:ℂ)+(α k i w:ℂ)⁻¹ ∧ a₁ w * a₂ w = 1) ∧
      (∀ w ∈ E, ‖a₁ w‖ ≤ 1 ∧ ‖a₂ w‖ ≤ 1)) →
    ∀ H : ℕ → ℝ, Tendsto H atTop atTop →
    let U := harmonicFullEvent K H Y (fun _ i => A i (1/2))
    (∀ p : ℝ, p < 1/4 → ∀ᶠ k in atTop, sign k → p < ((U k).card:ℝ) / (Y k).card) ∧
    ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → (∀ᶠ k in atTop, sign (φ k)) →
      1/4 ≤ liminf (fun k => ((U (φ k)).card:ℝ) / (Y (φ k)).card) atTop := by
  intro K B b sign
  let Q := harmonicJointRule E l sg old lev
  have hb : 0 < b := prod_pos (harmonic_compatible_family N D E twist Q r c₀ δ
    mixed_trace_exact ht tests compat)
  have sph (w) (hw : w ∉ E) (z) :
      Q w (twistPair (D w).label (twist w) z) ↔ ((D w).label z).1 = 0 := by
    simp only [Q,harmonicJointRule,if_neg hw,twistPair]
  have hs (w) (hw : w ∈ E) (z) (hz : Q w (twistPair (D w).label (twist w) z)) :
      labelSign ((D w).label z).2 = labelSign (sg w) := by
    simp only [Q,harmonicJointRule,if_pos hw,twistPair] at hz
    exact congrArg labelSign hz.2.1
  have sub (R : ℝ) : E ⊆ adjointCutoff E R := subset_union_left
  have caps (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) (R : ℝ)
      (model : ∀ B : ∀ w ∈ adjointCutoff E R, SpectralTest (N w).D (N w).h,
      let T := fun w hw => { N w with B := B w hw }
      ∀ᶠ k in atTop, harmonicCapShell (adjointCutoff E R) T η ξ s (h k) (hh k)
        (fun w _ => x w) (α k) (L R k) (fun i U => ‖a k i U‖^2)
        (fun i => adm k i ∧ ∀ w ∉ adjointCutoff E R, ((D w).label (x w i)).1 = 0)) :=
      (harmonic_cap_mass (adjointCutoff E R) η v
        (fun w hw => sub R (cover w hw)) ξ s axis ha N D (fun w _ => x w)
        (h ∘ φ) (fun j => hh (φ j)) (α ∘ φ) (L R ∘ φ)
        (fun j i U => ‖a (φ j) i U‖^2) (adm ∘ φ) (fun T => hφ.eventually (model T))
        (hK.comp hφ)).choose_spec.choose_spec.2.2.2 E (sub R) twist Q r c₀ δ he ht tests
          norm sph (Ω ∘ φ) (Eventually.of_forall fun j => packet.2.1 (φ j))
  have size := harmonic_ordinary_mixed E c q hc hq C G h hh hK f hf Ω Y
    (fun j => (packet.2.2.2.2.1 j).2) a b hb rows
    (models.mono fun R hr => (caps id tendsto_id R hr).1)
  refine ⟨hb,size.1,size.2.1,?_⟩
  intro ν ρ _ _ μ _ mass hm hρ u hu full H hH U
  suffices low : ∀ p : ℝ, p < 1/4 → ∀ᶠ k in atTop, sign k →
      p < ((U k).card:ℝ) / (Y k).card from
    ⟨low,harmonic_cap_signed_limit Y U (fun _ => filter_subset _ _) sign low⟩
  refine size.2.2 sign (harmonicFullEvent K H Ω (fun _ i => Z i (1/2)))
    (harmonicFullEvent K H Y (fun _ i => A i (1/2))) (fun _ => filter_subset _ _)
    (packet.2.2.2.2.2.2.2 K H) ?_
  intro φ hφ hsign
  let ε := ∏ w ∈ E, labelSign (sg w)
  have sq : ε * ε = 1 := by
    rw [← sq]
    unfold ε
    rw [← prod_pow]
    exact prod_eq_one fun _ _ => label_sign_square _
  have phase : ∀ᶠ j in atTop, (∏ v, (-1:ℝ)^((2*h (φ j) v-1+1)/2)) = ε := by
    refine Eventually.of_forall fun j => ?_
    have eq : (∏ v, (-1:ℝ)^(h (φ j) v)) * ε = 1 := hsign j
    refine (prod_congr rfl (g:=fun v => (-1:ℝ)^(h (φ j) v)) ?_).trans ?_
    · intro v _
      congr 1
      have := hh (φ j) v
      omega
    · have eq₂ := congrArg (fun z => z * ε) eq
      simpa only [mul_assoc,sq,mul_one,one_mul] using eq₂
  have htφ := hφ.tendsto_atTop
  filter_upwards [models] with R model
  have hr := caps φ htφ R model
  have hit := hr.2 ν ρ μ mass hm hρ u hu ε (fun w => labelSign (sg w))
    (fun _ i => Z i (1/2)) phase hs sq
  refine (hit ?_).2 (H ∘ φ) (hH.comp htφ)
  filter_upwards [htφ.eventually full] with j hj
  intro i hi
  obtain ⟨diff,a₁,a₂,ray,good,bad⟩ := hj (hsign j) i hi
  refine ⟨Z i,a₁,a₂,diff,ray,rfl,fun w hw => (good w (mt (@sub R w) hw)).2,?_⟩
  intro w _
  by_cases hwe : w ∈ E
  · exact bad w hwe
  obtain ⟨hu,hsum,hprod⟩ := good w hwe
  obtain ⟨hx,hy⟩ := harmonic_good_root_norm hu hsum hprod
  exact ⟨hx.le,hy.le⟩

end QuadraticTwists.Hilbert.Hecke

