import HilbertHarmonicProductDisk

/-! §24, 5488–5494. One restricted tensor embedding on the actual
Kirillov factors supplies compatible extensions of every packet. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology Finset
open scoped ContDiff
attribute [local instance] localMeas localBorel localProper hHaar
  projMeas projBorel localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] trace_product_haar trace_product_right
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Countable F]
local notation "P" => FinitePlace F
local notation "V" => InfinitePlace F
variable (E : Finset (FinitePlace F))
  (η : InfinitePlace F → Measure RealPGL) [∀ j, (η j).IsHaarMeasure]
    {ι : Type}
local notation "S₀" => mixedPrimeSet E
local notation "m" => finitePGLHaar F
local notation "Ω" => traceVolume m η
local notation "C" => continuousClasses Ω
local notation "H₀" => Lp ℂ 2 Ω
variable (Y : ∀ w : FinitePlace F, HarmonicKirillovData w)
    (x : ∀ w, ι → (harmonicKirillovPlace w (Y w)).D.Ω) (H : ℕ → InfinitePlace F → ℕ)
    (D₀ : ∀ w, MixedFamily w (harmonicKirillovPlace w (Y w)))
    (Q : ι → Submodule ℂ (Lp ℂ 2 (traceVolume (finitePGLHaar F) η)))
local notation "M₀" => (fun w => harmonicKirillovPlace w (Y w))
local notation "α" => (fun (_ : ℕ) i w => harmonicClassAlpha w (M₀ w) (D₀ w) (x w i))
local notation "n₀" => (fun k j => 2*H k j-1)
local notation "adm" => (fun k i => ∃ y ∈ Q i, y ∈ harmonicArchSpace η (n₀ k) ∧ y ≠ 0)
local notation "R" => traceRight m η

set_option quotPrecheck false
local notation "X₀" => (fun i w => (M₀ w).D.X (x w i))
local notation "d₀" => (fun i w => (M₀ w).D.ρ (x w i))
local notation "u₀" => (fun i w => harmonicGoodUnit w (Y w) (D₀ w) (x w i))

section
variable (K : ℝ) (n : InfinitePlace F → ℕ) (i : ι)
    (arch : ∀ j, RealVector (η j) (n j))
local notation "J" => Places (mixedPrimeSet E) K
local notation "W" => packetPlaces E (mixedPrimeSet E) K

theorem harmonic_injective_sites {I W₁ : Type} (e : I → W₁) (inj : Function.Injective e)
    (X : W₁ → Type) (ref : ∀ w, X w) (b : ∀ j, X (e j)) :
    ∃ y : ∀ w, X w, (∀ j, y (e j) = b j) ∧ ∀ w, (¬ ∃ j, e j = w) → y w = ref w := by
  refine ⟨fun w => if h : ∃ j, e j = w then h.choose_spec ▸ b h.choose else ref w,?_,?_⟩
  · intro j
    have h : ∃ a, e a = e j := ⟨j,rfl⟩
    dsimp only
    rw [dif_pos h]
    have transport (a : I) (ha : e a = e j) : (ha ▸ b a : X (e j)) = b j := by
      have eq := inj ha
      subst a
      rfl
    exact transport _ h.choose_spec
  intro w h
  exact dif_neg h

omit [IsTotallyReal F] [Countable F] in
theorem harmonic_packet_tuple {S : Finset P} (hs : Disjoint W S)
    (X : P → Type) (ref : ∀ w, X w) (u : ∀ w : ↥E, X w.val)
    (b : ∀ j : J, X (goodPlace j)) (r : ∀ w : ↥S, X w.val) :
    ∃ z : ∀ w, X w, (∀ w : ↥E, z w.val = u w) ∧
      (∀ j : J, z (goodPlace j) = b j) ∧ (∀ w : ↥S, z w.val = r w) ∧
      ∀ w ∉ W ∪ S, z w = ref w := by
  have outside (j : J) : goodPlace j ∉ E := fun hw =>
    disjoint_left.mp (good_disjoint E (fun t => (mixed_prime_mem E t).mpr) K) hw
      (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
  obtain ⟨y,val,off⟩ := harmonic_injective_sites goodPlace good_inj X ref b
  refine ⟨fun w => if h : w ∈ S then r ⟨w,h⟩ else if h : w ∈ E then u ⟨w,h⟩ else y w,?_,?_,?_,?_⟩
  · intro w
    have h : w.val ∉ S := disjoint_left.mp hs (mem_union_left _ w.property)
    simp [h,w.property]
  · intro j
    have h : goodPlace j ∉ S := disjoint_left.mp hs
      (mem_union_right E (mem_image.mpr ⟨j,mem_univ _,rfl⟩))
    simp [h,outside j,val]
  · intro w
    simp [w.property]
  intro w hw
  have h₁ : w ∉ S := fun h => hw (mem_union_right _ h)
  have h₂ : w ∉ E := fun h => hw (mem_union_left _ (mem_union_left _ h))
  have h₃ : ¬ ∃ j : J, goodPlace j = w := by
    rintro ⟨j,rfl⟩
    exact hw (mem_union_left _ (mem_union_right E (mem_image.mpr ⟨j,mem_univ _,rfl⟩)))
  simp [h₁,h₂,off w h₃]

omit [IsTotallyReal F] [Countable F] in
theorem harmonic_packet_product (S : Finset P) (hs : Disjoint W S)
    (f : P → ℂ) (outside : ∀ w ∉ W ∪ S, f w = 1) :
    (∏ᶠ w, f w) = ((∏ w : ↥E, f w.val) * ∏ j : J, f (goodPlace j)) *
      ∏ w : ↥S, f w.val := by
  have supp : Function.mulSupport f ⊆ ↑(W ∪ S) := fun w hw =>
    Classical.byContradiction fun hn => hw (outside w hn)
  have sub (T : Finset P) : ∏ w ∈ T, f w = ∏ w : ↥T, f w.val := by
    simpa only [attach_eq_univ] using (prod_attach T f).symm
  rw [finprod_eq_prod_of_mulSupport_subset _ supp,prod_union hs]
  unfold packetPlaces
  rw [prod_union (good_disjoint E (fun t => (mixed_prime_mem E t).mpr) K),
    prod_image good_inj.injOn,sub E,sub S]

theorem harmonic_packet_normalization {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (q : ℝ) (hq : 0 < q) (a : ℂ) (r : ℕ) (v y : Z)
    (hy : y = ((↑(q^((r:ℝ)/2)) : ℂ) * satakeSum a a⁻¹ r) • v) :
    (↑(q ^ (-(r:ℝ)/2)) : ℂ) • y = satakeSum a a⁻¹ r • v := by
  have nz : (↑(q ^ ((r:ℝ)/2)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hq _).ne'
  rw [hy,neg_div,Real.rpow_neg hq.le,Complex.ofReal_inv,smul_smul,inv_mul_cancel_left₀ nz]

omit [IsTotallyReal F] [Countable F] in
theorem harmonic_restricted_spherical (w : P) (hs : ((D₀ w).label (x w i)).1 = 0) :
    let q := (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
    let a := (harmonicClassAlpha w (M₀ w) (D₀ w) (x w i):ℂ)
    sphericalHaar w (projAt w '' {g | levelRep w 0 g}) = 1 ∧
    ‖u₀ i w‖ = 1 ∧ (∀ g ∈ unitAt w, d₀ i w g (u₀ i w) = u₀ i w) ∧
    ∀ r : ℕ, (↑(q ^ (-(r:ℝ)/2)) : ℂ) •
      (∫ y in sphericalSet w r, d₀ i w (pglAtHomeo w y) (u₀ i w) ∂sphericalHaar w) =
      satakeSum a a⁻¹ r • u₀ i w := by
  intro q a
  have h := harmonic_good_unit w (Y w) (D₀ w) (x w i) hs
  refine ⟨sphericalHaar_mass w,h.1,h.2.2,?_⟩
  intro r
  have pos : 0 < q := Nat.cast_pos.mpr (zero_lt_one.trans
    (NumberField.RingOfIntegers.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal))
  exact harmonic_packet_normalization q pos a r (u₀ i w) _
    ((harmonic_good_action w (Y w) (D₀ w) (x w i) hs).2 r)

theorem harmonic_split_embedding
    (z : ∀ S : Finset P, Disjoint W S → (∀ w : ↥E, X₀ i w.val) →
      (∀ j : J, X₀ i (goodPlace j)) → (∀ w : ↥S, X₀ i w.val) → ∀ w, X₀ i w)
    (he : ∀ S hs u b r (w : ↥E), z S hs u b r w.val = u w)
    (hj : ∀ S hs u b r (j : J), z S hs u b r (goodPlace j) = b j)
    (hr : ∀ (S : Finset P) hs u b r (w : ↥S), z S hs u b r w.val = r w)
    (ho : ∀ S hs u b r, ∀ w ∉ W ∪ S, z S hs u b r w = u₀ i w)
    (hsph : ∀ w ∉ E, ((D₀ w).label (x w i)).1 = 0)
    (t : (∀ w, X₀ i w) → (∀ j, (arch j).X) → H₀)
    (mem : ∀ z c, (∀ᶠ w in cofinite, z w = u₀ i w) → t z c ∈ Q i)
    (pair : ∀ z y c e, (∀ᶠ w in cofinite, z w = u₀ i w) →
      (∀ᶠ w in cofinite, y w = u₀ i w) →
      ⟪t z c,t y e⟫_ℂ = (∏ᶠ w, ⟪z w,y w⟫_ℂ) * ∏ j, ⟪c j,e j⟫_ℂ)
    (act : ∀ z c (g : TraceGroup F), (∀ᶠ w in cofinite, z w = u₀ i w) →
      R g (t z c) = t (fun w => d₀ i w (g.1 w) (z w)) (fun j => (arch j).ρ (g.2 j) (c j))) :
    ∃ base : (∀ w : ↥E, X₀ i w.val) → (∀ j : J, X₀ i (goodPlace j)) →
      (∀ j, (arch j).X) → H₀, (∀ u b c, base u b c ∈ Q i) ∧
      harmonicSmallExtensions E η Y x D₀ K n i arch base ∧
      ∀ u c, base u (fun j => u₀ i (goodPlace j)) c =
        t (fun w => if h : w ∈ E then u ⟨w,h⟩ else u₀ i w) c := by
  have support (S : Finset P) (hs : Disjoint W S) u b r :
      ∀ᶠ w in cofinite, z S hs u b r w = u₀ i w :=
    eventually_cofinite.mpr ((W ∪ S).finite_toSet.subset fun w h =>
      Classical.byContradiction fun hw => h (ho S hs u b r w hw))
  have split (w : P) (hw : w ∈ W) : w ∈ E ∨ ∃ j : J, goodPlace j = w := by
    rcases mem_union.mp hw with h|h
    · exact Or.inl h
    obtain ⟨j,_,eq⟩ := mem_image.mp h
    exact Or.inr ⟨j,eq⟩
  let y := fun u b => z ∅ (by simp) u b (fun w => u₀ i w.val)
  have out (u b) (w : P) (hw : w ∉ W) : y u b w = u₀ i w :=
    ho _ _ _ _ _ w (by simpa using hw)
  refine ⟨fun u b c => t (y u b) c,fun u b c => mem _ _ (support _ _ _ _ _),?_,?_⟩
  · intro S _ hs
    refine ⟨fun u b c r => t (z S hs u b r) c,?_,?_,?_⟩
    · intro u b c
      apply congrArg (fun v => t v c)
      funext w
      by_cases hw : w ∈ W
      · rcases split w hw with hw|⟨j,rfl⟩
        · exact (he _ _ _ _ _ ⟨w,hw⟩).trans (he _ _ _ _ _ ⟨w,hw⟩).symm
        exact (hj _ _ _ _ _ j).trans (hj _ _ _ _ _ j).symm
      rw [out u b w hw]
      by_cases h : w ∈ S
      · exact (hr S hs u b (fun v => u₀ i v.val) ⟨w,h⟩).symm
      exact (ho _ _ _ _ _ w (by simp [hw,h])).symm
    · intro u b c r v d e s
      rw [pair _ _ _ _ (support S hs u b r) (support S hs v d s)]
      let f := fun w => ⟪z S hs u b r w,z S hs v d s w⟫_ℂ
      have outPair (w) (hn : w ∉ W ∪ S) : f w = 1 := by
        have h : w ∉ E := fun h => hn (mem_union_left _ (mem_union_left _ h))
        dsimp only [f]
        rw [ho S hs u b r w hn,ho S hs v d s w hn,inner_self_eq_norm_sq_to_K,
          (harmonic_good_unit w (Y w) (D₀ w) (x w i) (hsph w h)).1]
        simp
      rw [harmonic_packet_product E K S hs f outPair]
      simp only [f,he,hj,hr]
      exact mul_right_comm _ _ _
    intro u b c r g
    rw [act _ _ _ (support S hs u b r)]
    congr 1
    funext w
    by_cases h : w ∈ W ∪ S
    · rw [truncate_inside _ _ _ h]
      rcases mem_union.mp h with hw|hw
      · rcases split w hw with hw|⟨j,rfl⟩
        · rw [he S hs u b r ⟨w,hw⟩,he S hs _ _ _ ⟨w,hw⟩]
        rw [hj,hj]
      rw [hr S hs u b r ⟨w,hw⟩,hr S hs _ _ _ ⟨w,hw⟩]
    rw [truncate_outside _ _ _ h,ho _ _ _ _ _ w h,ho _ _ _ _ _ w h]
    apply ((M₀ w).D.ρ (x w i) 1).injective
    rw [← (M₀ w).D.rep,one_mul]
  intro u c
  apply congrArg (fun v => t v c)
  funext w
  by_cases hw : w ∈ E
  · rw [dif_pos hw]
    exact he _ _ _ _ _ ⟨w,hw⟩
  rw [dif_neg hw]
  by_cases h : w ∈ W
  · obtain ⟨j,rfl⟩ := (split w h).resolve_left hw
    exact hj _ _ _ _ _ j
  exact out _ _ w h

theorem harmonic_restricted_tensor
    (hsph : ∀ w ∉ E, ((D₀ w).label (x w i)).1 = 0)
    (t : (∀ w, X₀ i w) → (∀ j, (arch j).X) → H₀)
    (mem : ∀ z c, (∀ᶠ w in cofinite, z w = u₀ i w) → t z c ∈ Q i)
    (pair : ∀ z y c e, (∀ᶠ w in cofinite, z w = u₀ i w) →
      (∀ᶠ w in cofinite, y w = u₀ i w) →
      ⟪t z c,t y e⟫_ℂ = (∏ᶠ w, ⟪z w,y w⟫_ℂ) * ∏ j, ⟪c j,e j⟫_ℂ)
    (act : ∀ z c (g : TraceGroup F), (∀ᶠ w in cofinite, z w = u₀ i w) →
      R g (t z c) = t (fun w => d₀ i w (g.1 w) (z w)) (fun j => (arch j).ρ (g.2 j) (c j))) :
    ∃ base : (∀ w : ↥E, X₀ i w.val) → (∀ j : J, X₀ i (goodPlace j)) →
      (∀ j, (arch j).X) → H₀, (∀ u b c, base u b c ∈ Q i) ∧
      harmonicSmallExtensions E η Y x D₀ K n i arch base ∧
      ∀ u c, base u (fun j => u₀ i (goodPlace j)) c =
        t (fun w => if h : w ∈ E then u ⟨w,h⟩ else u₀ i w) c := by
  choose z he hj hr ho using fun (S : Finset P) (hs : Disjoint W S) u b r =>
    harmonic_packet_tuple E K hs (X₀ i) (u₀ i) u b r
  exact harmonic_split_embedding E η Y x D₀ Q K n i arch z he hj hr ho hsph t mem pair act

end
end QuadraticTwists.Hilbert.Hecke
