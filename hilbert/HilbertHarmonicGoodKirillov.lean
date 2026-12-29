import HilbertHarmonicUniformShell
import HilbertHarmonicKirillovPowers

/-! §24 lines 5487–5493. Spherical factors on the actual Kirillov space. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open NumberField.RingOfIntegers.HeightOneSpectrum
open scoped Classical
attribute [local instance] localMeas localBorel localProper hHaar
  projMeas projBorel localPGLMeas localPGLBorel placePGLCompact placePGLCountable
  localPGLHausdorff localPGLHaar_isHaar
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
section Local
variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
variable (T : HarmonicKirillovData w)
local notation "L" => harmonicKirillovPlace w T
variable (A : MixedFamily w (harmonicKirillovPlace w T))
variable (π : (harmonicKirillovPlace w T).D.Ω)
local notation "α" => (harmonicClassAlpha w L A π : ℂ)
set_option quotPrecheck false
local notation "v₀" => oldVector (A.family.table π).table 0

def harmonicGoodUnit : (L).D.X π := ((‖v₀‖:ℂ)⁻¹) • v₀

theorem harmonic_good_unit (hs : (A.label π).1 = 0) :
    ‖harmonicGoodUnit w T A π‖ = 1 ∧
    harmonicGoodUnit w T A π ∈ invariantSpace (L).D (A.family.levels 0) π ∧
    ∀ k ∈ unitAt w, (L).D.ρ π k (harmonicGoodUnit w T A π) = harmonicGoodUnit w T A π := by
  obtain ⟨ne,hv,_⟩ := harmonic_new_line w L A π 0 hs
  have fix : harmonicGoodUnit w T A π ∈ invariantSpace (L).D (A.family.levels 0) π :=
    Submodule.smul_mem _ _ hv
  refine ⟨?_,fix,fun k hk => fix k ?_⟩
  · rw [harmonicGoodUnit,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀ (norm_ne_zero_iff.mpr ne)]
  change k ∈ (A.family.levels 0 : Set (L).D.G)
  rwa [harmonic_kirillov_level]

theorem harmonic_good_action (hs : (A.label π).1 = 0) :
    α + α⁻¹ = ((2*(α).re:ℝ):ℂ) ∧
    ∀ r : ℕ, (∫ y in sphericalSet w r,
      (L).D.ρ π (pglAtHomeo w y) (harmonicGoodUnit w T A π) ∂sphericalHaar w) =
      ((↑(q^((r:ℝ)/2)) : ℂ) * satakeSum α α⁻¹ r) • harmonicGoodUnit w T A π := by
  obtain ⟨hn,_,_,he⟩ := harmonic_class_coordinate w L A π (harmonic_class_roots w L A π) hs
  refine ⟨ww_unitary_trace _ hn,fun r => ?_⟩
  rw [satake_polynomial _ _ (mul_inv_cancel₀ (Units.ne_zero _)) _ he]
  exact harmonic_kirillov_integral w T A π _ (harmonic_good_unit w T A π hs).2.1 r

def harmonicGoodVector (hs : (A.label π).1 = 0) (r : ℕ) : GoodVector w (2*(α).re) r where
  X := (L).D.X π
  ρ := fun g => { toLinearEquiv := ((L).D.ρ π g).toLinearEquiv, norm_map' := (L).D.norm π g }
  rep := (L).D.rep π
  cont := (L).D.cont π
  v := harmonicGoodUnit w T A π
  unit := (harmonic_good_unit w T A π hs).1
  fixed := (harmonic_good_unit w T A π hs).2.2
  kl := fun _ => ⟨α,α⁻¹,mul_inv_cancel₀ (Units.ne_zero _),
    (harmonic_good_action w T A π hs).1,(harmonic_good_action w T A π hs).2 r⟩

theorem harmonic_good_powers (hs : (A.label π).1 = 0) :
    let B := harmonicGoodVector w T A π hs 0
    B.AllPowers ∧ ∃ U : B.X →ₗᵢ[ℂ] (L).D.X π, U B.v = harmonicGoodUnit w T A π ∧
      ∀ g z, U (B.ρ g z) = (L).D.ρ π g (U z) := by
  intro B
  exact ⟨⟨α,α⁻¹,mul_inv_cancel₀ (Units.ne_zero _),(harmonic_good_action w T A π hs).1,
    fun r _ => (harmonic_good_action w T A π hs).2 r⟩,LinearIsometry.id,rfl,fun _ _ => rfl⟩

end Local

open Finset
open scoped Classical ComplexConjugate nonZeroDivisors InnerProductSpace
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable finitePGLHaar_isHaar diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos
set_option maxHeartbeats 4000000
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

theorem harmonic_good_tail (z : H₀)
    (localFix : ∀ w ∉ E, ∀ a ∈ unitAt w, R (ttFiniteInsert w a,1) z = z)
    (g : FinitePGL F) (hg : g ∈ omittedUnits E) : R (g,1) z = z := by
  have he (w : P) (hw : w ∈ E) : g w = 1 :=
    congrFun (show finiteProjection E g = 1 from hg.2) ⟨w,hw⟩
  have one (w : P) : R (ttFiniteInsert w (g w),1) z = z := by
    by_cases hw : w ∈ E
    · rw [he w hw]
      have e : ttFiniteInsert w 1 = 1 := by
        apply Subtype.ext; funext k
        by_cases hk : k = w
        · subst k; exact tt_finsert_same w 1
        exact tt_finsert_other _ _ hk 1
      rw [e]; exact traceRight_one _ _ _
    exact localFix w hw _ (hg.1 w hw)
  let B := (omittedUnits E : Set (FinitePGL F)) ∩ {b | R (b,1) z = z}
  have cl : IsCompact B := (omitted_compact E).inter_right
    (isClosed_eq (((traceRight_continuous m η z)).comp (continuous_id.prodMk continuous_const)) continuous_const)
  let e : FinitePGL F → ∀ j : P, LocalPGL (fieldAt j) := fun b j => b j
  have ce : Continuous e := continuous_pi fun j => restricted_eval unitAt j
  have mem (s : Finset P) : finiteTruncate s g ∈ B := by
    constructor
    · constructor
      · intro j hj
        by_cases a : j ∈ s
        · rw [truncate_inside _ _ _ a]; exact hg.1 j hj
        rw [truncate_outside _ _ _ a]; exact (integralPGL (fieldAt j)).one_mem
      change finiteProjection E (finiteTruncate s g) = 1
      funext j
      change finiteTruncate _ g j.val = 1
      by_cases a : j.val ∈ s
      · rw [truncate_inside _ _ _ a,he _ j.property]
      exact truncate_outside _ _ _ a
    change R (finiteTruncate s g,1) z = z
    induction s using Finset.induction_on with
    | empty =>
      have e₀ : finiteTruncate ∅ g = 1 := Subtype.ext (funext fun j =>
        truncate_outside _ _ _ (by simp))
      rw [e₀]; exact traceRight_one _ _ _
    | @insert j s hj ih =>
      have e₀ : finiteTruncate (insert j s) g = ttFiniteInsert j (g j) * finiteTruncate s g := by
        apply Subtype.ext
        funext b
        change finiteTruncate _ g b = ttFiniteInsert j (g j) b * finiteTruncate s g b
        by_cases hb : b = j
        · subst b
          rw [truncate_inside _ _ _ (mem_insert_self _ _),tt_finsert_same,truncate_outside _ _ _ hj,mul_one]
        rw [tt_finsert_other _ _ hb,one_mul]
        by_cases hh : b ∈ s
        · rw [truncate_inside _ _ _ (mem_insert_of_mem hh),truncate_inside _ _ _ hh]
        rw [truncate_outside _ _ _ (by simp [hb,hh]),truncate_outside _ _ _ hh]
      rw [e₀,show ((ttFiniteInsert j (g j) * finiteTruncate s g,1) : TraceGroup F) =
        (ttFiniteInsert j (g j),1) * (finiteTruncate s g,1) from Prod.ext rfl (one_mul _).symm,
        traceRight_mul,ih,one]
  have ht : Tendsto (fun s : Finset P => e (finiteTruncate s g)) atTop (𝓝 (e g)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({j} : Finset P)] with s hs
    exact (truncate_inside s g j (hs (mem_singleton_self _))).symm
  obtain ⟨b,hb,eq⟩ := (cl.image ce).isClosed.mem_of_tendsto ht
    (Eventually.of_forall fun s => ⟨_,mem s,rfl⟩)
  have eb : b = g := Subtype.ext eq
  exact eb ▸ hb.2

set_option quotPrecheck false
local notation "X₀" => (fun i w => (M₀ w).D.X (x w i))
local notation "d₀" => (fun i w => (M₀ w).D.ρ (x w i))
local notation "u₀" => (fun i w => harmonicGoodUnit w (Y w) (D₀ w) (x w i))

/-- One block at a time, with no chosen good representation or Satake data.
The omitted factors are varied at just one more place. -/
def harmonicKirillovTensor (k : ℕ) (i : ι) : Prop :=
  let K := ∏ j, 2 * (H k j:ℝ)
  let J := Places (mixedPrimeSet E) K
  let W := packetPlaces E (mixedPrimeSet E) K
  ∃ (arch : ∀ j, RealVector (η j) (n₀ k j))
    (t : (∀ w : ↥E, X₀ i w.val) → (∀ j : J, X₀ i (goodPlace j)) →
      (∀ j, (arch j).X) → H₀),
    (∀ u b c, t u b c ∈ Q i) ∧
    (∀ u b c v d e, ⟪t u b c,t v d e⟫_ℂ =
      ((∏ w, ⟪u w,v w⟫_ℂ) * ∏ j, ⟪b j,d j⟫_ℂ) * ∏ j, ⟪c j,e j⟫_ℂ) ∧
    (∀ u b c (g : TraceGroup F), R (finiteTruncate W g.1,g.2) (t u b c) =
      t (fun w => d₀ i w.val (g.1 w.val) (u w))
        (fun j => d₀ i (goodPlace j) (g.1 (goodPlace j)) (b j))
        (fun j => (arch j).ρ (g.2 j) (c j))) ∧
    (∀ u b c, ∀ w ∉ W, ∃ f : X₀ i w →L[ℂ] H₀, f (u₀ i w) = t u b c ∧
      ∀ g y, f (d₀ i w g y) = R (ttFiniteInsert w g,1) (f y)) ∧
    ∀ j : V, let D := arch j
        ∃ (Z : Type) (_ : AddCommGroup Z) (_ : Module ℂ Z) (_ : UniformSpace Z)
          (_ : IsUniformAddGroup Z) (_ : ContinuousSMul ℂ Z) (_ : BaireSpace Z)
          (_ : FirstCountableTopology Z) (σ : RealPGL →* Module.End ℂ Z) (e : Z) (T₀ : Z →ₗ[ℂ] D.X),
          Continuous T₀ ∧ T₀ e = D.v ∧ (∀ g z, T₀ (σ g z) = D.ρ g (T₀ z)) ∧
          (∀ z, ∃ f : RealPGL → ℂ, Continuous f ∧ Integrable f (η j) ∧
            T₀ z = ∫ g, f g • D.ρ g D.v ∂η j) ∧
          (∀ z, t (fun w => (M₀ w.val).h (x w.val i))
            (fun k => u₀ i (goodPlace k)) (Function.update (fun k => (arch k).v) j (T₀ z)) ∈ C) ∧
          ∀ d f : Z →L[ℂ] ℂ,
            (∀ b : ℝ, ∀ z, d (σ (realClass (axisUnit b)) z) = charOne b * d z) →
            (∀ b : ℝ, ∀ z, f (σ (realClass (axisUnit b)) z) = charOne b * f z) →
            ∀ z w, d z * f w = d w * f z

theorem harmonic_kirillov_realization
    (B : ∀ w ∈ E, SpectralTest (M₀ w).D (M₀ w).h)
    (k : ℕ)
    (orth : ∀ i j, i ≠ j → ∀ z ∈ Q i, ∀ y ∈ Q j, ⟪z,y⟫_ℂ = 0)
    (tensor : ∀ i, adm k i → (∀ w ∉ E, ((D₀ w).label (x w i)).1 = 0) →
      harmonicKirillovTensor E η Y x H D₀ Q k i) :
    harmonicFiniteRealization E η Y x H D₀ Q B k := by
  unfold harmonicFiniteRealization
  intro T component K n sat p hp
  have ht (i : p) := tensor i.val (hp i.val i.property).1 (hp i.val i.property).2
  unfold harmonicKirillovTensor at ht
  dsimp only at ht
  choose arch t mem pair act tail smooth using ht
  have away (i : p) (j : Places (mixedPrimeSet E) K) :
      ((D₀ (goodPlace j)).label (x (goodPlace j) i.val)).1 = 0 := by
    apply (hp i.val i.property).2
    have bad : ∀ w ∈ E, w.maximalIdeal.asIdeal ∈ mixedPrimeSet E := fun w hw => ⟨w,hw,rfl⟩
    exact fun h => disjoint_left.mp (good_disjoint E bad K) h (mem_image.mpr ⟨j,mem_univ _,rfl⟩)
  let good := fun (i : p) (j : Places (mixedPrimeSet E) K) =>
    harmonicGoodVector (goodPlace j) (Y _) (D₀ _) (x _ i.val) (away i j) 0
  have he (w : ↥E) (g : LocalPGL (fieldAt w.val)) :
      originalEquiv w.val (T w.val w.property) g = g :=
    harmonic_kirillov_original w.val (Y w.val) g
  let M : PacketModel E mixedTraceChar T component p (fun _ => 0) sat η n H₀ := {
    ρ := R
    rep := traceRight_mul m η
    cont := traceRight_continuous m η
    good := good
    arch := arch
    pure := t
    pair := pair
    orth := fun i j h u b c v d e => orth i.val j.val (fun h' => h (Subtype.ext h'))
      _ (mem i u b c) _ (mem j v d e)
    action := by
      intro i u b c g
      simp_rw [he]
      exact act i u b c g
    omitted := by
      intro i u b c
      apply harmonic_good_tail
      intro w hw a ha
      have hw' : w ∉ E := fun h => hw (mem_union_left _ h)
      have hs := (hp i.val i.property).2 w hw'
      obtain ⟨f,ref,inter⟩ := tail i u b c w hw
      rw [← ref,← inter,(harmonic_good_unit w (Y w) (D₀ w) (x w i.val) hs).2.2 a ha] }
  exact ⟨M,rfl,fun i u => mem i u _ _,fun i j => ⟨LinearIsometry.id,fun _ _ => rfl⟩,smooth⟩

end QuadraticTwists.Hilbert.Hecke
