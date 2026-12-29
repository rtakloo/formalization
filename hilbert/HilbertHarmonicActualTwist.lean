import HilbertHarmonicTensorLevel
import HilbertHarmonicIwahoriGauss
import HilbertHarmonicUnramifiedLine
import HilbertHarmonicFellTwist

/-! §22, lines 5100–5112. The same global determinant multiplier
selects all local members and their newvector signs. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open Topology NumberField MeasureTheory Filter Finset
open scoped Classical
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
local notation "P" => FinitePlace ℚ
local notation "G" => TraceGroup ℚ
local notation "q" => leftProjection (MonoidHom.range (diagonalPGL ℚ))
local notation "W" => harmonicRatPlace
variable {D : ℤ} (hD : rationalFundamental D)

theorem harmonic_actual_local (w : P)
    (L : TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 ℚ)) w))
    (a : L.D.Ω) (exh : harmonicExhaustiveTemperedDual w L)
    (fell : harmonicFell L.D a) (irr : harmonicHilbertIrred L.D a)
    (Ξ : G →* ℂ) (hc : Continuous Ξ) (sq : ∀ g, Ξ g ^ 2 = 1) :
    ∃ (b : L.D.Ω) (V : L.D.X a ≃ₗᵢ[ℂ] L.D.X b), ∀ m z,
      L.D.ρ b (L.H.e (projAt w m)) (V z) =
        Ξ (harmonicInsert w m) • V (L.D.ρ a (L.H.e (projAt w m)) z) := by
  let ins : LocalPGL (fieldAt w) →* G := {
    toFun := fun g => (ttFiniteInsert w g,1)
    map_one' := by
      refine Prod.ext ?_ rfl
      apply Subtype.ext
      funext k
      by_cases hk : k = w
      · subst k; exact tt_finsert_same w 1
      exact tt_finsert_other _ _ hk 1
    map_mul' := by
      intro x y
      refine Prod.ext ?_ (one_mul _).symm
      apply Subtype.ext
      funext k
      change ttFiniteInsert w (x*y) k = ttFiniteInsert w x k * ttFiniteInsert w y k
      by_cases hk : k = w
      · subst k; simp only [tt_finsert_same]
      rw [tt_finsert_other _ _ hk,tt_finsert_other _ _ hk,tt_finsert_other _ _ hk,one_mul] }
  let φ := Ξ.comp (ins.comp (originalEquiv w L).symm.toMulEquiv.toMonoidHom)
  have cont : Continuous φ := hc.comp (((tt_good_insert_continuous w).prodMk
    continuous_const).comp (originalEquiv w L).symm.continuous)
  obtain ⟨b,V,h⟩ := harmonic_twist_occurs w L φ cont (fun g => sq _) exh a fell
    (fun S cl st hn => irr S hn cl st)
  refine ⟨b,V,fun m z => ?_⟩
  have he : (originalEquiv w L).symm (L.H.e (projAt w m)) = pglAtHomeo w (projAt w m) := by
    apply (originalEquiv w L).injective
    rw [ContinuousMulEquiv.apply_symm_apply]
    change _ = L.H.e ((pglAtHomeo w).symm (pglAtHomeo w _))
    rw [Homeomorph.symm_apply_apply]
  rw [h]
  change Ξ (ins ((originalEquiv w L).symm _)) • _ = _
  rw [he]
  rfl

theorem harmonic_actual_omitted [NeZero D.natAbs] (E : Finset P)
    (sub : D.natAbs.primeFactors.image W ⊆ E)
    (Ξ : G →* ℂ) (hc : Continuous Ξ)
    (ins : ∀ (w : P) (hd : ¬ (harmonicRatNorm w:ℤ) ∣ D) (b : InvertibleAt w),
      Ξ (harmonicInsert w b) = harmonicRatUnram w (harmonic_rat_unit D hD w hd).unit b.val.det)
    (g : FinitePGL ℚ) (hg : g ∈ omittedUnits E) : Ξ (g,1) = 1 := by
  have he (w : P) (hw : w ∈ E) : g w = 1 :=
    congrFun (show finiteProjection E g = 1 from hg.2) ⟨w,hw⟩
  have one (w : P) : Ξ (ttFiniteInsert w (g w),1) = 1 := by
    by_cases hw : w ∈ E
    · rw [he w hw]
      have e : ttFiniteInsert w 1 = 1 := by
        apply Subtype.ext; funext k
        by_cases hk : k = w
        · subst k; exact tt_finsert_same w 1
        exact tt_finsert_other _ _ hk 1
      rw [e]; exact map_one Ξ
    have hd : ¬ (harmonicRatNorm w:ℤ) ∣ D := by
      intro h
      exact hw (sub (mem_image.mpr ⟨_,Nat.mem_primeFactors.mpr ⟨harmonic_rat_prime w,
        by simpa using Int.natAbs_dvd_natAbs.mpr h,NeZero.ne _⟩,harmonic_rat_inverse w⟩))
    have hu : g w ∈ unitAt w := hg.1 w hw
    rw [← kOneImage_zero,kOneImage_eq] at hu
    obtain ⟨m,hm,eq⟩ := hu
    rw [← eq]
    exact (ins w hd m).trans ((harmonic_rat_unram w _).2.1 _ hm.1)
  let B := (omittedUnits E : Set (FinitePGL ℚ)) ∩ {b | Ξ (b,1) = 1}
  have cl : IsCompact B := (omitted_compact E).inter_right
    (isClosed_eq (hc.comp (continuous_id.prodMk continuous_const)) continuous_const)
  let e : FinitePGL ℚ → ∀ j : P, LocalPGL (fieldAt j) := fun b j => b j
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
    change Ξ (finiteTruncate s g,1) = 1
    induction s using Finset.induction_on with
    | empty =>
      have e₀ : finiteTruncate ∅ g = 1 := Subtype.ext (funext fun j =>
        truncate_outside _ _ _ (by simp))
      rw [e₀]; exact map_one Ξ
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
      rw [e₀,show ((ttFiniteInsert j (g j) * finiteTruncate s g,1) : G) =
        (ttFiniteInsert j (g j),1) * (finiteTruncate s g,1) from Prod.ext rfl (one_mul _).symm,
        map_mul,ih,one,mul_one]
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

variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) ν)
local notation "R" => traceRight (finitePGLHaar ℚ) ν
variable (M : ∀ v : FinitePlace ℚ, TracePlace v (mixedTraceChar v)
    (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (J : ∀ v, MixedFamily v (M v)) (a : ∀ v, (M v).D.Ω)

theorem harmonic_actual_twist [NeZero D.natAbs] (j : InfinitePlace ℚ)
    (exh : ∀ w, harmonicExhaustiveTemperedDual w (M w))
    (fell : ∀ w, harmonicFell (M w).D (a w))
    (irr : ∀ w i, harmonicHilbertIrred (M w).D i)
    (ha : ∀ p ∈ D.natAbs.primeFactors, ((J (W p)).label (a (W p))).1 ≤ 1) :
    ∃ (Ξ : G →* ℂ) (f : TraceQuotient ℚ → ℂ) (U : H ≃ₗᵢ[ℂ] H)
      (σ : ∀ w, (M w).D.Ω)
      (V : ∀ w, (M w).D.X (a w) ≃ₗᵢ[ℂ] (M w).D.X (σ w)),
      Continuous Ξ ∧ (∀ g, Ξ g ^ 2 = 1) ∧
      (∀ y : (AdeleRing (𝓞 ℚ) ℚ)ˣ, Ξ (mellinRepresentative y) =
        (harmonicIdeleClass hD j (y : mellinClass ℚ)).val) ∧
      Continuous f ∧ (∀ g : G, f (q g) = Ξ g) ∧
      (∀ z, ∀ᵐ y ∂(traceVolume (finitePGLHaar ℚ) ν), U z y = f y * z y) ∧
      Function.Involutive U ∧ (∀ g z, R g (U z) = Ξ g • U (R g z)) ∧
      (∀ E : Finset P, D.natAbs.primeFactors.image W ⊆ E → ∀ g ∈ omittedUnits E, Ξ (g,1) = 1) ∧
      (∀ w (m : InvertibleAt w) y,
        (M w).D.ρ (σ w) ((M w).H.e (projAt w m)) (V w y) =
          Ξ (harmonicInsert w m) • V w ((M w).D.ρ (a w) ((M w).H.e (projAt w m)) y)) ∧
      (∀ (w : P) (hd : ¬ (harmonicRatNorm w:ℤ) ∣ D),
        (∀ m : InvertibleAt w, Ξ (harmonicInsert w m) =
          harmonicRatUnram w (harmonic_rat_unit D hD w hd).unit m.val.det) ∧
        ((J w).label (σ w)).1 = ((J w).label (a w)).1 ∧
        (labelSign ((J w).label (σ w)).2:ℂ) =
          (rationalKronecker D (harmonicRatNorm w):ℂ) ^ ((J w).label (a w)).1 *
            (labelSign ((J w).label (a w)).2:ℂ)) ∧
      ∀ p (hp : p ∈ D.natAbs.primeFactors),
        letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
        letI : NeZero (rationalModulus D p) :=
          ⟨by rw [rational_modulus_pow]; exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero⟩
        let w := W p
        let T := harmonicRamifiedAction (M w) (σ w) hD hp
        let z := V w (harmonicAxisNew M J a w)
        (∀ m : InvertibleAt w, Ξ (harmonicInsert w m) =
          harmonicPadicChar hD hp (((harmonic_completion (p:=p)).choose).mapMatrix m.val).det) ∧
        ((J w).label (σ w)).1 = 2 * rationalExponent D p ∧
        harmonicAxisW M J σ w = harmonicPadicChar hD hp (-1) • harmonicAxisNew M J σ w ∧
        harmonicIwahoriFixed (p:=p) T z ∧
        ∃ ℓ : (M w).D.X (σ w) →ₗ[ℂ] ℂ, ∀ x : ℤ_[p],
          ℓ (T (harmonicShear D p x) z) = ZMod.stdAddChar (rationalReduction D p x) := by
  obtain ⟨Ξ,ψ,hΞ,sq,diag,tor,_,det,un,ram,_⟩ := harmonic_rational_components hD j
  obtain ⟨f,U,hf,hl,hU,hm,tr,_⟩ := harmonic_automorphic_twist (diagonalPGL ℚ).range
    ((finitePGLHaar ℚ).prod (Measure.pi ν)) Ξ hΞ sq diag
  choose σ V hv using fun w => harmonic_actual_local w (M w) (a w)
    (exh w) (fell w) (irr w _) Ξ hΞ sq
  have ins (w : P) (hd : ¬ (harmonicRatNorm w:ℤ) ∣ D) (b : InvertibleAt w) :
      Ξ (harmonicInsert w b) = harmonicRatUnram w (harmonic_rat_unit D hD w hd).unit b.val.det := by
    rw [det,un w hd]
  refine ⟨Ξ,f,U,σ,V,hΞ,sq,tor,hf,hl,hm,hU,tr,
    fun E sub => harmonic_actual_omitted hD E sub Ξ hΞ ins,hv,?_,?_⟩
  · intro w hd
    obtain ⟨hc,hs,_⟩ := harmonic_unramified_kronecker D hD w hd (M w) (J w)
      (a w) (σ w) (V w) (fun m y => by rw [hv,ins w hd])
    exact ⟨ins w hd,hc,hs⟩
  intro p hp
  letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  letI : NeZero (rationalModulus D p) :=
    ⟨by rw [rational_modulus_pow]; exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero⟩
  let w := W p
  have hram (m : InvertibleAt w) : Ξ (harmonicInsert w m) =
      harmonicPadicChar hD hp (((harmonic_completion (p:=p)).choose).mapMatrix m.val).det := by
    rw [← RingHom.map_det,det]
    exact ram ⟨p,hp⟩ _
  have tw (m : InvertibleAt w) y :
      (M w).D.ρ (σ w) ((M w).H.e (projAt w m)) (V w y) =
        harmonicPadicChar hD hp (((harmonic_completion (p:=p)).choose).mapMatrix m.val).det •
          V w ((M w).D.ρ (a w) ((M w).H.e (projAt w m)) y) := by rw [hv,hram]
  obtain ⟨hc,hs,_⟩ := harmonic_gauss_actual_scalar M J a σ hD hp (V w) tw (irr w) (ha p hp)
  exact ⟨hram,hc,hs,harmonic_gauss_actual (M w) (J w) (a w) (σ w) hD hp
    (V w) tw (irr w) (ha p hp)⟩

end QuadraticTwists.Hilbert.Hecke
