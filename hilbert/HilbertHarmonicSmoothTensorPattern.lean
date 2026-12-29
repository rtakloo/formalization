import HilbertHarmonicTensorLevel
import HilbertHarmonicIwahoriVector

/-! §30, lines 7036–7039. Realize the L² tensors on their smooth
newvectors and single-slot translates. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Finset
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

variable (ν : InfinitePlace ℚ → Measure RealPGL) [∀ j, (ν j).IsHaarMeasure]
local notation "Q" => TraceQuotient ℚ


local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) ν)
local notation "R" => traceRight (finitePGLHaar ℚ) ν
variable {τ : ∀ v : P, fieldAt v → ℂ} {d : P → ℕ}
    (M : ∀ v, TracePlace v (τ v) (d v)) (J : ∀ v, MixedFamily v (M v))
    (σ : ∀ v, (M v).D.Ω) (E : Finset P)
local notation "u₀" => (fun v : E => harmonicAxisNew M J σ v)
variable (Nlev : ℕ) (D : ℤ) (hN : Squarefree Nlev) (hD : rationalFundamental D)
local notation "S" => patternPrimes Nlev D
local notation "B₀" => D.natAbs.primeFactors
local notation "W" => harmonicRatPlace

variable (η : ℕ → ℤˣ)

variable (σ₀ : ∀ v, (M v).D.Ω)
local notation "u₁" => (fun v : E => harmonicAxisNew M J σ₀ v)
variable (V : ∀ w : E, (M w).D.X (σ₀ w) ≃ₗᵢ[ℂ] (M w).D.X (σ w))
    (Ξ : G →* ℂ)
    (det : ∀ (w : E) (m : InvertibleAt w.val) y,
      (M w).D.ρ (σ w) ((M w).H.e (projAt w.val m)) (V w y) =
        Ξ (harmonicInsert w.val m) •
          V w ((M w).D.ρ (σ₀ w) ((M w).H.e (projAt w.val m)) y))
local notation "Λ" => MonoidHom.range (diagonalPGL ℚ)
local notation "Ω" => traceVolume (finitePGLHaar ℚ) ν


include det in
theorem harmonic_smooth_new_pull (hc : Continuous Ξ) (sq : ∀ x, Ξ x ^ 2 = 1)
    (i : E) : (V i).symm (u₀ i) ∈ harmonicSmoothDomain (M i).D (σ₀ i) := by
  let e := originalEquiv i.val (M i)
  let ι := fun g : (M i).D.G => ((ttFiniteInsert i.val (e.symm g),1) : G)
  have hi : Continuous ι :=
    ((tt_good_insert_continuous i.val).comp e.symm.continuous).prodMk continuous_const
  have lc := (harmonic_sign_lc Ξ hc sq).comp_continuous hi
  have hf := (harmonic_new_line i.val (M i) (J i) (σ i) _ rfl).2.1
  have hl := harmonic_open_translate (M i).D (σ i) _ ((J i).family.opn _) hf 1
  rw [hf 1 ((J i).family.levels _).one_mem] at hl
  have law (g : (M i).D.G) (x : (M i).D.X (σ₀ i)) :
      (M i).D.ρ (σ i) g (V i x) = Ξ (ι g) • V i ((M i).D.ρ (σ₀ i) g x) := by
    obtain ⟨h,rfl⟩ := e.surjective g
    unfold ι
    rw [e.symm_apply_apply]
    obtain ⟨z,rfl⟩ := (pglAtHomeo i.val).surjective h
    obtain ⟨m,rfl⟩ := Quotient.exists_rep z
    have he (z : ProjectiveAt i.val) : e (pglAtHomeo i.val z) = (M i).H.e z := by
      change (M i).H.e ((pglAtHomeo i.val).symm (pglAtHomeo i.val _)) = _
      rw [Homeomorph.symm_apply_apply]
    rw [he]
    exact det i m x
  change IsLocallyConstant (fun g => (M i).D.ρ (σ₀ i) g ((V i).symm (u₀ i)))
  have eq : (fun g => (M i).D.ρ (σ₀ i) g ((V i).symm (u₀ i))) =
      fun g => Ξ (ι g) • (V i).symm ((M i).D.ρ (σ i) g (u₀ i)) := by
    funext g
    apply (V i).injective
    rw [map_smul,LinearIsometryEquiv.apply_symm_apply]
    have h := law g ((V i).symm (u₀ i))
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    rw [h,smul_smul,← pow_two,sq,one_smul]
  rw [eq]
  exact lc.comp₂ hl (fun a b => a • (V i).symm b)

/-- Extend the global realization algebraically. Only smooth inputs
are identified with representatives of the corresponding L² classes. -/
theorem harmonic_lp_new_tensor (k : InfinitePlace ℚ → ℕ)
    (B : MultilinearMap ℂ (fun i : E => (M i).D.X (σ i)) H)
    (sm : B u₀ ∈ harmonicFiniteSmooth ν k)
    (tail : ∀ y ∈ omittedUnits E, R (y,1) (B u₀) = B u₀)
    (act : ∀ (i : E) (m : InvertibleAt i.val),
      R (harmonicInsert i.val m) (B u₀) =
        B (Function.update (β := fun j : E => (M j).D.X (σ j)) u₀ i
          ((M i).D.ρ (σ i) ((M i).H.e (projAt i.val m)) (u₀ i)))) :
    ∃ Φ : Q → MultilinearMap ℂ (fun i : E => (M i).D.X (σ i)) ℂ,
      (∀ y, Φ y u₀ = harmonicRealization ν k ⟨B u₀,sm⟩ y) ∧
      (∀ g : G, ∀ y ∈ omittedUnits E, Φ (q (g*(y,1))) u₀ = Φ (q g) u₀) ∧
      ∀ (g : G) (i : E) (m : InvertibleAt i.val),
        Φ (q (g * harmonicInsert i.val m)) u₀ =
        Φ (q g) (Function.update (β := fun j : E => (M j).D.X (σ j)) u₀ i
          ((M i).D.ρ (σ i) ((M i).H.e (projAt i.val m)) (u₀ i))) := by
  obtain ⟨F,hF⟩ := (harmonicRealization ν k).exists_extend
  let ev := fun y : Q => (⟨⟨fun z : H => F z y,fun x z => by simp⟩,
    fun c z => by simp⟩ : H →ₗ[ℂ] ℂ)
  have eq (z : harmonicFiniteSmooth ν k) : F z.val = harmonicRealization ν k z :=
    DFunLike.congr_fun hF z
  let z : harmonicFiniteSmooth ν k := ⟨B u₀,sm⟩
  have tr (g : G) (a : FinitePGL ℚ) :
      F (B u₀) (q (g*(a,1))) = F (R (a,1) (B u₀)) (q g) := by
    have h := harmonic_realization_translate ν k a z (q g)
    rw [← eq,← eq,quotientRight_project] at h
    exact h.symm
  refine ⟨fun y => (ev y).compMultilinearMap B,fun y => congrArg (fun c : C(Q,ℂ) => c y) (eq z),?_,?_⟩
  · intro g y hy
    exact (tr g y).trans (by rw [tail y hy]; rfl)
  intro g i m
  exact (tr g (harmonicInsert i.val m).1).trans (by
    change F (R (harmonicInsert i.val m) (B u₀)) (q g) = _
    rw [act]
    rfl)

include hN det in
theorem harmonic_smooth_tensor_pattern [NeZero D.natAbs]
    (model : ∀ p (hp : p ∈ D.natAbs.primeFactors),
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      letI : NeZero (rationalModulus D p) :=
        ⟨by rw [rational_modulus_pow]; exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero⟩
      let T := harmonicRamifiedAction (M (W p)) (σ (W p)) hD hp
      harmonicHilbertIrred (M (W p)).D (σ (W p)) ∧
      ∃ z : (M (W p)).D.X (σ (W p)), harmonicIwahoriFixed (p:=p) T z ∧
        ∃ ℓ : (M (W p)).D.X (σ (W p)) →ₗ[ℂ] ℂ,
          ∀ x : ℤ_[p], ℓ (T (harmonicShear D p x) z) = ZMod.stdAddChar (rationalReduction D p x))
    (orig : ∀ p : ℕ, p.Prime → p ∣ Nlev → W p ∈ E ∧
      ((J (W p)).label (σ₀ (W p))).1 = 1 ∧
      (labelSign ((J (W p)).label (σ₀ (W p))).2 : ℂ) = ((η p:ℤ):ℂ))
    (U : H ≃ₗᵢ[ℂ] H) (inv : Function.Involutive U)
    (tr : ∀ g z, R g (U z) = Ξ g • U (R g z))
    (ins : ∀ (w : P) (hd : ¬ (harmonicRatNorm w:ℤ) ∣ D) (b : InvertibleAt w),
      Ξ (harmonicInsert w b) =
        harmonicRatUnram w (harmonic_rat_unit D hD w hd).unit b.val.det)
    (n : ℕ)
    (unram : ∀ v ∉ E, ((J v).label (σ v)).1 = 0)
    (hc : Continuous Ξ) (sq : ∀ x, Ξ x ^ 2 = 1)
    (A : Ideal (𝓞 ℚ)) (hA : A ≠ 0)
    (u : KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) A) (hu : u ≠ 0)
    (l : ℕ → ℂ)
    (base : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev → localExponent A (W p) = 0 ∧
      harmonicDegreeOne (W p) ν u.val = ((Real.sqrt p:ℂ)*l p) • u.val)
    (L : ∀ w : P, TracePlace w (mixedTraceChar w) (localExponent (differentIdeal ℤ (𝓞 ℚ)) w))
    (K : ∀ w, MixedFamily w (L w))
    (bound : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev → ¬ p ∣ D.natAbs → ‖l p‖ ≤ 2)
    (coverage : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev → ¬ p ∣ D.natAbs →
      harmonicCircleCoverage (W p) (L (W p)) (K (W p)))
    (T : Submodule ℂ H) (red : harmonicReducing ν T)
    (irr : ∀ Y, Y ≤ T → Y ≠ ⊥ → harmonicReducing ν Y → Y = T)
    (B : MultilinearMap ℂ (fun i : E => (M i).D.X (σ₀ i)) H)
    (origB : B u₁ = u.val)
    (image : ∀ x, B x ∈ T)
    (norm : ∀ x, ‖B x‖ = ∏ i, ‖x i‖)
    (sm : ∀ x, (∀ i : E, x i ∈ harmonicSmoothDomain (M i).D (σ₀ i)) →
      B x ∈ harmonicFiniteSmooth ν (fun _ => 2*n+1))
    (off : ∀ y ∈ omittedUnits E, Ξ (y,1) = 1)
    (tail : ∀ y ∈ omittedUnits E, ∀ x, R (y,1) (B x) = B x)
    (act : ∀ (w : E) (m : InvertibleAt w.val) x, R (harmonicInsert w.val m) (B x) =
      B (Function.update x w ((M w).D.ρ (σ₀ w) ((M w).H.e (projAt w.val m)) (x w))))
    (sub : (B₀).image W ⊆ E)
    (away : ∀ v ∉ harmonicRatSupport Nlev D, ((fun w => (J w).label (σ w)) v).1 = 0)
    (ε : ℤˣ) (he : (ε:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p))
    (neg : patternRoot ε n * (∏ p : S, η p.val) = -1) :
    let a := harmonicAxisPositive (harmonicUpperAxis n (harmonicRealization ν (fun _ => 2*n+1)
      ⟨u.val,harmonic_level_incl ν (fun _ => 2*n+1) A hA u.property⟩))
    let term := fun (s : ℂ) (i : ℕ) =>
      (rationalKronecker D (i+1):ℂ) * (a (i+1) / a 1) / (↑((i:ℝ)+1):ℂ)^s
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ s : ℂ, (n:ℝ)+3 < s.re →
        Summable (fun i => ‖term s i‖) ∧ HasSum (term s) (L s)) ∧
      L (n+1:ℕ) = 0 ∧
      ∀ L' : ℂ → ℂ, Differentiable ℂ L' → ∀ B : ℝ,
        (∀ x : ℝ, B < x → HasSum (term x) (L' x)) → L' = L := by
  let r := fun w : E => ((J w).label (σ w)).1
  let N := wwLevelIdeal E r
  have lev (w : P) (hw : w ∈ E) : localExponent N w = ((J w).label (σ w)).1 := by
    rw [show N = wwLevelIdeal E r from rfl,wwLevelIdeal_exponent,dif_pos hw]
  have level (p : ℕ) (pr : p.Prime) (hn : ¬ p ∣ Nlev) (hd : ¬ p ∣ D.natAbs) :
      localExponent N (W p) = 0 := by
    by_cases h : W p ∈ E
    · rw [lev _ h]
      apply away
      rw [harmonicRatSupport,mem_image]
      rintro ⟨k,hk,eq⟩
      have hp : k = p := (harmonic_rat_place k (Nat.prime_of_mem_primeFactors hk)).2.symm.trans
        ((congrArg harmonicRatNorm eq).trans (harmonic_rat_place p pr).2)
      subst k
      exact (pr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hk)).elim hn hd
    rw [show N = wwLevelIdeal E r from rfl,wwLevelIdeal_exponent,dif_neg h]
  let x := fun i : E => (V i).symm (u₀ i)
  have nz : B x ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [norm]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => norm_ne_zero_iff.mpr ?_
    exact (map_ne_zero_iff (V i).symm (V i).symm.injective).mpr
      (harmonic_axis_new_nonzero M J σ i)
  let k : InfinitePlace ℚ → ℕ := fun _ => 2*n+1

  let C₁ := U.toLinearEquiv.toLinearMap.compMultilinearMap
    (B.compLinearMap (fun i => (V i).symm.toLinearEquiv.toLinearMap))
  have smx := sm x (harmonic_smooth_new_pull M J σ E σ₀ V Ξ det hc sq)
  let z : harmonicFiniteSmooth ν k := ⟨B x,smx⟩
  have smw : C₁ u₀ ∈ harmonicFiniteSmooth ν k := harmonic_multiplier_smooth ν k Ξ U hc sq tr z
  let w : harmonicFiniteSmooth ν k := ⟨C₁ u₀,smw⟩
  obtain ⟨Φ,hΦ,oo,aa⟩ := harmonic_lp_new_tensor ν M J σ E k C₁ smw (by
    intro y hy
    change R (y,1) (U (B x)) = U (B x)
    rw [tr,off y hy,one_smul,tail y hy]) (by
    intro w m
    let z := u₀
    have upd (b : (M w).D.X (σ w)) : (fun i : E => (V i).symm (Function.update z w b i)) =
        Function.update (fun i : E => (V i).symm (z i)) w ((V w).symm b) := by
      funext i
      exact Function.apply_update (fun j => (V j).symm) z w b i
    have eq : (V w).symm ((M w).D.ρ (σ w) ((M w).H.e (projAt w.val m)) (z w)) =
        Ξ (harmonicInsert w.val m) •
          (M w).D.ρ (σ₀ w) ((M w).H.e (projAt w.val m)) ((V w).symm (z w)) := by
      apply (V w).injective
      rw [LinearIsometryEquiv.apply_symm_apply,map_smul,← det,
        LinearIsometryEquiv.apply_symm_apply]
    change R (harmonicInsert w.val m) (U (B x)) =
      U (B (fun i : E => (V i).symm (Function.update z w
        ((M w).D.ρ (σ w) ((M w).H.e (projAt w.val m)) (z w)) i)))
    rw [tr,act,upd,eq,MultilinearMap.map_update_smul,map_smul])
  have eq : ⇑(harmonicRealization ν k w) = fun y => Φ y u₀ := funext fun y => (hΦ y).symm
  have fix : w.val ∈ KLFixed ν (harmonicArchSpace ν k) N := by
    apply (harmonic_realization_level ν k N w).mpr
    rw [eq]
    intro a ha y
    obtain ⟨g,rfl⟩ := leftProjection_surj Λ y
    rw [quotientRight_project]
    have cyl : a ∈ finiteCylinder E := fun w _ => harmonic_level_unit_mem w N ha
    have slot (w : P) (hw : w ∈ E) (x : G) :
        Φ (q (x*(ttFiniteInsert w (a w),1))) u₀ = (1:ℂ) * Φ (q x) u₀ := by
      have h := ha w
      rw [lev w hw,kOneImage_eq] at h
      obtain ⟨m,hm,he⟩ := h
      rw [← he,one_mul]
      let i : E := ⟨w,hw⟩
      have fix : (M i).D.ρ (σ i) ((M i).H.e (projAt i.val m)) (u₀ i) = u₀ i :=
        ((J w).family.table (σ w)).fixed m hm
      have fact := aa x i m
      rw [fix,Function.update_eq_self] at fact
      exact fact
    simpa only [prod_const_one,one_mul] using
      harmonic_axis_strip E (fun x => Φ (q x) u₀) (fun _ => 1) a cyl
        (fun x b hb => oo x b hb) slot g
  let v : KLFixed ν (harmonicArchSpace ν k) N := ⟨w.val,fix⟩
  have hv : v ≠ 0 := fun h => (map_ne_zero_iff U U.injective).mpr nz (congrArg Subtype.val h)
  have smu : B u₁ ∈ harmonicFiniteSmooth ν k := by
    rw [origB]
    exact harmonic_level_incl ν k A hA u.property
  obtain ⟨Ψ,hΨ,_,au⟩ := harmonic_lp_new_tensor ν M J σ₀ E k B smu
    (fun y hy => tail y hy _) (fun i m => act i m _)
  let u' : harmonicFiniteSmooth ν k := ⟨u.val,harmonic_level_incl ν k A hA u.property⟩
  have eq₀ : ⇑(harmonicRealization ν k u') = fun y => Ψ y u₁ := by
    have he : u' = (⟨B u₁,smu⟩ : harmonicFiniteSmooth ν k) := Subtype.ext origB.symm
    rw [he]
    exact funext fun y => (hΨ y).symm
  have co := (harmonicRealization ν k u').continuous
  have re := harmonic_realization_ae ν k u'
  have ct := (harmonicRealization ν k w).continuous
  have rp := harmonic_realization_ae ν k w
  rw [eq₀] at co re
  rw [eq] at ct rp
  rw [eq₀]
  obtain ⟨rz,iz,_⟩ := harmonic_twist_summand ν Ξ U inv tr T red irr
  have resid (p) (hp : p ∈ S) : W p ∈ E :=
    (orig p (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
      (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1)).1
  refine harmonic_local_pattern ν M J σ E Φ Nlev D hN hD η σ₀ E Ψ model orig ?_
    au oo aa n unram N (wwLevelIdeal_ne E r) v ct rp A hA u hu co re hv l ?_
    resid sub away ε he neg
  · intro p hp
    have hq := (harmonic_rat_place p (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)).2
    have hd : ¬ (harmonicRatNorm (W p):ℤ) ∣ D := by rw [hq]; exact (mem_filter.mp hp).2
    refine ⟨(harmonic_rat_unit D hD (W p) hd).unit,by rw [IsUnit.unit_spec,hq],
      V ⟨W p,resid p hp⟩,?_⟩
    intro m y
    rw [← ins _ hd]
    exact det ⟨W p,resid p hp⟩ m y
  refine harmonic_twist_good ν hD U ?_ Nlev n A u hu l base bound N level _ rz iz
    ⟨B u₁,image _,congrArg U origB⟩ v ⟨B x,image _,rfl⟩ L K coverage
  intro w hd m z
  rw [tr,ins w hd]

end QuadraticTwists.Hilbert.Hecke
