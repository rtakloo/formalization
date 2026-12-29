import HilbertHarmonicActualTwist
import HilbertHarmonicRelativeTests

/-! §§22,30, lines 5109–5112 and 7043–7046. Realize both conductor-one
signs by unramified parity, then transport to the actual twist and
obtain positive Plancherel mass for the joint label. -/
noncomputable section
namespace QuadraticTwists.Hilbert.Hecke
open NumberField MeasureTheory Filter Topology
open scoped Classical
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 350000
attribute [local instance] realPGLMeas realPGLBorel realPGLHausdorff realPGLCompact realPGLCountable
  finiteGroupMeas finiteGroupBorel finiteGroupTop finiteGroupHausdorff finiteGroupCompact
  finiteGroupCountable diagonal_discrete diagonal_countable traceQuotientHausdorff
  traceQuotientOpens traceVolume_finite traceVolume_openPos trace_product_right trace_product_haar
  localMeas localBorel localProper hHaar finitePGLHaar_isHaar projMeas projBorel localPGLMeas
  localPGLBorel placePGLCompact placePGLCountable localPGLHausdorff localPGLHaar_isHaar
local notation "P" => FinitePlace ℚ
local notation "G" => TraceGroup ℚ
variable (w : P) (L : TracePlace w (mixedTraceChar w)
    (localExponent (differentIdeal ℤ (𝓞 ℚ)) w)) (A : MixedFamily w L)
local notation "K" => fieldAt w
local notation "q" => (Ideal.absNorm w.maximalIdeal.asIdeal:ℝ)
variable (exh : harmonicExhaustiveTemperedDual w L)
    (fell : ∀ i, harmonicFell L.D i)
    (irr : ∀ i, harmonicHilbertIrred L.D i)
    (sep : ∀ σ π, ∀ U : L.D.X σ ≃ₗᵢ[ℂ] L.D.X π,
      (∀ g v, L.D.ρ π g (U v) = U (L.D.ρ σ g v)) → σ = π)

include exh fell irr sep in
theorem harmonic_parity_flip :
    ∃ t : L.D.Ω → L.D.Ω, Function.Involutive t ∧ ∀ a, (A.label a).1 = 1 →
      A.label (t a) = (1,!(A.label a).2) := by
  let χ : Kˣ →* ℂ := (harmonicRatUnram w (-1)).toMonoidHom.comp (Units.coeHom K)
  have sq (x : Kˣ) : χ x ^ 2 = 1 := (harmonic_rat_unram w (-1)).1 _ x.ne_zero
  have unit (x : Kˣ) (hx : ‖x.val‖ = 1) : χ x = 1 :=
    (harmonic_rat_unram w (-1)).2.1 _ hx
  have hc : Continuous χ := harmonic_ray_cont w 0 χ (fun x hx => unit x hx.1)
  obtain ⟨t,V,inv,act⟩ := harmonic_tempered_twist w L χ sq hc exh fell
    (fun σ W cl st ne => irr σ W ne cl st) sep
  refine ⟨t,inv,fun a ha => ?_⟩
  obtain ⟨he,hs⟩ := harmonic_unramified_projective w L A a (t a) (V a) χ sq unit (act a)
  have hχ : χ (Units.mk0 A.family.a A.family.ne) = -1 := by
    have h := (harmonic_rat_unram w (-1)).2.2 A.family.a (by
      rw [← A.family.common a]
      exact (A.family.fricke a).norm)
    change harmonicRatUnram w (-1) A.family.a = -1
    simpa using h
  rw [ha,pow_one,hχ] at hs
  refine Prod.ext (he.trans ha) ?_
  cases h : (A.label a).2 <;> cases k : (A.label (t a)).2 <;>
    norm_num [h,k,labelSign] at hs ⊢

include exh in
theorem harmonic_actual_zero
    (pr : ∀ β : ℂˣ, (β:ℂ)^2 ≠ (q:ℂ) → (β:ℂ)^2 ≠ (q:ℂ)⁻¹ →
      ∀ W : Submodule ℂ (LocalPGL K → ℂ), W ≠ ⊥ →
      (∀ f ∈ W, harmonicSmoothInduced w β f) →
      (∀ g : LocalPGL K, ∀ f ∈ W, (fun x => f (x*g)) ∈ W) →
      ∀ f, harmonicSmoothInduced w β f → f ∈ W)
    (ind : harmonicUnitaryInductionCriterion w L) :
    ∃ a, (A.label a).1 = 0 := by
  obtain ⟨a,h,_⟩ := harmonic_tempered_circle_coverage w L A pr ind exh 1 (by simp)
  exact ⟨a,h⟩

variable (Ξ : G →* ℂ) (hc : Continuous Ξ) (hs : ∀ g, Ξ g ^ 2 = 1)
    (ψ : fieldAt w →*₀ ℂ)
    (det : ∀ m : InvertibleAt w, Ξ (harmonicInsert w m) = ψ m.val.det)
local notation "χ" => ψ.toMonoidHom.comp (Units.coeHom K)

include hc hs det in
theorem harmonic_actual_unit_character : Continuous χ ∧ ∀ x, χ x ^ 2 = 1 := by
  have eq (x : Kˣ) : χ x = Ξ (ttFiniteInsert w (localClass (mellinUnit x)),1) := by
    let m : InvertibleAt w := ⟨!![x.val,0;0,1],by simp [Matrix.det_fin_two]⟩
    have h : localClass (mellinUnit x) = pglAtHomeo w (projAt w m) := by
      rw [pglAt_lift]
      exact congrArg localClass (Units.ext rfl)
    rw [h]
    change ψ x.val = Ξ (harmonicInsert w m)
    rw [det]
    simp [m,Matrix.det_fin_two]
  constructor
  · rw [funext eq]
    exact hc.comp (((tt_good_insert_continuous w).comp mixed_diagonal_continuous).prodMk
      continuous_const)
  intro x
  rw [eq,hs]

include hc hs exh fell irr sep in
theorem harmonic_actual_joint_mass {D : ℤ} [NeZero D.natAbs] (hD : rationalFundamental D)
    (unram : ∀ (v : P) (hd : ¬ (harmonicRatNorm v:ℤ) ∣ D) (m : InvertibleAt v),
      Ξ (harmonicInsert v m) = harmonicRatUnram v (harmonic_rat_unit D hD v hd).unit m.val.det)
    (ram : ∀ p (hp : p ∈ D.natAbs.primeFactors),
      letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
      ∀ m : InvertibleAt (harmonicRatPlace p), Ξ (harmonicInsert (harmonicRatPlace p) m) =
        harmonicPadicChar hD hp (((harmonic_completion (p:=p)).choose).mapMatrix m.val).det)
    (r : ℕ)
    (bls : ∀ i k, ∀ U : L.D.X i ≃ₗᵢ[ℂ] L.D.X k,
      (∀ m z, L.D.ρ k (L.H.e (projAt w m)) (U z) =
        Ξ (harmonicInsert w m) • U (L.D.ρ i (L.H.e (projAt w m)) z)) →
      (A.label k).1 ≤ max (A.label i).1 (2*r))
    (stein : ∃ i, (A.label i).1 = 1)
    (pr : ∀ β : ℂˣ, (β:ℂ)^2 ≠ (q:ℂ) → (β:ℂ)^2 ≠ (q:ℂ)⁻¹ →
      ∀ W : Submodule ℂ (LocalPGL K → ℂ), W ≠ ⊥ →
      (∀ f ∈ W, harmonicSmoothInduced w β f) →
      (∀ g : LocalPGL K, ∀ f ∈ W, (fun x => f (x*g)) ∈ W) →
      ∀ f, harmonicSmoothInduced w β f → f ∈ W)
    (ind : harmonicUnitaryInductionCriterion w L) :
    ∃ (t : L.D.Ω → L.D.Ω) (V : ∀ i, L.D.X i ≃ₗᵢ[ℂ] L.D.X (t i)),
      Function.Involutive t ∧
      (∀ i m z, L.D.ρ (t i) (L.H.e (projAt w m)) (V i z) =
        Ξ (harmonicInsert w m) • V i (L.D.ρ i (L.H.e (projAt w m)) z)) ∧
      (∀ i k, ∀ U : L.D.X i ≃ₗᵢ[ℂ] L.D.X k,
        (∀ m z, L.D.ρ k (L.H.e (projAt w m)) (U z) =
          Ξ (harmonicInsert w m) • U (L.D.ρ i (L.H.e (projAt w m)) z)) → t i = k) ∧
      ∀ c : ℕ, c ≤ 1 → ∀ ε : Bool,
        ∃ i k, (A.label i).1 = c ∧ (c = 1 → (A.label i).2 = ε) ∧
          t i = k ∧ twistPair A.label t k = (A.label k,A.label i) ∧
          0 < L.pl.real {x | twistPair A.label t x = (A.label k,A.label i)} ∧
          ∀ Q : JointLabel → Prop, (∀ p, Q p → p.1.1 = c ∨ p.2.1 = c) →
            Q (A.label k,A.label i) → 0 < L.pl.real {x | Q (twistPair A.label t x)} := by
  have component (v : P) : ∃ φ : fieldAt v →*₀ ℂ, ∀ m : InvertibleAt v,
      Ξ (harmonicInsert v m) = φ m.val.det := by
    by_cases hd : ¬ (harmonicRatNorm v:ℤ) ∣ D
    · exact ⟨_,unram v hd⟩
    have hp : harmonicRatNorm v ∈ D.natAbs.primeFactors := Nat.mem_primeFactors.mpr
      ⟨harmonic_rat_prime v,by simpa using Int.natAbs_dvd_natAbs.mpr (not_not.mp hd),NeZero.ne _⟩
    suffices ∀ p ∈ D.natAbs.primeFactors, ∃ φ : fieldAt (harmonicRatPlace p) →*₀ ℂ,
        ∀ m : InvertibleAt (harmonicRatPlace p),
          Ξ (harmonicInsert (harmonicRatPlace p) m) = φ m.val.det by
      exact Eq.mp (congrArg (fun j : P => ∃ φ : fieldAt j →*₀ ℂ, ∀ m : InvertibleAt j,
        Ξ (harmonicInsert j m) = φ m.val.det) (harmonic_rat_inverse v)) (this _ hp)
    intro p h
    letI : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors h⟩
    refine ⟨(harmonicPadicChar hD h).comp
      (harmonic_completion (p:=p)).choose.toMonoidWithZeroHom,fun m => ?_⟩
    rw [ram p h,← RingHom.map_det]
    rfl
  obtain ⟨φ,hφ⟩ := component w
  obtain ⟨ct,sq⟩ := harmonic_actual_unit_character w Ξ hc hs φ hφ
  have act (i k) (U : L.D.X i ≃ₗᵢ[ℂ] L.D.X k)
      (h : ∀ g z, L.D.ρ k (originalEquiv w L g) (U z) =
        harmonicLocalDet (φ.toMonoidHom.comp (Units.coeHom K)) sq g • U (L.D.ρ i (originalEquiv w L g) z))
      (m : InvertibleAt w) (z) :
      L.D.ρ k (L.H.e (projAt w m)) (U z) =
        Ξ (harmonicInsert w m) • U (L.D.ρ i (L.H.e (projAt w m)) z) := by
    have he : originalEquiv w L (pglAtHomeo w (projAt w m)) = L.H.e (projAt w m) := by
      change L.H.e ((pglAtHomeo w).symm (pglAtHomeo w _)) = _
      rw [Homeomorph.symm_apply_apply]
    have e := h (pglAtHomeo w (projAt w m)) z
    rw [he] at e
    rw [hφ]
    exact e
  obtain ⟨t,V,inv,tv,_,_,_,mass⟩ := harmonic_relative_tests w L A (φ.toMonoidHom.comp (Units.coeHom K)) sq sep ct exh fell irr r
    (fun i k U h => bls i k U (act i k U h))
  have tr (i) := act i _ (V i) (tv i)
  have uniq (i k) (U : L.D.X i ≃ₗᵢ[ℂ] L.D.X k)
      (h : ∀ m z, L.D.ρ k (L.H.e (projAt w m)) (U z) =
        Ξ (harmonicInsert w m) • U (L.D.ρ i (L.H.e (projAt w m)) z)) : t i = k := by
    apply sep _ _ ((V i).symm.trans U)
    intro g z
    obtain ⟨m,rfl⟩ := harmonic_action_surj w L g
    obtain ⟨y,rfl⟩ := (V i).surjective z
    rw [LinearIsometryEquiv.trans_apply,(V i).symm_apply_apply,h,tr,map_smul,
      LinearIsometryEquiv.trans_apply,(V i).symm_apply_apply]
  refine ⟨t,V,inv,tr,uniq,?_⟩
  intro c hc₀ ε
  have hit : ∃ i, (A.label i).1 = c ∧ (c = 1 → (A.label i).2 = ε) := by
    rcases Nat.eq_zero_or_pos c with h|h
    · obtain ⟨i,hi⟩ := harmonic_actual_zero w L A exh pr ind
      exact ⟨i,hi.trans h.symm,fun e => by omega⟩
    have he : c = 1 := by omega
    obtain ⟨i,hi⟩ := stein
    by_cases hε : (A.label i).2 = ε
    · exact ⟨i,hi.trans he.symm,fun _ => hε⟩
    obtain ⟨s,_,flip⟩ := harmonic_parity_flip w L A exh fell irr sep
    refine ⟨s i,by rw [flip i hi,he],fun _ => ?_⟩
    rw [flip i hi]
    cases h₁ : (A.label i).2 <;> cases ε <;> simp [h₁] at hε ⊢
  obtain ⟨i,hi,hε⟩ := hit
  obtain ⟨k,U,hU⟩ := harmonic_actual_local w L i exh (fell i) (irr i) Ξ hc hs
  have eq := uniq i k U hU
  have pair : twistPair A.label t k = (A.label k,A.label i) := by
    rw [← eq,twistPair,inv]
  refine ⟨i,k,hi,hε,eq,pair,?_,?_⟩
  · exact (mass c (fun p => p = (A.label k,A.label i))
      (by rintro _ rfl; exact Or.inr hi)).2.mp ⟨k,pair⟩
  intro Q fixed hQ
  exact (mass c Q fixed).2.mp ⟨k,by rwa [pair]⟩

end QuadraticTwists.Hilbert.Hecke
