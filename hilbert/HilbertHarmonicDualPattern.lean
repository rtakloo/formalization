import HilbertHarmonicSmoothTensorPattern
import HilbertHarmonicActualTwist
import HilbertHarmonicTemperedInduction

/-! §30, lines 7036–7039. Start with the original squarefree tensor.
The same exhaustive dual supplies both the twist and spherical coverage. -/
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
local notation "H" => Lp ℂ 2 (traceVolume (finitePGLHaar ℚ) ν)
local notation "R" => traceRight (finitePGLHaar ℚ) ν
variable (Nlev : ℕ) (D : ℤ) (hN : Squarefree Nlev) (hD : rationalFundamental D)
local notation "S" => patternPrimes Nlev D
local notation "B₀" => D.natAbs.primeFactors
local notation "W" => harmonicRatPlace

variable (η : ℕ → ℤˣ)



local notation "Λ" => MonoidHom.range (diagonalPGL ℚ)
local notation "E" => harmonicRatSupport Nlev D
variable (M : ∀ v : P, TracePlace v (mixedTraceChar v)
    (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (J : ∀ v, MixedFamily v (M v)) (σ₀ : ∀ v, (M v).D.Ω)
local notation "u₁" => (fun v : E => harmonicAxisNew M J σ₀ v)

include hN hD in
theorem harmonic_dual_pattern
    (j : InfinitePlace ℚ)
    (exh : ∀ w, harmonicExhaustiveTemperedDual w (M w))
    (fell : ∀ w, harmonicFell (M w).D (σ₀ w))
    (ir : ∀ w i, harmonicHilbertIrred (M w).D i)
    (ind : ∀ w, harmonicUnitaryInductionCriterion w (M w))
    (principal : ∀ (w : P) (β : ℂˣ),
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ) →
      (β:ℂ)^2 ≠ ((Ideal.absNorm w.maximalIdeal.asIdeal:ℝ):ℂ)⁻¹ →
      ∀ Y : Submodule ℂ (LocalPGL (fieldAt w) → ℂ), Y ≠ ⊥ →
      (∀ f ∈ Y, harmonicSmoothInduced w β f) →
      (∀ g : LocalPGL (fieldAt w), ∀ f ∈ Y, (fun x => f (x*g)) ∈ Y) →
      ∀ f, harmonicSmoothInduced w β f → f ∈ Y)
    (cond : ∀ v, ((J v).label (σ₀ v)).1 = Nlev.factorization (harmonicRatNorm v))
    (sign : ∀ p : ℕ, p.Prime → p ∣ Nlev →
      (labelSign ((J (W p)).label (σ₀ (W p))).2 : ℂ) = ((η p:ℤ):ℂ))
    (n : ℕ)
    (T : Submodule ℂ H) (red : harmonicReducing ν T)
    (irr : ∀ Y, Y ≤ T → Y ≠ ⊥ → harmonicReducing ν Y → Y = T)
    (B : MultilinearMap ℂ (fun i : E => (M i).D.X (σ₀ i)) H)
    (image : ∀ x, B x ∈ T)
    (norm : ∀ x, ‖B x‖ = ∏ i, ‖x i‖)
    (sm : ∀ x, (∀ i : E, x i ∈ harmonicSmoothDomain (M i).D (σ₀ i)) →
      B x ∈ harmonicFiniteSmooth ν (fun _ => 2*n+1))
    (tail : ∀ y ∈ omittedUnits E, ∀ x, R (y,1) (B x) = B x)
    (act : ∀ (w : E) (m : InvertibleAt w.val) x, R (harmonicInsert w.val m) (B x) =
      B (Function.update x w ((M w).D.ρ (σ₀ w) ((M w).H.e (projAt w.val m)) (x w))))
    (l : ℕ → ℂ)
    (base : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev →
      harmonicDegreeOne (W p) ν (B u₁) = ((Real.sqrt p:ℂ)*l p) • B u₁)
    (bound : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev → ¬ p ∣ D.natAbs → ‖l p‖ ≤ 2)
    (ε : ℤˣ) (he : (ε:ℤ) = Int.sign D * rationalKronecker D (∏ p ∈ S, p))
    (neg : patternRoot ε n * (∏ p : S, η p.val) = -1) :
    ∃ z : harmonicFiniteSmooth ν (fun _ => 2*n+1), z.val = B u₁ ∧ z ≠ 0 ∧
    let a := harmonicAxisPositive (harmonicUpperAxis n (harmonicRealization ν (fun _ => 2*n+1) z))
    let term := fun (s : ℂ) (i : ℕ) =>
      (rationalKronecker D (i+1):ℂ) * (a (i+1) / a 1) / (↑((i:ℝ)+1):ℂ)^s
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
      (∀ s : ℂ, (n:ℝ)+3 < s.re →
        Summable (fun i => ‖term s i‖) ∧ HasSum (term s) (L s)) ∧
      L (n+1:ℕ) = 0 ∧
      ∀ L' : ℂ → ℂ, Differentiable ℂ L' → ∀ B : ℝ,
        (∀ x : ℝ, B < x → HasSum (term x) (L' x)) → L' = L := by
  have hd : D.natAbs ≠ 0 := by
    rcases hD with h | ⟨d,rfl,_,hd⟩
    · exact h.2.ne_zero
    rw [Int.natAbs_mul]
    exact mul_ne_zero (by decide) hd.ne_zero
  letI : NeZero D.natAbs := ⟨hd⟩
  have sub : (B₀).image W ⊆ E := by
    rw [harmonic_rat_support Nlev D hN hD]
    exact Finset.image_subset_image subset_union_left
  have small (p : ℕ) (hp : p ∈ B₀) : ((J (W p)).label (σ₀ (W p))).1 ≤ 1 := by
    have pr := Nat.prime_of_mem_primeFactors hp
    rw [cond,(harmonic_rat_place p pr).2]
    by_cases h : p ∣ Nlev
    · exact (Nat.factorization_eq_one_of_squarefree hN pr h).le
    rw [Nat.factorization_eq_zero_of_not_dvd h]
    exact Nat.zero_le _
  obtain ⟨Ξ,_,U,σ,V,hc,sq,_,_,_,_,inv,tr,off,det,un,ram⟩ :=
    harmonic_actual_twist hD ν M J σ₀ j exh fell ir small
  have away (v : P) (hv : v ∉ E) : ((J v).label (σ v)).1 = 0 := by
    rw [(un v (harmonic_rat_away Nlev D hN hD v hv)).2.1,cond]
    exact harmonic_rat_outside Nlev D hN hD v hv
  let r := fun w : E => ((J w).label (σ₀ w)).1
  let A := wwLevelIdeal E r
  have lev (w : P) (hw : w ∈ E) : localExponent A w = ((J w).label (σ₀ w)).1 := by
    rw [show A = wwLevelIdeal E r from rfl,wwLevelIdeal_exponent,dif_pos hw]
  let k : InfinitePlace ℚ → ℕ := fun _ => 2*n+1
  have smu : B u₁ ∈ harmonicFiniteSmooth ν k := by
    apply sm
    intro i
    have hf := (harmonic_new_line i.val (M i) (J i) (σ₀ i) _ rfl).2.1
    have hl := harmonic_open_translate (M i).D (σ₀ i) _ ((J i).family.opn _) hf 1
    rw [hf 1 ((J i).family.levels _).one_mem] at hl
    exact hl
  let z : harmonicFiniteSmooth ν k := ⟨B u₁,smu⟩
  have nz : B u₁ ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [norm]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      norm_ne_zero_iff.mpr (harmonic_axis_new_nonzero M J σ₀ i)
  refine ⟨z,rfl,fun h => nz (congrArg Subtype.val h),?_⟩
  obtain ⟨Φ,hΦ,oo,aa⟩ := harmonic_lp_new_tensor ν M J σ₀ E k B smu
    (fun y hy => tail y hy _) (fun i m => act i m _)
  have eq : ⇑(harmonicRealization ν k z) = fun y => Φ y u₁ := funext fun y => (hΦ y).symm
  have fix : z.val ∈ KLFixed ν (harmonicArchSpace ν k) A := by
    apply (harmonic_realization_level ν k A z).mpr
    rw [eq]
    intro a ha y
    obtain ⟨g,rfl⟩ := leftProjection_surj Λ y
    rw [quotientRight_project]
    have cyl : a ∈ finiteCylinder E := fun w _ => harmonic_level_unit_mem w A ha
    have slot (w : P) (hw : w ∈ E) (x : G) :
        Φ (q (x*(ttFiniteInsert w (a w),1))) u₁ = (1:ℂ) * Φ (q x) u₁ := by
      have h := ha w
      rw [lev w hw,kOneImage_eq] at h
      obtain ⟨m,hm,he⟩ := h
      rw [← he,one_mul]
      let i : E := ⟨w,hw⟩
      have fix : (M i).D.ρ (σ₀ i) ((M i).H.e (projAt i.val m)) (u₁ i) = u₁ i :=
        ((J w).family.table (σ₀ w)).fixed m hm
      have fact := aa x i m
      rw [fix,Function.update_eq_self] at fact
      exact fact
    simpa only [prod_const_one,one_mul] using
      harmonic_axis_strip E (fun x => Φ (q x) u₁) (fun _ => 1) a cyl
        (fun x b hb => oo x b hb) slot g
  let u : KLFixed ν (harmonicArchSpace ν k) A := ⟨z.val,fix⟩
  have hu : u ≠ 0 := fun h => nz (congrArg Subtype.val h)
  refine harmonic_smooth_tensor_pattern ν M J σ E Nlev D hN hD η σ₀
    (fun w => V w) Ξ (fun w => det w) ?_ ?_ U inv tr (fun w h => (un w h).1)
    n away hc sq A (wwLevelIdeal_ne E r) u hu l ?_ M J bound ?_ T red irr B rfl
    image norm sm (off E sub) tail act sub away ε he neg
  · intro p hp
    exact ⟨ir _ _,V (W p) (harmonicAxisNew M J σ₀ (W p)),(ram p hp).2.2.2⟩
  · intro p pr h
    refine ⟨?_,?_,sign p pr h⟩
    · exact mem_image.mpr ⟨p,Nat.mem_primeFactors.mpr
        ⟨pr,dvd_mul_of_dvd_left h _,mul_ne_zero hN.ne_zero hd⟩,rfl⟩
    rw [cond,(harmonic_rat_place p pr).2]
    exact Nat.factorization_eq_one_of_squarefree hN pr h
  · intro p pr h
    refine ⟨?_,base p pr h⟩
    by_cases hw : W p ∈ E
    · rw [lev _ hw,cond,(harmonic_rat_place p pr).2]
      exact Nat.factorization_eq_zero_of_not_dvd h
    rw [show A = wwLevelIdeal E r from rfl,wwLevelIdeal_exponent,dif_neg hw]
  intro p _ _ _
  exact harmonic_tempered_circle_coverage (W p) (M _) (J _) (principal _) (ind _) (exh _)

end QuadraticTwists.Hilbert.Hecke
