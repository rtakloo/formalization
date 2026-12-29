import HilbertHarmonicGaussExpansion
import HilbertHarmonicDualPattern
import HilbertHarmonicLowHeight
import HilbertHarmonicStripSeries

/-! §22, line 5097. Canonical series from the original squarefree tensor.
The new tuple level calculation follows harmonic_dual_pattern. -/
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

theorem harmonic_normalized_right (n : ℕ) (y : harmonicFiniteSmooth ν (fun _ => 2*n+1))
    (per : Function.Periodic (harmonicUpperAxis n (harmonicRealization ν (fun _ => 2*n+1) y)) 1)
    (s : ℂ) (hs : (n:ℝ)+3 < s.re) :
    let a := harmonicAxisPositive (harmonicUpperAxis n (harmonicRealization ν (fun _ => 2*n+1) y))
    Summable (fun i : ℕ => ‖(a (i+1) / a 1) / (↑((i:ℝ)+1):ℂ)^s‖) := by
  intro a
  obtain ⟨C,hC⟩ := harmonic_q_polynomial _ per
    (harmonic_upper_hol n _ (harmonic_realization_point ν _ y))
    (harmonic_strip_zero _ per (harmonic_upper_strip ν n y)) _ (harmonic_low_growth ν n y)
  refine harmonic_axis_abs (fun i => a (i+1) / a 1) (d:=n+2) (C:=C / ‖a 1‖) ?_ ?_
  · intro i
    rw [norm_div,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hC i) (norm_nonneg _)
  push_cast
  linarith

variable (Nlev : ℕ) (D : ℤ) (hN : Squarefree Nlev) (hD : rationalFundamental D)
local notation "S" => patternPrimes Nlev D
local notation "B₀" => D.natAbs.primeFactors
local notation "W" => harmonicRatPlace

local notation "Λ" => MonoidHom.range (diagonalPGL ℚ)
local notation "E" => harmonicRatSupport Nlev D
variable (M : ∀ v : P, TracePlace v (mixedTraceChar v)
    (localExponent (differentIdeal ℤ (𝓞 ℚ)) v))
    (J : ∀ v, MixedFamily v (M v)) (σ₀ : ∀ v, (M v).D.Ω)
local notation "u₁" => (fun v : E => harmonicAxisNew M J σ₀ v)

include hN hD in
theorem harmonic_original_prime_laws
    (cond : ∀ v, ((J v).label (σ₀ v)).1 = Nlev.factorization (harmonicRatNorm v))
    (n : ℕ)
    (B : MultilinearMap ℂ (fun i : E => (M i).D.X (σ₀ i)) H)
    (norm : ∀ x, ‖B x‖ = ∏ i, ‖x i‖)
    (smu : B u₁ ∈ harmonicFiniteSmooth ν (fun _ => 2*n+1))
    (tail : ∀ y ∈ omittedUnits E, ∀ x, R (y,1) (B x) = B x)
    (act : ∀ (w : E) (m : InvertibleAt w.val) x, R (harmonicInsert w.val m) (B x) =
      B (Function.update x w ((M w).D.ρ (σ₀ w) ((M w).H.e (projAt w.val m)) (x w))))
    (l : ℕ → ℂ)
    (base : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev →
      harmonicDegreeOne (W p) ν (B u₁) = ((Real.sqrt p:ℂ)*l p) • B u₁)
    : ∃ (A : Ideal (𝓞 ℚ)) (z : harmonicFiniteSmooth ν (fun _ => 2*n+1)),
      A ≠ 0 ∧ z.val = B u₁ ∧ z.val ≠ 0 ∧
      z.val ∈ KLFixed ν (harmonicArchSpace ν (fun _ => 2*n+1)) A ∧
      ∀ p : ℕ, p.Prime → ∃ d e : ℂ,
        harmonicTranslateLaw (harmonicUpperAxis n (harmonicRealization ν (fun _ => 2*n+1) z)) p d e := by
  have hd : D.natAbs ≠ 0 := by
    rcases hD with h | ⟨d,rfl,_,hd⟩
    · exact h.2.ne_zero
    rw [Int.natAbs_mul]
    exact mul_ne_zero (by decide) hd.ne_zero
  let r := fun w : E => ((J w).label (σ₀ w)).1
  let A := wwLevelIdeal E r
  have lev (w : P) (hw : w ∈ E) : localExponent A w = ((J w).label (σ₀ w)).1 := by
    rw [show A = wwLevelIdeal E r from rfl,wwLevelIdeal_exponent,dif_pos hw]
  let k : InfinitePlace ℚ → ℕ := fun _ => 2*n+1
  let z : harmonicFiniteSmooth ν k := ⟨B u₁,smu⟩
  have nz : B u₁ ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [norm]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      norm_ne_zero_iff.mpr (harmonic_axis_new_nonzero M J σ₀ i)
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
  have hn := wwLevelIdeal_ne E r
  refine ⟨A,z,hn,rfl,nz,fix,?_⟩
  intro p pr
  have hw := (harmonic_rat_place p pr).2
  by_cases h : p ∣ Nlev
  · have mem : W p ∈ E := mem_image.mpr ⟨p,Nat.mem_primeFactors.mpr
      ⟨pr,dvd_mul_of_dvd_left h _,mul_ne_zero hN.ne_zero hd⟩,rfl⟩
    let i : E := ⟨W p,mem⟩
    have hi : ((J i).label (σ₀ i)).1 = 1 := by
      rw [cond,hw]
      exact Nat.factorization_eq_one_of_squarefree hN pr h
    have hc : Continuous (fun y => Φ y u₁) := eq ▸ (harmonicRealization ν k z).continuous
    have rep : ⇑u.val =ᵐ[traceVolume (finitePGLHaar ℚ) ν] fun y => Φ y u₁ :=
      (harmonic_realization_ae ν k z).trans (Filter.EventuallyEq.of_eq eq)
    have hu := harmonic_steinberg_slot_U ν M J σ₀ E Φ aa n A hn u hc rep i p pr hw hi
    have ne : (Real.sqrt p:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (by exact_mod_cast pr.pos)).ne'
    rw [eq]
    exact ⟨_,_,harmonic_level_U_translate n p pr.pos _ (-(labelSign ((J i).label (σ₀ i)).2:ℂ) /
      (Real.sqrt p:ℂ)) (by intro y; rw [hu,mul_div_cancel₀ _ ne])⟩
  have away : localExponent A (W p) = 0 := by
    by_cases mem : W p ∈ E
    · rw [lev _ mem,cond,hw,Nat.factorization_eq_zero_of_not_dvd h]
    rw [show A = wwLevelIdeal E r from rfl,wwLevelIdeal_exponent,dif_neg mem]
  exact ⟨_,_,harmonic_good_pointwise ν (W p) A n u _ (harmonicRealization ν k z).continuous
    (harmonic_realization_ae ν k z) away p pr hw (l p) (base p pr h)⟩
include hN hD in
theorem harmonic_actual_expansion
    (j : InfinitePlace ℚ)
    (exh : ∀ w, harmonicExhaustiveTemperedDual w (M w))
    (fell : ∀ w, harmonicFell (M w).D (σ₀ w))
    (ir : ∀ w i, harmonicHilbertIrred (M w).D i)
    (cond : ∀ v, ((J v).label (σ₀ v)).1 = Nlev.factorization (harmonicRatNorm v))
    (n : ℕ)
    (B : MultilinearMap ℂ (fun i : E => (M i).D.X (σ₀ i)) H)
    (norm : ∀ x, ‖B x‖ = ∏ i, ‖x i‖)
    (smu : B u₁ ∈ harmonicFiniteSmooth ν (fun _ => 2*n+1))
    (tail : ∀ y ∈ omittedUnits E, ∀ x, R (y,1) (B x) = B x)
    (act : ∀ (w : E) (m : InvertibleAt w.val) x, R (harmonicInsert w.val m) (B x) =
      B (Function.update x w ((M w).D.ρ (σ₀ w) ((M w).H.e (projAt w.val m)) (x w))))
    (l : ℕ → ℂ)
    (base : ∀ p : ℕ, p.Prime → ¬ p ∣ Nlev →
      harmonicDegreeOne (W p) ν (B u₁) = ((Real.sqrt p:ℂ)*l p) • B u₁)
    : ∃ (Ξ : G →* ℂ) (U : H ≃ₗᵢ[ℂ] H) (σ : ∀ w, (M w).D.Ω)
      (V : ∀ w, (M w).D.X (σ₀ w) ≃ₗᵢ[ℂ] (M w).D.X (σ w))
      (x y : harmonicFiniteSmooth ν (fun _ => 2*n+1)),
      (∀ w (m : InvertibleAt w) v, (M w).D.ρ (σ w) ((M w).H.e (projAt w m)) (V w v) =
        Ξ (harmonicInsert w m) • V w ((M w).D.ρ (σ₀ w) ((M w).H.e (projAt w m)) v)) ∧
      (∀ g v, R g (U v) = Ξ g • U (R g v)) ∧
      (∀ b : (AdeleRing (𝓞 ℚ) ℚ)ˣ, Ξ (mellinRepresentative b) =
        (harmonicIdeleClass hD j (b : mellinClass ℚ)).val) ∧
      x.val = B u₁ ∧ y.val = U (B (fun i => (V i).symm (harmonicAxisNew M J σ i))) ∧
      let a := harmonicAxisPositive (harmonicUpperAxis n (harmonicRealization ν (fun _ => 2*n+1) x))
      let b := harmonicAxisPositive (harmonicUpperAxis n (harmonicRealization ν (fun _ => 2*n+1) y))
      a 1 ≠ 0 ∧ b 1 ≠ 0 ∧
      (∀ i : ℕ, 0 < i → b i / b 1 = (rationalKronecker D i:ℂ) * (a i / a 1)) ∧
      ∀ s : ℂ, (n:ℝ)+3 < s.re →
        let t := fun i : ℕ => (b (i+1)/b 1) / (↑((i:ℝ)+1):ℂ)^s
        let r := fun i : ℕ => (rationalKronecker D (i+1):ℂ) *
          (a (i+1)/a 1) / (↑((i:ℝ)+1):ℂ)^s
        Summable (fun i => ‖t i‖) ∧ Summable (fun i => ‖r i‖) ∧ HasSum t (∑' i, r i) := by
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
  obtain ⟨Ξ,ψ,U,σ,V,hc,sq,tor,hψ,lift,hm,inv,tr,off,det,un,ram⟩ :=
    harmonic_actual_twist hD ν M J σ₀ j exh fell ir small
  letI : ∀ p : ↥B₀, Fact (Nat.Prime p.val) := fun p => ⟨Nat.prime_of_mem_primeFactors p.property⟩
  letI : ∀ p : ↥B₀, NeZero (rationalModulus D p) := fun p =>
    ⟨by rw [rational_modulus_pow]; exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
  obtain ⟨N,x,hn,hx,hne,hv,law⟩ :=
    harmonic_original_prime_laws ν Nlev D hN hD M J σ₀ cond n B norm smu tail act l base
  have sub' (p : ℕ) (hp : p ∈ B₀) : W p ∈ E := sub (mem_image_of_mem _ hp)
  have away (v : ↥(E \ (B₀).image W)) : ¬ (harmonicRatNorm v.val:ℤ) ∣ D := by
    intro h
    apply (mem_sdiff.mp v.property).2
    refine mem_image.mpr ⟨_,Nat.mem_primeFactors.mpr ⟨harmonic_rat_prime v.val,?_,hd⟩,
      harmonic_rat_inverse v.val⟩
    simpa using Int.natAbs_dvd_natAbs.mpr h
  obtain ⟨χ,c,hp,hq,hk,hnc,_,smooth⟩ := harmonic_gauss_common ν M J σ₀ σ hD E sub'
    (fun i => V i) B (by
      intro i g t
      obtain ⟨b,rfl⟩ := pglAt_surj i.val g
      have e : originalEquiv i.val (M i) (pglAtHomeo i.val (projAt i.val b)) =
          (M i).H.e (projAt i.val b) := by
        change (M i).H.e ((pglAtHomeo i.val).symm (pglAtHomeo i.val _)) = _
        rw [Homeomorph.symm_apply_apply]
      rw [e]
      exact act i b t) N (by rw [← hx]; exact hv.2)
    (fun p b t => by exact (det _ b t).trans (by rw [(ram p p.property).1]))
    (fun p => ir _) (fun p => small p p.property)
    (fun v => (harmonic_rat_unit D hD v.val (away v)).unit)
    (fun v b t => by exact (det _ b t).trans (by rw [(un _ (away v)).1]))
  let k : InfinitePlace ℚ → ℕ := fun _ => 2*n+1
  obtain ⟨he,_,hy,_⟩ := smooth k Ξ U hc sq tr inv smu
  let y : harmonicFiniteSmooth ν k := ⟨_,hy⟩
  have eq : U (harmonicGaussLpVector ν χ x.val) = c • y.val := by rw [hx]; exact he
  obtain ⟨_,upper⟩ := harmonic_gauss_upper_realized ν χ n x y Ξ U hc sq tr ψ hψ lift hm c eq
  let v : KLFixed ν (harmonicArchSpace ν k) N := ⟨_,hv⟩
  have nz : v ≠ 0 := fun h => hne (congrArg Subtype.val h)
  have hf := harmonic_level_first ν n N hn v nz _ (harmonicRealization ν k x).continuous
    (harmonic_realization_ae ν k x) law
  obtain ⟨_,nonzero,coeff⟩ := harmonic_gauss_expansion_coeff ν χ n x y hp hq N hv c hnc upper hf
  refine ⟨Ξ,U,σ,V,x,y,det,tr,tor,hx,rfl,hf,nonzero,?_⟩
  constructor
  · intro i hi
    rw [← hk i hi]
    exact (coeff i hi).2
  intro s hs t r
  have per := harmonic_axis_period n _ N ((harmonic_realization_level ν k N x).mp hv)
  obtain ⟨pt,_,_⟩ := harmonic_gauss_analytic χ n (harmonicRealization ν k x) per
    (harmonic_upper_hol n _ (harmonic_realization_point ν k x))
    (harmonic_strip_zero _ per (harmonic_upper_strip ν n x))
  have ht : Summable (fun i => ‖t i‖) := harmonic_normalized_right ν n y
    (fun w => mul_left_cancel₀ hnc (by rw [upper,upper,pt])) s hs
  have htr : t = r := by
    funext i
    unfold t r
    rw [(coeff (i+1) (Nat.succ_pos i)).2,hk _ (Nat.succ_pos i)]
  rw [← htr]
  exact ⟨ht,ht,ht.of_norm.hasSum⟩

end QuadraticTwists.Hilbert.Hecke
